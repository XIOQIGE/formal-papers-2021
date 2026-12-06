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
public import Papers.arxiv_2107_09025.CyclesIntegral
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spum and Sum-Diameter Bounds for Cycle Graphs

Formalization of Section 4 (`\label{section: spum cycle}`, Remark 4.1 and Theorem 4.2) and the
cycle results of Section 9 (`\label{proposition: trivial C_n uspum bounds}`, Propositions 9.1 and
9.2) of Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum graphs"*
(`arXiv:2107.09025`). Section 5 (`ispum` of cycles) is re-exported via `CyclesIntegral`.

## Main declarations

- `two_le_sumNumber_cycleGraph`, `sumNumber_cycleGraph_four`, `sumNumber_cycleGraph_of_ne_four`:
  $\sigma(C_4) = 3$ and $\sigma(C_n) = 2$ for $n \ge 3, n \ne 4$
- `spum_cycleGraph_three`, `spum_cycleGraph_four` (Remark 4.1), `spum_cycleGraph_five`,
  `spum_cycleGraph_five_ne_nine`, `spum_cycleGraph_eq_of_ge_six`, `spum_cycleGraph`: exact
  $\mathrm{spum}(C_n)$ for all $n \ge 3$
- `sumDiameter_cycleGraph_bounds` (Prop. 9.1) and `integralSumDiameter_cycleGraph_bounds`
  (Prop. 9.2): $2n - 2 \le \mathrm{sd}(C_n) \le 2n - 1$ and
  $2n - 5 \le \mathrm{isd}(C_n) \le 2n - 1$ for $n \ge 4$

## Formalization Notes

- `\label{theorem: spum C_n}` (`main.tex:337` in `arXiv:2107.09025`) states
  $\mathrm{spum}(C_n) = 2n - 1$ for all $n \ge 4$, which gives $9$ at $n = 5$, whereas
  $\mathrm{spum}(C_5) = 10$ (attained by $\{1, 2, 4, 5, 6, 8, 11\}$). We prove the counterexample
  `spum_cycleGraph_five_ne_nine`, the exact value `spum_cycleGraph_five`, the sharp repaired
  classification `spum_cycleGraph`, and Prop. 9.1 via the $C_5 + 3K_1$ witness
  $\{3, 4, 5, 6, 8, 10, 11, 12\}$.
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset

/-! ### 1. Sum Numbers $\sigma(C_n)$ -/

private lemma finite_pos_cycle_labeling (verts isos : List ℤ)
    (hpos : ∀ x ∈ verts.toFinset ∪ isos.toFinset, 0 < x)
    (hcert :
      let n := verts.length; let k := isos.length; let L := verts.toFinset ∪ isos.toFinset
      verts.Nodup ∧ isos.Nodup ∧ (∀ x ∈ verts, x ∉ isos) ∧
      (∀ i : Fin n, ∀ j : Fin n, i ≠ j →
        (verts[i.1] + verts[j.1] ∈ L ↔ (i - j).val = 1 ∨ (j - i).val = 1)) ∧
      (∀ j : Fin k, ∀ x ∈ L, isos[j.1] ≠ x → isos[j.1] + x ∉ L)) :
    IsSumLabelingWith (SimpleGraph.cycleGraph verts.length) isos.length
      (verts.toFinset ∪ isos.toFinset) :=
  ⟨hpos, finite_cycle_labeling verts isos hcert⟩

private lemma two_le_of_pos_labeling_minDegree_two {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : ∀ v : V, 2 ≤ G.degree v)
    {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) : 2 ≤ k := by
  classical
  let S := vertexLabels e
  have hS : S.Nonempty := by obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, mem_image_of_mem _ (mem_univ v)⟩
  obtain ⟨vₙ, _, hvₙ⟩ := mem_image.mp (S.max'_mem hS)
  have hdeg : 1 < (G.neighborFinset vₙ).card := by
    rw [G.card_neighborFinset_eq_degree]; have := hmin vₙ; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hdeg
  let s₁ := (e (Sum.inl vₙ)).1 + (e (Sum.inl u₁)).1
  let s₂ := (e (Sum.inl vₙ)).1 + (e (Sum.inl u₂)).1
  have hmem : ∀ {u}, u ∈ G.neighborFinset vₙ → (e (Sum.inl vₙ)).1 + (e (Sum.inl u)).1 ∈ L \ S := by
    intro u hu
    have ha := (inducedSumGraph_adj.mp (e.map_adj_iff.mpr
      (addIsolated_adj_inl_inl.mpr ((G.mem_neighborFinset vₙ u).mp hu)))).2
    have hpos := hp _ (e (Sum.inl u)).2
    exact mem_sdiff.mpr ⟨ha, fun hm ↦ by have := S.le_max' _ hm; linarith⟩
  have hs_ne : s₁ ≠ s₂ := fun hEq ↦ hne <| Sum.inl.inj <| e.injective <| Subtype.ext <| by
    dsimp [s₁, s₂] at hEq; omega
  have hsub : ({s₁, s₂} : Finset ℤ) ⊆ L \ S := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact hmem hu₁
    · rw [mem_singleton.mp hx]; exact hmem hu₂
  have hc := card_le_card hsub
  rw [card_pair hs_ne, card_sdiff_of_subset (vertexLabels_subset e), card_eq_add_isolated e,
    card_vertexLabels e] at hc; omega

/-- For `n ≥ 3`, `2 ≤ sumNumber (SimpleGraph.cycleGraph n)`. -/
lemma two_le_sumNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ sumNumber (SimpleGraph.cycleGraph n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨L, hp, _⟩ := exists_spum_labeling (SimpleGraph.cycleGraph n)
  obtain ⟨e⟩ := hp.2
  exact two_le_of_pos_labeling_minDegree_two (fun v ↦ (cycleGraph_degree hn v).ge) hp.1 e

private lemma fin4_props (v : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj v (v + 1) ∧ (SimpleGraph.cycleGraph 4).Adj v (v + 3) ∧
    (SimpleGraph.cycleGraph 4).Adj (v + 2) (v + 1) ∧
    (SimpleGraph.cycleGraph 4).Adj (v + 2) (v + 3) ∧
    v + 1 ≠ v ∧ v + 2 ≠ v ∧ v + 3 ≠ v ∧ v + 1 ≠ v + 3 ∧
    ∀ u : Fin 4, u = v ∨ u = v + 1 ∨ u = v + 2 ∨ u = v + 3 := by
  fin_cases v <;> decide

private lemma cycle3_pos_labeling :
    IsSumLabelingWith (SimpleGraph.cycleGraph 3) 2
      (([2, 3, 5] : List ℤ).toFinset ∪ ([7, 8] : List ℤ).toFinset) :=
  finite_pos_cycle_labeling [2, 3, 5] [7, 8] (by decide) (by decide)

private lemma cycle4_pos_labeling :
    IsSumLabelingWith (SimpleGraph.cycleGraph 4) 3
      (([3, 5, 4, 6] : List ℤ).toFinset ∪ ([8, 9, 10] : List ℤ).toFinset) :=
  finite_pos_cycle_labeling [3, 5, 4, 6] [8, 9, 10] (by decide) (by decide)

private lemma cycle5_pos_labeling :
    IsSumLabelingWith (SimpleGraph.cycleGraph 5) 2
      (([1, 4, 2, 6, 5] : List ℤ).toFinset ∪ ([8, 11] : List ℤ).toFinset) :=
  finite_pos_cycle_labeling [1, 4, 2, 6, 5] [8, 11] (by decide) (by decide)

private lemma cycle5_sd_labeling :
    IsSumLabelingWith (SimpleGraph.cycleGraph 5) 3
      (([3, 5, 6, 4, 8] : List ℤ).toFinset ∪ ([10, 11, 12] : List ℤ).toFinset) :=
  finite_pos_cycle_labeling [3, 5, 6, 4, 8] [10, 11, 12] (by decide) (by decide)

/-- **Harary (1990)**: `sumNumber (SimpleGraph.cycleGraph 4) = 3` ($\sigma(C_4) = 3$). -/
theorem sumNumber_cycleGraph_four : sumNumber (SimpleGraph.cycleGraph 4) = 3 := by
  refine le_antisymm (sumNumber_le_of_isSumLabelingWith cycle4_pos_labeling) ?_
  classical
  obtain ⟨L, ⟨hp, ⟨e⟩⟩, _⟩ := exists_spum_labeling (SimpleGraph.cycleGraph 4)
  have hge2 := two_le_of_pos_labeling_minDegree_two
    (fun v ↦ (cycleGraph_degree (by decide) v).ge) hp e
  by_contra hlt
  have hσ2 : sumNumber (SimpleGraph.cycleGraph 4) = 2 := by omega
  let S := vertexLabels e
  have hS : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin 4))⟩
  obtain ⟨v, _, hv⟩ := mem_image.mp (S.max'_mem hS)
  obtain ⟨ha1, ha3, hb1, hb3, hn10, hn20, hn30, hn13, hexh⟩ := fin4_props v
  let f : Fin 4 → ℤ := fun i ↦ (e (Sum.inl i)).1
  have hf_inj : Function.Injective f := fun i j h ↦ Sum.inl.inj (e.injective (Subtype.ext h))
  have hf_pos : ∀ i, 0 < f i := fun i ↦ hp _ (e (Sum.inl i)).2
  have hf_le : ∀ i, f i ≤ f v := fun i ↦ by
    have hm : f i ≤ S.max' hS := S.le_max' _ (mem_image_of_mem _ (mem_univ i))
    change f v = S.max' hS at hv; omega
  have hsumL : ∀ {i j}, (SimpleGraph.cycleGraph 4).Adj i j → f i + f j ∈ L := fun h ↦
    (inducedSumGraph_adj.mp (e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr h))).2
  let d := f v; let w := f (v + 2); let u₁ := min (f (v + 1)) (f (v + 3))
  let u₂ := max (f (v + 1)) (f (v + 3))
  have h13_ne : f (v + 1) ≠ f (v + 3) := hf_inj.ne hn13
  have hu_lt : u₁ < u₂ := lt_of_le_of_ne min_le_max
    (by rcases lt_or_gt_of_ne h13_ne with h | h <;> simp [u₁, u₂, h.le, h.ne])
  have hu₁_pos : 0 < u₁ := lt_min (hf_pos _) (hf_pos _)
  have hw_lt : w < d := lt_of_le_of_ne (hf_le _) (hf_inj.ne hn20)
  have hu₂_lt : u₂ < d := max_lt (lt_of_le_of_ne (hf_le _) (hf_inj.ne hn10))
    (lt_of_le_of_ne (hf_le _) (hf_inj.ne hn30))
  have hdu₁ : d + u₁ ∈ L := by
    dsimp [u₁]; rcases le_total (f (v + 1)) (f (v + 3)) with h | h
    · rw [min_eq_left h]; exact hsumL ha1
    · rw [min_eq_right h]; exact hsumL ha3
  have hdu₂ : d + u₂ ∈ L := by
    dsimp [u₂]; rcases le_total (f (v + 1)) (f (v + 3)) with h | h
    · rw [max_eq_right h]; exact hsumL ha3
    · rw [max_eq_left h]; exact hsumL ha1
  have hwu₁ : w + u₁ ∈ L := by
    dsimp [u₁]; rcases le_total (f (v + 1)) (f (v + 3)) with h | h
    · rw [min_eq_left h]; exact hsumL hb1
    · rw [min_eq_right h]; exact hsumL hb3
  have hwu₂ : w + u₂ ∈ L := by
    dsimp [u₂]; rcases le_total (f (v + 1)) (f (v + 3)) with h | h
    · rw [max_eq_right h]; exact hsumL hb3
    · rw [max_eq_left h]; exact hsumL hb1
  have hLS_eq : L \ S = {d + u₁, d + u₂} := by
    refine (eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · rcases mem_insert.mp hz with rfl | hz
      · exact mem_sdiff.mpr ⟨hdu₁, fun hm ↦ by have := S.le_max' _ hm; change d = _ at hv; omega⟩
      · rw [mem_singleton.mp hz]
        exact mem_sdiff.mpr ⟨hdu₂, fun hm ↦ by have := S.le_max' _ hm; change d = _ at hv; omega⟩
    · rw [card_sdiff_of_subset (vertexLabels_subset e), card_eq_add_isolated e,
        card_vertexLabels e, card_pair (by omega)]; omega
  have hdu₁_iso : d + u₁ ∈ L \ S := hLS_eq ▸ mem_insert_self _ _
  have hwu₁_S : w + u₁ ∈ S := by
    by_contra hnot
    have hm : w + u₁ ∈ ({d + u₁, d + u₂} : Finset ℤ) := hLS_eq ▸ mem_sdiff.mpr ⟨hwu₁, hnot⟩
    simp only [mem_insert, mem_singleton] at hm; omega
  obtain ⟨u, _, hu⟩ := mem_image.mp hwu₁_S
  have hw_pos : 0 < w := hf_pos (v + 2)
  have hu_cases : w + u₁ = u₂ ∨ w + u₁ = d := by
    rcases hexh u with rfl | rfl | rfl | rfl
    · exact Or.inr hu.symm
    · left; change f (v + 1) = w + u₁ at hu
      rcases le_total (f (v + 1)) (f (v + 3)) with h | h
      · have : u₁ = f (v + 1) := min_eq_left h; omega
      · have : u₂ = f (v + 1) := max_eq_left h; omega
    · change w = w + u₁ at hu; omega
    · left; change f (v + 3) = w + u₁ at hu
      rcases le_total (f (v + 1)) (f (v + 3)) with h | h
      · have : u₂ = f (v + 3) := max_eq_right h; omega
      · have : u₁ = f (v + 3) := min_eq_right h; omega
  rcases hu_cases with h | h
  · have hw_eq : (e (Sum.inl (v + 2))).1 = w := rfl
    exact isolated_not_sum_mem e hdu₁_iso (e (Sum.inl (v + 2))).2 (by rw [hw_eq]; linarith)
      (by convert hdu₂ using 1; rw [hw_eq]; linarith)
  · have hwu₂_LS : w + u₂ ∈ ({d + u₁, d + u₂} : Finset ℤ) :=
      hLS_eq ▸ mem_sdiff.mpr ⟨hwu₂, fun hm ↦ by have := S.le_max' _ hm; change d = _ at hv; omega⟩
    simp only [mem_insert, mem_singleton] at hwu₂_LS
    have hu₁L : u₁ ∈ L := by
      dsimp [u₁]; rcases le_total (f (v + 1)) (f (v + 3)) with hle | hle
      · rw [min_eq_left hle]; exact (e (Sum.inl (v + 1))).2
      · rw [min_eq_right hle]; exact (e (Sum.inl (v + 3))).2
    exact isolated_not_sum_mem e hdu₁_iso hu₁L (by omega) (by convert hdu₂ using 1; omega)

private lemma exists_cycleGraph_pos_labeling_ge_six {n : ℕ} (hn : 6 ≤ n) :
    ∃ L : Finset ℤ, IsSumLabelingWith (SimpleGraph.cycleGraph n) 2 L ∧
      labelRange L = 2 * n - 1 := by
  let a : ℤ := 2 * (n / 2 : ℕ) - 2; let m : ℤ := 2 * ((n + 1) / 2 : ℕ)
  let f : Fin n → ℤ := fun i ↦
    if i.1 = 0 then a else if i.1 % 2 = 1 then a + i.1 else a + m - i.1
  let iso : Fin 2 → ℤ := fun j ↦ if j.1 = 0 then a + 2 * n - 3 else a + 2 * n - 1
  let L : Finset ℤ := Icc a (a + n - 1) ∪ {a + 2 * n - 3, a + 2 * n - 1}
  have hf_mem : ∀ i : Fin n, f i ∈ Icc a (a + n - 1) := fun i ↦ by
    have hi := i.2; dsimp [f]; split_ifs <;> rw [mem_Icc] <;> (dsimp [a, m] at *; omega)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hi := i.2; have hj := j.2; dsimp [f] at hij
    split_ifs at hij <;> exact Fin.ext (by dsimp [a, m] at *; omega)
  have hf_img : univ.image f = Icc a (a + n - 1) := by
    refine eq_of_subset_of_card_le
      (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hf_mem i) ?_
    rw [card_image_of_injective _ hf_inj, card_fin, Int.card_Icc]; dsimp [a]; omega
  have hiso_inj : Function.Injective iso := fun j₁ j₂ h ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [iso] at h <;> first | rfl | omega
  have hiso_img : univ.image iso = {a + 2 * n - 3, a + 2 * n - 1} := by
    ext x; simp only [iso, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp at hj <;> omega,
      fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, by simp⟩, ⟨1, by simp⟩]⟩
  have hL_mem : ∀ z : ℤ, z ∈ L ↔ (a ≤ z ∧ z ≤ a + n - 1) ∨
      z = a + 2 * n - 3 ∨ z = a + 2 * n - 1 := fun z ↦ by
    simp only [L, mem_union, mem_Icc, mem_insert, mem_singleton]
  have hcyc : ∀ i j : Fin n, i ≠ j → (f i + f j ∈ L ↔ (i - j).val = 1 ∨ (j - i).val = 1) := by
    intro i j hij; have hi := i.2; have hj := j.2; have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hdiff : ((i - j).val = 1 ∨ (j - i).val = 1) ↔
        (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ (i.1 = 0 ∧ j.1 = n - 1) ∨ (j.1 = 0 ∧ i.1 = n - 1)) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.sub_val_of_le hlt.le]; omega
      · rw [Fin.sub_val_of_le hlt.le, Fin.coe_sub_iff_lt.mpr hlt]; omega
    rw [hL_mem, hdiff]; dsimp [f]; split_ifs <;> (dsimp [a, m] at *; omega)
  refine ⟨L, ⟨fun x hx ↦ by rw [hL_mem] at hx; dsimp [a] at *; omega, ⟨addIsolatedCycleIso f iso
    (by rw [hf_img, hiso_img]) hf_inj hiso_inj
    (fun i j ↦ by have := mem_Icc.mp (hf_mem i); fin_cases j <;> dsimp [iso] <;> omega)
    hcyc (fun j x hx hne hm ↦ by
      rw [hL_mem] at hx hm
      fin_cases j <;> dsimp [iso] at hne hm <;> (dsimp [a] at *; omega))⟩⟩, ?_⟩
  have hL_ne : L.Nonempty := ⟨a, (hL_mem a).mpr (Or.inl ⟨le_rfl, by omega⟩)⟩
  have hr := labelRange_eq_of_bounds hL_ne ((hL_mem a).mpr (Or.inl ⟨le_rfl, by omega⟩))
    (fun x hx ↦ by rw [hL_mem] at hx; omega)
    ((hL_mem (a + 2 * n - 1)).mpr (Or.inr (Or.inr rfl)))
    (fun x hx ↦ by rw [hL_mem] at hx; omega)
  omega

/-- **Harary (1990)**: for `n ≥ 3` with `n ≠ 4`, `sumNumber (SimpleGraph.cycleGraph n) = 2`. -/
theorem sumNumber_cycleGraph_of_ne_four {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 4) :
    sumNumber (SimpleGraph.cycleGraph n) = 2 := by
  refine le_antisymm ?_ (two_le_sumNumber_cycleGraph hn)
  rcases eq_or_lt_of_le hn with rfl | h4
  · exact sumNumber_le_of_isSumLabelingWith cycle3_pos_labeling
  · rcases eq_or_lt_of_le (show 5 ≤ n by omega) with rfl | h6
    · exact sumNumber_le_of_isSumLabelingWith cycle5_pos_labeling
    · obtain ⟨L, hL, _⟩ := exists_cycleGraph_pos_labeling_ge_six h6
      exact sumNumber_le_of_isSumLabelingWith hL

/-! ### 2. Positive Cycle-Walk Search Engine and Spum of Cycles (Section 4) -/

private def hasMemPos : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, y => (x == y) || hasMemPos xs y

private lemma hasMemPos_iff_mem : ∀ (xs : List ℕ) (y : ℕ), hasMemPos xs y = true ↔ y ∈ xs
  | [], _ => by simp [hasMemPos]
  | x :: xs, y => by
    simp only [hasMemPos, Bool.or_eq_true, beq_iff_eq, List.mem_cons, hasMemPos_iff_mem xs y]
    exact ⟨fun h ↦ h.imp Eq.symm id, fun h ↦ h.imp Eq.symm id⟩

private def degInPos (a1 : ℕ) (xs : List ℕ) (u : ℕ) : ℕ :=
  (xs.filter (fun w ↦ w != u && hasMemPos xs (u + w + a1))).length

private lemma length_filter_disjoint_or {α : Type*} (l : List α) (p q : α → Bool)
    (hdisj : ∀ a ∈ l, ¬ (p a = true ∧ q a = true)) :
    (l.filter (fun a ↦ p a || q a)).length =
      (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hdisj' : ∀ b ∈ l, ¬ (p b = true ∧ q b = true) := fun b hb ↦ hdisj b (by simp [hb])
    have ha := hdisj a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private lemma degInPos_le_two {a1 : ℕ} {M : Finset ℕ} {xs : List ℕ} {u : ℕ}
    (hnd : xs.Nodup) (hsub : ∀ z ∈ xs, z ∈ M) (hu : u ∈ M)
    (hdeg : ∀ v ∈ M, (M.filter (fun w ↦ w ≠ v ∧ v + w + a1 ∈ M)).card ≤ 2) :
    degInPos a1 xs u ≤ 2 := by
  dsimp [degInPos]
  let f := xs.filter (fun w ↦ w != u && hasMemPos xs (u + w + a1))
  have hf_nd : f.Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hf_nd]
  refine (card_le_card fun w hw ↦ ?_).trans (hdeg u hu)
  rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne, hasMemPos_iff_mem] at hw
  exact mem_filter.mpr ⟨hsub w hw.1, hw.2.1, hsub _ hw.2.2⟩

private lemma degInPos_cons_self {a1 x : ℕ} {xs : List ℕ} (ha1 : 1 ≤ a1) (hx : x ∉ xs) :
    degInPos a1 (x :: xs) x = (xs.filter (fun y ↦ hasMemPos xs (x + y + a1))).length := by
  dsimp [degInPos]; rw [List.filter_cons]; simp only [bne_self_eq_false, Bool.false_and]
  congr 1; refine List.filter_congr fun y hy ↦ ?_
  have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
  have hsum : x + y + a1 ≠ x := by omega
  have hne : (y != x) = true := bne_iff_ne.mpr hyx
  have heq : (x == x + y + a1) = false := beq_false_of_ne hsum.symm
  simp only [hasMemPos, hne, heq, Bool.false_or, Bool.true_and]

private lemma degInPos_cons_ne {a1 x y : ℕ} {xs : List ℕ} (ha1 : 1 ≤ a1)
    (hnd : xs.Nodup) (hx : x ∉ xs) (hy : y ∈ xs) :
    degInPos a1 (x :: xs) y = degInPos a1 xs y +
      (if hasMemPos xs (x + y + a1) = true then 1 else 0) +
      (if (decide (y + a1 ≤ x) && decide (2 * y + a1 ≠ x) &&
          hasMemPos xs (x - (y + a1))) = true then 1 else 0) := by
  have hyx : x ≠ y := fun h ↦ hx (h ▸ hy)
  dsimp [degInPos]; rw [List.filter_cons]
  have hhead : (x != y && hasMemPos (x :: xs) (y + x + a1)) = hasMemPos xs (x + y + a1) := by
    have hne : (x != y) = true := bne_iff_ne.mpr hyx
    have heq : (x == x + y + a1) = false := beq_false_of_ne (by omega)
    have hxy : y + x + a1 = x + y + a1 := by omega
    rw [hxy]; simp only [hasMemPos, hne, heq, Bool.false_or, Bool.true_and]
  have htail_eq :
      (xs.filter (fun w ↦ w != y && hasMemPos (x :: xs) (y + w + a1))) =
      (xs.filter (fun w ↦ (w != y && hasMemPos xs (y + w + a1)) ||
        (w != y && decide (y + w + a1 = x)))) := by
    refine List.filter_congr fun w _ ↦ ?_
    simp only [hasMemPos]
    cases (w != y)
    · simp
    · simp only [Bool.true_and, Bool.or_comm]
      congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact eq_comm
  have hdisj : ∀ w ∈ xs, ¬ ((w != y && hasMemPos xs (y + w + a1)) = true ∧
      (w != y && decide (y + w + a1 = x)) = true) := by
    intro w _ ⟨h1, h2⟩
    have hm := (hasMemPos_iff_mem xs _).mp (Bool.and_eq_true_iff.mp h1).2
    have he := decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp h2).2
    exact hx (he ▸ hm)
  have hsplit := length_filter_disjoint_or xs (fun w ↦ w != y && hasMemPos xs (y + w + a1))
    (fun w ↦ w != y && decide (y + w + a1 = x)) hdisj
  have hlen2 : (xs.filter (fun w ↦ w != y && decide (y + w + a1 = x))).length =
      if (decide (y + a1 ≤ x) && decide (2 * y + a1 ≠ x) &&
          hasMemPos xs (x - (y + a1))) = true then 1 else 0 := by
    by_cases hc : (decide (y + a1 ≤ x) && decide (2 * y + a1 ≠ x) &&
        hasMemPos xs (x - (y + a1))) = true
    · rw [ite_eq_left hc]
      rcases Bool.and_eq_true_iff.mp hc with ⟨hc1, hmx⟩
      rcases Bool.and_eq_true_iff.mp hc1 with ⟨hle, hne⟩
      have hle' := decide_eq_true_iff.mp hle
      have hne' : 2 * y + a1 ≠ x := decide_eq_true_iff.mp hne
      have hmx' := (hasMemPos_iff_mem xs _).mp hmx
      let f := xs.filter (fun w ↦ w != y && decide (y + w + a1 = x))
      have hf_eq : f.toFinset = {x - (y + a1)} := by
        ext w; simp only [f, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
          decide_eq_true_eq, mem_singleton]
        exact ⟨fun ⟨_, hw1, hw2⟩ ↦ by omega, fun hw ↦ by subst hw; exact ⟨hmx', by omega, by omega⟩⟩
      rw [← List.toFinset_card_of_nodup (hnd.filter _), hf_eq, card_singleton]
    · rw [ite_eq_right hc]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w hw hfw
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hfw
      apply hc; simp only [Bool.and_eq_true, decide_eq_true_eq, hasMemPos_iff_mem]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      convert hw using 1; omega
  rw [htail_eq, hhead]
  cases hhd : hasMemPos xs (x + y + a1)
  · simp only [Bool.false_eq_true, ↓reduceIte, hsplit, hlen2, Nat.add_zero]
  · simp only [↓reduceIte, List.length_cons, hsplit, hlen2]
    exact Nat.add_right_comm _ _ _

@[inline] private def nlePos (a b : ℕ) : Bool := Nat.ble a b
@[inline] private def nltPos (a b : ℕ) : Bool := Nat.ble (a + 1) b

private def norm012 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ => 2

private lemma norm012_of_le_two {n : ℕ} (h : n ≤ 2) : norm012 n = n := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> rfl

private def getDegPos : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | x :: xs, d :: ds, u => if x == u then d else getDegPos xs ds u

private lemma getDegPos_eq {a1 : ℕ} (all : List ℕ) :
    ∀ {xs degs : List ℕ} {u : ℕ}, degs = xs.map (degInPos a1 all) → u ∈ xs →
      getDegPos xs degs u = degInPos a1 all u
  | [], _, _, _, hu => by simp at hu
  | _ :: _, [], _, hdegs, _ => by simp at hdegs
  | x :: xs, d :: ds, u, hdegs, hu => by
    simp only [List.map_cons, List.cons.injEq] at hdegs
    dsimp [getDegPos]
    by_cases hxu : x = u
    · subst hxu; simp [hdegs.1]
    · simp only [beq_false_of_ne hxu, Bool.false_eq_true, ↓reduceIte]
      exact getDegPos_eq all hdegs.2 ((List.mem_cons.mp hu).resolve_left (Ne.symm hxu))

private def addVertPosGo (a1 x : ℕ) (xs : List ℕ) :
    List ℕ → List ℕ → ℕ → Option (List ℕ × ℕ)
  | [], [], degX => if nlePos degX 2 then some ([], norm012 degX) else none
  | y :: ys, d :: ds, degX =>
      let e1 := hasMemPos xs (x + y + a1)
      let e2 := nlePos (y + a1) x && (2 * y + a1 != x) && hasMemPos xs (x - (y + a1))
      let dy := d + (if e1 then 1 else 0) + (if e2 then 1 else 0)
      let degX2 := degX + (if e1 then 1 else 0)
      if nltPos 2 dy || nltPos 2 degX2 then none
      else match addVertPosGo a1 x xs ys ds degX2 with
        | none => none
        | some (ds2, finDegX) => some (norm012 dy :: ds2, finDegX)
  | _, _, _ => none

private def addVertPos (a1 cap x : ℕ) (xs degs : List ℕ) (len : ℕ) :
    Option (List ℕ × List ℕ × ℕ) :=
  if hasMemPos xs x then some (xs, degs, len)
  else if nlePos cap len then none
  else match addVertPosGo a1 x xs xs degs 0 with
    | none => none
    | some (ndegs, degX) => some (x :: xs, degX :: ndegs, len + 1)

private def addListPos (a1 cap : ℕ) :
    List ℕ → List ℕ → List ℕ → ℕ → Option (List ℕ × List ℕ × ℕ)
  | [], xs, degs, len => some (xs, degs, len)
  | x :: zs, xs, degs, len =>
    match addVertPos a1 cap x xs degs len with
    | none => none
    | some (xs1, degs1, len1) => addListPos a1 cap zs xs1 degs1 len1

private lemma addVertPosGo_some {a1 x : ℕ} {M : Finset ℕ} {xs : List ℕ}
    (ha1 : 1 ≤ a1) (hx : x ∉ xs) (hxM : x ∈ M) (hnd : xs.Nodup) (hsub : ∀ z ∈ xs, z ∈ M)
    (hdeg : ∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ u + w + a1 ∈ M)).card ≤ 2) :
    ∀ ys ds degX, ys.Nodup → (∀ y ∈ ys, y ∈ xs) → ds = ys.map (degInPos a1 xs) →
      degX + (ys.filter (fun y ↦ hasMemPos xs (x + y + a1))).length =
        degInPos a1 (x :: xs) x →
      addVertPosGo a1 x xs ys ds degX =
        some (ys.map (degInPos a1 (x :: xs)), degInPos a1 (x :: xs) x)
  | [], [], degX, _, _, _, hsum => by
    have hdegX : degInPos a1 (x :: xs) x ≤ 2 :=
      degInPos_le_two (List.nodup_cons.mpr ⟨hx, hnd⟩)
        (fun z hz ↦ by rcases List.mem_cons.mp hz with rfl | hz; exacts [hxM, hsub z hz]) hxM hdeg
    simp only [List.filter_nil, List.length_nil, add_zero] at hsum
    have hnorm : norm012 (degInPos a1 (x :: xs) x) = degInPos a1 (x :: xs) x :=
      norm012_of_le_two hdegX
    simp [addVertPosGo, nlePos, hsum, hdegX, hnorm]
  | y :: ys, d :: ds, degX, hynd, hysub, hds, hsum => by
    have hyxs : y ∈ xs := hysub y (by simp)
    have hys_sub : ∀ z ∈ ys, z ∈ xs := fun z hz ↦ hysub z (by simp [hz])
    have hynd' : ys.Nodup := (List.nodup_cons.mp hynd).2
    have hds_cons : d = degInPos a1 xs y ∧ ds = ys.map (degInPos a1 xs) := by
      simpa [List.map_cons] using hds
    have he2_eq : (nlePos (y + a1) x && (2 * y + a1 != x) && hasMemPos xs (x - (y + a1))) =
        (decide (y + a1 ≤ x) && decide (2 * y + a1 ≠ x) && hasMemPos xs (x - (y + a1))) := by
      rw [Bool.eq_iff_iff]; simp [nlePos]
    have hdy_eq : degInPos a1 xs y +
        (if hasMemPos xs (x + y + a1) = true then 1 else 0) +
        (if (nlePos (y + a1) x && (2 * y + a1 != x) &&
          hasMemPos xs (x - (y + a1))) = true then 1 else 0) =
        degInPos a1 (x :: xs) y := by
      rw [he2_eq]; exact (degInPos_cons_ne ha1 hnd hx hyxs).symm
    have hdy_le : degInPos a1 (x :: xs) y ≤ 2 :=
      degInPos_le_two (List.nodup_cons.mpr ⟨hx, hnd⟩)
        (fun z hz ↦ by rcases List.mem_cons.mp hz with rfl | hz; exacts [hxM, hsub z hz])
        (hsub y hyxs) hdeg
    have hdegX_tot : degInPos a1 (x :: xs) x ≤ 2 :=
      degInPos_le_two (List.nodup_cons.mpr ⟨hx, hnd⟩)
        (fun z hz ↦ by rcases List.mem_cons.mp hz with rfl | hz; exacts [hxM, hsub z hz]) hxM hdeg
    rw [List.filter_cons] at hsum
    have hstep : degX + (if hasMemPos xs (x + y + a1) = true then 1 else 0) +
        (ys.filter (fun z ↦ hasMemPos xs (x + z + a1))).length =
        degInPos a1 (x :: xs) x := by
      cases hh : hasMemPos xs (x + y + a1) <;> simp [hh] at hsum ⊢ <;> omega
    have hdx2_le : degX + (if hasMemPos xs (x + y + a1) = true then 1 else 0) ≤ 2 := by omega
    have ih := addVertPosGo_some ha1 hx hxM hnd hsub hdeg ys ds
      (degX + if hasMemPos xs (x + y + a1) = true then 1 else 0)
      hynd' hys_sub hds_cons.2 hstep
    dsimp [addVertPosGo]
    rw [hds_cons.1, hdy_eq]
    have hcond : (nltPos 2 (degInPos a1 (x :: xs) y) ||
        nltPos 2 (degX + if hasMemPos xs (x + y + a1) = true then 1 else 0)) = false := by
      simp [nltPos, Bool.eq_false_iff]; omega
    rw [hcond, ite_eq_right Bool.false_ne_true, ih]
    simp [norm012_of_le_two hdy_le]
  | _ :: _, [], _, _, _, hds, _ => by simp at hds
  | [], _ :: _, _, _, _, hds, _ => by simp at hds

private lemma addVertPos_some {a1 cap x : ℕ} {M : Finset ℕ} {xs degs : List ℕ} {len : ℕ}
    (ha1 : 1 ≤ a1) (hcap : M.card ≤ cap) (hxM : x ∈ M)
    (hnd : xs.Nodup) (hsub : ∀ z ∈ xs, z ∈ M) (hlen : len = xs.length)
    (hdegs : degs = xs.map (degInPos a1 xs))
    (hdeg : ∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ u + w + a1 ∈ M)).card ≤ 2) :
    ∃ xs' degs' len', addVertPos a1 cap x xs degs len = some (xs', degs', len') ∧
      xs'.Nodup ∧ (∀ z ∈ xs', z ∈ M) ∧ (∀ z ∈ xs, z ∈ xs') ∧ x ∈ xs' ∧
      len' = xs'.length ∧ degs' = xs'.map (degInPos a1 xs') := by
  dsimp [addVertPos]
  by_cases hmem : x ∈ xs
  · rw [ite_eq_left ((hasMemPos_iff_mem xs x).mpr hmem)]
    exact ⟨xs, degs, len, rfl, hnd, hsub, fun _ h ↦ h, hmem, hlen, hdegs⟩
  · have hm_f : hasMemPos xs x = false := by
      cases h : hasMemPos xs x with
      | false => rfl
      | true => exact absurd ((hasMemPos_iff_mem xs x).mp h) hmem
    have hxs_lt : xs.length < M.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz ↦ hsub z (List.mem_toFinset.mp hz),
         fun heq ↦ hmem (List.mem_toFinset.mp (heq ▸ hxM))⟩)
    have hgo := addVertPosGo_some ha1 hmem hxM hnd hsub hdeg xs degs 0 hnd
      (fun _ h ↦ h) hdegs (by rw [zero_add, ← degInPos_cons_self ha1 hmem])
    have hcap_f : nlePos cap len = false := by simp [nlePos, Bool.eq_false_iff]; omega
    rw [hm_f, ite_eq_right Bool.false_ne_true, hcap_f, ite_eq_right Bool.false_ne_true, hgo]
    refine ⟨x :: xs, degInPos a1 (x :: xs) x :: xs.map (degInPos a1 (x :: xs)), len + 1,
      rfl, List.nodup_cons.mpr ⟨hmem, hnd⟩,
      fun z hz ↦ (List.mem_cons.mp hz).elim (fun he ↦ he ▸ hxM) (hsub z),
      fun _ hz ↦ List.mem_cons_of_mem x hz, List.mem_cons_self, by simp [hlen], rfl⟩

private lemma addListPos_some {a1 cap : ℕ} {M : Finset ℕ} :
    ∀ (zs xs degs : List ℕ) (len : ℕ), 1 ≤ a1 → M.card ≤ cap → (∀ z ∈ zs, z ∈ M) →
      xs.Nodup → (∀ z ∈ xs, z ∈ M) → len = xs.length → degs = xs.map (degInPos a1 xs) →
      (∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ u + w + a1 ∈ M)).card ≤ 2) →
      ∃ xs' degs' len', addListPos a1 cap zs xs degs len = some (xs', degs', len') ∧
        xs'.Nodup ∧ (∀ z ∈ xs', z ∈ M) ∧ (∀ z ∈ xs, z ∈ xs') ∧ (∀ z ∈ zs, z ∈ xs') ∧
        len' = xs'.length ∧ degs' = xs'.map (degInPos a1 xs')
  | [], xs, degs, len, _, _, _, hnd, hsub, hlen, hdegs, _ =>
    ⟨xs, degs, len, rfl, hnd, hsub, fun _ h ↦ h, fun _ h ↦ by simp at h, hlen, hdegs⟩
  | z :: zs, xs, degs, len, ha1, hcap, hzs, hnd, hsub, hlen, hdegs, hdeg => by
    obtain ⟨xs1, degs1, len1, hadd1, hnd1, hsub1, hkeep1, hz1, hlen1, hdegs1⟩ :=
      addVertPos_some ha1 hcap (hzs z (by simp)) hnd hsub hlen hdegs hdeg
    obtain ⟨xs2, degs2, len2, hadd2, hnd2, hsub2, hkeep2, hzs2, hlen2, hdegs2⟩ :=
      addListPos_some zs xs1 degs1 len1 ha1 hcap (fun w hw ↦ hzs w (by simp [hw]))
        hnd1 hsub1 hlen1 hdegs1 hdeg
    refine ⟨xs2, degs2, len2, ?_, hnd2, hsub2, fun w hw ↦ hkeep2 w (hkeep1 w hw),
      fun w hw ↦ (List.mem_cons.mp hw).elim (fun he ↦ he ▸ hkeep2 z hz1) (hzs2 w), hlen2, hdegs2⟩
    dsimp [addListPos]; rw [hadd1]; exact hadd2

private def walkPosCycle (a1 r n : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, prev, last, _, xs, degs, len =>
    let sm := prev + last + a1
    if nlePos sm r then (addVertPos a1 (n + 2) sm xs degs len).isSome
    else false
  | rem + 1, prev, last, vis, xs, degs, len =>
    if len == n + 2 || getDegPos xs degs prev == 2 then
      xs.any fun w ↦
        if !hasMemPos vis w && nlePos (prev + w + a1) r &&
            hasMemPos xs (prev + w + a1) then
          walkPosCycle a1 r n rem w last (w :: vis) xs degs len
        else false
    else
      anyInRange 1 (fun w ↦
        if !hasMemPos vis w && nlePos (prev + w + a1) r then
          match addListPos a1 (n + 2) [w, prev + w + a1] xs degs len with
          | none => false
          | some (xs2, degs2, len2) =>
            walkPosCycle a1 r n rem w last (w :: vis) xs2 degs2 len2
        else false) (r - a1)

private def checkPosCycle (a1 r n p : ℕ) : Bool :=
  match addListPos a1 (n + 2) (r :: List.range p) [] [] 0 with
  | none => false
  | some (xs0, degs0, len0) =>
    anyInRange 1 (fun v1 ↦
      anyInRange (v1 + 1) (fun vn1 ↦
        if nlePos (v1 + a1) r && nlePos (vn1 + a1) r then
          match addListPos a1 (n + 2) [v1, v1 + a1, vn1, vn1 + a1] xs0 degs0 len0 with
          | none => false
          | some (xs1, degs1, len1) =>
            walkPosCycle a1 r n (n - 3) v1 vn1 [0, v1, vn1] xs1 degs1 len1
        else false) (r - a1 - v1)) (r - a1)

private lemma checkPosCycle_true_of_labeling {n : ℕ} (hn : 3 ≤ n) {L : Finset ℤ}
    (e : addIsolated (SimpleGraph.cycleGraph n) 2 ≃g inducedSumGraph L)
    (hL : L.Nonempty) (a1 r p : ℕ) (hp_le : p ≤ r) (ha1 : 1 ≤ a1)
    (hminL : L.min' hL = (a1 : ℤ))
    (hminS : (vertexLabels e).min' ⟨_, mem_image_of_mem _ (mem_univ ⟨0, by omega⟩)⟩ = (a1 : ℤ))
    (hrng : labelRange L = r) (hinit : ∀ j < p, (a1 : ℤ) + j ∈ L) :
    checkPosCycle a1 r n p = true := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hmax : L.max' hL = (a1 : ℤ) + r := by have := intCast_labelRange hL; omega
  let M : Finset ℕ := (range (r + 1)).filter (fun j ↦ (a1 : ℤ) + j ∈ L)
  have hM_mem : ∀ j : ℕ, j ∈ M ↔ j ≤ r ∧ (a1 : ℤ) + j ∈ L := fun j ↦ by
    simp [M, mem_filter, mem_range]
  have hM_card : M.card = n + 2 := by
    have hbij : M.card = L.card :=
      Finset.card_bij (fun j _ ↦ (a1 : ℤ) + (j : ℤ))
        (fun j hj ↦ (hM_mem j).mp hj |>.2) (fun _ _ _ _ h ↦ by omega)
        (fun x hx ↦ by
          have := hminL ▸ L.min'_le x hx; have := hmax ▸ L.le_max' x hx
          refine ⟨(x - a1).toNat, (hM_mem _).mpr ⟨by omega, by convert hx using 1; omega⟩, ?_⟩
          omega)
    have hcL := card_eq_add_isolated e; rw [card_cycleGraph_verts] at hcL; omega
  have hdeg : ∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ u + w + a1 ∈ M)).card ≤ 2 := by
    intro u huM; obtain ⟨_, huL⟩ := (hM_mem u).mp huM
    have hle : (M.filter (fun w ↦ w ≠ u ∧ u + w + a1 ∈ M)).card ≤
        (inducedSumGraph L).degree ⟨(a1 : ℤ) + u, huL⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have himg : (M.filter (fun w ↦ w ≠ u ∧ u + w + a1 ∈ M)).attach.image
          (fun y ↦ (⟨(a1 : ℤ) + y.1, ((hM_mem y.1).mp (mem_filter.mp y.2).1).2⟩ : L)) ⊆
          (inducedSumGraph L).neighborFinset ⟨(a1 : ℤ) + u, huL⟩ := by
        intro w hw; obtain ⟨⟨y, hy⟩, _, rfl⟩ := mem_image.mp hw
        obtain ⟨_, hne, hsumM⟩ := mem_filter.mp hy
        have hsumL := ((hM_mem _).mp hsumM).2
        refine (SimpleGraph.mem_neighborFinset _ _ _).mpr (inducedSumGraph_adj.mpr ⟨?_, ?_⟩)
        · dsimp; omega
        · dsimp; convert hsumL using 1; push_cast; ring
      calc (M.filter _).card
          = (M.filter _).attach.card := card_attach.symm
        _ = _ := (card_image_of_injective _ fun y₁ y₂ h ↦ Subtype.ext (by
            have := congrArg Subtype.val h; dsimp at this; omega)).symm
        _ ≤ _ := card_le_card himg
    obtain ⟨v, hv⟩ := e.surjective ⟨(a1 : ℤ) + u, huL⟩
    rcases v with i | j
    · exact hle.trans (by rw [← hv, degree_in_inducedSumGraph_eq e i, cycleGraph_degree hn i])
    · exact hle.trans (by rw [← hv, degree_addIsolated_inr e j]; omega)
  let hS : (vertexLabels e).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ ⟨0, by omega⟩)⟩
  obtain ⟨i₀, _, hi₀⟩ := mem_image.mp ((vertexLabels e).min'_mem hS)
  have hi₀_eq : (e (Sum.inl i₀)).1 = a1 := hi₀.trans hminS
  let rev := decide ((e (Sum.inl (i₀ - 1))).1 < (e (Sum.inl (i₀ + 1))).1)
  obtain ⟨g, hg0, hg_adj, hg_f, hg_t⟩ := exists_cycleGraph_reparam hn i₀ rev
  have hn1 : 1 < n := by omega
  have h1_mod : 1 % n = 1 := Nat.mod_eq_of_lt hn1
  have h1_val : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt hn1
  have h0_eq : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
  have h1_eq : (⟨1, by omega⟩ : Fin n) = 1 := Fin.ext (by simp [h1_mod])
  rw [h0_eq] at hg0; rw [h1_eq] at hg_adj hg_f hg_t
  let f : Fin n → ℤ := fun i ↦ (e (Sum.inl (g i))).1
  have hf_inj : Function.Injective f := fun i j h ↦
    g.injective (Sum.inl.inj (e.injective (Subtype.ext h)))
  let s : Fin n → ℕ := fun i ↦ (f i - a1).toNat
  have hf_ge : ∀ i, (a1 : ℤ) ≤ f i := fun i ↦
    hminS ▸ (vertexLabels e).min'_le _ (mem_image_of_mem _ (mem_univ (g i)))
  have hs_eq : ∀ i, (a1 : ℤ) + s i = f i := fun i ↦ by have := hf_ge i; dsimp [s]; omega
  have hs_inj : Function.Injective s := fun i j h ↦ hf_inj (by rw [← hs_eq i, ← hs_eq j, h])
  have hs0 : s 0 = 0 := by
    have : f 0 = a1 := by dsimp [f]; rw [hg0]; exact hi₀_eq
    have := hs_eq 0; omega
  have hs_pos : ∀ i : Fin n, i ≠ 0 → 1 ≤ s i := fun i hi ↦ by
    have := hs_inj.ne hi; rw [hs0] at this; omega
  have hs_M : ∀ i : Fin n, s i ∈ M := fun i ↦ by
    have := hmax ▸ L.le_max' _ (e (Sum.inl (g i))).2
    have hse : (a1 : ℤ) + s i = (e (Sum.inl (g i))).1 := hs_eq i
    exact (hM_mem _).mpr ⟨by omega, hse.symm ▸ (e (Sum.inl (g i))).2⟩
  have hedge_M : ∀ i : Fin n, s i + s (i + 1) + a1 ≤ r ∧ s i + s (i + 1) + a1 ∈ M := fun i ↦ by
    have hadj := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr (hg_adj i))
    have hsumL : f i + f (i + 1) ∈ L := (inducedSumGraph_adj.mp hadj).2
    have := hmax ▸ L.le_max' _ hsumL
    have heq : (a1 : ℤ) + ↑(s i + s (i + 1) + a1) = f i + f (i + 1) := by
      have h1 := hs_eq i; have h2 := hs_eq (i + 1); push_cast; linarith
    exact ⟨by omega, (hM_mem _).mpr ⟨by omega, heq.symm ▸ hsumL⟩⟩
  have hs_ub : ∀ i : Fin n, s i ≤ r - a1 := fun i ↦ by have := (hedge_M i).1; omega
  let idx1 : Fin n := ⟨1, by omega⟩; let idxN : Fin n := ⟨n - 1, by omega⟩
  have h1N_lt : s idx1 < s idxN := by
    have hne_s : s idx1 ≠ s idxN :=
      hs_inj.ne (Fin.ne_of_val_ne (by change 1 ≠ n - 1; omega))
    have hidx1_eq : idx1 = 1 := h1_eq
    cases hrev : rev with
    | false =>
      obtain ⟨h1, h2⟩ := hg_f hrev
      have hf_le : f idx1 ≤ f idxN := by
        have := decide_eq_false_iff_not.mp hrev
        dsimp [f, idxN] at *; rw [hidx1_eq, h1, h2]; omega
      have := hs_eq idx1; have := hs_eq idxN; omega
    | true =>
      obtain ⟨h1, h2⟩ := hg_t hrev
      have hf_lt : f idx1 < f idxN := by
        have := decide_eq_true_iff.mp hrev
        dsimp [f, idxN] at *; rw [hidx1_eq, h1, h2]; omega
      have := hs_eq idx1; have := hs_eq idxN; omega
  have hwalk : ∀ rem t (ht : 1 ≤ t) (hrem : t + rem = n - 2) (vis xs degs : List ℕ) (len : ℕ),
      xs.Nodup → (∀ z ∈ xs, z ∈ M) → len = xs.length → degs = xs.map (degInPos a1 xs) →
      s ⟨t, by omega⟩ ∈ xs →
      (∀ w ∈ vis, w = 0 ∨ w = s idxN ∨ ∃ u : Fin n, u.1 ≤ t ∧ w = s u) →
      walkPosCycle a1 r n rem (s ⟨t, by omega⟩) (s idxN) vis xs degs len = true := by
    intro rem
    induction rem with
    | zero =>
      intro t ht hrem vis xs degs len hnd hsub hlen hdegs _ _
      have ht_eq : (⟨t, by omega⟩ : Fin n) + 1 = idxN := by
        ext; rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega : t + 1 < n)]
        change t + 1 = n - 1; omega
      obtain ⟨hle, hsmM⟩ := hedge_M ⟨t, by omega⟩; rw [ht_eq] at hle hsmM
      dsimp [walkPosCycle]
      have hle_b : nlePos (s ⟨t, by omega⟩ + s idxN + a1) r = true := by simp [nlePos, hle]
      rw [ite_eq_left hle_b]
      obtain ⟨_, _, _, hadd, _⟩ :=
        addVertPos_some ha1 (by omega : M.card ≤ n + 2) hsmM hnd hsub hlen hdegs hdeg
      simp [hadd]
    | succ rem ih =>
      intro t ht hrem vis xs degs len hnd hsub hlen hdegs hcur_xs hvis
      let nxt : Fin n := ⟨t + 1, by omega⟩
      have hnxt_eq : (⟨t, by omega⟩ : Fin n) + 1 = nxt := by
        ext; rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega : t + 1 < n)]
      obtain ⟨hle, hsmM⟩ := hedge_M ⟨t, by omega⟩; rw [hnxt_eq] at hle hsmM
      have hw_ge1 : 1 ≤ s nxt := hs_pos nxt
        (by intro h; have := congrArg Fin.val h; dsimp [nxt] at this; omega)
      have hw_ub : s nxt < 1 + (r - a1) := by have := hs_ub nxt; omega
      have hnot_vis : hasMemPos vis (s nxt) = false := by
        cases hv : hasMemPos vis (s nxt) with
        | false => rfl
        | true =>
          rcases hvis (s nxt) ((hasMemPos_iff_mem vis _).mp hv) with h0 | hN | ⟨u, hut, hu⟩
          · omega
          · have := hs_inj hN; have := congrArg Fin.val this; dsimp [nxt, idxN] at this; omega
          · have := hs_inj hu.symm; have := congrArg Fin.val this; dsimp [nxt] at this; omega
      dsimp [walkPosCycle]
      have hvis_next : ∀ w ∈ (s nxt :: vis),
          w = 0 ∨ w = s idxN ∨ ∃ u : Fin n, u.1 ≤ t + 1 ∧ w = s u := fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inr (Or.inr ⟨nxt, le_rfl, rfl⟩)
        · rcases hvis w hw with h0 | hN | ⟨u, hut, hu⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl hN)
          · exact Or.inr (Or.inr ⟨u, by omega, hu⟩)
      have hle_b : nlePos (s ⟨t, by omega⟩ + s nxt + a1) r = true := by
        simp [nlePos, hle]
      by_cases hfast : (len == n + 2 || getDegPos xs degs (s ⟨t, by omega⟩) == 2) = true
      · have hpair : s nxt ∈ xs ∧ hasMemPos xs (s ⟨t, by omega⟩ + s nxt + a1) = true := by
          rcases Bool.or_eq_true_iff.mp hfast with hlen_eq | hdeg_eq
          · have hfull : len = n + 2 := beq_iff_eq.mp hlen_eq
            have hxs_eq : xs.toFinset = M := eq_of_subset_of_card_le
              (fun z hz ↦ hsub z (List.mem_toFinset.mp hz))
              (by rw [List.toFinset_card_of_nodup hnd]; omega)
            exact ⟨List.mem_toFinset.mp (hxs_eq ▸ hs_M nxt),
              (hasMemPos_iff_mem xs _).mpr (List.mem_toFinset.mp (hxs_eq ▸ hsmM))⟩
          · have hdeg2 : degInPos a1 xs (s ⟨t, by omega⟩) = 2 := by
              rw [← getDegPos_eq xs hdegs hcur_xs]; exact beq_iff_eq.mp hdeg_eq
            let f := xs.filter (fun w ↦ w != s ⟨t, by omega⟩ &&
              hasMemPos xs (s ⟨t, by omega⟩ + w + a1))
            have hf_sub : f.toFinset ⊆
                M.filter (fun w ↦ w ≠ s ⟨t, by omega⟩ ∧ s ⟨t, by omega⟩ + w + a1 ∈ M) :=
              fun w hw ↦ by
                rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
                  hasMemPos_iff_mem] at hw
                exact mem_filter.mpr ⟨hsub w hw.1, hw.2.1, hsub _ hw.2.2⟩
            have hf_card : f.toFinset.card = 2 := by
              rw [List.toFinset_card_of_nodup (hnd.filter _)]; exact hdeg2
            have hf_eq : f.toFinset =
                M.filter (fun w ↦ w ≠ s ⟨t, by omega⟩ ∧ s ⟨t, by omega⟩ + w + a1 ∈ M) :=
              eq_of_subset_of_card_le hf_sub
                ((hdeg _ (hsub _ hcur_xs)).trans (by omega))
            have hne_cur : s nxt ≠ s ⟨t, by omega⟩ :=
              hs_inj.ne (Fin.ne_of_val_ne (by dsimp [nxt]; omega))
            have hmem_f : s nxt ∈ f.toFinset :=
              hf_eq ▸ mem_filter.mpr ⟨hs_M nxt, hne_cur, hsmM⟩
            rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
              hasMemPos_iff_mem] at hmem_f
            exact ⟨hmem_f.1, (hasMemPos_iff_mem xs _).mpr hmem_f.2.2⟩
        have ih_true :
            walkPosCycle a1 r n rem (s nxt) (s idxN) (s nxt :: vis) xs degs len = true :=
          ih (t + 1) (by omega) (by omega) (s nxt :: vis) xs degs len
            hnd hsub hlen hdegs hpair.1 hvis_next
        rw [ite_eq_left hfast, List.any_eq_true]
        exact ⟨s nxt, hpair.1, by simp [hnot_vis, hle_b, hpair.2, ih_true]⟩
      · have hfast_f : (len == n + 2 || getDegPos xs degs (s ⟨t, by omega⟩) == 2) = false :=
          Bool.eq_false_iff.mpr hfast
        rw [hfast_f, ite_eq_right Bool.false_ne_true]
        refine anyInRange_true_of_exists (fun w ↦
            if !hasMemPos vis w && nlePos (s ⟨t, by omega⟩ + w + a1) r then
              match addListPos a1 (n + 2) [w, s ⟨t, by omega⟩ + w + a1] xs degs len with
              | none => false
              | some (xs2, degs2, len2) =>
                walkPosCycle a1 r n rem w (s idxN) (w :: vis) xs2 degs2 len2
            else false) (r - a1) 1 (s nxt) hw_ge1 hw_ub ?_
        simp only [hnot_vis, Bool.not_false, hle_b, Bool.and_self, ↓reduceIte]
        obtain ⟨xs2, degs2, len2, hadd2, hnd2, hsub2, _, hzs2, hlen2, hdegs2⟩ :=
          addListPos_some [s nxt, s ⟨t, by omega⟩ + s nxt + a1] xs degs len ha1
            (by omega : M.card ≤ n + 2)
            (fun z hz ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl; exacts [hs_M nxt, hsmM])
            hnd hsub hlen hdegs hdeg
        rw [hadd2]
        exact ih (t + 1) (by omega) (by omega) (s nxt :: vis) xs2 degs2 len2
          hnd2 hsub2 hlen2 hdegs2 (hzs2 (s nxt) (by simp)) hvis_next
  obtain ⟨xs0, degs0, len0, hadd0, hnd0, hsub0, _, _, hlen0, hdegs0⟩ :=
    addListPos_some (r :: List.range p) [] [] 0 ha1 (by omega : M.card ≤ n + 2)
      (fun z hz ↦ by
        rcases List.mem_cons.mp hz with hzr | hz
        · rw [hzr]; exact (hM_mem r).mpr ⟨le_rfl, hmax ▸ L.max'_mem hL⟩
        · obtain hjp := List.mem_range.mp hz
          exact (hM_mem z).mpr ⟨by omega, hinit z hjp⟩)
      List.nodup_nil (fun _ h ↦ by simp at h) rfl rfl hdeg
  dsimp [checkPosCycle]; rw [hadd0]
  refine anyInRange_true_of_exists (fun v1 ↦
      anyInRange (v1 + 1) (fun vn1 ↦
        if nlePos (v1 + a1) r && nlePos (vn1 + a1) r then
          match addListPos a1 (n + 2) [v1, v1 + a1, vn1, vn1 + a1] xs0 degs0 len0 with
          | none => false
          | some (xs1, degs1, len1) =>
            walkPosCycle a1 r n (n - 3) v1 vn1 [0, v1, vn1] xs1 degs1 len1
        else false) (r - a1 - v1)) (r - a1) 1 (s idx1)
    (hs_pos idx1 (by intro h; have := congrArg Fin.val h; dsimp [idx1] at this; omega))
    (by have := hs_ub idx1; omega) ?_
  refine anyInRange_true_of_exists (fun vn1 ↦
      if nlePos (s idx1 + a1) r && nlePos (vn1 + a1) r then
        match addListPos a1 (n + 2) [s idx1, s idx1 + a1, vn1, vn1 + a1] xs0 degs0 len0 with
        | none => false
        | some (xs1, degs1, len1) =>
          walkPosCycle a1 r n (n - 3) (s idx1) vn1 [0, s idx1, vn1] xs1 degs1 len1
      else false) (r - a1 - s idx1) (s idx1 + 1) (s idxN)
    (by omega) (by have := hs_ub idxN; omega) ?_
  have he01 : (0 : Fin n) + 1 = idx1 := by ext; simp [idx1, h1_mod]
  have heN0 : idxN + 1 = 0 := by
    ext; dsimp [idxN]; rw [Fin.val_add, h1_val, show n - 1 + 1 = n by omega, Nat.mod_self]
  have h01 := hedge_M 0; rw [hs0, zero_add, he01] at h01
  have hN0 := hedge_M idxN; rw [heN0, hs0, add_zero] at hN0
  have h01b : nlePos (s idx1 + a1) r = true := by simp [nlePos, h01.1]
  have hN0b : nlePos (s idxN + a1) r = true := by simp [nlePos, hN0.1]
  simp only [h01b, hN0b, Bool.and_self, ↓reduceIte]
  obtain ⟨xs1, degs1, len1, hadd1, hnd1, hsub1, _, hzs1, hlen1, hdegs1⟩ :=
    addListPos_some [s idx1, s idx1 + a1, s idxN, s idxN + a1] xs0 degs0 len0 ha1
      (by omega : M.card ≤ n + 2)
      (fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hs_M idx1
        · exact (hM_mem _).mpr ⟨by omega, by convert ((hM_mem _).mp h01.2).2 using 2⟩
        · exact hs_M idxN
        · exact (hM_mem _).mpr ⟨by omega, by convert ((hM_mem _).mp hN0.2).2 using 2⟩)
      hnd0 hsub0 hlen0 hdegs0 hdeg
  rw [hadd1]
  refine hwalk (n - 3) 1 le_rfl (by omega) [0, s idx1, s idxN] xs1 degs1 len1
    hnd1 hsub1 hlen1 hdegs1 (hzs1 (s idx1) (by simp)) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨idx1, le_rfl, rfl⟩), Or.inr (Or.inl rfl)]

private lemma no_pos_cycle3 :
    ∀ r ∈ ({4, 5} : Finset ℕ), ∀ a1 ∈ ({1, 2} : Finset ℕ),
      checkPosCycle a1 r 3 1 = false := by decide

private lemma no_pos_cycle5 :
    ∀ r ∈ ({6, 7, 8, 9} : Finset ℕ), ∀ a1 ∈ ({1, 2, 3, 4} : Finset ℕ),
      checkPosCycle a1 r 5 1 = false := by decide

private lemma no_pos_cycle_ge6_a :
    ∀ p ∈ ([(6, 2), (7, 2), (7, 3), (8, 2), (8, 3), (9, 2), (9, 3), (9, 4)] : List (ℕ × ℕ)),
      checkPosCycle p.2 (2 * p.1 - 2) p.1 (p.2 + 1) = false := by decide

private lemma no_pos_cycle_ge6_b :
    ∀ p ∈ ([(10, 3), (10, 4), (10, 5)] : List (ℕ × ℕ)),
      checkPosCycle p.2 (2 * p.1 - 2) p.1 (p.2 + 1) = false := by decide

private lemma no_pos_cycle_11_4 : checkPosCycle 4 20 11 5 = false := by decide

private lemma no_pos_cycle_ge6 :
    ∀ p ∈ ([(6, 2), (7, 2), (7, 3), (8, 2), (8, 3), (9, 2), (9, 3), (9, 4),
      (10, 3), (10, 4), (10, 5), (11, 4)] : List (ℕ × ℕ)),
      checkPosCycle p.2 (2 * p.1 - 2) p.1 (p.2 + 1) = false := by
  intro p hp
  rcases by simpa using hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (refine no_pos_cycle_ge6_a _ ?_; decide)
        | (refine no_pos_cycle_ge6_b _ ?_; decide) | exact no_pos_cycle_11_4

private lemma min_eq_and_ub_of_spum_cycle_two_iso {n : ℕ} (hn : 3 ≤ n)
    (hσ : sumNumber (SimpleGraph.cycleGraph n) = 2) {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated (SimpleGraph.cycleGraph n) 2 ≃g inducedSumGraph L)
    (hr : labelRange L = spum (SimpleGraph.cycleGraph n)) :
    have hL : L.Nonempty := ⟨(e (Sum.inl ⟨0, by omega⟩)).1, (e (Sum.inl ⟨0, by omega⟩)).2⟩
    have hS : (vertexLabels e).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ ⟨0, by omega⟩)⟩
    L.min' hL = (vertexLabels e).min' hS ∧ (L.min' hL : ℤ) + n ≤ (labelRange L : ℤ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro hL hS; let S := vertexLabels e
  have hminL : L.min' hL = S.min' hS := by
    obtain ⟨hp', k', hk', e', _⟩ := filter_ge_min_vertexLabel hp e
    have hk2 : k' = 2 := by
      have := two_le_of_pos_labeling_minDegree_two (fun v ↦ (cycleGraph_degree hn v).ge) hp' e'
      omega
    have hopt : labelRange L ≤ labelRange (L.filter (S.min' hS ≤ ·)) := by
      rw [hr]; exact spum_le_of_labeling ⟨hp', ⟨hσ.symm ▸ hk2 ▸ e'⟩⟩
    have hL'ne : (L.filter (S.min' hS ≤ ·)).Nonempty :=
      ⟨_, mem_filter.mpr ⟨(e (Sum.inl (⟨0, by omega⟩ : Fin n))).2,
        min'_le _ _ (mem_image_of_mem _ (mem_univ (⟨0, by omega⟩ : Fin n)))⟩⟩
    have hmax_le : (L.filter (S.min' hS ≤ ·)).max' hL'ne ≤ L.max' hL :=
      max'_le _ _ _ fun x hx ↦ L.le_max' x (filter_subset _ _ hx)
    have hminL' : S.min' hS ≤ (L.filter (S.min' hS ≤ ·)).min' hL'ne :=
      le_min' _ _ _ fun x hx ↦ (mem_filter.mp hx).2
    have hmin_le := L.min'_le _ (vertexLabels_subset e (S.min'_mem hS))
    have := intCast_labelRange hL; have := intCast_labelRange hL'ne; omega
  refine ⟨hminL, ?_⟩
  let a1 := S.min' hS
  obtain ⟨vₙ, _, hvₙ⟩ := mem_image.mp (S.max'_mem hS)
  have hsubS : S ⊆ Icc a1 (S.max' hS) := fun x hx ↦ mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
  have haₙ_ge : a1 + n - 1 ≤ S.max' hS := by
    have hc := card_le_card hsubS
    rw [card_vertexLabels e, card_cycleGraph_verts, Int.card_Icc] at hc
    have := S.min'_le _ (S.max'_mem hS); omega
  have hdeg : 1 < ((SimpleGraph.cycleGraph n).neighborFinset vₙ).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, cycleGraph_degree hn vₙ]; decide
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hdeg
  have hsum : ∀ {u}, u ∈ (SimpleGraph.cycleGraph n).neighborFinset vₙ →
      S.max' hS + (e (Sum.inl u)).1 ∈ L := fun hu ↦ by
    have ha := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr
      (((SimpleGraph.cycleGraph n).mem_neighborFinset vₙ _).mp hu))
    rw [inducedSumGraph_adj, hvₙ] at ha; exact ha.2
  have hy_ne : (e (Sum.inl u₁)).1 ≠ (e (Sum.inl u₂)).1 :=
    fun h ↦ hne (Sum.inl.inj (e.injective (Subtype.ext h)))
  have h1 := S.min'_le _ (mem_image_of_mem _ (mem_univ u₁))
  have h2 := S.min'_le _ (mem_image_of_mem _ (mem_univ u₂))
  have hm1 := L.le_max' _ (hsum hu₁); have hm2 := L.le_max' _ (hsum hu₂)
  rw [intCast_labelRange hL, hminL]; omega

private lemma spum_cycleGraph_small_lb {n bound : ℕ} (hn : 3 ≤ n) (hne : n ≠ 4)
    (hchk : ∀ r, n + 1 ≤ r → r < bound → ∀ a1, 1 ≤ a1 → a1 + n ≤ r →
      checkPosCycle a1 r n 1 = false) :
    bound ≤ spum (SimpleGraph.cycleGraph n) := by
  have hσ := sumNumber_cycleGraph_of_ne_four hn hne
  obtain ⟨L, ⟨hp, ⟨e₀⟩⟩, hr⟩ := exists_spum_labeling (SimpleGraph.cycleGraph n)
  let e : addIsolated (SimpleGraph.cycleGraph n) 2 ≃g inducedSumGraph L := hσ ▸ e₀
  have hL : L.Nonempty := ⟨(e (Sum.inl ⟨0, by omega⟩)).1, (e (Sum.inl ⟨0, by omega⟩)).2⟩
  have hcard : n + 2 ≤ labelRange L + 1 := by
    have := card_le_labelRange_add_one L hL
    have hLn := card_eq_add_isolated e; rw [card_cycleGraph_verts] at hLn; omega
  by_contra hlt
  have ha1_pos : 0 < L.min' hL := hp _ (L.min'_mem hL)
  obtain ⟨hminLS, ha1_ub⟩ := min_eq_and_ub_of_spum_cycle_two_iso hn hσ hp e hr
  let a1 : ℕ := (L.min' hL).toNat
  have ha1_eq : L.min' hL = (a1 : ℤ) := by dsimp [a1]; omega
  have ht := checkPosCycle_true_of_labeling hn e hL a1 (labelRange L) 1 (by omega)
    (by omega) ha1_eq (hminLS.symm.trans ha1_eq) rfl (fun j hj ↦ by
      rw [show j = 0 by omega, Nat.cast_zero, add_zero, ← ha1_eq]; exact L.min'_mem hL)
  have hf := hchk (labelRange L) (by omega) (by omega) a1 (by omega) (by omega)
  rw [ht] at hf; cases hf

/-- `spum (SimpleGraph.cycleGraph 3) = 6`. -/
theorem spum_cycleGraph_three : spum (SimpleGraph.cycleGraph 3) = 6 := by
  have hσ := sumNumber_cycleGraph_of_ne_four (by decide : 3 ≤ 3) (by decide)
  refine le_antisymm ((spum_le_of_labeling (hσ.symm ▸ cycle3_pos_labeling)).trans (by decide)) ?_
  exact spum_cycleGraph_small_lb (by decide) (by decide) fun r h1 h2 a1 ha1 ha2 ↦
    no_pos_cycle3 r (by simp; omega) a1 (by simp; omega)

/-- **Remark 4.1 / Theorem 4.2 ($n = 4$)**: `spum (SimpleGraph.cycleGraph 4) = 7`. -/
theorem spum_cycleGraph_four : spum (SimpleGraph.cycleGraph 4) = 7 := by
  have hσ := sumNumber_cycleGraph_four
  refine le_antisymm ((spum_le_of_labeling (hσ.symm ▸ cycle4_pos_labeling)).trans (by decide)) ?_
  obtain ⟨L, ⟨hp, ⟨e₀⟩⟩, hr⟩ := exists_spum_labeling (SimpleGraph.cycleGraph 4)
  let e : addIsolated (SimpleGraph.cycleGraph 4) 3 ≃g inducedSumGraph L := hσ ▸ e₀
  have hL : L.Nonempty := ⟨(e (Sum.inl 0)).1, (e (Sum.inl 0)).2⟩
  have hcardL : L.card = 7 := by have := card_eq_add_isolated e; rwa [card_cycleGraph_verts] at this
  have h6 : 6 ≤ labelRange L := by have := card_le_labelRange_add_one L hL; omega
  by_contra hlt
  have hr6 : labelRange L = 6 := by omega
  let a := L.min' hL
  have ha_pos : 0 < a := hp a (L.min'_mem hL)
  have hmax : L.max' hL = a + 6 := by have := intCast_labelRange hL; omega
  have hL_sub : L ⊆ Icc a (a + 6) := fun x hx ↦ mem_Icc.mpr ⟨L.min'_le x hx, hmax ▸ L.le_max' x hx⟩
  have hL_eq : L = Icc a (a + 6) :=
    eq_of_subset_of_card_le hL_sub (by rw [hcardL, Int.card_Icc]; omega)
  have hmem_Icc : ∀ x, x ∈ L ↔ a ≤ x ∧ x ≤ a + 6 := fun x ↦ by rw [hL_eq, mem_Icc]
  by_cases ha3 : a ≤ 3
  · have hsub : ({a + 1, a + 2, a + 3} : Finset ℤ) ⊆
        ((inducedSumGraph L).neighborFinset ⟨a, L.min'_mem hL⟩).image Subtype.val := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      have hxL : x ∈ L := (hmem_Icc x).mpr ⟨by omega, by omega⟩
      refine mem_image.mpr ⟨⟨x, hxL⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
      exact inducedSumGraph_adj.mpr ⟨by dsimp; omega, (hmem_Icc (a + x)).mpr ⟨by omega, by omega⟩⟩
    have hdeg3 : 3 ≤ (inducedSumGraph L).degree ⟨a, L.min'_mem hL⟩ := by
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp), card_pair (by omega),
        card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree] at hc; exact hc
    obtain ⟨u, hu⟩ := e.surjective ⟨a, L.min'_mem hL⟩
    rcases u with v | j
    · rw [← hu, degree_in_inducedSumGraph_eq e v, cycleGraph_degree (by decide) v] at hdeg3; omega
    · rw [← hu, degree_addIsolated_inr e j] at hdeg3; omega
  · have hex : ∃ i : Fin 4, (e (Sum.inl i)).1 ≠ a ∧ (e (Sum.inl (i + 1))).1 ≠ a := by
      by_contra hall; push Not at hall
      have inj : ∀ i j : Fin 4, (e (Sum.inl i)).1 = a → (e (Sum.inl j)).1 = a → i = j :=
        fun i j hi hj ↦ Sum.inl.inj (e.injective (Subtype.ext (hi.trans hj.symm)))
      by_cases h0 : (e (Sum.inl 0)).1 = a
      · exact absurd (inj 0 2 h0 (hall 1 (fun h1 ↦ absurd (inj 0 1 h0 h1) (by decide)))) (by decide)
      · have h1 := hall 0 h0
        exact absurd (inj 1 3 h1 (hall 2 (fun h2 ↦ absurd (inj 1 2 h1 h2) (by decide)))) (by decide)
    obtain ⟨i, hi1, hi2⟩ := hex
    have hadj : (inducedSumGraph L).Adj (e (Sum.inl i)) (e (Sum.inl (i + 1))) :=
      e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr (fin4_props i).1)
    have h1 := (hmem_Icc _).mp (e (Sum.inl i)).2
    have h2 := (hmem_Icc _).mp (e (Sum.inl (i + 1))).2
    have h3 := (hmem_Icc _).mp (inducedSumGraph_adj.mp hadj).2
    have hne := (inducedSumGraph_adj.mp hadj).1; omega

/-- Exact value `spum (SimpleGraph.cycleGraph 5) = 10`, correcting `main.tex:337` ($2n - 1 = 9$). -/
theorem spum_cycleGraph_five : spum (SimpleGraph.cycleGraph 5) = 10 := by
  have hσ := sumNumber_cycleGraph_of_ne_four (by decide : 3 ≤ 5) (by decide)
  refine le_antisymm ((spum_le_of_labeling (hσ.symm ▸ cycle5_pos_labeling)).trans (by decide)) ?_
  exact spum_cycleGraph_small_lb (by decide) (by decide) fun r h1 h2 a1 ha1 ha2 ↦
    no_pos_cycle5 r (by simp; omega) a1 (by simp; omega)

/-- **Counterexample to `main.tex:337` at $n = 5$**:
the paper states $\mathrm{spum}(C_n) = 2n - 1$ for all $n \ge 4$, giving $9$ at $n = 5$,
whereas $\mathrm{spum}(C_5) = 10 \ne 9$. -/
theorem spum_cycleGraph_five_ne_nine : spum (SimpleGraph.cycleGraph 5) ≠ 9 := by
  rw [spum_cycleGraph_five]; decide

private lemma deg_le_two_triple {S L : Finset ℤ}
    (hdeg : ∀ x ∈ S, (S.filter (fun y ↦ y ≠ x ∧ x + y ∈ L)).card ≤ 2)
    {u x₁ x₂ x₃ : ℤ} (hu : u ∈ S) (h1 : x₁ ∈ S) (h2 : x₂ ∈ S) (h3 : x₃ ∈ S)
    (hn1 : x₁ ≠ u) (hn2 : x₂ ≠ u) (hn3 : x₃ ≠ u)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hs1 : u + x₁ ∈ L) (hs2 : u + x₂ ∈ L) (hs3 : u + x₃ ∈ L) : False := by
  have hsub : ({x₁, x₂, x₃} : Finset ℤ) ⊆ S.filter (fun y ↦ y ≠ u ∧ u + y ∈ L) := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [mem_filter.mpr ⟨h1, hn1, hs1⟩, mem_filter.mpr ⟨h2, hn2, hs2⟩,
      mem_filter.mpr ⟨h3, hn3, hs3⟩]
  have hc := (card_le_card hsub).trans (hdeg u hu)
  rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at hc; omega

private lemma card_sdiff_Icc_le {S : Finset ℤ} (hS : S.Nonempty) (hi : ℤ)
    (hpos : 0 < (S \ Icc (S.min' hS) hi).card) :
    ((S \ Icc (S.min' hS) hi).card : ℤ) ≤ S.max' hS - hi := by
  have hsub : S \ Icc (S.min' hS) hi ⊆ Icc (hi + 1) (S.max' hS) := by
    intro x hx; obtain ⟨hxS, hnot⟩ := mem_sdiff.mp hx
    have h1 := S.min'_le x hxS; have h2 := S.le_max' x hxS
    have : hi + 1 ≤ x := by by_contra h; exact hnot (mem_Icc.mpr ⟨h1, by omega⟩)
    exact mem_Icc.mpr ⟨this, h2⟩
  obtain ⟨z, hz⟩ := card_pos.mp hpos; have hzI := mem_Icc.mp (hsub hz)
  have hc := card_le_card hsub; rw [Int.card_Icc] at hc; omega

private lemma mem_spum_cycle_search_list {n a1 : ℕ} (h1 : 6 ≤ n) (h2 : n ≤ 11)
    (h3 : 2 ≤ a1) (h4 : 3 * a1 ≤ 2 * n - 5) (h6 : n = 11 → a1 ≤ 4) (h7 : n ≤ a1 + 7) :
    (n, a1) ∈ ([(6, 2), (7, 2), (7, 3), (8, 2), (8, 3), (9, 2), (9, 3), (9, 4),
      (10, 3), (10, 4), (10, 5), (11, 4)] : List (ℕ × ℕ)) := by
  rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : a1 = 2) with rfl; decide
  · rcases (by omega : a1 = 2 ∨ a1 = 3) with rfl | rfl <;> decide
  · rcases (by omega : a1 = 2 ∨ a1 = 3) with rfl | rfl <;> decide
  · rcases (by omega : a1 = 2 ∨ a1 = 3 ∨ a1 = 4) with rfl | rfl | rfl <;> decide
  · rcases (by omega : a1 = 3 ∨ a1 = 4 ∨ a1 = 5) with rfl | rfl | rfl <;> decide
  · rcases (by omega : a1 = 4) with rfl; decide

/-- **Theorem 4.2 ($n \ge 6$)**: for every `n ≥ 6`,
`spum (SimpleGraph.cycleGraph n) = 2 * n - 1`. -/
theorem spum_cycleGraph_eq_of_ge_six {n : ℕ} (hn : 6 ≤ n) :
    spum (SimpleGraph.cycleGraph n) = 2 * n - 1 := by
  classical
  have hn3 : 3 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hσ := sumNumber_cycleGraph_of_ne_four hn3 (by omega)
  refine le_antisymm (by obtain ⟨L, hL, hr⟩ := exists_cycleGraph_pos_labeling_ge_six hn
                         exact (spum_le_of_labeling (hσ.symm ▸ hL)).trans hr.le) ?_
  have hge : 2 * n - 2 ≤ spum (SimpleGraph.cycleGraph n) := by
    have h := spum_ge_degree_bound (SimpleGraph.cycleGraph n) (cycleGraph_not_isIsolated hn3)
    rwa [card_cycleGraph_verts, cycleGraph_maxDegree hn3, cycleGraph_minDegree hn3] at h
  by_contra hlt
  have hspum : spum (SimpleGraph.cycleGraph n) = 2 * n - 2 := by omega
  obtain ⟨L, ⟨hp, ⟨e₀⟩⟩, hr⟩ := exists_spum_labeling (SimpleGraph.cycleGraph n)
  let e : addIsolated (SimpleGraph.cycleGraph n) 2 ≃g inducedSumGraph L := hσ ▸ e₀
  have hr_eq : labelRange L = 2 * n - 2 := hr.trans hspum
  have hL : L.Nonempty := ⟨(e (Sum.inl ⟨0, by omega⟩)).1, (e (Sum.inl ⟨0, by omega⟩)).2⟩
  let S := vertexLabels e
  have hS : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (⟨0, by omega⟩ : Fin n))⟩
  have hSL : S ⊆ L := vertexLabels_subset e
  have hcardS : S.card = n := by rw [card_vertexLabels e, card_cycleGraph_verts]
  have hcardL : L.card = n + 2 := by
    have := card_eq_add_isolated e; rwa [card_cycleGraph_verts] at this
  obtain ⟨hmin_eq, ha1_ub0⟩ := min_eq_and_ub_of_spum_cycle_two_iso hn3 hσ hp e hr
  let a1 := S.min' hS; let an := S.max' hS
  have hmin_a1 : L.min' hL = a1 := hmin_eq
  have ha1_ub' : a1 + (n : ℤ) ≤ (labelRange L : ℤ) := by rw [← hmin_a1]; exact ha1_ub0
  have ha1_pos : 0 < a1 := hp a1 (hSL (S.min'_mem hS))
  have hmaxL : L.max' hL = a1 + 2 * (n : ℤ) - 2 := by
    have := intCast_labelRange hL; rw [hmin_a1, hr_eq] at this; omega
  have hIcc_S : Icc a1 (2 * a1) ⊆ S :=
    mem_Icc_of_sumLabeling_range_eq (SimpleGraph.cycleGraph n) (cycleGraph_not_isIsolated hn3) hp e
      (by rw [hr_eq, card_cycleGraph_verts, cycleGraph_maxDegree hn3, cycleGraph_minDegree hn3]
          omega)
  have hdeg_S_le : ∀ x ∈ S, (S.filter (fun y ↦ y ≠ x ∧ x + y ∈ L)).card ≤ 2 := by
    intro x hx; obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    have hsub : S.filter (fun y ↦ y ≠ (e (Sum.inl v)).1 ∧ (e (Sum.inl v)).1 + y ∈ L) ⊆
        ((SimpleGraph.cycleGraph n).neighborFinset v).image (fun w ↦ (e (Sum.inl w)).1) := by
      intro y hy; obtain ⟨hyS, hne, hsum⟩ := mem_filter.mp hy
      obtain ⟨w, _, rfl⟩ := mem_image.mp hyS
      exact mem_image.mpr ⟨w, ((SimpleGraph.cycleGraph n).mem_neighborFinset v w).mpr
        (addIsolated_adj_inl_inl.mp
          (e.map_adj_iff.mp (inducedSumGraph_adj.mpr ⟨hne.symm, hsum⟩))), rfl⟩
    calc (S.filter _).card
        ≤ (((SimpleGraph.cycleGraph n).neighborFinset v).image _).card := card_le_card hsub
      _ ≤ ((SimpleGraph.cycleGraph n).neighborFinset v).card := card_image_le
      _ = 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, cycleGraph_degree hn3 v]
  have hdeg_a1 := hdeg_S_le a1 (S.min'_mem hS)
  have hdeg_2a1 := hdeg_S_le (2 * a1) (hIcc_S (mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have ha1_le_n2 : a1 ≤ (n : ℤ) - 2 := by rw [hr_eq] at ha1_ub'; omega
  obtain ⟨vₙ, _, hvₙ⟩ := mem_image.mp (S.max'_mem hS)
  have hdeg_vn : 1 < ((SimpleGraph.cycleGraph n).neighborFinset vₙ).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, cycleGraph_degree hn3 vₙ]; decide
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp hdeg_vn
  let y₁ := min (e (Sum.inl u₁)).1 (e (Sum.inl u₂)).1
  let y₂ := max (e (Sum.inl u₁)).1 (e (Sum.inl u₂)).1
  have hy_ne : (e (Sum.inl u₁)).1 ≠ (e (Sum.inl u₂)).1 :=
    fun h ↦ hu_ne (Sum.inl.inj (e.injective (Subtype.ext h)))
  have hy12_lt : y₁ < y₂ := lt_of_le_of_ne min_le_max
    (by rcases lt_or_gt_of_ne hy_ne with h | h <;> simp [y₁, y₂, h.le, h.ne])
  have hy₁_ge : a1 ≤ y₁ := le_min (S.min'_le _ (mem_image_of_mem _ (mem_univ u₁)))
    (S.min'_le _ (mem_image_of_mem _ (mem_univ u₂)))
  have hynL : ∀ {u}, u ∈ (SimpleGraph.cycleGraph n).neighborFinset vₙ →
      an + (e (Sum.inl u)).1 ∈ L := fun hu ↦ by
    have ha := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr
      (((SimpleGraph.cycleGraph n).mem_neighborFinset vₙ _).mp hu))
    rw [inducedSumGraph_adj, hvₙ] at ha; exact ha.2
  have hy₁_L : an + y₁ ∈ L := by
    dsimp [y₁]; rcases le_total (e (Sum.inl u₁)).1 (e (Sum.inl u₂)).1 with h | h
    · rw [min_eq_left h]; exact hynL hu₁
    · rw [min_eq_right h]; exact hynL hu₂
  have hy₂_L : an + y₂ ∈ L := by
    dsimp [y₂]; rcases le_total (e (Sum.inl u₁)).1 (e (Sum.inl u₂)).1 with h | h
    · rw [max_eq_right h]; exact hynL hu₂
    · rw [max_eq_left h]; exact hynL hu₁
  have han_le : an ≤ 2 * (n : ℤ) - 3 := by have := L.le_max' _ hy₂_L; omega
  have ha1_ge2 : 2 ≤ a1 := by
    by_contra hlt2; have ha1_1 : a1 = 1 := by omega
    let M := Icc (2 : ℤ) (2 * (n : ℤ) - 2) \ L
    have hM_card : M.card = n - 3 := by
      have hsub : L \ ({(1 : ℤ), 2 * (n : ℤ) - 1} : Finset ℤ) ⊆ Icc (2 : ℤ) (2 * (n : ℤ) - 2) := by
        intro x hx; obtain ⟨hxL, hxne⟩ := mem_sdiff.mp hx
        have h1 := L.min'_le x hxL; have h2 := L.le_max' x hxL
        rw [hmin_a1, ha1_1] at h1; rw [hmaxL, ha1_1] at h2
        simp only [mem_insert, mem_singleton, not_or] at hxne
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      have hM_eq : M = Icc (2 : ℤ) (2 * (n : ℤ) - 2) \
          (L \ ({(1 : ℤ), 2 * (n : ℤ) - 1} : Finset ℤ)) := by
        ext x; simp only [M, mem_sdiff, mem_Icc, mem_insert, mem_singleton]
        by_cases hxL : x ∈ L <;> simp [hxL]; omega
      have hsub2 : ({(1 : ℤ), 2 * (n : ℤ) - 1} : Finset ℤ) ⊆ L := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact ha1_1 ▸ hSL (S.min'_mem hS)
        · rw [mem_singleton.mp hx]
          exact (show L.max' hL = 2 * (n : ℤ) - 1 by omega) ▸ L.max'_mem hL
      rw [hM_eq, card_sdiff_of_subset hsub, Int.card_Icc, card_sdiff_of_subset hsub2, hcardL,
        card_pair (by omega)]; omega
    let bad := M ∪ M.image (· - 1); let good := Icc (2 : ℤ) (2 * (n : ℤ) - 2) \ bad
    have hbad_le : bad.card ≤ 2 * n - 6 :=
      (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans (by omega))
    have hgood_ge : 3 ≤ good.card := by
      have h1 : (Icc (2 : ℤ) (2 * (n : ℤ) - 2)).card ≤ good.card + bad.card :=
        calc (Icc (2 : ℤ) (2 * (n : ℤ) - 2)).card
            = (good ∪ (Icc (2 : ℤ) (2 * (n : ℤ) - 2) ∩ bad)).card := by
              congr 1; ext x; simp [good]
          _ ≤ good.card + (Icc (2 : ℤ) (2 * (n : ℤ) - 2) ∩ bad).card := card_union_le _ _
          _ ≤ good.card + bad.card := Nat.add_le_add_left (card_le_card inter_subset_right) _
      rw [Int.card_Icc] at h1; omega
    have h1L : (1 : ℤ) ∈ L := ha1_1 ▸ hSL (S.min'_mem hS)
    have hgood_sub : good ⊆ ((inducedSumGraph L).neighborFinset ⟨1, h1L⟩).image Subtype.val := by
      intro x hx; obtain ⟨hxI, hxbad⟩ := mem_sdiff.mp hx; obtain ⟨_, _⟩ := mem_Icc.mp hxI
      have hxL : x ∈ L := by
        by_contra h; exact hxbad (mem_union_left _ (mem_sdiff.mpr ⟨hxI, h⟩))
      have hx1L : x + 1 ∈ L := by
        by_cases ht : x = 2 * (n : ℤ) - 2
        · exact (show L.max' hL = x + 1 by omega) ▸ L.max'_mem hL
        · by_contra h
          exact hxbad (mem_union_right _ (mem_image.mpr
            ⟨x + 1, mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h⟩, by omega⟩))
      refine mem_image.mpr ⟨⟨x, hxL⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
      exact inducedSumGraph_adj.mpr ⟨by dsimp; omega, by dsimp; rw [add_comm]; exact hx1L⟩
    have hdeg3 := hgood_ge.trans (card_le_card hgood_sub)
    rw [card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree] at hdeg3
    obtain ⟨v1, _, hv1⟩ := mem_image.mp (S.min'_mem hS)
    have hv1' : e (Sum.inl v1) = ⟨1, h1L⟩ := Subtype.ext (by change (e (Sum.inl v1)).1 = 1; omega)
    rw [← hv1', degree_in_inducedSumGraph_eq e v1, cycleGraph_degree hn3 v1] at hdeg3; omega
  let X := S ∩ Icc (2 * a1 + 1) (3 * a1)
  have hX_le : X.card ≤ 2 := by
    have himg : X.image (· - a1) ⊆ S.filter (fun y ↦ y ≠ a1 ∧ a1 + y ∈ L) := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxS, hxI⟩ := mem_inter.mp hx; obtain ⟨_, _⟩ := mem_Icc.mp hxI
      exact mem_filter.mpr ⟨hIcc_S (mem_Icc.mpr ⟨by omega, by omega⟩), by omega,
        by convert hSL hxS using 1; omega⟩
    calc X.card = (X.image (· - a1)).card := (card_image_of_injective _ fun _ _ h ↦ by omega).symm
      _ ≤ 2 := (card_le_card himg).trans hdeg_a1
  have hIcc1_card : ((Icc a1 (2 * a1)).card : ℤ) = a1 + 1 := by rw [Int.card_Icc]; omega
  have ha1_ge_n7 : (n : ℤ) - 7 ≤ a1 := by
    let S2 := S \ Icc a1 (2 * a1); let I1 := S2.image (· - a1); let A := I1 \ S
    let S3 := S \ Icc a1 (3 * a1); let I2 := S3.image (· - 2 * a1); let B := I2 \ S
    let T := Icc a1 an \ S
    have hS2_card : (S2.card : ℤ) = (n : ℤ) - a1 - 1 := by
      have hc : S2.card = S.card - (Icc a1 (2 * a1)).card := card_sdiff_of_subset hIcc_S
      have hle := card_le_card hIcc_S; omega
    have hI1S_le : (I1 ∩ S).card ≤ 2 := by
      refine (card_le_card fun y hy ↦ ?_).trans hdeg_a1
      obtain ⟨hy1, hyS⟩ := mem_inter.mp hy; obtain ⟨x, hx2, rfl⟩ := mem_image.mp hy1
      obtain ⟨hxS, hnot⟩ := mem_sdiff.mp hx2; have := S.min'_le x hxS
      have : 2 * a1 < x := by by_contra h; exact hnot (mem_Icc.mpr ⟨this, by omega⟩)
      exact mem_filter.mpr ⟨hyS, by omega, by convert hSL hxS using 1; omega⟩
    have hA_card : (A.card : ℤ) = (n : ℤ) - a1 - 1 - ((I1 ∩ S).card : ℤ) := by
      have h1 : I1.card = S2.card := card_image_of_injective S2 (fun _ _ h ↦ by omega)
      have h2 : A.card + (I1 ∩ S).card = I1.card := card_sdiff_add_card_inter I1 S; omega
    have hS3_card : (S3.card : ℤ) = (n : ℤ) - a1 - 1 - (X.card : ℤ) := by
      have hunion : S2 = S3 ∪ X := by
        ext x; simp only [S2, S3, X, mem_sdiff, mem_union, mem_inter, mem_Icc]
        constructor
        · rintro ⟨hxS, hnot⟩
          have hax := S.min'_le x hxS
          have h2a : 2 * a1 < x := by by_contra h; exact hnot ⟨hax, by omega⟩
          by_cases h3 : x ≤ 3 * a1
          · exact Or.inr ⟨hxS, h2a, h3⟩
          · exact Or.inl ⟨hxS, fun ⟨_, hle⟩ ↦ h3 hle⟩
        · rintro (⟨hxS, hnot⟩ | ⟨hxS, h2a, _⟩)
          · exact ⟨hxS, fun ⟨h1, h2⟩ ↦ hnot ⟨h1, by omega⟩⟩
          · exact ⟨hxS, fun ⟨_, h2⟩ ↦ by omega⟩
      have hdisj : Disjoint S3 X := disjoint_left.mpr fun x hx3 hxX ↦
        (mem_sdiff.mp hx3).2 (mem_Icc.mpr ⟨by have := S.min'_le x (mem_inter.mp hxX).1; omega,
          (mem_Icc.mp (mem_inter.mp hxX).2).2⟩)
      have hu := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj] at hu; omega
    have hI2S_le : (I2 ∩ S).card ≤ 3 := by
      have hsub : I2 ∩ S ⊆ insert (2 * a1) (S.filter (fun y ↦ y ≠ 2 * a1 ∧ 2 * a1 + y ∈ L)) := by
        intro y hy; obtain ⟨hy2, hyS⟩ := mem_inter.mp hy
        obtain ⟨x, hx3, rfl⟩ := mem_image.mp hy2; obtain ⟨hxS, _⟩ := mem_sdiff.mp hx3
        by_cases h2a : x - 2 * a1 = 2 * a1
        · exact mem_insert.mpr (Or.inl h2a)
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hyS, h2a, by convert hSL hxS using 1; omega⟩)
      exact ((card_le_card hsub).trans (card_insert_le _ _)).trans (by omega)
    have hB_card : (B.card : ℤ) = (n : ℤ) - a1 - 1 - (X.card : ℤ) - ((I2 ∩ S).card : ℤ) := by
      have h1 : I2.card = S3.card := card_image_of_injective S3 (fun _ _ h ↦ by omega)
      have h2 : B.card + (I2 ∩ S).card = I2.card := card_sdiff_add_card_inter I2 S; omega
    have hX_AB_le : X.card + (A ∩ B).card ≤ (I1 ∩ S).card := by
      let D1 := X.image (· - a1); let D2 := (A ∩ B).image (· + a1)
      have hD1_sub : D1 ⊆ I1 ∩ S := by
        intro y hy; obtain ⟨w, hwX, rfl⟩ := mem_image.mp hy
        obtain ⟨hwS, hwI⟩ := mem_inter.mp hwX; obtain ⟨hw1, hw2⟩ := mem_Icc.mp hwI
        exact mem_inter.mpr ⟨mem_image.mpr ⟨w, mem_sdiff.mpr ⟨hwS, fun hm ↦ by
          have := (mem_Icc.mp hm).2; omega⟩, rfl⟩, hIcc_S (mem_Icc.mpr ⟨by omega, by omega⟩)⟩
      have hD2_sub : D2 ⊆ I1 ∩ S := by
        intro y hy; obtain ⟨t, htAB, rfl⟩ := mem_image.mp hy
        obtain ⟨htA, htB⟩ := mem_inter.mp htAB
        obtain ⟨x1, hx1, htx1⟩ := mem_image.mp (mem_sdiff.mp htA).1
        obtain ⟨y1, hy1, hty1⟩ := mem_image.mp (mem_sdiff.mp htB).1
        have hx1S := (mem_sdiff.mp hx1).1; have hy1S := (mem_sdiff.mp hy1).1
        have h1y := S.min'_le y1 hy1S
        have hy1_gt : 3 * a1 < y1 := by
          by_contra h; exact (mem_sdiff.mp hy1).2 (mem_Icc.mpr ⟨h1y, by omega⟩)
        have hxy : t + a1 = x1 := by omega
        have hy12 : y1 ∈ S2 := mem_sdiff.mpr ⟨hy1S, fun hm ↦ by
          have := (mem_Icc.mp hm).2; omega⟩
        exact mem_inter.mpr ⟨mem_image.mpr ⟨y1, hy12, by omega⟩, hxy ▸ hx1S⟩
      have hdisj : Disjoint D1 D2 := disjoint_left.mpr fun y hy1 hy2 ↦ by
        obtain ⟨w, hwX, rfl⟩ := mem_image.mp hy1
        have hwI := mem_Icc.mp (mem_inter.mp hwX).2
        obtain ⟨t, htAB, hty⟩ := mem_image.mp hy2
        obtain ⟨x1, hx1, htx1⟩ := mem_image.mp (mem_sdiff.mp (mem_inter.mp htAB).1).1
        have hx1S := (mem_sdiff.mp hx1).1; have h1x := S.min'_le x1 hx1S
        have hx1_gt : 2 * a1 < x1 := by
          by_contra h; exact (mem_sdiff.mp hx1).2 (mem_Icc.mpr ⟨h1x, by omega⟩)
        omega
      have h1 : D1.card = X.card := card_image_of_injective _ fun _ _ h ↦ by omega
      have h2 : D2.card = (A ∩ B).card := card_image_of_injective _ fun _ _ h ↦ by omega
      calc X.card + (A ∩ B).card = D1.card + D2.card := by rw [h1, h2]
        _ = (D1 ∪ D2).card := (card_union_of_disjoint hdisj).symm
        _ ≤ (I1 ∩ S).card := card_le_card (union_subset hD1_sub hD2_sub)
    have hAB_sub : A ∪ B ⊆ T := by
      intro t ht; rcases mem_union.mp ht with htA | htB
      · obtain ⟨ht1, htS⟩ := mem_sdiff.mp htA; obtain ⟨x, hx2, rfl⟩ := mem_image.mp ht1
        have hxS := (mem_sdiff.mp hx2).1; have h1 := S.min'_le x hxS; have h2 := S.le_max' x hxS
        have : 2 * a1 < x := by by_contra h; exact (mem_sdiff.mp hx2).2 (mem_Icc.mpr ⟨h1, by omega⟩)
        exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, htS⟩
      · obtain ⟨ht2, htS⟩ := mem_sdiff.mp htB; obtain ⟨x, hx3, rfl⟩ := mem_image.mp ht2
        have hxS := (mem_sdiff.mp hx3).1; have h1 := S.min'_le x hxS; have h2 := S.le_max' x hxS
        have : 3 * a1 < x := by by_contra h; exact (mem_sdiff.mp hx3).2 (mem_Icc.mpr ⟨h1, by omega⟩)
        exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, htS⟩
    have hT_card : (T.card : ℤ) ≤ (n : ℤ) - a1 - 2 := by
      have hS_sub : S ⊆ Icc a1 an := fun x hx ↦ mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
      have hc : T.card = (Icc a1 an).card - S.card := card_sdiff_of_subset hS_sub
      have hle := card_le_card hS_sub
      have hI_an : ((Icc a1 an).card : ℤ) = an - a1 + 1 := by
        rw [Int.card_Icc]; have := S.min'_le _ (S.max'_mem hS); omega
      omega
    have := card_union_add_card_inter A B; have := card_le_card hAB_sub; omega
  have hX2_gt : X.card = 2 → 3 * a1 < an → a1 < y₁ := by
    intro hX2 han_gt; by_contra hle; have hy1_eq : y₁ = a1 := by omega
    have hsub : insert an (X.image (· - a1)) ⊆ S.filter (fun y ↦ y ≠ a1 ∧ a1 + y ∈ L) := by
      intro y hy; rcases mem_insert.mp hy with rfl | hyX
      · exact mem_filter.mpr ⟨S.max'_mem hS, by omega, by rw [add_comm, ← hy1_eq]; exact hy₁_L⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hyX
        obtain ⟨hxS, hxI⟩ := mem_inter.mp hx; obtain ⟨_, _⟩ := mem_Icc.mp hxI
        exact mem_filter.mpr ⟨hIcc_S (mem_Icc.mpr ⟨by omega, by omega⟩), by omega,
          by convert hSL hxS using 1; omega⟩
    have han_not : an ∉ X.image (· - a1) := fun h ↦ by
      obtain ⟨x, hx, _⟩ := mem_image.mp h; have := mem_Icc.mp (mem_inter.mp hx).2; omega
    have hc := (card_le_card hsub).trans hdeg_a1
    rw [card_insert_of_notMem han_not, card_image_of_injective _ fun _ _ h ↦ by omega] at hc; omega
  have h_a1_small : a1 ≤ (n : ℤ) - 6 → 3 * a1 ≤ (n : ℤ) + 2 := by
    intro hle6
    let Y := S ∩ Icc (3 * a1) (4 * a1 - 1)
    have hY_le : Y.card ≤ 2 := by
      have himg : Y.image (· - 2 * a1) ⊆ S.filter (fun y ↦ y ≠ 2 * a1 ∧ 2 * a1 + y ∈ L) := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨hxS, hxI⟩ := mem_inter.mp hx; obtain ⟨_, _⟩ := mem_Icc.mp hxI
        exact mem_filter.mpr ⟨hIcc_S (mem_Icc.mpr ⟨by omega, by omega⟩), by omega,
          by convert hSL hxS using 1; omega⟩
      calc Y.card = (Y.image (· - 2 * a1)).card :=
            (card_image_of_injective _ fun _ _ h ↦ by omega).symm
        _ ≤ 2 := (card_le_card himg).trans hdeg_2a1
    have hlo_sub : S ∩ Icc a1 (4 * a1 - 1) ⊆ Icc a1 (2 * a1) ∪ X ∪ Y := fun x hx ↦ by
      obtain ⟨hxS, hxI⟩ := mem_inter.mp hx; obtain ⟨h1, h2⟩ := mem_Icc.mp hxI
      by_cases c1 : x ≤ 2 * a1
      · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨h1, c1⟩))
      · by_cases c2 : x ≤ 3 * a1
        · exact mem_union_left _ (mem_union_right _
            (mem_inter.mpr ⟨hxS, mem_Icc.mpr ⟨by omega, c2⟩⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hxS, mem_Icc.mpr ⟨by omega, h2⟩⟩)
    have hlo_le := (card_le_card hlo_sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hsp := card_sdiff_add_card_inter S (Icc a1 (4 * a1 - 1))
    have hpos_diff : 0 < (S \ Icc (S.min' hS) (4 * a1 - 1)).card := by
      change 0 < (S \ Icc a1 (4 * a1 - 1)).card; omega
    have hhi_ge : ((S \ Icc a1 (4 * a1 - 1)).card : ℤ) ≤ an - (4 * a1 - 1) :=
      card_sdiff_Icc_le hS (4 * a1 - 1) hpos_diff
    have := L.le_max' _ hy₂_L
    by_cases hX2 : X.card = 2
    · have := hX2_gt hX2 (by omega); omega
    · omega
  have h_a1_med : a1 ≤ (n : ℤ) - 4 → 3 * a1 ≤ 2 * (n : ℤ) - 5 := by
    intro hle4
    have hlo_sub : S ∩ Icc a1 (3 * a1) ⊆ Icc a1 (2 * a1) ∪ X := fun x hx ↦ by
      obtain ⟨hxS, hxI⟩ := mem_inter.mp hx; obtain ⟨h1, h2⟩ := mem_Icc.mp hxI
      by_cases c1 : x ≤ 2 * a1
      · exact mem_union_left _ (mem_Icc.mpr ⟨h1, c1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxS, mem_Icc.mpr ⟨by omega, h2⟩⟩)
    have hlo_le := (card_le_card hlo_sub).trans (card_union_le _ _)
    have hsp := card_sdiff_add_card_inter S (Icc a1 (3 * a1))
    have hpos_diff : 0 < (S \ Icc (S.min' hS) (3 * a1)).card := by
      change 0 < (S \ Icc a1 (3 * a1)).card; omega
    have hhi_ge : ((S \ Icc a1 (3 * a1)).card : ℤ) ≤ an - 3 * a1 :=
      card_sdiff_Icc_le hS (3 * a1) hpos_diff
    have := L.le_max' _ hy₂_L
    by_cases hX2 : X.card = 2
    · have := hX2_gt hX2 (by omega); omega
    · omega
  have ha1_le_n4 : a1 ≤ (n : ℤ) - 4 := by
    by_contra hgt
    rcases (show a1 = (n : ℤ) - 2 ∨ a1 = (n : ℤ) - 3 by omega) with ha2 | ha3
    · have hS_eq : S = Icc ((n : ℤ) - 2) (2 * (n : ℤ) - 3) :=
        eq_of_subset_of_card_le (fun x hx ↦ mem_Icc.mpr ⟨by have := S.min'_le x hx; omega,
          by have := S.le_max' x hx; omega⟩) (by rw [hcardS, Int.card_Icc]; omega)
      have han_eq : an = 2 * (n : ℤ) - 3 := by
        have := S.le_max' (2 * (n : ℤ) - 3) (hS_eq ▸ mem_Icc.mpr ⟨by omega, le_rfl⟩); omega
      have := L.le_max' _ hy₂_L
      exact deg_le_two_triple hdeg_S_le (u := (n : ℤ) - 1) (x₁ := (n : ℤ) - 2)
        (x₂ := 2 * (n : ℤ) - 4) (x₃ := 2 * (n : ℤ) - 3)
        (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩) (hS_eq ▸ mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩) (hS_eq ▸ mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hSL (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩))
        (by convert hy₁_L using 1; omega) (by convert L.max'_mem hL using 1; omega)
    · have hIcc_lo : Icc ((n : ℤ) - 3) (2 * (n : ℤ) - 6) ⊆ S := fun x hx ↦
        hIcc_S (mem_Icc.mpr ⟨by have := (mem_Icc.mp hx).1; omega,
          by have := (mem_Icc.mp hx).2; omega⟩)
      have hS_sub : S ⊆ Icc ((n : ℤ) - 3) (2 * (n : ℤ) - 3) := fun x hx ↦
        mem_Icc.mpr ⟨by have := S.min'_le x hx; omega, by have := S.le_max' x hx; omega⟩
      by_cases han4 : an = 2 * (n : ℤ) - 4
      · have hS_eq : S = Icc ((n : ℤ) - 3) (2 * (n : ℤ) - 4) :=
          eq_of_subset_of_card_le (fun x hx ↦ mem_Icc.mpr ⟨by have := S.min'_le x hx; omega,
            by have := S.le_max' x hx; omega⟩) (by rw [hcardS, Int.card_Icc]; omega)
        have hy₂_eq : y₂ = (n : ℤ) - 1 := by
          have := L.le_max' _ hy₂_L; by_contra hne
          have hsub3 : ({an + y₁, an + y₂, L.max' hL} : Finset ℤ) ⊆ L \ S := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            exacts [mem_sdiff.mpr ⟨hy₁_L, fun hm ↦ by have := S.le_max' _ hm; omega⟩,
              mem_sdiff.mpr ⟨hy₂_L, fun hm ↦ by have := S.le_max' _ hm; omega⟩,
              mem_sdiff.mpr ⟨L.max'_mem hL, fun hm ↦ by have := S.le_max' _ hm; omega⟩]
          have hc := card_le_card hsub3
          rw [card_insert_of_notMem (by simp; omega), card_pair (by omega),
            card_sdiff_of_subset hSL, hcardL, hcardS] at hc; omega
        by_cases hy₁_eq : y₁ = (n : ℤ) - 2
        · exact deg_le_two_triple hdeg_S_le (u := (n : ℤ) - 1) (x₁ := (n : ℤ) - 3)
            (x₂ := 2 * (n : ℤ) - 5) (x₃ := 2 * (n : ℤ) - 4)
            (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩) (hS_eq ▸ mem_Icc.mpr ⟨le_rfl, by omega⟩)
            (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩) (hS_eq ▸ mem_Icc.mpr ⟨by omega, le_rfl⟩)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (hSL (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩))
            (by convert hy₁_L using 1; omega) (by convert hy₂_L using 1; omega)
        · exact deg_le_two_triple hdeg_S_le (u := (n : ℤ) - 3) (x₁ := (n : ℤ) - 2)
            (x₂ := (n : ℤ) - 1) (x₃ := 2 * (n : ℤ) - 4)
            (hS_eq ▸ mem_Icc.mpr ⟨le_rfl, by omega⟩) (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩)
            (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩) (hS_eq ▸ mem_Icc.mpr ⟨by omega, le_rfl⟩)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (hSL (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩))
            (hSL (hS_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩)) (by convert hy₁_L using 1; omega)
      · have han3 : an = 2 * (n : ℤ) - 3 := by
          have hsub_an : S ⊆ Icc a1 an := fun x hx ↦ mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
          have hc := card_le_card hsub_an
          rw [hcardS, Int.card_Icc] at hc; have := S.min'_le _ (S.max'_mem hS); omega
        have := L.le_max' _ hy₂_L
        obtain ⟨k, hk⟩ := card_eq_one.mp
          (show (Icc ((n : ℤ) - 3) (2 * (n : ℤ) - 3) \ S).card = 1 by
            rw [card_sdiff_of_subset hS_sub, hcardS, Int.card_Icc]; omega)
        have hk_mem := hk ▸ mem_singleton_self k; have hk_I := mem_Icc.mp (mem_sdiff.mp hk_mem).1
        have hk_ge : 2 * (n : ℤ) - 5 ≤ k := by
          by_contra h; exact (mem_sdiff.mp hk_mem).2 (hIcc_lo (mem_Icc.mpr ⟨hk_I.1, by omega⟩))
        have hk_le : k ≤ 2 * (n : ℤ) - 4 := by
          by_contra h; have hanS : an ∈ S := S.max'_mem hS
          exact (mem_sdiff.mp hk_mem).2 (by convert hanS using 1; omega)
        have hmemS : ∀ z : ℤ, (n : ℤ) - 3 ≤ z → z ≤ 2 * (n : ℤ) - 3 → z ≠ k → z ∈ S := by
          intro z h1 h2 hne; by_contra hnot
          exact hne (mem_singleton.mp (hk ▸ mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, hnot⟩))
        by_cases hk5 : k = 2 * (n : ℤ) - 5
        · exact deg_le_two_triple hdeg_S_le (u := (n : ℤ) - 3) (x₁ := (n : ℤ) - 1) (x₂ := (n : ℤ))
            (x₃ := 2 * (n : ℤ) - 3)
            (hmemS _ le_rfl (by omega) (by omega)) (hmemS _ (by omega) (by omega) (by omega))
            (hmemS _ (by omega) (by omega) (by omega)) (hmemS _ (by omega) le_rfl (by omega))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (hSL (hmemS _ (by omega) (by omega) (by omega)))
            (hSL (hmemS _ (by omega) (by omega) (by omega))) (by convert hy₁_L using 1; omega)
        · exact deg_le_two_triple hdeg_S_le (u := (n : ℤ) - 3) (x₁ := (n : ℤ) - 2) (x₂ := (n : ℤ))
            (x₃ := 2 * (n : ℤ) - 3)
            (hmemS _ le_rfl (by omega) (by omega)) (hmemS _ (by omega) (by omega) (by omega))
            (hmemS _ (by omega) (by omega) (by omega)) (hmemS _ (by omega) le_rfl (by omega))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (hSL (hmemS _ (by omega) (by omega) (by omega)))
            (hSL (hmemS _ (by omega) (by omega) (by omega))) (by convert hy₁_L using 1; omega)
  have hmed := h_a1_med ha1_le_n4
  have hn11 : n ≤ 11 := by by_contra hgt; have := h_a1_small (by omega); omega
  let a1n : ℕ := a1.toNat
  have ha1n_eq : a1 = (a1n : ℤ) := by dsimp [a1n]; omega
  have hchk := checkPosCycle_true_of_labeling hn3 e hL a1n (2 * n - 2) (a1n + 1)
    (by omega) (by omega) (hmin_eq.trans ha1n_eq) ha1n_eq hr_eq
    (fun j hj ↦ hSL (hIcc_S (mem_Icc.mpr ⟨by omega, by omega⟩)))
  have hmem_list := @mem_spum_cycle_search_list n a1n hn hn11 (by omega) (by omega)
    (fun h ↦ by have := h_a1_small (by omega); omega) (by omega)
  have hf := no_pos_cycle_ge6 (n, a1n) hmem_list
  rw [hchk] at hf; cases hf

/-- **Theorem 4.2 (sharp repaired classification)**: exact spum of `SimpleGraph.cycleGraph n` for
all `n ≥ 3`: `6` at `n = 3`, `10` at `n = 5`, and `2 * n - 1` for `n = 4` or `n ≥ 6`. -/
theorem spum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    spum (SimpleGraph.cycleGraph n) = if n = 3 then 6 else if n = 5 then 10 else 2 * n - 1 := by
  by_cases h3 : n = 3
  · subst h3; simpa using spum_cycleGraph_three
  · by_cases h5 : n = 5
    · subst h5; simpa using spum_cycleGraph_five
    · simp only [h3, h5, ↓reduceIte]
      by_cases h4 : n = 4
      · subst h4; exact spum_cycleGraph_four
      · exact spum_cycleGraph_eq_of_ge_six (by omega)

/-! ### 3. Section 9 Cycle Sum-Diameter Bounds (Propositions 9.1 and 9.2) -/

/-- **Proposition 9.1**:
for all `n ≥ 4`, `2 * n - 2 ≤ sumDiameter (SimpleGraph.cycleGraph n) ≤ 2 * n - 1`. -/
theorem sumDiameter_cycleGraph_bounds {n : ℕ} (hn : 4 ≤ n) :
    2 * n - 2 ≤ sumDiameter (SimpleGraph.cycleGraph n) ∧
      sumDiameter (SimpleGraph.cycleGraph n) ≤ 2 * n - 1 := by
  have hn3 : 3 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, ?_⟩
  · have h := sumDiameter_ge_degree_bound (SimpleGraph.cycleGraph n) (cycleGraph_not_isIsolated hn3)
    rwa [card_cycleGraph_verts, cycleGraph_maxDegree hn3, cycleGraph_minDegree hn3] at h
  · by_cases h5 : n = 5
    · subst h5
      exact (sumDiameter_le_of_labeling ⟨cycle5_sd_labeling.1, 3, cycle5_sd_labeling.2⟩).trans
        (by decide)
    · have hsp : spum (SimpleGraph.cycleGraph n) = 2 * n - 1 := by
        by_cases h4 : n = 4
        · subst h4; exact spum_cycleGraph_four
        · exact spum_cycleGraph_eq_of_ge_six (by omega)
      exact hsp ▸ sumDiameter_le_spum (SimpleGraph.cycleGraph n)

/-- **Proposition 9.2**:
for all `n ≥ 4`, `2 * n - 5 ≤ integralSumDiameter (SimpleGraph.cycleGraph n) ≤ 2 * n - 1`. -/
theorem integralSumDiameter_cycleGraph_bounds {n : ℕ} (hn : 4 ≤ n) :
    2 * n - 5 ≤ integralSumDiameter (SimpleGraph.cycleGraph n) ∧
      integralSumDiameter (SimpleGraph.cycleGraph n) ≤ 2 * n - 1 := by
  have hn3 : 3 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, (integralSumDiameter_le_sumDiameter _).trans (sumDiameter_cycleGraph_bounds hn).2⟩
  have h := integralSumDiameter_ge_degree_bound (SimpleGraph.cycleGraph n)
    (cycleGraph_not_isIsolated hn3)
  rwa [card_cycleGraph_verts, cycleGraph_maxDegree hn3] at h

end Papers.arxiv_2107_09025
