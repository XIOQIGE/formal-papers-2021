module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distance-Layered Monotone BFS Spanning-Forest Ordering

Auxiliary graph-ordering theorem used by the BFS shape counting bound (`psdness.tex:1188-1203`):
any finite simple graph reachable from a prescribed ordered root set `R₀` admits an ordering
extending `R₀` together with a weakly monotone spanning-forest parent map `par`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph
open scoped BigOperators

/-! ### Auxiliary combinatorial count -/

/-- Auxiliary: the number of pairs `(a, b) ∈ Fin (v + 1) × Fin (v + 1)` with `a + b ≤ v` is
at most `2 * 2 ^ v` for all `v ≥ 1`. -/
theorem card_uvPairs_le {v : ℕ} (hv : 1 ≤ v) :
    (Finset.univ.filter fun p : Fin (v + 1) × Fin (v + 1) ↦ p.1.1 + p.2.1 ≤ v).card ≤
      2 * 2 ^ v := by
  have hcnt : (Finset.univ.filter fun p : Fin (v + 1) × Fin (v + 1) ↦ p.1.1 + p.2.1 ≤ v).card =
      ∑ a ∈ Finset.range (v + 1), (v + 1 - a) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter
        fun p : Fin (v + 1) × Fin (v + 1) ↦ p.1.1 + p.2.1 ≤ v)
      (t := Finset.range (v + 1)) (f := fun p ↦ p.1.1)
      (fun p _ ↦ Finset.mem_range.mpr p.1.2)
    rw [hfib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hav : a < v + 1 := Finset.mem_range.mp ha
    rw [← Finset.card_range (v + 1 - a)]
    refine Finset.card_bij (fun (p : Fin (v + 1) × Fin (v + 1)) _ ↦ p.2.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_range.mpr (by omega)
    · intro p₁ h₁ p₂ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext hEq)
    · intro b hb
      have hblt : b < v + 1 - a := Finset.mem_range.mp hb
      refine ⟨(⟨a, hav⟩, ⟨b, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, trivial⟩
  have hsum_id : ∀ m : ℕ, 2 * ∑ a ∈ Finset.range (m + 1), (m + 1 - a) = (m + 1) * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hshift : ∑ a ∈ Finset.range (m + 2), (m + 2 - a) =
          (m + 2) + ∑ a ∈ Finset.range (m + 1), (m + 1 - a) := by
        rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ by omega
      rw [hshift, mul_add, ih]
      ring
  have hineq : ∀ m : ℕ, 1 ≤ m → (m + 1) * (m + 2) ≤ 4 * 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le (show 0 ≤ m by omega) with rfl | hmpos
      · norm_num
      · have ih' := ih hmpos
        have hstep : (m + 2) * (m + 3) ≤ 2 * ((m + 1) * (m + 2)) := by nlinarith
        calc (m + 2) * (m + 3)
            ≤ 2 * ((m + 1) * (m + 2)) := hstep
          _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih'
          _ = 4 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  have h1 := hsum_id v
  have h2 := hineq v hv
  omega

/-! ### Distance-layered spanning-forest ordering -/

/-- Lexicographic order on `Fin v` by key `f : Fin v → ℕ`, breaking ties by vertex index. -/
private def lexKeyRel {v : ℕ} (f : Fin v → ℕ) (a b : Fin v) : Prop :=
  f a < f b ∨ (f a = f b ∧ a.1 ≤ b.1)

private lemma lexKeyRel_isTrans {v : ℕ} (f : Fin v → ℕ) : IsTrans (Fin v) (lexKeyRel f) :=
  ⟨fun _ _ _ h1 h2 ↦ by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩ <;>
      first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩⟩

private lemma lexKeyRel_antisymm {v : ℕ} (f : Fin v → ℕ) : Std.Antisymm (lexKeyRel f) :=
  ⟨fun _ _ h1 h2 ↦ Fin.ext (by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩ <;> omega)⟩

private lemma lexKeyRel_total {v : ℕ} (f : Fin v → ℕ) : Std.Total (lexKeyRel f) :=
  ⟨fun a b ↦ by
    rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.1 b.1 with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)⟩

/-- Minimum parent position in `Lprev` among layer-`t` neighbors of `x`. -/
private noncomputable def bfsParKey {v : ℕ} (G : SimpleGraph (Fin v)) (dist : Fin v → ℕ)
    (t : ℕ) (Lprev : List (Fin v)) (x : Fin v) : ℕ := by
  classical
  exact if h : (Finset.univ.filter fun y ↦ dist y = t ∧ G.Adj y x).Nonempty then
    ((Finset.univ.filter fun y ↦ dist y = t ∧ G.Adj y x).image fun y ↦ Lprev.idxOf y).min'
      (h.image _)
  else 0

/-- Sorted `(t + 1)`-th distance layer appended to `Lprev`. -/
private noncomputable def bfsSortedLayer {v : ℕ} (G : SimpleGraph (Fin v)) (dist : Fin v → ℕ)
    (t : ℕ) (Lprev : List (Fin v)) : List (Fin v) := by
  classical
  have : IsTrans (Fin v) (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_isTrans _
  have : Std.Antisymm (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_antisymm _
  have : Std.Total (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_total _
  exact (Finset.univ.filter fun x ↦ dist x = t + 1).sort (lexKeyRel (bfsParKey G dist t Lprev))

/-- Distance-layered vertex list enumerating `{x | dist x ≤ t}` in monotone-parent order. -/
private noncomputable def bfsLayerBuild {v : ℕ} (G : SimpleGraph (Fin v))
    (R₀ : Finset (Fin v)) (ordR₀ : Fin R₀.card ≃ R₀) (dist : Fin v → ℕ) : ℕ → List (Fin v)
  | 0 => List.ofFn fun i : Fin R₀.card ↦ (ordR₀ i).1
  | t + 1 =>
    let Lprev := bfsLayerBuild G R₀ ordR₀ dist t
    Lprev ++ bfsSortedLayer G dist t Lprev

private lemma bfsSortedLayer_nodup {v : ℕ} (G : SimpleGraph (Fin v)) (dist : Fin v → ℕ)
    (t : ℕ) (Lprev : List (Fin v)) : (bfsSortedLayer G dist t Lprev).Nodup := by
  classical
  unfold bfsSortedLayer
  have : IsTrans (Fin v) (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_isTrans _
  have : Std.Antisymm (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_antisymm _
  have : Std.Total (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_total _
  exact Finset.sort_nodup _ _

private lemma mem_bfsSortedLayer {v : ℕ} (G : SimpleGraph (Fin v)) (dist : Fin v → ℕ)
    (t : ℕ) (Lprev : List (Fin v)) (x : Fin v) :
    x ∈ bfsSortedLayer G dist t Lprev ↔ dist x = t + 1 := by
  classical
  unfold bfsSortedLayer
  have : IsTrans (Fin v) (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_isTrans _
  have : Std.Antisymm (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_antisymm _
  have : Std.Total (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_total _
  simp

private lemma bfsSortedLayer_pairwise {v : ℕ} (G : SimpleGraph (Fin v)) (dist : Fin v → ℕ)
    (t : ℕ) (Lprev : List (Fin v)) :
    (bfsSortedLayer G dist t Lprev).Pairwise (lexKeyRel (bfsParKey G dist t Lprev)) := by
  classical
  unfold bfsSortedLayer
  have : IsTrans (Fin v) (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_isTrans _
  have : Std.Antisymm (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_antisymm _
  have : Std.Total (lexKeyRel (bfsParKey G dist t Lprev)) := lexKeyRel_total _
  exact Finset.pairwise_sort _ _

/-- For any finite simple graph `G` on `Fin v` in which every vertex is reachable from a root set
`R₀` with prescribed prefix ordering `ordR₀ : Fin R₀.card ≃ R₀`, there exists a vertex ordering
`ord : Fin v ≃ Fin v` extending `ordR₀` and a weakly monotone spanning-forest parent map
`par : Fin v → Fin v` with `par j < j` and `G.Adj (ord (par j)) (ord j)` for all `j ≥ R₀.card`. -/
theorem exists_monotone_parent_order {v : ℕ} (G : SimpleGraph (Fin v))
    (R₀ : Finset (Fin v)) (ordR₀ : Fin R₀.card ≃ R₀)
    (hreach : ∀ x : Fin v, ∃ r ∈ R₀, G.Reachable r x) :
    ∃ (ord : Fin v ≃ Fin v) (par : Fin v → Fin v),
      (∀ i : Fin R₀.card, ord ⟨i.1, lt_of_lt_of_le i.2 (by
          simpa using Finset.card_le_card (Finset.subset_univ R₀))⟩ = (ordR₀ i).1) ∧
      (∀ j : Fin v, R₀.card ≤ j.1 → (par j).1 < j.1 ∧ G.Adj (ord (par j)) (ord j)) ∧
      (∀ j₁ j₂ : Fin v, R₀.card ≤ j₁.1 → j₁.1 ≤ j₂.1 → (par j₁).1 ≤ (par j₂).1) := by
  classical
  have hex_dist : ∀ x : Fin v, ∃ d : ℕ, ∃ r ∈ R₀, ∃ p : G.Walk r x, p.length = d := fun x ↦ by
    obtain ⟨r, hr, ⟨p⟩⟩ := hreach x
    exact ⟨p.length, r, hr, p, rfl⟩
  let dist : Fin v → ℕ := fun x ↦ Nat.find (hex_dist x)
  have hdist_spec : ∀ x : Fin v, ∃ r ∈ R₀, ∃ p : G.Walk r x, p.length = dist x :=
    fun x ↦ Nat.find_spec (hex_dist x)
  have hdist_le : ∀ {x r : Fin v}, r ∈ R₀ → ∀ (p : G.Walk r x), dist x ≤ p.length :=
    fun hr p ↦ Nat.find_min' (hex_dist _) ⟨_, hr, p, rfl⟩
  have hdist_zero_iff : ∀ x : Fin v, dist x = 0 ↔ x ∈ R₀ := fun x ↦ by
    constructor
    · intro h0
      obtain ⟨r, hr, p, hp⟩ := hdist_spec x
      rw [h0] at hp
      cases p with
      | nil => exact hr
      | cons _ _ => simp at hp
    · intro hx
      exact Nat.eq_zero_of_le_zero (hdist_le hx SimpleGraph.Walk.nil)
  have hdist_lt_v : ∀ x : Fin v, dist x < v := fun x ↦ by
    obtain ⟨r, hr, p, _⟩ := hdist_spec x
    have hp := p.toPath
    have hnodup : hp.1.support.Nodup := hp.2.support_nodup
    have hlen : hp.1.support.length ≤ v := by
      have := hnodup.length_le_card; simpa using this
    have hsup : hp.1.support.length = hp.1.length + 1 := SimpleGraph.Walk.length_support hp.1
    have hd : dist x ≤ hp.1.length := hdist_le hr hp.1
    omega
  have hdist_pred : ∀ x : Fin v, 0 < dist x →
      ∃ y : Fin v, dist y = dist x - 1 ∧ G.Adj y x := fun x hpos ↦ by
    obtain ⟨r, hr, p, hp⟩ := hdist_spec x
    cases hrev : p.reverse with
    | nil =>
      have hlen0 : p.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
        exact this
      omega
    | @cons _ y _ hadj q =>
      have hq_len : q.reverse.length = dist x - 1 := by
        have hlen1 : p.length = q.length + 1 := by
          have := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
          exact this
        rw [SimpleGraph.Walk.length_reverse]; omega
      have hdy_le : dist y ≤ dist x - 1 := hq_len ▸ hdist_le hr q.reverse
      have hdy_ge : dist x - 1 ≤ dist y := by
        obtain ⟨r', hr', p', hp'⟩ := hdist_spec y
        have hstep := hdist_le hr' (p'.concat hadj.symm)
        simp only [SimpleGraph.Walk.length_concat, hp'] at hstep
        omega
      exact ⟨y, by omega, hadj.symm⟩
  have hR₀_le : R₀.card ≤ v := by simpa using Finset.card_le_card (Finset.subset_univ R₀)
  let buildL : ℕ → List (Fin v) := bfsLayerBuild G R₀ ordR₀ dist
  have hbuild_props : ∀ t : ℕ,
      (buildL t).Nodup ∧ (∀ x : Fin v, x ∈ buildL t ↔ dist x ≤ t) := by
    intro t
    induction t with
    | zero =>
      constructor
      · exact List.nodup_ofFn.mpr fun i j h ↦ ordR₀.injective (Subtype.ext h)
      · intro x
        change x ∈ List.ofFn (fun i : Fin R₀.card ↦ (ordR₀ i).1) ↔ dist x ≤ 0
        rw [List.mem_ofFn, Nat.le_zero, hdist_zero_iff]
        constructor
        · rintro ⟨i, rfl⟩; exact (ordR₀ i).2
        · intro hx; exact ⟨ordR₀.symm ⟨x, hx⟩, congrArg Subtype.val (ordR₀.apply_symm_apply _)⟩
    | succ t ih =>
      obtain ⟨hnodup, hmem⟩ := ih
      have hsort_nodup : (bfsSortedLayer G dist t (buildL t)).Nodup :=
        bfsSortedLayer_nodup G dist t (buildL t)
      have hsort_mem : ∀ x : Fin v, x ∈ bfsSortedLayer G dist t (buildL t) ↔ dist x = t + 1 :=
        mem_bfsSortedLayer G dist t (buildL t)
      have hdisj : List.Disjoint (buildL t) (bfsSortedLayer G dist t (buildL t)) := by
        intro x hx1 hx2
        have h1 := (hmem x).mp hx1
        have h2 := (hsort_mem x).mp hx2
        omega
      refine ⟨List.nodup_append.mpr ⟨hnodup, hsort_nodup,
        fun a ha b hb hEq ↦ hdisj ha (hEq ▸ hb)⟩, fun x ↦ ?_⟩
      change x ∈ buildL t ++ bfsSortedLayer G dist t (buildL t) ↔ dist x ≤ t + 1
      rw [List.mem_append, hmem x, hsort_mem x]; omega
  have hprefix : ∀ t m : ℕ, t ≤ m → buildL t <+: buildL m := by
    intro t m htm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htm
    clear htm
    induction d with
    | zero => exact List.prefix_rfl
    | succ d ih => exact ih.trans (List.prefix_append _ _)
  have hidx_stable : ∀ {t m : ℕ}, t ≤ m → ∀ {y : Fin v}, y ∈ buildL t →
      (buildL m).idxOf y = (buildL t).idxOf y := by
    intro t m htm y hy
    obtain ⟨rest, hEq⟩ := hprefix t m htm
    rw [← hEq, List.idxOf_append_of_mem hy]
  let L : List (Fin v) := buildL v
  have hL_nodup : L.Nodup := (hbuild_props v).1
  have hL_mem : ∀ x : Fin v, x ∈ L := fun x ↦ (hbuild_props v).2 x |>.mpr (hdist_lt_v x).le
  have hL_len : L.length = v := by
    have h1 : L.toFinset = Finset.univ := by ext x; simp [hL_mem x]
    rw [← List.toFinset_card_of_nodup hL_nodup, h1, Finset.card_univ, Fintype.card_fin]
  let ord : Fin v ≃ Fin v :=
    Equiv.ofBijective (fun j : Fin v ↦ L[j.1]'(hL_len.symm ▸ j.2))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp h), by simp⟩)
  have hidx_ord : ∀ j : Fin v, L.idxOf (ord j) = j.1 := fun j ↦ by
    change L.idxOf (L[j.1]'(hL_len.symm ▸ j.2)) = j.1
    exact List.Nodup.idxOf_getElem hL_nodup j.1 (hL_len.symm ▸ j.2)
  have hord_idx : ∀ x : Fin v, (ord.symm x).1 = L.idxOf x := fun x ↦ by
    have := hidx_ord (ord.symm x); simpa using this.symm
  have h0len : (buildL 0).length = R₀.card := by
    change (List.ofFn fun i : Fin R₀.card ↦ (ordR₀ i).1).length = R₀.card
    simp
  have hord_R₀ : ∀ i : Fin R₀.card,
      ord ⟨i.1, lt_of_lt_of_le i.2 hR₀_le⟩ = (ordR₀ i).1 := fun i ↦ by
    obtain ⟨rest, hEq⟩ := hprefix 0 v (Nat.zero_le v)
    change L[i.1]'(hL_len.symm ▸ lt_of_lt_of_le i.2 hR₀_le) = (ordR₀ i).1
    have hget : L[i.1]'(hL_len.symm ▸ lt_of_lt_of_le i.2 hR₀_le) =
        (buildL 0)[i.1]'(h0len.symm ▸ i.2) := by
      have h1 : L[i.1]'(hL_len.symm ▸ lt_of_lt_of_le i.2 hR₀_le) =
          (buildL 0 ++ rest)[i.1]'(by rw [hEq, hL_len]; exact lt_of_lt_of_le i.2 hR₀_le) := by
        congr 1; exact hEq.symm
      rw [h1, List.getElem_append_left (h0len.symm ▸ i.2)]
    rw [hget]
    change (List.ofFn fun k : Fin R₀.card ↦ (ordR₀ k).1)[i.1]'(by simp) = (ordR₀ i).1
    simp
  have hdist_pos_of_ge : ∀ j : Fin v, R₀.card ≤ j.1 → 0 < dist (ord j) := fun j hj ↦ by
    by_contra h0
    have hd0 : dist (ord j) = 0 := by omega
    have hmem0 : ord j ∈ buildL 0 := (hbuild_props 0).2 (ord j) |>.mpr (by omega)
    have hidx_lt : (buildL 0).idxOf (ord j) < (buildL 0).length :=
      List.idxOf_lt_length_iff.mpr hmem0
    have hstab : L.idxOf (ord j) = (buildL 0).idxOf (ord j) := hidx_stable (Nat.zero_le v) hmem0
    rw [hidx_ord j] at hstab
    omega
  have hpar_ex : ∀ (j : Fin v) (hj : R₀.card ≤ j.1),
      let x := ord j
      let t := dist x - 1
      let S := Finset.univ.filter fun y ↦ dist y = t ∧ G.Adj y x
      ∃ y ∈ S, L.idxOf y = (S.image fun z ↦ (buildL t).idxOf z).min'
        (by
          obtain ⟨y₀, hy₀d, hy₀a⟩ := hdist_pred x (hdist_pos_of_ge j hj)
          exact ⟨(buildL t).idxOf y₀, Finset.mem_image.mpr
            ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀d, hy₀a⟩, rfl⟩⟩) := by
    intro j hj
    let x := ord j
    let t := dist x - 1
    let S := Finset.univ.filter fun y ↦ dist y = t ∧ G.Adj y x
    have hSne : S.Nonempty := by
      obtain ⟨y₀, hy₀d, hy₀a⟩ := hdist_pred x (hdist_pos_of_ge j hj)
      exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀d, hy₀a⟩⟩
    have hmin_mem := Finset.min'_mem (S.image fun z ↦ (buildL t).idxOf z) (hSne.image _)
    obtain ⟨y, hyS, hyEq⟩ := Finset.mem_image.mp hmin_mem
    have hy_in : y ∈ buildL t := (hbuild_props t).2 y |>.mpr (Finset.mem_filter.mp hyS).2.1.le
    have ht_le : t ≤ v := by have := hdist_lt_v x; omega
    exact ⟨y, hyS, (hidx_stable ht_le hy_in).trans hyEq⟩
  let par : Fin v → Fin v := fun j ↦
    if hj : R₀.card ≤ j.1 then ord.symm (Classical.choose (hpar_ex j hj)) else j
  refine ⟨ord, par, hord_R₀, ?_, ?_⟩
  · intro j hj
    have hspec := Classical.choose_spec (hpar_ex j hj)
    set y := Classical.choose (hpar_ex j hj)
    have hyS : y ∈ Finset.univ.filter fun z ↦ dist z = dist (ord j) - 1 ∧ G.Adj z (ord j) :=
      hspec.1
    have hy_dist : dist y = dist (ord j) - 1 := (Finset.mem_filter.mp hyS).2.1
    have hy_adj : G.Adj y (ord j) := (Finset.mem_filter.mp hyS).2.2
    have hpar_eq : par j = ord.symm y := by simp only [par, hj, ↓reduceDIte, y]
    rw [hpar_eq, Equiv.apply_symm_apply]
    refine ⟨?_, hy_adj⟩
    have hpos := hdist_pos_of_ge j hj
    have hy_in : y ∈ buildL (dist (ord j) - 1) := (hbuild_props _).2 y |>.mpr hy_dist.le
    have hx_not : ord j ∉ buildL (dist (ord j) - 1) := fun hm ↦ by
      have := (hbuild_props _).2 (ord j) |>.mp hm; omega
    have hlt_len : (buildL (dist (ord j) - 1)).idxOf y < (buildL (dist (ord j) - 1)).length :=
      List.idxOf_lt_length_iff.mpr hy_in
    have hge_len : (buildL (dist (ord j) - 1)).length ≤ L.idxOf (ord j) := by
      by_contra hlt
      obtain ⟨rest, hEq⟩ := hprefix (dist (ord j) - 1) v (by have := hdist_lt_v (ord j); omega)
      have hidx_j := hidx_ord j
      have hmem_prev : ord j ∈ buildL (dist (ord j) - 1) := by
        have hget : L[j.1]'(hL_len.symm ▸ j.2) =
            (buildL (dist (ord j) - 1))[j.1]'(by omega) := by
          have h1 : L[j.1]'(hL_len.symm ▸ j.2) =
              (buildL (dist (ord j) - 1) ++ rest)[j.1]'(by rw [hEq, hL_len]; exact j.2) := by
            congr 1; exact hEq.symm
          rw [h1, List.getElem_append_left (by omega)]
        change L[j.1]'(hL_len.symm ▸ j.2) ∈ _
        rw [hget]; exact List.getElem_mem _
      exact hx_not hmem_prev
    rw [hord_idx y, hidx_stable (by have := hdist_lt_v (ord j); omega) hy_in]
    rw [hidx_ord j] at hge_len
    omega
  · intro j₁ j₂ hj₁ hj₁₂
    have hj₂ : R₀.card ≤ j₂.1 := hj₁.trans hj₁₂
    have hpos₁ := hdist_pos_of_ge j₁ hj₁
    have hpos₂ := hdist_pos_of_ge j₂ hj₂
    have hsp₁ := Classical.choose_spec (hpar_ex j₁ hj₁)
    have hsp₂ := Classical.choose_spec (hpar_ex j₂ hj₂)
    set y₁ := Classical.choose (hpar_ex j₁ hj₁)
    set y₂ := Classical.choose (hpar_ex j₂ hj₂)
    have hpar₁ : par j₁ = ord.symm y₁ := by simp only [par, hj₁, ↓reduceDIte, y₁]
    have hpar₂ : par j₂ = ord.symm y₂ := by simp only [par, hj₂, ↓reduceDIte, y₂]
    rw [hpar₁, hpar₂, hord_idx y₁, hord_idx y₂]
    have hdist_mono : dist (ord j₁) ≤ dist (ord j₂) := by
      by_contra hgt
      have hm2 : ord j₂ ∈ buildL (dist (ord j₂)) := (hbuild_props _).2 _ |>.mpr le_rfl
      have hnm1 : ord j₁ ∉ buildL (dist (ord j₂)) := fun h ↦ by
        have := (hbuild_props _).2 _ |>.mp h; omega
      have hlt2 : L.idxOf (ord j₂) < (buildL (dist (ord j₂))).length := by
        rw [hidx_stable (hdist_lt_v (ord j₂)).le hm2]
        exact List.idxOf_lt_length_iff.mpr hm2
      have hge1 : (buildL (dist (ord j₂))).length ≤ L.idxOf (ord j₁) := by
        by_contra hlt
        obtain ⟨rest, hEq⟩ := hprefix (dist (ord j₂)) v (hdist_lt_v (ord j₂)).le
        have hget : L[j₁.1]'(hL_len.symm ▸ j₁.2) = (buildL (dist (ord j₂)))[j₁.1]'(by
            rw [hidx_ord j₁] at hlt; omega) := by
          have h1 : L[j₁.1]'(hL_len.symm ▸ j₁.2) =
              (buildL (dist (ord j₂)) ++ rest)[j₁.1]'(by rw [hEq, hL_len]; exact j₁.2) := by
            congr 1; exact hEq.symm
          rw [h1, List.getElem_append_left (by rw [hidx_ord j₁] at hlt; omega)]
        exact hnm1 (by change L[j₁.1]'(hL_len.symm ▸ j₁.2) ∈ _; rw [hget]; exact List.getElem_mem _)
      rw [hidx_ord j₁] at hge1; rw [hidx_ord j₂] at hlt2; omega
    rcases Nat.eq_or_lt_of_le hdist_mono with hdEq | hdLt
    · set t := dist (ord j₁) - 1
      have ht1 : dist (ord j₁) = t + 1 := by omega
      have ht2 : dist (ord j₂) = t + 1 := by omega
      have hky₁ : L.idxOf y₁ = bfsParKey G dist t (buildL t) (ord j₁) := by
        rw [hsp₁.2]
        have hne : (Finset.univ.filter fun y ↦ dist y = t ∧ G.Adj y (ord j₁)).Nonempty :=
          ⟨y₁, hsp₁.1⟩
        unfold bfsParKey
        simp only [hne, ↓reduceDIte, t]
      have hky₂ : L.idxOf y₂ = bfsParKey G dist t (buildL t) (ord j₂) := by
        have hmin_congr : ∀ {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty),
            A = B → A.min' hA = B.min' hB := by rintro A B hA hB rfl; rfl
        have hne : (Finset.univ.filter fun y ↦ dist y = t ∧ G.Adj y (ord j₂)).Nonempty := by
          have := Finset.mem_filter.mp hsp₂.1
          exact ⟨y₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, this.2.2⟩⟩
        have ht_eq : dist (ord j₂) - 1 = t := by omega
        have himg_eq :
            ((Finset.univ.filter fun y ↦ dist y = dist (ord j₂) - 1 ∧ G.Adj y (ord j₂)).image
              fun z ↦ (buildL (dist (ord j₂) - 1)).idxOf z) =
            ((Finset.univ.filter fun y ↦ dist y = t ∧ G.Adj y (ord j₂)).image
              fun z ↦ (buildL t).idxOf z) := by rw [ht_eq]
        have hsp₂' : L.idxOf y₂ =
            ((Finset.univ.filter fun y ↦ dist y = t ∧ G.Adj y (ord j₂)).image
              fun z ↦ (buildL t).idxOf z).min' (hne.image _) :=
          hsp₂.2.trans (hmin_congr _ _ himg_eq)
        rw [hsp₂']
        unfold bfsParKey
        simp only [hne, ↓reduceDIte]
      rw [hky₁, hky₂]
      rcases Nat.eq_or_lt_of_le hj₁₂ with hjeq | hjlt
      · have : j₁ = j₂ := Fin.ext hjeq; subst this; exact le_rfl
      · let SL := bfsSortedLayer G dist t (buildL t)
        have hbt1 : buildL (t + 1) = buildL t ++ SL := rfl
        obtain ⟨rest, hEq⟩ := hprefix (t + 1) v (by have := hdist_lt_v (ord j₁); omega)
        have hL_eq : L = buildL t ++ SL ++ rest := by rw [← hbt1]; exact hEq.symm
        have hge1 : (buildL t).length ≤ j₁.1 := by
          by_contra hlt
          have hmem_t : ord j₁ ∈ buildL t := by
            have hget : L[j₁.1]'(hL_len.symm ▸ j₁.2) = (buildL t)[j₁.1]'(by omega) := by
              have h1 : L[j₁.1]'(hL_len.symm ▸ j₁.2) =
                  (buildL t ++ SL ++ rest)[j₁.1]'(by rw [← hL_eq, hL_len]; exact j₁.2) := by
                congr 1
              rw [h1, List.getElem_append_left (by rw [List.length_append]; omega),
                List.getElem_append_left (by omega)]
            change L[j₁.1]'(hL_len.symm ▸ j₁.2) ∈ _; rw [hget]; exact List.getElem_mem _
          have := (hbuild_props t).2 (ord j₁) |>.mp hmem_t; omega
        have hlt2 : j₂.1 < (buildL t).length + SL.length := by
          have hm2 : ord j₂ ∈ buildL (t + 1) := (hbuild_props (t + 1)).2 _ |>.mpr ht2.le
          have hi2 : L.idxOf (ord j₂) = (buildL (t + 1)).idxOf (ord j₂) :=
            hidx_stable (by have := hdist_lt_v (ord j₁); omega) hm2
          have hlt := List.idxOf_lt_length_iff.mpr hm2
          rw [hidx_ord j₂] at hi2
          rw [hbt1, List.length_append] at hlt
          rw [hbt1] at hi2
          omega
        let k₁ := j₁.1 - (buildL t).length
        let k₂ := j₂.1 - (buildL t).length
        have hk12 : k₁ < k₂ := by omega
        have hk2 : k₂ < SL.length := by omega
        have hSL_k1 : SL[k₁]'(by omega) = ord j₁ := by
          change _ = L[j₁.1]'(hL_len.symm ▸ j₁.2)
          have h1 : L[j₁.1]'(hL_len.symm ▸ j₁.2) =
              (buildL t ++ SL ++ rest)[j₁.1]'(by rw [← hL_eq, hL_len]; exact j₁.2) := by congr 1
          rw [h1, List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_right hge1]
        have hSL_k2 : SL[k₂]'hk2 = ord j₂ := by
          change _ = L[j₂.1]'(hL_len.symm ▸ j₂.2)
          have h1 : L[j₂.1]'(hL_len.symm ▸ j₂.2) =
              (buildL t ++ SL ++ rest)[j₂.1]'(by rw [← hL_eq, hL_len]; exact j₂.2) := by congr 1
          rw [h1, List.getElem_append_left (by rw [List.length_append]; exact hlt2),
            List.getElem_append_right (by omega)]
        have hsorted : SL.Pairwise (lexKeyRel (bfsParKey G dist t (buildL t))) :=
          bfsSortedLayer_pairwise G dist t (buildL t)
        have hrel12 : lexKeyRel (bfsParKey G dist t (buildL t)) (ord j₁) (ord j₂) := by
          rw [← hSL_k1, ← hSL_k2]
          exact (List.pairwise_iff_getElem.mp hsorted) k₁ k₂ (by omega) hk2 hk12
        rcases hrel12 with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
    · have hd1 : dist y₁ = dist (ord j₁) - 1 := (Finset.mem_filter.mp hsp₁.1).2.1
      have hd2 : dist y₂ = dist (ord j₂) - 1 := (Finset.mem_filter.mp hsp₂.1).2.1
      have hlt_d : dist y₁ < dist y₂ := by omega
      have hm1 : y₁ ∈ buildL (dist y₁) := (hbuild_props _).2 _ |>.mpr le_rfl
      have hnm2 : y₂ ∉ buildL (dist y₁) := fun h ↦ by
        have := (hbuild_props _).2 _ |>.mp h; omega
      have hlt1 : L.idxOf y₁ < (buildL (dist y₁)).length := by
        rw [hidx_stable (hdist_lt_v y₁).le hm1]
        exact List.idxOf_lt_length_iff.mpr hm1
      have hge2 : (buildL (dist y₁)).length ≤ L.idxOf y₂ := by
        by_contra hlt
        obtain ⟨rest, hEq⟩ := hprefix (dist y₁) v (hdist_lt_v y₁).le
        have hy2_idx := hord_idx y₂
        have hget : L[(ord.symm y₂).1]'(hL_len.symm ▸ (ord.symm y₂).2) =
            (buildL (dist y₁))[(ord.symm y₂).1]'(by omega) := by
          have h1 : L[(ord.symm y₂).1]'(hL_len.symm ▸ (ord.symm y₂).2) =
              (buildL (dist y₁) ++ rest)[(ord.symm y₂).1]'(by
                rw [hEq, hL_len]; exact (ord.symm y₂).2) := by congr 1; exact hEq.symm
          rw [h1, List.getElem_append_left (by omega)]
        have hval : L[(ord.symm y₂).1]'(hL_len.symm ▸ (ord.symm y₂).2) = y₂ := by
          change ord (ord.symm y₂) = y₂; simp
        rw [hval] at hget
        exact hnm2 (hget ▸ List.getElem_mem _)
      omega

/-! ### Block-list indexing helpers for shape encoding -/

/-- Indexing into a 4-part concatenated block list `(pU ++ pV) ++ List.ofFn fK ++ pR`. -/
theorem getElem_four_blocks {α : Type*} {k : ℕ} (bU bV : Bool) (lU lV : α)
    (fK : Fin k → α) (pR : List α) :
    let B := ((if bU then [lU] else []) ++ (if bV then [lV] else [])) ++ List.ofFn fK ++ pR
    (bU = true → ∃ h : 0 < B.length, B[0]'h = lU) ∧
    (bV = true → ∃ h : (if bU then 1 else 0) < B.length,
      B[if bU then 1 else 0]'h = lV) ∧
    (∀ t : Fin k, ∃ h : (if bU then 1 else 0) + (if bV then 1 else 0) + t.1 < B.length,
      B[(if bU then 1 else 0) + (if bV then 1 else 0) + t.1]'h = fK t) := by
  intro B
  have hU : (if bU then [lU] else []).length = if bU then 1 else 0 := by split_ifs <;> simp
  have hV : (if bV then [lV] else []).length = if bV then 1 else 0 := by split_ifs <;> simp
  have hlen : B.length = (if bU then 1 else 0) + (if bV then 1 else 0) + k + pR.length := by
    simp only [B, List.length_append, hU, hV, List.length_ofFn]
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun t ↦ ?_⟩
  · have h0 : 0 < B.length := by rw [hlen, hb]; simp
    refine ⟨h0, ?_⟩
    subst hb; simp [B]
  · have hv : (if bU then 1 else 0) < B.length := by rw [hlen, hb]; simp; omega
    refine ⟨hv, ?_⟩
    subst hb; cases bU <;> simp [B]
  · have hk : (if bU then 1 else 0) + (if bV then 1 else 0) + t.1 < B.length := by
      rw [hlen]; omega
    refine ⟨hk, ?_⟩
    have h1 : B = ((if bU then [lU] else []) ++ (if bV then [lV] else [])) ++
        (List.ofFn fK ++ pR) := by simp [B, List.append_assoc]
    have hpre : ((if bU then [lU] else []) ++ (if bV then [lV] else [])).length =
        (if bU then 1 else 0) + (if bV then 1 else 0) := by rw [List.length_append, hU, hV]
    have hget1 : B[(if bU then 1 else 0) + (if bV then 1 else 0) + t.1]'hk =
        (((if bU then [lU] else []) ++ (if bV then [lV] else [])) ++
          (List.ofFn fK ++ pR))[(if bU then 1 else 0) + (if bV then 1 else 0) + t.1]'(h1 ▸ hk) := by
      congr 1
    rw [hget1, List.getElem_append_right (by rw [hpre]; omega)]
    have hsub : (if bU then 1 else 0) + (if bV then 1 else 0) + t.1 -
        ((if bU then [lU] else []) ++ (if bV then [lV] else [])).length = t.1 := by
      rw [hpre]; omega
    simp only [hsub, List.getElem_append_left (by simp : t.1 < (List.ofFn fK).length),
      List.getElem_ofFn]

/-- Element at the start of block `i` in `L.flatten` equals `(L[i])[0]`. -/
theorem getElem_flatten_at_start {α : Type*} (L : List (List α)) {i : ℕ}
    (hi : i < L.length) (hne : L[i]'hi ≠ [])
    (hst : ((L.take i).map List.length).sum < L.flatten.length) :
    L.flatten[((L.take i).map List.length).sum]'hst =
      (L[i]'hi)[0]'(List.length_pos_iff.mpr hne) := by
  have hdecomp : L = L.take i ++ L[i]'hi :: L.drop (i + 1) := by
    calc L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
      _ = L.take i ++ L[i]'hi :: L.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi]
  have hflat_eq : L.flatten = (L.take i).flatten ++ L[i]'hi ++ (L.drop (i + 1)).flatten := by
    conv_lhs => rw [hdecomp]
    rw [List.flatten_append, List.flatten_cons, List.append_assoc]
  have htake_len : (L.take i).flatten.length = ((L.take i).map List.length).sum :=
    List.length_flatten
  have hpos : 0 < (L[i]'hi).length := List.length_pos_iff.mpr hne
  set s := ((L.take i).map List.length).sum
  let M := (L.take i).flatten ++ L[i]'hi ++ (L.drop (i + 1)).flatten
  have h1 : L.flatten[s]'hst = M[s]'(by simpa [M, ← hflat_eq] using hst) := by congr 1
  rw [h1]
  change ((L.take i).flatten ++ L[i]'hi ++ (L.drop (i + 1)).flatten)[s]'_ = _
  rw [List.getElem_append_left (by rw [List.length_append, htake_len]; omega),
    List.getElem_append_right (by rw [htake_len])]
  simp only [htake_len, Nat.sub_self]

/-- Element at index `j` in `L.flatten` lying between prefix sums `take i` and `take (i + 1)`
belongs to `L[i]`. -/
theorem getElem_flatten_of_between {α : Type*} (L : List (List α)) {i j : ℕ}
    (hi : i < L.length)
    (hlo : ((L.take i).map List.length).sum ≤ j)
    (hhi : j < ((L.take (i + 1)).map List.length).sum)
    (hj : j < L.flatten.length) :
    L.flatten[j]'hj ∈ L[i]'hi := by
  have hdecomp : L = L.take i ++ L[i]'hi :: L.drop (i + 1) := by
    calc L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
      _ = L.take i ++ L[i]'hi :: L.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi]
  have hflat_eq : L.flatten = (L.take i).flatten ++ L[i]'hi ++ (L.drop (i + 1)).flatten := by
    conv_lhs => rw [hdecomp]
    rw [List.flatten_append, List.flatten_cons, List.append_assoc]
  have htake_len : (L.take i).flatten.length = ((L.take i).map List.length).sum :=
    List.length_flatten
  have htake1_len : ((L.take (i + 1)).map List.length).sum =
      ((L.take i).map List.length).sum + (L[i]'hi).length := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.map_append, List.sum_append]
    simp
  have h1 : L.flatten[j]'hj =
      ((L.take i).flatten ++ L[i]'hi ++ (L.drop (i + 1)).flatten)[j]'(hflat_eq ▸ hj) := by
    congr 1
  rw [h1, List.getElem_append_left (by rw [List.length_append, htake_len]; omega),
    List.getElem_append_right (by rw [htake_len]; exact hlo)]
  exact List.getElem_mem _

end Papers.arxiv_2111_09250
