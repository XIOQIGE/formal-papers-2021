module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth

import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Rectangular Grid Graphs and Truncated-Cross Bramble Treewidth Lower Bound

Defines finite rectangular grid graphs `rectGridGraph m n` on `Fin m × Fin n` with Manhattan
distance `rectGridDist` and proves the truncated-cross bramble lower bound
`r ≤ (rectGridGraph r r).treewidth` for all `2 ≤ r` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2112_07524.ExcludedGrid.rectGridDist`
* `Papers.arxiv_2112_07524.ExcludedGrid.rectGridGraph`

## Main results

* `Papers.arxiv_2112_07524.ExcludedGrid.le_treewidth_rectGridGraph_self`
* `Papers.arxiv_2112_07524.ExcludedGrid.le_treewidth_of_isMinor_rectGridGraph`
-/

public section

namespace Papers.arxiv_2112_07524.ExcludedGrid

open SimpleGraph

/-- Manhattan ($\ell_1$) grid distance between two grid points in `Fin m × Fin n`. -/
@[expose] def rectGridDist {m n : ℕ} (u v : Fin m × Fin n) : ℕ :=
  Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) + Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ))

/-- Expansion of `rectGridDist`. -/
lemma rectGridDist_def {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist u v =
      Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) +
      Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) := rfl

/-- The `m × n` finite rectangular grid graph on `Fin m × Fin n`, with edges connecting pairs at
Manhattan distance `1`. -/
@[expose] def rectGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj u v := rectGridDist u v = 1
  symm := ⟨fun u v h ↦ by
    dsimp only [rectGridDist] at h ⊢
    omega⟩
  loopless := ⟨fun u h ↦ by
    dsimp only [rectGridDist] at h
    omega⟩

/-- Adjacency characterization for `rectGridGraph` in terms of `rectGridDist`. -/
lemma rectGridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔ rectGridDist u v = 1 := Iff.rfl

/-- Coordinatewise adjacency characterization for `rectGridGraph`. -/
lemma rectGridGraph_adj_iff {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  rw [rectGridGraph_adj, rectGridDist_def]
  constructor
  · intro h
    by_cases h1 : u.1.val = v.1.val
    · left
      refine ⟨Fin.ext h1, ?_⟩
      omega
    · right
      have h2 : u.2.val = v.2.val := by omega
      refine ⟨Fin.ext h2, ?_⟩
      omega
  · rintro (⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩)
    · rw [h1]; omega
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h2]; omega

private def rectGridCross {r : ℕ} (i j : Fin (r - 1)) : Set (Fin r × Fin r) :=
  {u | (u.1.val = i.val ∧ u.2.val < r - 1) ∨ (u.2.val = j.val ∧ u.1.val < r - 1)}

private def rectGridBottomRow (r : ℕ) : Set (Fin r × Fin r) :=
  {u | u.1.val = r - 1 ∧ u.2.val < r - 1}

private def rectGridRightCol (r : ℕ) : Set (Fin r × Fin r) :=
  {u | u.2.val = r - 1}

private lemma reachable_induce_horiz {r k : ℕ} {S : Set (Fin r × Fin r)} (hkr : k ≤ r)
    (i : Fin r) (hmem : ∀ c : ℕ, (hc : c < k) → (i, ⟨c, lt_of_lt_of_le hc hkr⟩) ∈ S)
    (c : ℕ) (hc : c < k) (h0 : 0 < k) :
    ((rectGridGraph r r).induce S).Reachable
      ⟨(i, ⟨0, lt_of_lt_of_le h0 hkr⟩), hmem 0 h0⟩
      ⟨(i, ⟨c, lt_of_lt_of_le hc hkr⟩), hmem c hc⟩ := by
  induction c with
  | zero => exact .refl _
  | succ c ih =>
    have hc' : c < k := Nat.lt_of_succ_lt hc
    have hadj : ((rectGridGraph r r).induce S).Adj
        ⟨(i, ⟨c, lt_of_lt_of_le hc' hkr⟩), hmem c hc'⟩
        ⟨(i, ⟨c + 1, lt_of_lt_of_le hc hkr⟩), hmem (c + 1) hc⟩ :=
      rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl rfl⟩)
    exact (ih hc').trans hadj.reachable

private lemma reachable_induce_vert {r k : ℕ} {S : Set (Fin r × Fin r)} (hkr : k ≤ r)
    (j : Fin r) (hmem : ∀ a : ℕ, (ha : a < k) → (⟨a, lt_of_lt_of_le ha hkr⟩, j) ∈ S)
    (a : ℕ) (ha : a < k) (h0 : 0 < k) :
    ((rectGridGraph r r).induce S).Reachable
      ⟨(⟨0, lt_of_lt_of_le h0 hkr⟩, j), hmem 0 h0⟩
      ⟨(⟨a, lt_of_lt_of_le ha hkr⟩, j), hmem a ha⟩ := by
  induction a with
  | zero => exact .refl _
  | succ a ih =>
    have ha' : a < k := Nat.lt_of_succ_lt ha
    have hadj : ((rectGridGraph r r).induce S).Adj
        ⟨(⟨a, lt_of_lt_of_le ha' hkr⟩, j), hmem a ha'⟩
        ⟨(⟨a + 1, lt_of_lt_of_le ha hkr⟩, j), hmem (a + 1) ha⟩ :=
      rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl rfl⟩)
    exact (ih ha').trans hadj.reachable

private lemma connected_induce_rectGridCross {r : ℕ} (hr : 2 ≤ r) (i j : Fin (r - 1)) :
    ((rectGridGraph r r).induce (rectGridCross i j)).Connected := by
  have hk : r - 1 ≤ r := Nat.sub_le r 1
  have h0 : 0 < r - 1 := by omega
  let i' : Fin r := ⟨i.val, by omega⟩
  let j' : Fin r := ⟨j.val, by omega⟩
  have hcenter : (i', j') ∈ rectGridCross i j := .inl ⟨rfl, j.isLt⟩
  have hrow : ∀ c : ℕ, (hc : c < r - 1) →
      (i', ⟨c, lt_of_lt_of_le hc hk⟩) ∈ rectGridCross i j := fun _ hc ↦ .inl ⟨rfl, hc⟩
  have hcol : ∀ a : ℕ, (ha : a < r - 1) →
      (⟨a, lt_of_lt_of_le ha hk⟩, j') ∈ rectGridCross i j := fun _ ha ↦ .inr ⟨rfl, ha⟩
  have to_center : ∀ x : rectGridCross i j,
      ((rectGridGraph r r).induce (rectGridCross i j)).Reachable
        ⟨(i', j'), hcenter⟩ x := by
    rintro ⟨⟨a, b⟩, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · have ha_eq : a = i' := Fin.ext ha
      have h1 := reachable_induce_horiz hk i' hrow j.val j.isLt h0
      have h2 := reachable_induce_horiz hk i' hrow b.val hb h0
      have hres := h1.symm.trans h2
      have hsrc : (⟨(i', ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), hrow j.val j.isLt⟩ :
          rectGridCross i j) = ⟨(i', j'), hcenter⟩ := Subtype.ext (Prod.ext rfl rfl)
      have hdst : (⟨(i', ⟨b.val, lt_of_lt_of_le hb hk⟩), hrow b.val hb⟩ :
          rectGridCross i j) = ⟨(a, b), .inl ⟨ha, hb⟩⟩ :=
        Subtype.ext (Prod.ext ha_eq.symm (Fin.ext rfl))
      rwa [hsrc, hdst] at hres
    · have hb_eq : b = j' := Fin.ext hb
      have h1 := reachable_induce_vert hk j' hcol i.val i.isLt h0
      have h2 := reachable_induce_vert hk j' hcol a.val ha h0
      have hres := h1.symm.trans h2
      have hsrc : (⟨(⟨i.val, lt_of_lt_of_le i.isLt hk⟩, j'), hcol i.val i.isLt⟩ :
          rectGridCross i j) = ⟨(i', j'), hcenter⟩ := Subtype.ext (Prod.ext rfl rfl)
      have hdst : (⟨(⟨a.val, lt_of_lt_of_le ha hk⟩, j'), hcol a.val ha⟩ :
          rectGridCross i j) = ⟨(a, b), .inr ⟨hb, ha⟩⟩ :=
        Subtype.ext (Prod.ext (Fin.ext rfl) hb_eq.symm)
      rwa [hsrc, hdst] at hres
  exact (connected_iff _).mpr
    ⟨fun x y ↦ (to_center x).symm.trans (to_center y), ⟨⟨(i', j'), hcenter⟩⟩⟩

private lemma connected_induce_rectGridBottomRow {r : ℕ} (hr : 2 ≤ r) :
    ((rectGridGraph r r).induce (rectGridBottomRow r)).Connected := by
  have hk : r - 1 ≤ r := Nat.sub_le r 1
  have h0 : 0 < r - 1 := by omega
  let r' : Fin r := ⟨r - 1, by omega⟩
  have hrow : ∀ c : ℕ, (hc : c < r - 1) →
      (r', ⟨c, lt_of_lt_of_le hc hk⟩) ∈ rectGridBottomRow r := fun _ hc ↦ ⟨rfl, hc⟩
  have to_base : ∀ x : rectGridBottomRow r,
      ((rectGridGraph r r).induce (rectGridBottomRow r)).Reachable
        ⟨(r', ⟨0, lt_of_lt_of_le h0 hk⟩), hrow 0 h0⟩ x := by
    rintro ⟨⟨a, b⟩, ha, hb⟩
    have hres := reachable_induce_horiz hk r' hrow b.val hb h0
    have hdst : (⟨(r', ⟨b.val, lt_of_lt_of_le hb hk⟩), hrow b.val hb⟩ :
        rectGridBottomRow r) = ⟨(a, b), ha, hb⟩ :=
      Subtype.ext (Prod.ext (Fin.ext ha.symm) (Fin.ext rfl))
    rwa [hdst] at hres
  exact (connected_iff _).mpr ⟨fun x y ↦ (to_base x).symm.trans (to_base y),
    ⟨⟨(r', ⟨0, lt_of_lt_of_le h0 hk⟩), hrow 0 h0⟩⟩⟩

private lemma connected_induce_rectGridRightCol {r : ℕ} (hr : 2 ≤ r) :
    ((rectGridGraph r r).induce (rectGridRightCol r)).Connected := by
  have h0 : 0 < r := by omega
  let r' : Fin r := ⟨r - 1, by omega⟩
  have hcol : ∀ a : ℕ, (ha : a < r) → (⟨a, ha⟩, r') ∈ rectGridRightCol r :=
    fun _ _ ↦ rfl
  have to_base : ∀ x : rectGridRightCol r,
      ((rectGridGraph r r).induce (rectGridRightCol r)).Reachable
        ⟨(⟨0, h0⟩, r'), hcol 0 h0⟩ x := by
    rintro ⟨⟨a, b⟩, hb⟩
    have hres := reachable_induce_vert le_rfl r' hcol a.val a.isLt h0
    have hdst : (⟨(⟨a.val, a.isLt⟩, r'), hcol a.val a.isLt⟩ :
        rectGridRightCol r) = ⟨(a, b), hb⟩ :=
      Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hb.symm))
    rwa [hdst] at hres
  exact (connected_iff _).mpr ⟨fun x y ↦ (to_base x).symm.trans (to_base y),
    ⟨⟨(⟨0, h0⟩, r'), hcol 0 h0⟩⟩⟩

private lemma le_ncard_of_hits_rectGridTruncatedCross {r : ℕ} (hr : 2 ≤ r)
    {H : Set (Fin r × Fin r)}
    (hcross : ∀ i j : Fin (r - 1), (H ∩ rectGridCross i j).Nonempty)
    (hbot : (H ∩ rectGridBottomRow r).Nonempty)
    (hright : (H ∩ rectGridRightCol r).Nonempty) : r + 1 ≤ H.ncard := by
  classical
  let Hright : Set (Fin r × Fin r) := H ∩ rectGridRightCol r
  let Hbot : Set (Fin r × Fin r) := H ∩ rectGridBottomRow r
  let Hint : Set (Fin r × Fin r) := {u ∈ H | u.1.val < r - 1 ∧ u.2.val < r - 1}
  have h1 : 1 ≤ Hright.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hright
  have h2 : 1 ≤ Hbot.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hbot
  have hdisj_rb : Disjoint Hright Hbot := by
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    have hru : u.2.val = r - 1 := hu1.2
    have hbu : u.2.val < r - 1 := hu2.2.2
    omega
  have hdisj_rbi : Disjoint (Hright ∪ Hbot) Hint := by
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rcases hu1 with hr_mem | hb_mem
    · have hru : u.2.val = r - 1 := hr_mem.2
      have hiu : u.2.val < r - 1 := hu2.2.2
      omega
    · have hbu : u.1.val = r - 1 := hb_mem.2.1
      have hiu : u.1.val < r - 1 := hu2.2.1
      omega
  have hsub : (Hright ∪ Hbot) ∪ Hint ⊆ H := by
    rintro u ((hu | hu) | hu)
    · exact hu.1
    · exact hu.1
    · exact hu.1
  have hrow_or_col :
      (∀ i : Fin (r - 1), ∃ u ∈ Hint, u.1.val = i.val) ∨
        (∀ j : Fin (r - 1), ∃ u ∈ Hint, u.2.val = j.val) := by
    by_contra! hboth
    rcases hboth with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    obtain ⟨u, huH, huC⟩ := hcross i j
    rcases huC with ⟨hu1, hu2⟩ | ⟨hu2, hu1⟩
    · exact hi u ⟨huH, by omega, hu2⟩ hu1
    · exact hj u ⟨huH, hu1, by omega⟩ hu2
  have h3 : r - 1 ≤ Hint.ncard := by
    rcases hrow_or_col with hrows | hcols
    · choose f hf_mem hf_val using hrows
      have hinj : Set.InjOn f (Set.univ : Set (Fin (r - 1))) := fun i₁ _ i₂ _ heq ↦
        Fin.ext (by rw [← hf_val i₁, ← hf_val i₂, heq])
      have hle := Set.ncard_le_ncard_of_injOn f (fun i _ ↦ hf_mem i) hinj (Set.toFinite _)
      simpa [Set.ncard_univ] using hle
    · choose f hf_mem hf_val using hcols
      have hinj : Set.InjOn f (Set.univ : Set (Fin (r - 1))) := fun j₁ _ j₂ _ heq ↦
        Fin.ext (by rw [← hf_val j₁, ← hf_val j₂, heq])
      have hle := Set.ncard_le_ncard_of_injOn f (fun j _ ↦ hf_mem j) hinj (Set.toFinite _)
      simpa [Set.ncard_univ] using hle
  have hcard_u1 : (Hright ∪ Hbot).ncard = Hright.ncard + Hbot.ncard :=
    Set.ncard_union_eq hdisj_rb (Set.toFinite _) (Set.toFinite _)
  have hcard_u2 : ((Hright ∪ Hbot) ∪ Hint).ncard = (Hright ∪ Hbot).ncard + Hint.ncard :=
    Set.ncard_union_eq hdisj_rbi (Set.toFinite _) (Set.toFinite _)
  have hcard_le : ((Hright ∪ Hbot) ∪ Hint).ncard ≤ H.ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Lower bound via the truncated-cross bramble and Helly's subtree theorem: for every `r ≥ 2`,
the `r × r` rectangular grid graph has treewidth at least `r`. -/
theorem le_treewidth_rectGridGraph_self {r : ℕ} (hr : 2 ≤ r) :
    r ≤ (rectGridGraph r r).treewidth := by
  obtain ⟨n, T, X, hTD, hbags⟩ := (rectGridGraph r r).hasTreewidthLe_treewidth
  let S : (Fin (r - 1) × Fin (r - 1)) ⊕ Bool → Set (Fin r × Fin r) := fun
    | .inl (i, j) => rectGridCross i j
    | .inr false => rectGridBottomRow r
    | .inr true => rectGridRightCol r
  have hconn : ∀ a, ((rectGridGraph r r).induce (S a)).Connected := by
    rintro (⟨i, j⟩ | _ | _)
    · exact connected_induce_rectGridCross hr i j
    · exact connected_induce_rectGridBottomRow hr
    · exact connected_induce_rectGridRightCol hr
  have htouch_cb : ∀ (i j : Fin (r - 1)),
      ∃ x ∈ rectGridCross i j, ∃ y ∈ rectGridBottomRow r,
        (rectGridGraph r r).Adj x y := fun i j ↦
    ⟨(⟨r - 2, by omega⟩, ⟨j.val, by omega⟩), .inr ⟨rfl, by dsimp; omega⟩,
      (⟨r - 1, by omega⟩, ⟨j.val, by omega⟩), ⟨rfl, j.isLt⟩,
      rectGridGraph_adj_iff.mpr (.inr ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  have htouch_cr : ∀ (i j : Fin (r - 1)),
      ∃ x ∈ rectGridCross i j, ∃ y ∈ rectGridRightCol r,
        (rectGridGraph r r).Adj x y := fun i j ↦
    ⟨(⟨i.val, by omega⟩, ⟨r - 2, by omega⟩), .inl ⟨rfl, by dsimp; omega⟩,
      (⟨i.val, by omega⟩, ⟨r - 1, by omega⟩), rfl,
      rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  have htouch_br :
      ∃ x ∈ rectGridBottomRow r, ∃ y ∈ rectGridRightCol r,
        (rectGridGraph r r).Adj x y :=
    ⟨(⟨r - 1, by omega⟩, ⟨r - 2, by omega⟩), ⟨rfl, by dsimp; omega⟩,
      (⟨r - 1, by omega⟩, ⟨r - 1, by omega⟩), rfl,
      rectGridGraph_adj_iff.mpr (.inl ⟨rfl, .inl (by dsimp; omega)⟩)⟩
  have htouch : ∀ a b,
      (S a ∩ S b).Nonempty ∨
        ∃ x ∈ S a, ∃ y ∈ S b, (rectGridGraph r r).Adj x y := by
    rintro (⟨i₁, j₁⟩ | _ | _) (⟨i₂, j₂⟩ | _ | _)
    · exact .inl ⟨(⟨i₁.val, by omega⟩, ⟨j₂.val, by omega⟩),
        .inl ⟨rfl, j₂.isLt⟩, .inr ⟨rfl, i₁.isLt⟩⟩
    · exact .inr (htouch_cb i₁ j₁)
    · exact .inr (htouch_cr i₁ j₁)
    · obtain ⟨x, hx, y, hy, hadj⟩ := htouch_cb i₂ j₂
      exact .inr ⟨y, hy, x, hx, hadj.symm⟩
    · exact .inl ⟨(⟨r - 1, by omega⟩, ⟨0, by omega⟩),
        ⟨rfl, by dsimp; omega⟩, ⟨rfl, by dsimp; omega⟩⟩
    · exact .inr htouch_br
    · obtain ⟨x, hx, y, hy, hadj⟩ := htouch_cr i₂ j₂
      exact .inr ⟨y, hy, x, hx, hadj.symm⟩
    · obtain ⟨x, hx, y, hy, hadj⟩ := htouch_br
      exact .inr ⟨y, hy, x, hx, hadj.symm⟩
    · exact .inl ⟨(⟨0, by omega⟩, ⟨r - 1, by omega⟩), rfl, rfl⟩
  obtain ⟨t, ht⟩ := hTD.isTree.iInter_nonempty_of_preconnected
    (F := fun a ↦ bagFiber X (S a))
    (fun a ↦ (hTD.connected_bagFiber (hconn a)).preconnected)
    (fun a b ↦ hTD.bagFiber_inter_nonempty (htouch a b))
  have hcross : ∀ i j : Fin (r - 1), (X t ∩ rectGridCross i j).Nonempty :=
    fun i j ↦ Set.mem_iInter.mp ht (.inl (i, j))
  have hbot : (X t ∩ rectGridBottomRow r).Nonempty := Set.mem_iInter.mp ht (.inr false)
  have hright : (X t ∩ rectGridRightCol r).Nonempty := Set.mem_iInter.mp ht (.inr true)
  have hcard_ge : r + 1 ≤ (X t).ncard :=
    le_ncard_of_hits_rectGridTruncatedCross hr hcross hbot hright
  have hcard_le : (X t).ncard ≤ (rectGridGraph r r).treewidth + 1 := (hbags t).2
  omega

/-- Every finite simple graph containing `rectGridGraph r r` (`2 ≤ r`) as a minor has treewidth
at least `r`. -/
theorem le_treewidth_of_isMinor_rectGridGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hr : 2 ≤ r) (hmin : IsMinor (rectGridGraph r r) G) :
    r ≤ G.treewidth :=
  (le_treewidth_rectGridGraph_self hr).trans hmin.treewidth_le

end Papers.arxiv_2112_07524.ExcludedGrid
