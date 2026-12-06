module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.PlanarDecomp

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Tree Decomposition Builder): Construction and Correctness of `buildTD`

This module completes Section 7's bounded-width tree decomposition constructor by proving
connectivity/pairwise-disjointness of `splitComps`, defining `tdExpandTask`, `tdExpandRound`, and
`buildTD`, and proving `buildTD_spec` (establishing `IsTreeDecompositionOfWidthLe _ _ (4 * w + 3)`
whenever `G.HasTreewidthLe w` and `3 ^ (3 * w + 3) ≤ budget`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph

section BuildTD

/-- Components returned by `splitComps` are pairwise disjoint and each component is connected in the
induced subgraph on `mask`. -/
theorem splitComps_connected_and_pairwise {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (mask : List Bool) :
    (∀ c ∈ splitComps n adj mask, ∀ u₁ u₂ : Fin n,
      c.getD u₁.val false = true → c.getD u₂.val false = true →
      ∃ hu₁ : mask.getD u₁.val false = true, ∃ hu₂ : mask.getD u₂.val false = true,
        (G.induce {i : Fin n | mask.getD i.val false = true}).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩) ∧
    (splitComps n adj mask).Pairwise fun c₁ c₂ ↦
      ∀ v : Fin n, !(c₁.getD v.val false && c₂.getD v.val false) := by
  let f : List Bool × List (List Bool) → ℕ → List Bool × List (List Bool) := fun acc v ↦
    if mask.getD v false && !acc.1.getD v false then
      let c := compReachMask n adj mask v
      let seen' := (List.range n).map fun i ↦ acc.1.getD i false || c.getD i false
      (seen', c :: acc.2)
    else acc
  let Inv : List Bool × List (List Bool) → Prop := fun acc ↦
    (∀ c ∈ acc.2, ∃ (s : Fin n) (hs : mask.getD s.val false = true),
      c = compReachMask n adj mask s.val) ∧
    (∀ i : Fin n, acc.1.getD i.val false = true ↔ ∃ c ∈ acc.2, c.getD i.val false = true) ∧
    (acc.2.Pairwise fun c₁ c₂ ↦ ∀ v : Fin n, !(c₁.getD v.val false && c₂.getD v.val false))
  have hbase : Inv (List.replicate n false, []) := by
    refine ⟨fun _ h ↦ by simp at h, fun i ↦ ?_, List.Pairwise.nil⟩
    simp [List.getD_eq_getElem?_getD, i.isLt]
  have hstep : ∀ acc v, v < n → Inv acc → Inv (f acc v) := by
    intro acc v hv ⟨hsrc, hseen, hpw⟩
    dsimp only [f]
    by_cases hcond : (mask.getD v false && !acc.1.getD v false) = true
    · simp only [hcond, ↓reduceIte]
      have hv_m : mask.getD v false = true := (Bool.and_eq_true _ _).mp hcond |>.1
      have hv_unseen : acc.1.getD v false = false := by
        have := (Bool.and_eq_true _ _).mp hcond |>.2
        simpa using this
      let v' : Fin n := ⟨v, hv⟩
      let c := compReachMask n adj mask v
      have hc_disj : ∀ c' ∈ acc.2, ∀ w : Fin n,
          !(c.getD w.val false && c'.getD w.val false) := by
        intro c' hc' w
        by_contra hnot
        have hcw : c.getD w.val false = true := by
          cases h1 : c.getD w.val false <;> cases h2 : c'.getD w.val false <;> simp_all
        have hc'w : c'.getD w.val false = true := by
          cases h1 : c.getD w.val false <;> cases h2 : c'.getD w.val false <;> simp_all
        obtain ⟨s, hs, rfl⟩ := hsrc c' hc'
        obtain ⟨hw_m, hr_vw⟩ := (compReachMask_iff G adj hadj mask ⟨v', hv_m⟩ w).mp hcw
        obtain ⟨_, hr_sw⟩ := (compReachMask_iff G adj hadj mask ⟨s, hs⟩ w).mp hc'w
        have hv_in : (compReachMask n adj mask s.val).getD v false = true :=
          (compReachMask_iff G adj hadj mask ⟨s, hs⟩ v').mpr
            ⟨hv_m, hr_sw.trans hr_vw.symm⟩
        have hv_seen : acc.1.getD v false = true :=
          (hseen v').mpr ⟨compReachMask n adj mask s.val, hc', hv_in⟩
        rw [hv_unseen] at hv_seen; contradiction
      refine ⟨fun c' hc' ↦ ?_, fun i ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hc' with rfl | hmem
        · exact ⟨v', hv_m, rfl⟩
        · exact hsrc c' hmem
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
          Option.map_some, Option.getD_some, Bool.or_eq_true, List.mem_cons]
        constructor
        · rintro (hi_old | hi_c)
          · obtain ⟨c', hc', hic'⟩ := (hseen i).mp hi_old
            exact ⟨c', Or.inr hc', hic'⟩
          · exact ⟨c, Or.inl rfl, hi_c⟩
        · rintro ⟨c', rfl | hc', hic'⟩
          · exact Or.inr hic'
          · exact Or.inl ((hseen i).mpr ⟨c', hc', hic'⟩)
      · exact List.Pairwise.cons hc_disj hpw
    · have hcf : (mask.getD v false && !acc.1.getD v false) = false :=
        Bool.eq_false_of_not_eq_true hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hsrc, hseen, hpw⟩
  have hfold : ∀ (l : List ℕ) (acc : List Bool × List (List Bool)),
      (∀ x ∈ l, x < n) → Inv acc → Inv (l.foldl f acc) := by
    intro l
    induction l with
    | nil => intro acc _ hi; exact hi
    | cons a t ih =>
      intro acc ha hi
      rw [List.foldl_cons]
      exact ih _ (fun x hx ↦ ha x (List.mem_cons_of_mem _ hx))
        (hstep acc a (ha a List.mem_cons_self) hi)
  have hfin := hfold (List.range n) (List.replicate n false, [])
    (fun _ h ↦ List.mem_range.mp h) hbase
  rw [splitComps_def]
  dsimp only
  have hpw_res : ((((List.range n).foldl f (List.replicate n false, [])).2).reverse).Pairwise
      fun c₁ c₂ ↦ ∀ v : Fin n, !(c₁.getD v.val false && c₂.getD v.val false) := by
    rw [List.pairwise_reverse]
    refine hfin.2.2.imp ?_
    intro a b hab v
    simpa [Bool.and_comm] using hab v
  refine ⟨fun c hc u₁ u₂ hu₁ hu₂ ↦ ?_, hpw_res⟩
  obtain ⟨s, hs, rfl⟩ := hfin.1 c (List.mem_reverse.mp hc)
  obtain ⟨hm₁, hr₁⟩ := (compReachMask_iff G adj hadj mask ⟨s, hs⟩ u₁).mp hu₁
  obtain ⟨hm₂, hr₂⟩ := (compReachMask_iff G adj hadj mask ⟨s, hs⟩ u₂).mp hu₂
  exact ⟨hm₁, hm₂, hr₁.symm.trans hr₂⟩

/-- Single task expansion step in Reed's bounded-width tree decomposition builder.
Children are capped to `n` entries via `.take n`, which is an identity on bounded-treewidth inputs
since active child `wMask`s are non-empty and pairwise disjoint inside `Fin n`. -/
@[expose] def tdExpandTask (n w : ℕ) (adj : List (List Bool)) (budget : ℕ)
    (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))
    (t : (List Bool × List Bool) × ℕ) :
    List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ) :=
  let nodes := st.1
  let next := st.2
  let wMask := t.1.1
  let sMask := t.1.2
  let par := t.2
  let myIdx := nodes.length
  if maskCount n sMask < 3 * w + 3 then
    let un := maskOr n wMask sMask
    if maskCount n un ≤ 4 * w + 4 then
      (nodes ++ [(un, par)], next)
    else
      let v₀ := firstTrue n wMask
      let bag := maskSetBit n sMask v₀
      let w' := maskClearBit n wMask v₀
      let comps := splitComps n adj w'
      let kids := comps.map fun c ↦ ((c, bag), myIdx)
      (nodes ++ [(bag, par)], (next ++ kids).take n)
  else
    match findBalancedSep n w adj wMask sMask budget with
    | none => (nodes ++ [(sMask, par)], next)
    | some ((s1, s2), (srem, yMask)) =>
      let bag := maskOr n sMask yMask
      let w' := maskDiff n wMask yMask
      let comps := splitComps n adj w'
      let kids := comps.map fun c ↦
        let sChild := if touchesMask n adj c s1 then
          maskOr n (maskOr n s1 srem) yMask
        else
          maskOr n (maskOr n s2 srem) yMask
        ((c, sChild), myIdx)
      (nodes ++ [(bag, par)], (next ++ kids).take n)

/-- Expand one frontier layer of active tasks. -/
@[expose] def tdExpandRound (n w : ℕ) (adj : List (List Bool)) (budget : ℕ)
    (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ)) :
    List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ) :=
  st.2.foldl (tdExpandTask n w adj budget) (st.1, [])

/-- Build a parent-indexed tree decomposition of `G` (represented by `adj` on `Fin n`) of width at
most `4 * w + 3` when `G.HasTreewidthLe w` and `3 ^ (3 * w + 3) ≤ budget`. -/
@[expose] def buildTD (n w : ℕ) (adj : List (List Bool)) (budget : ℕ) : List (List Bool × ℕ) :=
  if n = 0 then []
  else
    let w0 := List.replicate n true
    let s0 := List.replicate n false
    let st0 : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ) := ([], [((w0, s0), 0)])
    ((List.range (2 * n + 2)).foldl (fun st _ ↦ tdExpandRound n w adj budget st) st0).1

lemma maskCount_le_add_of_subset {n : ℕ} (c a b : List Bool)
    (hsub : ∀ v : Fin n, c.getD v.val false = true →
      a.getD v.val false = true ∨ b.getD v.val false = true) :
    maskCount n c ≤ maskCount n a + maskCount n b := by
  rw [maskCount_eq_fin_card, maskCount_eq_fin_card, maskCount_eq_fin_card]
  have hsub_fin : (Finset.univ.filter fun v : Fin n ↦ c.getD v.val false = true) ⊆
      (Finset.univ.filter fun v : Fin n ↦ a.getD v.val false = true) ∪
      (Finset.univ.filter fun v : Fin n ↦ b.getD v.val false = true) := by
    intro v hv
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hvc := (Finset.mem_filter.mp hv).2
    rcases hsub v hvc with ha | hb
    · exact Or.inl ⟨Finset.mem_univ _, ha⟩
    · exact Or.inr ⟨Finset.mem_univ _, hb⟩
  exact (Finset.card_le_card hsub_fin).trans (Finset.card_union_le _ _)

lemma maskCount_maskOr_eq_add_of_disjoint {n : ℕ} (a b : List Bool)
    (hdisj : ∀ v : Fin n, !(a.getD v.val false && b.getD v.val false)) :
    maskCount n (maskOr n a b) = maskCount n a + maskCount n b := by
  rw [maskCount_eq_fin_card, maskCount_eq_fin_card, maskCount_eq_fin_card]
  have hun : (Finset.univ.filter fun v : Fin n ↦ (maskOr n a b).getD v.val false = true) =
      (Finset.univ.filter fun v : Fin n ↦ a.getD v.val false = true) ∪
      (Finset.univ.filter fun v : Fin n ↦ b.getD v.val false = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      maskOr_getD _ _ v.isLt, Bool.or_eq_true]
  have hdj : Disjoint
      (Finset.univ.filter fun v : Fin n ↦ a.getD v.val false = true)
      (Finset.univ.filter fun v : Fin n ↦ b.getD v.val false = true) := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    rw [Finset.mem_filter] at hva hvb
    have := hdisj v
    rw [hva.2, hvb.2] at this
    simp at this
  rw [hun, Finset.card_union_of_disjoint hdj]

lemma maskCount_maskSetBit_le (n : ℕ) (m : List Bool) (idx : ℕ) :
    maskCount n (maskSetBit n m idx) ≤ maskCount n m + 1 := by
  rw [maskCount_eq_fin_card, maskCount_eq_fin_card]
  have hsub : (Finset.univ.filter fun v : Fin n ↦ (maskSetBit n m idx).getD v.val false = true) ⊆
      (Finset.univ.filter fun v : Fin n ↦ m.getD v.val false = true) ∪
      (Finset.univ.filter fun v : Fin n ↦ v.val = idx) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [maskSetBit_getD m v.isLt, Bool.or_eq_true, decide_eq_true_eq] at hv
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hv.2 with hm | hi
    · exact Or.inl ⟨Finset.mem_univ _, hm⟩
    · exact Or.inr ⟨Finset.mem_univ _, hi⟩
  have hcard1 : (Finset.univ.filter fun v : Fin n ↦ v.val = idx).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Fin.ext (ha.2.trans hb.2.symm)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

lemma maskCount_sub_of_subset {n : ℕ} (a b : List Bool)
    (hsub : ∀ v : Fin n, a.getD v.val false = true → b.getD v.val false = true) :
    maskCount n a ≤ maskCount n b := by
  rw [maskCount_eq_fin_card, maskCount_eq_fin_card]
  exact Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hsub v (Finset.mem_filter.mp hv).2⟩

lemma maskCount_maskClearBit_lt {n idx : ℕ} (m : List Bool) (hidx : idx < n)
    (hm : m.getD idx false = true) :
    maskCount n (maskClearBit n m idx) + 1 ≤ maskCount n m := by
  rw [maskCount_eq_fin_card, maskCount_eq_fin_card]
  let S := Finset.univ.filter fun v : Fin n ↦ m.getD v.val false = true
  let idxF : Fin n := ⟨idx, hidx⟩
  have hmem : idxF ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hsub : (Finset.univ.filter fun v : Fin n ↦
      (maskClearBit n m idx).getD v.val false = true) ⊆ S.erase idxF := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [maskClearBit_getD m v.isLt, Bool.and_eq_true, Bool.not_eq_true'] at hv
    refine Finset.mem_erase.mpr ⟨fun h ↦ by
      have h1 : decide (v.val = idx) = true := decide_eq_true (congrArg Fin.val h)
      rw [hv.2.2] at h1; contradiction,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.1⟩⟩
  have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hmem)
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨idxF, hmem⟩
  dsimp only [S] at *
  omega

lemma maskCount_maskDiff_lt_of_pos {n : ℕ} (wMask yMask : List Bool)
    (hy_sub : ∀ v : Fin n, yMask.getD v.val false = true → wMask.getD v.val false = true)
    (hy_pos : 0 < maskCount n yMask) :
    maskCount n (maskDiff n wMask yMask) + 1 ≤ maskCount n wMask := by
  rw [maskCount_eq_fin_card] at hy_pos
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hy_pos
  rw [Finset.mem_filter] at hy₀
  rw [maskCount_eq_fin_card, maskCount_eq_fin_card]
  let Wf := Finset.univ.filter fun v : Fin n ↦ wMask.getD v.val false = true
  have hy₀W : y₀ ∈ Wf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_sub y₀ hy₀.2⟩
  have hsub : (Finset.univ.filter fun v : Fin n ↦
      (maskDiff n wMask yMask).getD v.val false = true) ⊆ Wf.erase y₀ := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [maskDiff_getD _ _ v.isLt, Bool.and_eq_true, Bool.not_eq_true'] at hv
    refine Finset.mem_erase.mpr ⟨fun h ↦ by
      subst h; rw [hy₀.2] at hv; exact absurd hv.2.2 (by decide),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.1⟩⟩
  have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hy₀W)
  have hpos : 0 < Wf.card := Finset.card_pos.mpr ⟨y₀, hy₀W⟩
  dsimp only [Wf] at *
  omega

lemma maskCount_eq_count {n : ℕ} (m : List Bool) (hlen : m.length = n) :
    maskCount n m = m.count true := by
  rw [maskCount_eq_countP, ← hlen]
  have hl : ∀ l : List Bool,
      ((List.range l.length).countP fun k ↦ l.getD k false) = l.count true := by
    intro l
    induction l with
    | nil => simp
    | cons b t ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
        List.count_cons]
      have hsub : (List.range t.length).countP ((fun k ↦ (b :: t).getD k false) ∘ Nat.succ) =
          (List.range t.length).countP (fun k ↦ t.getD k false) := by
        congr 1
      rw [hsub, ih]
      cases b <;> simp
  exact hl m

private lemma pairwise_nonempty_length_le {n : ℕ} {β : Type*}
    (L : List ((List Bool × List Bool) × β))
    (hne : ∀ t ∈ L, ∃ v : Fin n, t.1.1.getD v.val false = true)
    (hpw : L.Pairwise fun a b ↦ ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false)) :
    L.length ≤ n := by
  have hgen : ∀ (S : Finset (Fin n)) (M : List ((List Bool × List Bool) × β)),
      (∀ t ∈ M, ∃ v ∈ S, t.1.1.getD v.val false = true) →
      (M.Pairwise fun a b ↦ ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false)) →
      M.length ≤ S.card := by
    intro S M
    induction M generalizing S with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hmem hpw'
      rw [List.pairwise_cons] at hpw'
      obtain ⟨v, hvS, hva⟩ := hmem a List.mem_cons_self
      have hrest : ∀ b ∈ t, ∃ u ∈ S.erase v, b.1.1.getD u.val false = true := by
        intro b hbt
        obtain ⟨u, huS, hub⟩ := hmem b (List.mem_cons_of_mem _ hbt)
        refine ⟨u, Finset.mem_erase.mpr ⟨fun heq ↦ ?_, huS⟩, hub⟩
        subst heq
        have hdisj := hpw'.1 b hbt u
        rw [hva, hub] at hdisj
        simp at hdisj
      have hlen := ih (S.erase v) hrest hpw'.2
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
      rw [Finset.card_erase_of_mem hvS] at hlen
      rw [List.length_cons]
      omega
  refine (hgen Finset.univ L (fun t ht ↦ ?_) hpw).trans_eq (Finset.card_fin n)
  obtain ⟨v, hv⟩ := hne t ht
  exact ⟨v, Finset.mem_univ _, hv⟩

private def TDTaskInv (n w r : ℕ) (G : SimpleGraph (Fin n)) (isNext : Bool)
    (nodes : List (List Bool × ℕ)) (t : (List Bool × List Bool) × ℕ) : Prop :=
  t.1.1.length = n ∧ t.1.2.length = n ∧
  (∃ v : Fin n, t.1.1.getD v.val false = true) ∧
  (∀ v : Fin n, !(t.1.1.getD v.val false && t.1.2.getD v.val false)) ∧
  maskCount n t.1.2 ≤ 3 * w + 3 ∧
  (nodes = [] → t.2 = 0 ∧ ∀ v : Fin n, t.1.2.getD v.val false = false) ∧
  (0 < nodes.length → ∃ hpar : t.2 < nodes.length,
    ∀ v : Fin n, t.1.2.getD v.val false = true → nodes[t.2].1.getD v.val false = true) ∧
  (∀ u v : Fin n, t.1.1.getD u.val false = true → G.Adj u v →
    t.1.1.getD v.val false = true ∨ t.1.2.getD v.val false = true) ∧
  2 * maskCount n t.1.1 + (if maskCount n t.1.2 = 3 * w + 3 then 1 else 0) +
    (if isNext then r + 1 else r) ≤ 2 * n + 1

private def TDInnerInv (n w r : ℕ) (G : SimpleGraph (Fin n)) (nodes : List (List Bool × ℕ))
    (next rem : List ((List Bool × List Bool) × ℕ)) : Prop :=
  ((nodes = [] ∧ next = [] ∧
      rem = [((List.replicate n true, List.replicate n false), 0)]) ∨
    (0 < nodes.length ∧ ∀ h0 : 0 < nodes.length, nodes[0].2 = 0)) ∧
  nodes.length + rem.length ≤ (r + 1) * n ∧
  (∀ i : Fin nodes.length, nodes[i].1.length = n ∧ nodes[i].1.count true ≤ 4 * w + 4 ∧
    (0 < i.val → nodes[i].2 < i.val)) ∧
  (∀ (v : Fin n) (j : Fin nodes.length),
    nodes[j].1.getD v.val false = true →
    (∃ i : Fin nodes.length, i.val < j.val ∧ nodes[i].1.getD v.val false = true) →
    (nodes.getD nodes[j].2 ([], 0)).1.getD v.val false = true) ∧
  (∀ v : Fin n, (∃ i : Fin nodes.length, nodes[i].1.getD v.val false = true) ∨
    (∃ t ∈ next ++ rem, t.1.1.getD v.val false = true)) ∧
  (∀ u v : Fin n, G.Adj u v →
    (∃ i : Fin nodes.length, nodes[i].1.getD u.val false = true ∧
      nodes[i].1.getD v.val false = true) ∨
    (∃ t ∈ next ++ rem, t.1.1.getD u.val false = true ∨ t.1.1.getD v.val false = true)) ∧
  ((next ++ rem).Pairwise fun a b ↦
    ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false)) ∧
  (∀ t ∈ next ++ rem, ∀ i : Fin nodes.length, ∀ v : Fin n,
    t.1.1.getD v.val false = true → nodes[i].1.getD v.val false = false) ∧
  (∀ t ∈ next, TDTaskInv n w r G true nodes t) ∧
  (∀ t ∈ rem, TDTaskInv n w r G false nodes t)

private lemma td_disj_sym {n : ℕ} {a b : (List Bool × List Bool) × ℕ}
    (hab : ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false)) :
    ∀ v : Fin n, !(b.1.1.getD v.val false && a.1.1.getD v.val false) := by
  intro v; simpa [Bool.and_comm] using hab v

private lemma tdPushNode {n w r : ℕ} {G : SimpleGraph (Fin n)}
    {nodes : List (List Bool × ℕ)} {next remTail : List ((List Bool × List Bool) × ℕ)}
    {t : (List Bool × List Bool) × ℕ}
    (hinv : TDInnerInv n w r G nodes next (t :: remTail))
    (bag : List Bool) (hbag_len : bag.length = n) (hbag_cnt : maskCount n bag ≤ 4 * w + 4)
    (hbag_sub : ∀ v : Fin n, bag.getD v.val false = true →
      t.1.1.getD v.val false = true ∨ t.1.2.getD v.val false = true) :
    let nodes' := nodes ++ [(bag, t.2)]
    ((0 < nodes'.length ∧ ∀ h0 : 0 < nodes'.length, nodes'[0].2 = 0) ∧
    (∀ i : Fin nodes'.length, nodes'[i].1.length = n ∧ nodes'[i].1.count true ≤ 4 * w + 4 ∧
      (0 < i.val → nodes'[i].2 < i.val)) ∧
    (∀ (v : Fin n) (j : Fin nodes'.length),
      nodes'[j].1.getD v.val false = true →
      (∃ i : Fin nodes'.length, i.val < j.val ∧ nodes'[i].1.getD v.val false = true) →
      (nodes'.getD nodes'[j].2 ([], 0)).1.getD v.val false = true)) := by
  obtain ⟨hroot, _, hnd, hrun, _, _, _, hfut, _, hrem_inv⟩ := hinv
  obtain ⟨_, _, _, _, _, ht_nil, ht_pos, _, _⟩ := hrem_inv t List.mem_cons_self
  intro nodes'
  have hne' : 0 < nodes'.length := by simp [nodes']
  have h0' : ∀ h0 : 0 < nodes'.length, nodes'[0].2 = 0 := by
    intro _
    rcases hroot with ⟨rfl, _, _⟩ | ⟨hn0, hnr⟩
    · simp [nodes', (ht_nil rfl).1]
    · simpa [nodes', List.getElem_append_left hn0] using hnr hn0
  refine ⟨⟨hne', h0'⟩, fun i ↦ ?_, fun v j hvj ⟨i, hij, hvi⟩ ↦ ?_⟩
  · by_cases hi : i.val < nodes.length
    · have heq : nodes'[i] = nodes[i.val] := by simp [nodes', List.getElem_append_left hi]
      rw [heq]
      exact hnd ⟨i.val, hi⟩
    · have hi_eq : i.val = nodes.length := by
        have := i.isLt; simp [nodes'] at this; omega
      have heq : nodes'[i] = (bag, t.2) := by
        simp [nodes', hi_eq]
      rw [heq]
      refine ⟨hbag_len, by rw [← maskCount_eq_count bag hbag_len]; exact hbag_cnt,
        fun hi_pos ↦ ?_⟩
      have hn_pos : 0 < nodes.length := by omega
      exact hi_eq ▸ (ht_pos hn_pos).1
  · by_cases hj : j.val < nodes.length
    · have hj_eq : nodes'[j] = nodes[j.val] := by simp [nodes', List.getElem_append_left hj]
      have hi_lt : i.val < nodes.length := hij.trans hj
      have hi_eq : nodes'[i] = nodes[i.val] := by
        simp [nodes', List.getElem_append_left hi_lt]
      rw [hj_eq] at hvj ⊢
      rw [hi_eq] at hvi
      have hpar_lt : nodes[j.val].2 < nodes.length := by
        by_cases hj0 : j.val = 0
        · rcases hroot with ⟨rfl, _, _⟩ | ⟨hn0, hnr⟩
          · omega
          · simp only [hj0, hnr hn0]; exact hn0
        · have hlt := (hnd ⟨j.val, hj⟩).2.2 (Nat.pos_of_ne_zero hj0)
          exact hlt.trans hj
      have hgetD_eq : nodes'.getD nodes[j.val].2 ([], 0) =
          nodes.getD nodes[j.val].2 ([], 0) := by
        simp [nodes', List.getD_eq_getElem?_getD, hpar_lt, List.getElem?_append_left]
      rw [hgetD_eq]
      exact hrun v ⟨j.val, hj⟩ hvj ⟨⟨i.val, hi_lt⟩, hij, hvi⟩
    · have hj_eq : j.val = nodes.length := by
        have := j.isLt; simp [nodes'] at this; omega
      have hi_lt : i.val < nodes.length := by omega
      have hn_pos : 0 < nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt
      have hi_eq : nodes'[i] = nodes[i.val] := by
        simp [nodes', List.getElem_append_left hi_lt]
      have hj_val : nodes'[j] = (bag, t.2) := by
        simp [nodes', hj_eq]
      rw [hj_val] at hvj ⊢
      rw [hi_eq] at hvi
      have hw_f : t.1.1.getD v.val false = false := Bool.eq_false_of_not_eq_true fun h ↦ by
        have hf := hfut t (List.mem_append_right _ List.mem_cons_self) ⟨i.val, hi_lt⟩ v h
        change nodes[i.val].1.getD v.val false = false at hf
        rw [hvi] at hf; contradiction
      have hs_t : t.1.2.getD v.val false = true := by
        rcases hbag_sub v hvj with hw | hs
        · rw [hw] at hw_f; contradiction
        · exact hs
      obtain ⟨hpar_lt, hpar_mem⟩ := ht_pos hn_pos
      have hgetD_eq : (nodes'.getD t.2 ([], 0)) = nodes[t.2] := by
        simp [nodes', List.getD_eq_getElem?_getD, hpar_lt, List.getElem?_append_left]
      rw [hgetD_eq]
      exact hpar_mem v hs_t

private lemma tdTaskPush {n w r : ℕ} {G : SimpleGraph (Fin n)}
    {nodes : List (List Bool × ℕ)} {next remTail : List ((List Bool × List Bool) × ℕ)}
    {t : (List Bool × List Bool) × ℕ}
    (hinv : TDInnerInv n w r G nodes next (t :: remTail))
    (bag : List Bool)
    (hbag_sub : ∀ v : Fin n, bag.getD v.val false = true →
      t.1.1.getD v.val false = true ∨ t.1.2.getD v.val false = true)
    (a : (List Bool × List Bool) × ℕ) (isN : Bool)
    (hdisj_wa : ∀ v : Fin n, !(t.1.1.getD v.val false && a.1.1.getD v.val false))
    (hfut_a : ∀ i : Fin nodes.length, ∀ v : Fin n,
      a.1.1.getD v.val false = true → nodes[i].1.getD v.val false = false)
    (ha_inv : TDTaskInv n w r G isN nodes a) :
    (∀ i : Fin (nodes ++ [(bag, t.2)]).length, ∀ v : Fin n,
      a.1.1.getD v.val false = true →
      (nodes ++ [(bag, t.2)])[i].1.getD v.val false = false) ∧
    TDTaskInv n w r G isN (nodes ++ [(bag, t.2)]) a := by
  obtain ⟨hroot, _, _, _, _, _, _, _, _, hrem_inv⟩ := hinv
  obtain ⟨_, _, _, _, _, ht_nil, ht_pos, _, _⟩ := hrem_inv t List.mem_cons_self
  let nodes' := nodes ++ [(bag, t.2)]
  have hfut' : ∀ i : Fin nodes'.length, ∀ v : Fin n,
      a.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false := by
    intro i v hva
    by_cases hi : i.val < nodes.length
    · have heq : nodes'[i] = nodes[i.val] := by simp [nodes', List.getElem_append_left hi]
      rw [heq]; exact hfut_a ⟨i.val, hi⟩ v hva
    · have hi_eq : i.val = nodes.length := by
        have := i.isLt; simp [nodes'] at this; omega
      have heq : nodes'[i] = (bag, t.2) := by
        simp [nodes', hi_eq]
      rw [heq]
      by_contra hnb
      have hbt : bag.getD v.val false = true := Bool.eq_true_of_not_eq_false hnb
      rcases hbag_sub v hbt with hvw | hvs
      · have hd := hdisj_wa v; rw [hvw, hva] at hd; simp at hd
      · rcases hroot with ⟨rfl, _, _⟩ | ⟨hn0, _⟩
        · have := (ht_nil rfl).2 v; rw [hvs] at this; contradiction
        · obtain ⟨hpar_lt, hpar_mem⟩ := ht_pos hn0
          have hfut_par := hfut_a ⟨t.2, hpar_lt⟩ v hva
          change nodes[t.2].1.getD v.val false = false at hfut_par
          rw [hpar_mem v hvs] at hfut_par; contradiction
  refine ⟨hfut', ha_inv.1, ha_inv.2.1, ha_inv.2.2.1, ha_inv.2.2.2.1, ha_inv.2.2.2.2.1,
    fun hnil ↦ by simp at hnil, fun _ ↦ ?_, ha_inv.2.2.2.2.2.2.2.1, ha_inv.2.2.2.2.2.2.2.2⟩
  rcases hroot with ⟨rfl, _, _⟩ | ⟨hn0, _⟩
  · have h0 := (ha_inv.2.2.2.2.2.1 rfl).1
    have hfalse := (ha_inv.2.2.2.2.2.1 rfl).2
    refine ⟨by simp [h0], fun v hvs ↦ ?_⟩
    rw [hfalse v] at hvs; contradiction
  · obtain ⟨hp_lt, hp_mem⟩ := ha_inv.2.2.2.2.2.2.1 hn0
    refine ⟨Nat.lt_trans hp_lt (by simp), fun v hvs ↦ ?_⟩
    simp only [List.getElem_append_left hp_lt]
    exact hp_mem v hvs

private lemma td_disj_t_nr {n : ℕ}
    {next remTail : List ((List Bool × List Bool) × ℕ)} {t : (List Bool × List Bool) × ℕ}
    (hpw : (next ++ t :: remTail).Pairwise
      fun a b ↦ ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false)) :
    ∀ b ∈ next ++ remTail,
      ∀ v : Fin n, !(t.1.1.getD v.val false && b.1.1.getD v.val false) := by
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  intro b hb v
  rcases List.mem_append.mp hb with hbn | hbr
  · exact td_disj_sym (hpw.2.2 b hbn t List.mem_cons_self) v
  · exact hpw.2.1.1 b hbr v

private lemma tdExpandTask_step_case1a {n w r : ℕ} (G : SimpleGraph (Fin n))
    (nodes : List (List Bool × ℕ)) (next remTail : List ((List Bool × List Bool) × ℕ))
    (t : (List Bool × List Bool) × ℕ)
    (hinv : TDInnerInv n w r G nodes next (t :: remTail))
    (hun_le : maskCount n (maskOr n t.1.1 t.1.2) ≤ 4 * w + 4) :
    TDInnerInv n w r G (nodes ++ [(maskOr n t.1.1 t.1.2, t.2)]) next remTail := by
  have ⟨_, hlen_bound, _, _, hvert, hedge, hpw, hfut, hnext_inv, hrem_inv⟩ := hinv
  have ht_inv := hrem_inv t List.mem_cons_self
  obtain ⟨_, _, _, _, _, _, _, ht_edge, _⟩ := ht_inv
  let wMask := t.1.1; let sMask := t.1.2; let par := t.2
  let un := maskOr n wMask sMask
  have hun_sub : ∀ v : Fin n, un.getD v.val false = true →
      wMask.getD v.val false = true ∨ sMask.getD v.val false = true := by
    intro v hv
    dsimp only [un] at hv
    rw [maskOr_getD wMask sMask v.isLt, Bool.or_eq_true] at hv
    exact hv
  have hnode_ok := tdPushNode hinv un (maskOr_length n wMask sMask) hun_le hun_sub
  have hpw_split := hpw
  rw [List.pairwise_append, List.pairwise_cons] at hpw_split
  have hpw_nr : (next ++ remTail).Pairwise
      fun a b ↦ ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false) := by
    rw [List.pairwise_append]
    exact ⟨hpw_split.1, hpw_split.2.1.2, fun a ha b hb ↦
      hpw_split.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
  have hdisj_t_nr := td_disj_t_nr hpw
  let nodes' := nodes ++ [(un, par)]
  have hfut_next : ∀ a ∈ next, (∀ i : Fin nodes'.length, ∀ v : Fin n,
      a.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false) ∧
      TDTaskInv n w r G true nodes' a := fun a ha ↦
    tdTaskPush hinv un hun_sub a true (hdisj_t_nr a (List.mem_append_left _ ha))
      (fun i v hva ↦ hfut a (List.mem_append_left _ ha) i v hva) (hnext_inv a ha)
  have hfut_rem : ∀ a ∈ remTail, (∀ i : Fin nodes'.length, ∀ v : Fin n,
      a.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false) ∧
      TDTaskInv n w r G false nodes' a := fun a ha ↦
    tdTaskPush hinv un hun_sub a false (hdisj_t_nr a (List.mem_append_right _ ha))
      (fun i v hva ↦ hfut a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)) i v hva)
      (hrem_inv a (List.mem_cons_of_mem _ ha))
  refine ⟨Or.inr hnode_ok.1, by simp only [List.length_append, List.length_cons,
      List.length_nil] at hlen_bound ⊢; omega,
    hnode_ok.2.1, hnode_ok.2.2, fun v ↦ ?_, fun u v huv ↦ ?_, hpw_nr, fun a ha ↦ ?_,
    fun a ha ↦ (hfut_next a ha).2, fun a ha ↦ (hfut_rem a ha).2⟩
  · rcases hvert v with ⟨i, hvi⟩ | ⟨a, ha, hva⟩
    · exact Or.inl ⟨⟨i.val, by simp only [List.length_append, List.length_cons]; omega⟩, by
        simpa [List.getElem_append_left i.isLt] using hvi⟩
    · rw [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | (rfl | ha)
      · exact Or.inr ⟨a, List.mem_append_left _ ha, hva⟩
      · left
        refine ⟨⟨nodes.length, by simp⟩, ?_⟩
        change (nodes ++ [(un, par)])[nodes.length].1.getD v.val false = true
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        dsimp only [un]
        rw [maskOr_getD wMask sMask v.isLt, hva, Bool.true_or]
      · exact Or.inr ⟨a, List.mem_append_right _ ha, hva⟩
  · rcases hedge u v huv with ⟨i, hui, hvi⟩ | ⟨a, ha, hauv⟩
    · exact Or.inl ⟨⟨i.val, by simp only [List.length_append, List.length_cons]; omega⟩, by
        simpa [List.getElem_append_left i.isLt] using hui, by
        simpa [List.getElem_append_left i.isLt] using hvi⟩
    · rw [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | (rfl | ha)
      · exact Or.inr ⟨a, List.mem_append_left _ ha, hauv⟩
      · left
        refine ⟨⟨nodes.length, by simp⟩, ?_⟩
        have hun_uv : wMask.getD u.val false = true ∧ wMask.getD v.val false = true ∨
            wMask.getD u.val false = true ∧ sMask.getD v.val false = true ∨
            sMask.getD u.val false = true ∧ wMask.getD v.val false = true := by
          rcases hauv with hu | hv
          · rcases ht_edge u v hu huv with hvw | hvs
            · exact Or.inl ⟨hu, hvw⟩
            · exact Or.inr (Or.inl ⟨hu, hvs⟩)
          · rcases ht_edge v u hv huv.symm with huw | hus
            · exact Or.inl ⟨huw, hv⟩
            · exact Or.inr (Or.inr ⟨hus, hv⟩)
        change (nodes ++ [(un, par)])[nodes.length].1.getD u.val false = true ∧
          (nodes ++ [(un, par)])[nodes.length].1.getD v.val false = true
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        dsimp only [un]
        rw [maskOr_getD wMask sMask u.isLt, maskOr_getD wMask sMask v.isLt,
          Bool.or_eq_true, Bool.or_eq_true]
        rcases hun_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl h1, Or.inl h2⟩
        · exact ⟨Or.inl h1, Or.inr h2⟩
        · exact ⟨Or.inr h1, Or.inl h2⟩
      · exact Or.inr ⟨a, List.mem_append_right _ ha, hauv⟩
  · rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact (hfut_next a ha).1
    · exact (hfut_rem a ha).1

private lemma tdExpandTask_step_case1b {n w r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (nodes : List (List Bool × ℕ)) (next remTail : List ((List Bool × List Bool) × ℕ))
    (t : (List Bool × List Bool) × ℕ)
    (hinv : TDInnerInv n w r G nodes next (t :: remTail))
    (hs_lt : maskCount n t.1.2 < 3 * w + 3)
    (hun_le : ¬ maskCount n (maskOr n t.1.1 t.1.2) ≤ 4 * w + 4) :
    let v₀ := firstTrue n t.1.1
    let bag := maskSetBit n t.1.2 v₀
    let kids := (splitComps n adj (maskClearBit n t.1.1 v₀)).map fun c ↦ ((c, bag), nodes.length)
    TDInnerInv n w r G (nodes ++ [(bag, t.2)]) ((next ++ kids).take n) remTail := by
  have ⟨_, hlen_bound, _, _, hvert, hedge, hpw, hfut, hnext_inv, hrem_inv⟩ := hinv
  have ht_inv := hrem_inv t List.mem_cons_self
  obtain ⟨_, _, _, ht_disj, _, _, _, ht_edge, ht_pot⟩ := ht_inv
  let wMask := t.1.1; let sMask := t.1.2; let par := t.2
  let myIdx := nodes.length
  let un := maskOr n wMask sMask
  have hun_gt : 4 * w + 4 < maskCount n un := Nat.lt_of_not_le hun_le
  have hun_eq : maskCount n un = maskCount n wMask + maskCount n sMask :=
    maskCount_maskOr_eq_add_of_disjoint wMask sMask ht_disj
  have hs_lt' : maskCount n sMask < 3 * w + 3 := hs_lt
  have hw_pos : 0 < maskCount n wMask := by omega
  have hv0_lt : firstTrue n wMask < n := by
    rw [(firstTrue_spec wMask).1]
    rw [maskCount_eq_fin_card] at hw_pos
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hw_pos
    exact ⟨v₀.val, v₀.isLt, (Finset.mem_filter.mp hv₀).2⟩
  let v₀ := firstTrue n wMask
  have hv0_w : wMask.getD v₀ false = true := (firstTrue_spec wMask).2 hv0_lt
  let bag := maskSetBit n sMask v₀
  let w' := maskClearBit n wMask v₀
  let comps := splitComps n adj w'
  let kids := comps.map fun c ↦ ((c, bag), myIdx)
  have hbag_cnt : maskCount n bag ≤ 4 * w + 4 :=
    (maskCount_maskSetBit_le n sMask v₀).trans (by omega)
  have hbag_sub : ∀ v : Fin n, bag.getD v.val false = true →
      wMask.getD v.val false = true ∨ sMask.getD v.val false = true := by
    intro v hv
    rw [maskSetBit_getD sMask v.isLt, Bool.or_eq_true, decide_eq_true_eq] at hv
    rcases hv with hvs | heqv
    · exact Or.inr hvs
    · exact Or.inl (heqv ▸ hv0_w)
  have hnode_ok := tdPushNode hinv bag (maskSetBit_length n sMask v₀) hbag_cnt hbag_sub
  let nodes' := nodes ++ [(bag, par)]
  have hsc := splitComps_spec G adj hadj w'
  have hspw := splitComps_connected_and_pairwise G adj hadj w'
  have hpw_split := hpw
  rw [List.pairwise_append, List.pairwise_cons] at hpw_split
  have hdisj_t_nr := td_disj_t_nr hpw
  have hkids_sub : ∀ k ∈ kids, ∀ v : Fin n, k.1.1.getD v.val false = true →
      wMask.getD v.val false = true := fun k hk v hkv ↦ by
    rw [List.mem_map] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    have hcw := (hsc.1 c hc).2.2.1 v hkv
    rw [maskClearBit_getD wMask v.isLt, Bool.and_eq_true] at hcw
    exact hcw.1
  have hpw_nkr : (next ++ kids ++ remTail).Pairwise
      fun a b ↦ ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false) := by
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hpw_split.1, ?_, fun a ha k hk v ↦ ?_⟩, hpw_split.2.1.2, fun a ha b hb v ↦ ?_⟩
    · rw [List.pairwise_map]
      exact hspw.2.imp fun hab v ↦ hab v
    · have hkw := hkids_sub k hk v
      by_cases hkv : k.1.1.getD v.val false = true
      · have hwa := hdisj_t_nr a (List.mem_append_left _ ha) v
        rw [hkw hkv, Bool.true_and, Bool.not_eq_true'] at hwa
        rw [hwa, Bool.false_and, Bool.not_false]
      · have hkf : k.1.1.getD v.val false = false := Bool.eq_false_of_not_eq_true hkv
        rw [hkf, Bool.and_false, Bool.not_false]
    · rw [List.mem_append] at ha
      rcases ha with han | hak
      · exact hpw_split.2.2 a han b (List.mem_cons_of_mem _ hb) v
      · have hkw := hkids_sub a hak v
        by_cases hav : a.1.1.getD v.val false = true
        · have hwb := hdisj_t_nr b (List.mem_append_right _ hb) v
          rw [hkw hav, Bool.true_and, Bool.not_eq_true'] at hwb
          rw [hwb, Bool.and_false, Bool.not_false]
        · have haf : a.1.1.getD v.val false = false := Bool.eq_false_of_not_eq_true hav
          rw [haf, Bool.false_and, Bool.not_false]
  have hne_nkr : ∀ a ∈ next ++ kids ++ remTail,
      ∃ v : Fin n, a.1.1.getD v.val false = true := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (han | hak) | har
    · exact (hnext_inv a han).2.2.1
    · rw [List.mem_map] at hak
      obtain ⟨c, hc, rfl⟩ := hak
      exact (hsc.1 c hc).2.1
    · exact (hrem_inv a (List.mem_cons_of_mem _ har)).2.2.1
  have hlen_nkr : (next ++ kids ++ remTail).length ≤ n :=
    pairwise_nonempty_length_le _ hne_nkr hpw_nkr
  have htake_eq : (next ++ kids).take n = next ++ kids :=
    List.take_of_length_le (by simp only [List.length_append] at hlen_nkr ⊢; omega)
  dsimp only
  rw [htake_eq]
  have hfut_next : ∀ a ∈ next, (∀ i : Fin nodes'.length, ∀ v : Fin n,
      a.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false) ∧
      TDTaskInv n w r G true nodes' a := fun a ha ↦
    tdTaskPush hinv bag hbag_sub a true (hdisj_t_nr a (List.mem_append_left _ ha))
      (fun i v hva ↦ hfut a (List.mem_append_left _ ha) i v hva) (hnext_inv a ha)
  have hfut_rem : ∀ a ∈ remTail, (∀ i : Fin nodes'.length, ∀ v : Fin n,
      a.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false) ∧
      TDTaskInv n w r G false nodes' a := fun a ha ↦
    tdTaskPush hinv bag hbag_sub a false (hdisj_t_nr a (List.mem_append_right _ ha))
      (fun i v hva ↦ hfut a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)) i v hva)
      (hrem_inv a (List.mem_cons_of_mem _ ha))
  have hbag_mem : ∀ x : Fin n, bag.getD x.val false = true ↔
      sMask.getD x.val false = true ∨ x.val = v₀ := fun x ↦ by
    dsimp only [bag]
    rw [maskSetBit_getD sMask x.isLt, Bool.or_eq_true, decide_eq_true_eq]
  have hw'_mem : ∀ x : Fin n, w'.getD x.val false = true ↔
      wMask.getD x.val false = true ∧ x.val ≠ v₀ := fun x ↦ by
    dsimp only [w']
    rw [maskClearBit_getD wMask x.isLt, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
  have hlen_nodes' : nodes.length < nodes'.length := by
    simp only [nodes', List.length_append, List.length_cons]; omega
  have hnodes'_last : nodes'[nodes.length]'hlen_nodes' = (bag, par) := by
    simp only [nodes', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  have hfut_kids : ∀ k ∈ kids, (∀ i : Fin nodes'.length, ∀ v : Fin n,
      k.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false) ∧
      TDTaskInv n w r G true nodes' k := by
    intro k hk
    rw [List.mem_map] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    obtain ⟨hc_len, hc_ne, hc_sub, hc_closed⟩ := hsc.1 c hc
    have hfut_c : ∀ i : Fin nodes'.length, ∀ v : Fin n,
        c.getD v.val false = true → nodes'[i].1.getD v.val false = false := by
      intro i v hcv
      have hcw := (hw'_mem v).mp (hc_sub v hcv)
      by_cases hi : i.val < nodes.length
      · have heq : nodes'[i] = nodes[i.val] := by simp [nodes', List.getElem_append_left hi]
        rw [heq]; exact hfut t (List.mem_append_right _ List.mem_cons_self) ⟨i.val, hi⟩ v hcw.1
      · have hi_eq : i.val = nodes.length := by
          have := i.isLt; simp [nodes'] at this; omega
        have heq : nodes'[i] = (bag, par) := by simp [nodes', hi_eq]
        rw [heq]
        change bag.getD v.val false = false
        have hv_ns : sMask.getD v.val false = false := by
          have := ht_disj v; rw [hcw.1] at this; simpa using this
        exact Bool.eq_false_of_not_eq_true fun h ↦ by
          rcases (hbag_mem v).mp h with hs | hv0
          · rw [hs] at hv_ns; contradiction
          · exact hcw.2 hv0
    have hdisj_cb : ∀ v : Fin n, !(c.getD v.val false && bag.getD v.val false) := by
      intro v
      by_cases hcv : c.getD v.val false = true
      · have hbw := hfut_c ⟨nodes.length, hlen_nodes'⟩ v hcv
        change nodes'[nodes.length].1.getD v.val false = false at hbw
        rw [hnodes'_last] at hbw
        rw [hbw, Bool.and_false, Bool.not_false]
      · have hcf : c.getD v.val false = false := Bool.eq_false_of_not_eq_true hcv
        rw [hcf, Bool.false_and, Bool.not_false]
    have hbag_cnt_s : maskCount n bag ≤ 3 * w + 3 :=
      (maskCount_maskSetBit_le n sMask v₀).trans (by omega)
    have hedge_c : ∀ u v : Fin n, c.getD u.val false = true → G.Adj u v →
        c.getD v.val false = true ∨ bag.getD v.val false = true := by
      intro u v hcu huv
      have hcw := (hw'_mem u).mp (hc_sub u hcu)
      rcases ht_edge u v hcw.1 huv with hvw | hvs
      · by_cases hvv0 : v.val = v₀
        · exact Or.inr ((hbag_mem v).mpr (Or.inr hvv0))
        · have hvw' : w'.getD v.val false = true := (hw'_mem v).mpr ⟨hvw, hvv0⟩
          exact Or.inl (hc_closed u v hcu hvw' huv)
      · exact Or.inr ((hbag_mem v).mpr (Or.inl hvs))
    have hc_lt : maskCount n c + 1 ≤ maskCount n wMask :=
      (Nat.add_le_add_right (maskCount_sub_of_subset c w' hc_sub) 1).trans
        (maskCount_maskClearBit_lt wMask hv0_lt hv0_w)
    have hpot_c : 2 * maskCount n c + (if maskCount n bag = 3 * w + 3 then 1 else 0) +
        (r + 1) ≤ 2 * n + 1 := by
      change 2 * maskCount n wMask + (if maskCount n sMask = 3 * w + 3 then 1 else 0) +
        r ≤ 2 * n + 1 at ht_pot
      split_ifs at ht_pot ⊢ <;> omega
    refine ⟨hfut_c, hc_len, maskSetBit_length n sMask v₀, hc_ne, hdisj_cb, hbag_cnt_s,
      fun hnil ↦ by simp [nodes'] at hnil, fun _ ↦ ⟨hlen_nodes', fun v hv ↦ by
        change nodes'[nodes.length].1.getD v.val false = true
        rw [hnodes'_last]; exact hv⟩, hedge_c, hpot_c⟩
  refine ⟨Or.inr hnode_ok.1, by
      rw [List.length_append, List.length_cons, List.length_nil]
      rw [List.length_cons] at hlen_bound
      omega, hnode_ok.2.1, hnode_ok.2.2,
    fun v ↦ ?_, fun u v huv ↦ ?_, ?_, fun a ha ↦ ?_, fun a ha ↦ ?_,
    fun a ha ↦ (hfut_rem a ha).2⟩
  · rcases hvert v with ⟨i, hvi⟩ | ⟨a, ha, hva⟩
    · exact Or.inl ⟨⟨i.val, by
        rw [List.length_append, List.length_cons, List.length_nil]
        exact Nat.lt_succ_of_lt i.isLt⟩, by
        simpa [List.getElem_append_left i.isLt] using hvi⟩
    · rw [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | (rfl | ha)
      · exact Or.inr ⟨a, List.mem_append_left _ (List.mem_append_left _ ha), hva⟩
      · by_cases hvv0 : v.val = v₀
        · left; refine ⟨⟨nodes.length, hlen_nodes'⟩, ?_⟩
          change nodes'[nodes.length].1.getD v.val false = true
          rw [hnodes'_last]; exact (hbag_mem v).mpr (Or.inr hvv0)
        · have hvw' : w'.getD v.val false = true := (hw'_mem v).mpr ⟨hva, hvv0⟩
          obtain ⟨c, hc, hcv⟩ := hsc.2.1 v hvw'
          exact Or.inr ⟨((c, bag), myIdx),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)), hcv⟩
      · exact Or.inr ⟨a, List.mem_append_right _ ha, hva⟩
  · rcases hedge u v huv with ⟨i, hui, hvi⟩ | ⟨a, ha, hauv⟩
    · exact Or.inl ⟨⟨i.val, by
        rw [List.length_append, List.length_cons, List.length_nil]
        exact Nat.lt_succ_of_lt i.isLt⟩, by
        simpa [List.getElem_append_left i.isLt] using hui, by
        simpa [List.getElem_append_left i.isLt] using hvi⟩
    · rw [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | (rfl | ha)
      · exact Or.inr ⟨a, List.mem_append_left _ (List.mem_append_left _ ha), hauv⟩
      · by_cases huw' : w'.getD u.val false = true
        · obtain ⟨c, hc, hcu⟩ := hsc.2.1 u huw'
          exact Or.inr ⟨((c, bag), myIdx),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)),
            Or.inl hcu⟩
        · by_cases hvw' : w'.getD v.val false = true
          · obtain ⟨c, hc, hcv⟩ := hsc.2.1 v hvw'
            exact Or.inr ⟨((c, bag), myIdx),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)),
              Or.inr hcv⟩
          · left
            refine ⟨⟨nodes.length, hlen_nodes'⟩, ?_, ?_⟩
            · change nodes'[nodes.length].1.getD u.val false = true
              rw [hnodes'_last, hbag_mem u]
              rcases hauv with huw | hvw
              · right; by_contra hne; exact huw' ((hw'_mem u).mpr ⟨huw, hne⟩)
              · rcases ht_edge v u hvw huv.symm with huw | hus
                · right; by_contra hne; exact huw' ((hw'_mem u).mpr ⟨huw, hne⟩)
                · exact Or.inl hus
            · change nodes'[nodes.length].1.getD v.val false = true
              rw [hnodes'_last, hbag_mem v]
              rcases hauv with huw | hvw
              · rcases ht_edge u v huw huv with hvw | hvs
                · right; by_contra hne; exact hvw' ((hw'_mem v).mpr ⟨hvw, hne⟩)
                · exact Or.inl hvs
              · right; by_contra hne; exact hvw' ((hw'_mem v).mpr ⟨hvw, hne⟩)
      · exact Or.inr ⟨a, List.mem_append_right _ ha, hauv⟩
  · simpa [List.append_assoc] using hpw_nkr
  · rw [List.mem_append, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact (hfut_next a ha).1
    · exact (hfut_kids a ha).1
    · exact (hfut_rem a ha).1
  · rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact (hfut_next a ha).2
    · exact (hfut_kids a ha).2

private lemma tdExpandTask_step_case2 {n w r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (hTW : G.HasTreewidthLe w) {budget : ℕ} (hbudget : 3 ^ (3 * w + 3) ≤ budget)
    (nodes : List (List Bool × ℕ)) (next remTail : List ((List Bool × List Bool) × ℕ))
    (t : (List Bool × List Bool) × ℕ)
    (hinv : TDInnerInv n w r G nodes next (t :: remTail))
    (hs_lt : ¬ maskCount n t.1.2 < 3 * w + 3) :
    let st' := tdExpandTask n w adj budget (nodes, next) t
    TDInnerInv n w r G st'.1 st'.2 remTail := by
  have ⟨_, hlen_bound, _, _, hvert, hedge, hpw, hfut, hnext_inv, hrem_inv⟩ := hinv
  have ht_inv := hrem_inv t List.mem_cons_self
  obtain ⟨_, _, _, ht_disj, hs_le, _, _, ht_edge, ht_pot⟩ := ht_inv
  let wMask := t.1.1; let sMask := t.1.2; let par := t.2
  let myIdx := nodes.length
  have hs_le' : maskCount n sMask ≤ 3 * w + 3 := hs_le
  have hs_lt'' : ¬ maskCount n sMask < 3 * w + 3 := hs_lt
  have hs_eq : maskCount n sMask = 3 * w + 3 := by omega
  dsimp only [tdExpandTask]
  have hs_lt' : ¬ (maskCount n t.1.2 < 3 * w + 3) := hs_lt
  simp only [hs_lt', ↓reduceIte]
  obtain ⟨hsep_s, hsep_c⟩ := findBalancedSep_spec G adj hadj wMask sMask budget ht_disj
  have hsome := hsep_c hTW hs_eq hbudget
  cases hfb : findBalancedSep n w adj t.1.1 t.1.2 budget with
  | none =>
    have hfb' : findBalancedSep n w adj wMask sMask budget = none := hfb
    rw [hfb'] at hsome; simp at hsome
  | some res =>
    rcases res with ⟨⟨s1, s2⟩, ⟨srem, yMask⟩⟩
    have hfb' : findBalancedSep n w adj wMask sMask budget =
        some ((s1, s2), (srem, yMask)) := hfb
    obtain ⟨hsrem_len, hy_len, hs1_sub, hs2_sub, hs_part, hs_srem, hy_sub, hs1_ne, hs2_ne,
      hs1_le, hs2_le, hsy_le, hsep⟩ := hsep_s s1 s2 srem yMask hfb'
    let bag := maskOr n sMask yMask
    let w' := maskDiff n wMask yMask
    let comps := splitComps n adj w'
    let kids := comps.map fun c ↦
      let sChild := if touchesMask n adj c s1 then
        maskOr n (maskOr n s1 srem) yMask
      else
        maskOr n (maskOr n s2 srem) yMask
      ((c, sChild), myIdx)
    have hbag_cnt : maskCount n bag ≤ 4 * w + 4 := by
      have := maskCount_le_add_of_subset bag sMask yMask (fun v hv ↦ by
        dsimp only [bag] at hv
        rw [maskOr_getD sMask yMask v.isLt, Bool.or_eq_true] at hv
        exact hv)
      omega
    have hbag_sub : ∀ v : Fin n, bag.getD v.val false = true →
        wMask.getD v.val false = true ∨ sMask.getD v.val false = true := by
      intro v hv
      rw [maskOr_getD sMask yMask v.isLt, Bool.or_eq_true] at hv
      rcases hv with hvs | hvy
      · exact Or.inr hvs
      · exact Or.inl (hy_sub v hvy).1
    have hnode_ok := tdPushNode hinv bag (maskOr_length n sMask yMask) hbag_cnt hbag_sub
    let nodes' := nodes ++ [(bag, par)]
    have hsc := splitComps_spec G adj hadj w'
    have hspw := splitComps_connected_and_pairwise G adj hadj w'
    have hpw_split := hpw
    rw [List.pairwise_append, List.pairwise_cons] at hpw_split
    have hdisj_t_nr := td_disj_t_nr hpw
    have hkids_sub : ∀ k ∈ kids, ∀ v : Fin n, k.1.1.getD v.val false = true →
        wMask.getD v.val false = true := fun k hk v hkv ↦ by
      rw [List.mem_map] at hk
      obtain ⟨c, hc, rfl⟩ := hk
      have hcw := (hsc.1 c hc).2.2.1 v hkv
      rw [maskDiff_getD wMask yMask v.isLt, Bool.and_eq_true] at hcw
      exact hcw.1
    have hpw_nkr : (next ++ kids ++ remTail).Pairwise
        fun a b ↦ ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false) := by
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hpw_split.1, ?_, fun a ha k hk v ↦ ?_⟩, hpw_split.2.1.2, fun a ha b hb v ↦ ?_⟩
      · rw [List.pairwise_map]
        exact hspw.2.imp fun hab v ↦ hab v
      · have hkw := hkids_sub k hk v
        by_cases hkv : k.1.1.getD v.val false = true
        · have hwa := hdisj_t_nr a (List.mem_append_left _ ha) v
          rw [hkw hkv, Bool.true_and, Bool.not_eq_true'] at hwa
          rw [hwa, Bool.false_and, Bool.not_false]
        · have hkf : k.1.1.getD v.val false = false := Bool.eq_false_of_not_eq_true hkv
          rw [hkf, Bool.and_false, Bool.not_false]
      · rw [List.mem_append] at ha
        rcases ha with han | hak
        · exact hpw_split.2.2 a han b (List.mem_cons_of_mem _ hb) v
        · have hkw := hkids_sub a hak v
          by_cases hav : a.1.1.getD v.val false = true
          · have hwb := hdisj_t_nr b (List.mem_append_right _ hb) v
            rw [hkw hav, Bool.true_and, Bool.not_eq_true'] at hwb
            rw [hwb, Bool.and_false, Bool.not_false]
          · have haf : a.1.1.getD v.val false = false := Bool.eq_false_of_not_eq_true hav
            rw [haf, Bool.false_and, Bool.not_false]
    have hne_nkr : ∀ a ∈ next ++ kids ++ remTail,
        ∃ v : Fin n, a.1.1.getD v.val false = true := by
      intro a ha
      simp only [List.mem_append] at ha
      rcases ha with (han | hak) | har
      · exact (hnext_inv a han).2.2.1
      · rw [List.mem_map] at hak
        obtain ⟨c, hc, rfl⟩ := hak
        exact (hsc.1 c hc).2.1
      · exact (hrem_inv a (List.mem_cons_of_mem _ har)).2.2.1
    have hlen_nkr : (next ++ kids ++ remTail).length ≤ n :=
      pairwise_nonempty_length_le _ hne_nkr hpw_nkr
    have htake_eq : (next ++ kids).take n = next ++ kids :=
      List.take_of_length_le (by simp only [List.length_append] at hlen_nkr ⊢; omega)
    dsimp only
    rw [htake_eq]
    have hfut_next : ∀ a ∈ next, (∀ i : Fin nodes'.length, ∀ v : Fin n,
        a.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false) ∧
        TDTaskInv n w r G true nodes' a := fun a ha ↦
      tdTaskPush hinv bag hbag_sub a true (hdisj_t_nr a (List.mem_append_left _ ha))
        (fun i v hva ↦ hfut a (List.mem_append_left _ ha) i v hva) (hnext_inv a ha)
    have hfut_rem : ∀ a ∈ remTail, (∀ i : Fin nodes'.length, ∀ v : Fin n,
        a.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false) ∧
        TDTaskInv n w r G false nodes' a := fun a ha ↦
      tdTaskPush hinv bag hbag_sub a false (hdisj_t_nr a (List.mem_append_right _ ha))
        (fun i v hva ↦ hfut a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)) i v hva)
        (hrem_inv a (List.mem_cons_of_mem _ ha))
    have hs_part_sum : maskCount n s1 + maskCount n s2 + maskCount n srem ≤ 3 * w + 3 := by
      rw [maskCount_eq_fin_card, maskCount_eq_fin_card, maskCount_eq_fin_card]
      let S1f := Finset.univ.filter fun v : Fin n ↦ s1.getD v.val false = true
      let S2f := Finset.univ.filter fun v : Fin n ↦ s2.getD v.val false = true
      let Srf := Finset.univ.filter fun v : Fin n ↦ srem.getD v.val false = true
      let Sf := Finset.univ.filter fun v : Fin n ↦ sMask.getD v.val false = true
      have hd12 : Disjoint S1f S2f := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        have := (hs1_sub v (Finset.mem_filter.mp h1).2).2.1
        rw [(Finset.mem_filter.mp h2).2] at this; contradiction
      have hd1r : Disjoint S1f Srf := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        have := (hs1_sub v (Finset.mem_filter.mp h1).2).2.2
        rw [(Finset.mem_filter.mp h2).2] at this; contradiction
      have hd2r : Disjoint S2f Srf := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        have := (hs2_sub v (Finset.mem_filter.mp h1).2).2.2
        rw [(Finset.mem_filter.mp h2).2] at this; contradiction
      have hsub_all : S1f ∪ S2f ∪ Srf ⊆ Sf := fun v hv ↦ by
        rw [Finset.mem_union, Finset.mem_union] at hv
        rcases hv with (h1 | h2) | hr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hs1_sub v (Finset.mem_filter.mp h1).2).1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hs2_sub v (Finset.mem_filter.mp h2).2).1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hs_srem v (Finset.mem_filter.mp hr).2⟩
      change S1f.card + S2f.card + Srf.card ≤ 3 * w + 3
      rw [← Finset.card_union_of_disjoint hd12,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd1r, hd2r⟩)]
      exact (Finset.card_le_card hsub_all).trans (by rw [← maskCount_eq_fin_card]; omega)
    have hs1_pos : 0 < maskCount n s1 := by
      obtain ⟨v, hv⟩ := hs1_ne
      rw [maskCount_eq_fin_card]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hs2_pos : 0 < maskCount n s2 := by
      obtain ⟨v, hv⟩ := hs2_ne
      rw [maskCount_eq_fin_card]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hbag_mem : ∀ x : Fin n, bag.getD x.val false = true ↔
        sMask.getD x.val false = true ∨ yMask.getD x.val false = true := fun x ↦ by
      dsimp only [bag]
      rw [maskOr_getD sMask yMask x.isLt, Bool.or_eq_true]
    have hw'_mem : ∀ x : Fin n, w'.getD x.val false = true ↔
        wMask.getD x.val false = true ∧ yMask.getD x.val false = false := fun x ↦ by
      dsimp only [w']
      rw [maskDiff_getD wMask yMask x.isLt, Bool.and_eq_true, Bool.not_eq_true']
    have hmaskOr_le : ∀ a b : List Bool,
        maskCount n (maskOr n a b) ≤ maskCount n a + maskCount n b := fun a b ↦
      maskCount_le_add_of_subset _ a b fun v hv ↦ by
        rw [maskOr_getD a b v.isLt, Bool.or_eq_true] at hv; exact hv
    have hlen_nodes' : nodes.length < nodes'.length := by
      simp only [nodes', List.length_append, List.length_cons]; omega
    have hnodes'_last : nodes'[nodes.length]'hlen_nodes' = (bag, par) := by
      simp only [nodes', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    have hfut_kids : ∀ k ∈ kids, (∀ i : Fin nodes'.length, ∀ v : Fin n,
        k.1.1.getD v.val false = true → nodes'[i].1.getD v.val false = false) ∧
        TDTaskInv n w r G true nodes' k := by
      intro k hk
      rw [List.mem_map] at hk
      obtain ⟨c, hc, rfl⟩ := hk
      obtain ⟨hc_len, hc_ne, hc_sub, hc_closed⟩ := hsc.1 c hc
      let sChild := if touchesMask n adj c s1 then
        maskOr n (maskOr n s1 srem) yMask
      else
        maskOr n (maskOr n s2 srem) yMask
      have hsChild_len : sChild.length = n := by
        dsimp only [sChild]; split_ifs <;> exact maskOr_length n _ _
      have hsChild_sub_bag : ∀ v : Fin n, sChild.getD v.val false = true →
          bag.getD v.val false = true := by
        intro v hv
        rw [hbag_mem v]
        dsimp only [sChild] at hv
        split_ifs at hv
        · rw [maskOr_getD _ yMask v.isLt, maskOr_getD s1 srem v.isLt,
            Bool.or_eq_true, Bool.or_eq_true] at hv
          rcases hv with (h1 | hr) | hy
          · exact Or.inl (hs1_sub v h1).1
          · exact Or.inl (hs_srem v hr)
          · exact Or.inr hy
        · rw [maskOr_getD _ yMask v.isLt, maskOr_getD s2 srem v.isLt,
            Bool.or_eq_true, Bool.or_eq_true] at hv
          rcases hv with (h2 | hr) | hy
          · exact Or.inl (hs2_sub v h2).1
          · exact Or.inl (hs_srem v hr)
          · exact Or.inr hy
      have hfut_c : ∀ i : Fin nodes'.length, ∀ v : Fin n,
          c.getD v.val false = true → nodes'[i].1.getD v.val false = false := by
        intro i v hcv
        have hcw := (hw'_mem v).mp (hc_sub v hcv)
        by_cases hi : i.val < nodes.length
        · have heq : nodes'[i] = nodes[i.val] := by simp [nodes', List.getElem_append_left hi]
          rw [heq]; exact hfut t (List.mem_append_right _ List.mem_cons_self) ⟨i.val, hi⟩ v hcw.1
        · have hi_eq : i.val = nodes.length := by
            have := i.isLt; simp [nodes'] at this; omega
          have heq : nodes'[i] = (bag, par) := by simp [nodes', hi_eq]
          rw [heq]
          change bag.getD v.val false = false
          have hv_ns : sMask.getD v.val false = false := by
            have := ht_disj v; rw [hcw.1] at this; simpa using this
          exact Bool.eq_false_of_not_eq_true fun h ↦ by
            rcases (hbag_mem v).mp h with hs | hy
            · rw [hs] at hv_ns; contradiction
            · rw [hy] at hcw; exact absurd hcw.2 (by decide)
      have hdisj_cb : ∀ v : Fin n, !(c.getD v.val false && sChild.getD v.val false) := by
        intro v
        by_cases hcv : c.getD v.val false = true
        · have hbw := hfut_c ⟨nodes.length, hlen_nodes'⟩ v hcv
          change nodes'[nodes.length].1.getD v.val false = false at hbw
          rw [hnodes'_last] at hbw
          have hsc_f : sChild.getD v.val false = false := Bool.eq_false_of_not_eq_true
            fun h ↦ by rw [hsChild_sub_bag v h] at hbw; contradiction
          rw [hsc_f, Bool.and_false, Bool.not_false]
        · have hcf : c.getD v.val false = false := Bool.eq_false_of_not_eq_true hcv
          rw [hcf, Bool.false_and, Bool.not_false]
      have hsChild_cnt : maskCount n sChild ≤ 3 * w + 3 := by
        dsimp only [sChild]
        split_ifs
        · have h1 := hmaskOr_le (maskOr n s1 srem) yMask
          have h2 := hmaskOr_le s1 srem
          omega
        · have h1 := hmaskOr_le (maskOr n s2 srem) yMask
          have h2 := hmaskOr_le s2 srem
          omega
      have hedge_c : ∀ u v : Fin n, c.getD u.val false = true → G.Adj u v →
          c.getD v.val false = true ∨ sChild.getD v.val false = true := by
        intro u v hcu huv
        have hcw := (hw'_mem u).mp (hc_sub u hcu)
        rcases ht_edge u v hcw.1 huv with hvw | hvs
        · by_cases hvy : yMask.getD v.val false = true
          · right; dsimp only [sChild]
            split_ifs <;> rw [maskOr_getD _ yMask v.isLt, hvy, Bool.or_true]
          · have hvy_f : yMask.getD v.val false = false := Bool.eq_false_of_not_eq_true hvy
            have hvw' : w'.getD v.val false = true := (hw'_mem v).mpr ⟨hvw, hvy_f⟩
            exact Or.inl (hc_closed u v hcu hvw' huv)
        · right
          rcases hs_part v hvs with hv1 | hv2 | hvr
          · have htouch : touchesMask n adj c s1 = true :=
              (touchesMask_iff G adj hadj c s1).mpr ⟨u, v, hcu, hv1, huv⟩
            dsimp only [sChild]
            simp only [htouch, ↓reduceIte]
            rw [maskOr_getD _ yMask v.isLt, maskOr_getD s1 srem v.isLt, hv1]
            simp
          · by_cases htouch : touchesMask n adj c s1 = true
            · exfalso
              obtain ⟨u₁, w₁, hcu1, hw1_s1, hu1w1⟩ :=
                (touchesMask_iff G adj hadj c s1).mp htouch
              obtain ⟨hu_w', hu1_w', ⟨q⟩⟩ := hspw.1 c hc u u₁ hcu hcu1
              let Ssep : Set (Fin n) := {i : Fin n |
                (wMask.getD i.val false || sMask.getD i.val false) = true ∧
                srem.getD i.val false = false ∧ yMask.getD i.val false = false}
              have hw'_sub : ∀ i : Fin n, w'.getD i.val false = true → i ∈ Ssep := by
                intro i hi
                have hi' := (hw'_mem i).mp hi
                have his : sMask.getD i.val false = false := by
                  have := ht_disj i; rw [hi'.1] at this; simpa using this
                have hir : srem.getD i.val false = false := Bool.eq_false_of_not_eq_true
                  fun h ↦ by rw [hs_srem i h] at his; contradiction
                exact ⟨by rw [hi'.1, Bool.true_or], hir, hi'.2⟩
              have hw1_mem : w₁ ∈ Ssep := by
                have hsm := (hs1_sub w₁ hw1_s1).1
                have hyf : yMask.getD w₁.val false = false := Bool.eq_false_of_not_eq_true
                  fun h ↦ by rw [(hy_sub w₁ h).2] at hsm; contradiction
                exact ⟨by rw [hsm, Bool.or_true], (hs1_sub w₁ hw1_s1).2.2, hyf⟩
              have hv_mem : v ∈ Ssep := by
                have hsm := (hs2_sub v hv2).1
                have hyf : yMask.getD v.val false = false := Bool.eq_false_of_not_eq_true
                  fun h ↦ by rw [(hy_sub v h).2] at hsm; contradiction
                exact ⟨by rw [hsm, Bool.or_true], (hs2_sub v hv2).2.2, hyf⟩
              let emb : G.induce {i : Fin n | w'.getD i.val false = true} →g G.induce Ssep :=
                ⟨fun x ↦ ⟨x.val, hw'_sub x.val x.2⟩, fun h ↦ h⟩
              have hreach_w1_v : (G.induce Ssep).Reachable ⟨w₁, hw1_mem⟩ ⟨v, hv_mem⟩ :=
                ⟨(Walk.cons (G := G.induce Ssep) (u := ⟨v, hv_mem⟩)
                  (v := ⟨u, hw'_sub u hu_w'⟩) (w := ⟨w₁, hw1_mem⟩) huv.symm
                  ((q.map emb).concat hu1w1)).reverse⟩
              exact hsep w₁ v hw1_mem hv_mem hw1_s1 hv2 hreach_w1_v
            · have htouch_f : touchesMask n adj c s1 = false :=
                Bool.eq_false_of_not_eq_true htouch
              dsimp only [sChild]
              simp only [htouch_f, Bool.false_eq_true, ↓reduceIte]
              rw [maskOr_getD _ yMask v.isLt, maskOr_getD s2 srem v.isLt, hv2]
              simp
          · dsimp only [sChild]
            split_ifs <;>
              · rw [maskOr_getD _ yMask v.isLt, maskOr_getD _ srem v.isLt, hvr]
                simp
      have hc_le : maskCount n c ≤ maskCount n wMask :=
        maskCount_sub_of_subset c wMask fun v hv ↦ ((hw'_mem v).mp (hc_sub v hv)).1
      have hpot_c : 2 * maskCount n c + (if maskCount n sChild = 3 * w + 3 then 1 else 0) +
          (r + 1) ≤ 2 * n + 1 := by
        change 2 * maskCount n wMask + (if maskCount n sMask = 3 * w + 3 then 1 else 0) +
          r ≤ 2 * n + 1 at ht_pot
        have hs_eq' : maskCount n sMask = 3 * w + 3 := hs_eq
        by_cases hy0 : maskCount n yMask = 0
        · have hsChild_lt : maskCount n sChild < 3 * w + 3 := by
            dsimp only [sChild]
            split_ifs
            · have h1 := hmaskOr_le (maskOr n s1 srem) yMask
              have h2 := hmaskOr_le s1 srem
              omega
            · have h1 := hmaskOr_le (maskOr n s2 srem) yMask
              have h2 := hmaskOr_le s2 srem
              omega
          split_ifs at ht_pot ⊢ <;> omega
        · have hc_lt : maskCount n c + 1 ≤ maskCount n wMask :=
            (Nat.add_le_add_right (maskCount_sub_of_subset c w' hc_sub) 1).trans
              (maskCount_maskDiff_lt_of_pos wMask yMask (fun v hv ↦ (hy_sub v hv).1) (by omega))
          split_ifs at ht_pot ⊢ <;> omega
      refine ⟨hfut_c, hc_len, hsChild_len, hc_ne, hdisj_cb, hsChild_cnt,
        fun hnil ↦ by simp [nodes'] at hnil, fun _ ↦ ⟨hlen_nodes', fun v hv ↦ by
          change nodes'[nodes.length].1.getD v.val false = true
          rw [hnodes'_last]; exact hsChild_sub_bag v hv⟩, hedge_c, hpot_c⟩
    refine ⟨Or.inr hnode_ok.1, by
        rw [List.length_append, List.length_cons, List.length_nil]
        rw [List.length_cons] at hlen_bound
        omega, hnode_ok.2.1, hnode_ok.2.2,
      fun v ↦ ?_, fun u v huv ↦ ?_, ?_, fun a ha ↦ ?_, fun a ha ↦ ?_,
      fun a ha ↦ (hfut_rem a ha).2⟩
    · rcases hvert v with ⟨i, hvi⟩ | ⟨a, ha, hva⟩
      · exact Or.inl ⟨⟨i.val, by
          rw [List.length_append, List.length_cons, List.length_nil]
          exact Nat.lt_succ_of_lt i.isLt⟩, by
          simpa [List.getElem_append_left i.isLt] using hvi⟩
      · rw [List.mem_append, List.mem_cons] at ha
        rcases ha with ha | (rfl | ha)
        · exact Or.inr ⟨a, List.mem_append_left _ (List.mem_append_left _ ha), hva⟩
        · by_cases hvy : yMask.getD v.val false = true
          · left; refine ⟨⟨nodes.length, hlen_nodes'⟩, ?_⟩
            change nodes'[nodes.length].1.getD v.val false = true
            rw [hnodes'_last, hbag_mem v]
            exact Or.inr hvy
          · have hvy_f : yMask.getD v.val false = false := Bool.eq_false_of_not_eq_true hvy
            have hvw' : w'.getD v.val false = true := (hw'_mem v).mpr ⟨hva, hvy_f⟩
            obtain ⟨c, hc, hcv⟩ := hsc.2.1 v hvw'
            exact Or.inr ⟨((c, if touchesMask n adj c s1 then
                maskOr n (maskOr n s1 srem) yMask
              else maskOr n (maskOr n s2 srem) yMask), myIdx),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)), hcv⟩
        · exact Or.inr ⟨a, List.mem_append_right _ ha, hva⟩
    · rcases hedge u v huv with ⟨i, hui, hvi⟩ | ⟨a, ha, hauv⟩
      · exact Or.inl ⟨⟨i.val, by
          rw [List.length_append, List.length_cons, List.length_nil]
          exact Nat.lt_succ_of_lt i.isLt⟩, by
          simpa [List.getElem_append_left i.isLt] using hui, by
          simpa [List.getElem_append_left i.isLt] using hvi⟩
      · rw [List.mem_append, List.mem_cons] at ha
        rcases ha with ha | (rfl | ha)
        · exact Or.inr ⟨a, List.mem_append_left _ (List.mem_append_left _ ha), hauv⟩
        · by_cases huw' : w'.getD u.val false = true
          · obtain ⟨c, hc, hcu⟩ := hsc.2.1 u huw'
            exact Or.inr ⟨((c, if touchesMask n adj c s1 then
                maskOr n (maskOr n s1 srem) yMask
              else maskOr n (maskOr n s2 srem) yMask), myIdx),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)),
              Or.inl hcu⟩
          · by_cases hvw' : w'.getD v.val false = true
            · obtain ⟨c, hc, hcv⟩ := hsc.2.1 v hvw'
              exact Or.inr ⟨((c, if touchesMask n adj c s1 then
                  maskOr n (maskOr n s1 srem) yMask
                else maskOr n (maskOr n s2 srem) yMask), myIdx),
                List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)),
                Or.inr hcv⟩
            · left
              refine ⟨⟨nodes.length, hlen_nodes'⟩, ?_, ?_⟩
              · change nodes'[nodes.length].1.getD u.val false = true
                rw [hnodes'_last, hbag_mem u]
                rcases hauv with huw | hvw
                · right; exact Bool.eq_true_of_not_eq_false fun hyf ↦
                    huw' ((hw'_mem u).mpr ⟨huw, hyf⟩)
                · rcases ht_edge v u hvw huv.symm with huw | hus
                  · right; exact Bool.eq_true_of_not_eq_false fun hyf ↦
                      huw' ((hw'_mem u).mpr ⟨huw, hyf⟩)
                  · exact Or.inl hus
              · change nodes'[nodes.length].1.getD v.val false = true
                rw [hnodes'_last, hbag_mem v]
                rcases hauv with huw | hvw
                · rcases ht_edge u v huw huv with hvw | hvs
                  · right; exact Bool.eq_true_of_not_eq_false fun hyf ↦
                      hvw' ((hw'_mem v).mpr ⟨hvw, hyf⟩)
                  · exact Or.inl hvs
                · right; exact Bool.eq_true_of_not_eq_false fun hyf ↦
                    hvw' ((hw'_mem v).mpr ⟨hvw, hyf⟩)
        · exact Or.inr ⟨a, List.mem_append_right _ ha, hauv⟩
    · simpa [List.append_assoc] using hpw_nkr
    · rw [List.mem_append, List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact (hfut_next a ha).1
      · exact (hfut_kids a ha).1
      · exact (hfut_rem a ha).1
    · rw [List.mem_append] at ha
      rcases ha with ha | ha
      · exact (hfut_next a ha).2
      · exact (hfut_kids a ha).2

private lemma tdExpandTask_step {n w r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (hTW : G.HasTreewidthLe w) {budget : ℕ} (hbudget : 3 ^ (3 * w + 3) ≤ budget)
    (nodes : List (List Bool × ℕ)) (next : List ((List Bool × List Bool) × ℕ))
    (t : (List Bool × List Bool) × ℕ) (remTail : List ((List Bool × List Bool) × ℕ))
    (hinv : TDInnerInv n w r G nodes next (t :: remTail)) :
    let st' := tdExpandTask n w adj budget (nodes, next) t
    TDInnerInv n w r G st'.1 st'.2 remTail := by
  by_cases hs_lt : maskCount n t.1.2 < 3 * w + 3
  · by_cases hun_le : maskCount n (maskOr n t.1.1 t.1.2) ≤ 4 * w + 4
    · simpa [tdExpandTask, hs_lt, hun_le] using
        tdExpandTask_step_case1a G nodes next remTail t hinv hun_le
    · simpa [tdExpandTask, hs_lt, hun_le] using
        tdExpandTask_step_case1b G adj hadj nodes next remTail t hinv hs_lt hun_le
  · exact tdExpandTask_step_case2 G adj hadj hTW hbudget nodes next remTail t hinv hs_lt

/-- Correctness and width bound (`≤ 4 * w + 3`) of `buildTD` on any non-empty graph `G` with
`G.HasTreewidthLe w` and unary `budget ≥ 3 ^ (3 * w + 3)`. -/
theorem buildTD_spec {n w : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (hTW : G.HasTreewidthLe w) {budget : ℕ} (hbudget : 3 ^ (3 * w + 3) ≤ budget) :
    let nodes := buildTD n w adj budget
    0 < nodes.length ∧
    nodes.length ≤ n * (2 * n + 2) ∧
    nodes[0]?.map Prod.snd = some 0 ∧
    (∀ i : Fin nodes.length, nodes[i].1.length = n ∧ (0 < i.val → nodes[i].2 < i.val)) ∧
    G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) (4 * w + 3) := by
  classical
  have hfold_inner : ∀ (r : ℕ) (rem : List ((List Bool × List Bool) × ℕ))
      (nodes : List (List Bool × ℕ)) (next : List ((List Bool × List Bool) × ℕ)),
      TDInnerInv n w r G nodes next rem →
      let st := rem.foldl (tdExpandTask n w adj budget) (nodes, next)
      TDInnerInv n w r G st.1 st.2 [] := by
    intro r rem
    induction rem with
    | nil => intro nodes next hi; exact hi
    | cons t remTail ih =>
      intro nodes next hi
      rw [List.foldl_cons]
      exact ih _ _ (tdExpandTask_step G adj hadj hTW hbudget nodes next t remTail hi)
  let TDInv (r : ℕ) (nodes : List (List Bool × ℕ))
      (rem : List ((List Bool × List Bool) × ℕ)) : Prop :=
    TDInnerInv n w r G nodes [] rem
  have hround : ∀ (r : ℕ) (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ)),
      TDInv r st.1 st.2 →
      TDInv (r + 1) (tdExpandRound n w adj budget st).1
        (tdExpandRound n w adj budget st).2 := by
    intro r ⟨nodes, rem⟩ htd
    dsimp only [tdExpandRound]
    obtain ⟨hroot, hlen_bound, hnd, hrun, hvert, hedge, hpw, hfut, hnext_inv, hrem_inv⟩ :=
      hfold_inner r rem nodes [] htd
    set res := rem.foldl (tdExpandTask n w adj budget) (nodes, [])
    rcases hroot with ⟨_, _, heq⟩ | hroot'
    · exact absurd heq (by simp)
    · have hpw_res : res.2.Pairwise fun a b ↦
          ∀ v : Fin n, !(a.1.1.getD v.val false && b.1.1.getD v.val false) := by
        simpa using hpw
      have hne_res : ∀ a ∈ res.2, ∃ v : Fin n, a.1.1.getD v.val false = true :=
        fun a ha ↦ (hnext_inv a ha).2.2.1
      have hres2_len : res.2.length ≤ n := pairwise_nonempty_length_le _ hne_res hpw_res
      refine ⟨Or.inr hroot', by simp only [List.length_nil] at hlen_bound; nlinarith, hnd, hrun,
        by simpa using hvert, by simpa using hedge, by simpa using hpw,
        fun a ha ↦ hfut a (by simpa using ha), fun _ h ↦ by simp at h, fun a ha ↦ hnext_inv a ha⟩
  have htd_init : TDInv 0 [] [((List.replicate n true, List.replicate n false), 0)] := by
    refine ⟨Or.inl ⟨rfl, rfl, rfl⟩,
      by simp only [List.length_nil, List.length_cons, zero_add, one_mul]; exact hn,
      fun i ↦ Fin.elim0 i,
      fun _ j ↦ Fin.elim0 j, fun v ↦ Or.inr ⟨_, List.mem_cons_self, by simp [v.isLt]⟩,
      fun u v _ ↦ Or.inr ⟨_, List.mem_cons_self, Or.inl (by simp [u.isLt])⟩,
      List.pairwise_singleton _ _, fun _ _ i ↦ Fin.elim0 i, fun _ h ↦ by simp at h,
      fun a ha ↦ ?_⟩
    rw [List.mem_singleton] at ha
    subst ha
    refine ⟨List.length_replicate, List.length_replicate, ⟨⟨0, hn⟩, by simp [hn]⟩,
      fun v ↦ by simp, by simp [maskCount_eq_fin_card],
      fun _ ↦ ⟨rfl, fun v ↦ by simp⟩, fun h ↦ by simp at h,
      fun u v _ _ ↦ Or.inl (by simp [v.isLt]), ?_⟩
    have hmc_w : maskCount n (List.replicate n true) ≤ n := by
      rw [maskCount_eq_fin_card]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have hmc_s : maskCount n (List.replicate n false) = 0 := by
      rw [maskCount_eq_fin_card]
      simp
    simp only [hmc_s, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> linarith [hmc_w]
  let st0 : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ) :=
    ([], [((List.replicate n true, List.replicate n false), 0)])
  have htd_range : ∀ k : ℕ,
      TDInv k ((List.range k).foldl (fun st _ ↦ tdExpandRound n w adj budget st) st0).1
        ((List.range k).foldl (fun st _ ↦ tdExpandRound n w adj budget st) st0).2 := by
    intro k
    induction k with
    | zero => simpa [st0] using htd_init
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hround k _ ih
  have hrem_nil : ∀ {r nodes rem}, 2 * n ≤ r → TDInv r nodes rem → rem = [] := by
    intro r nodes rem hr ⟨_, _, _, _, _, _, _, _, _, hrem⟩
    cases rem with
    | nil => rfl
    | cons a t =>
      have ha := hrem a List.mem_cons_self
      obtain ⟨_, _, ⟨v, hv⟩, _, _, _, _, _, hpot⟩ := ha
      have ha_pos : 0 < maskCount n a.1.1 := by
        rw [maskCount_eq_fin_card]
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hpot
      omega
  have htd_2n := htd_range (2 * n)
  set st2n := (List.range (2 * n)).foldl (fun st _ ↦ tdExpandRound n w adj budget st) st0
  have h2n_nil : st2n.2 = [] := hrem_nil le_rfl htd_2n
  have hround_nil : ∀ nodes', tdExpandRound n w adj budget (nodes', []) = (nodes', []) := by
    intro nodes'; simp [tdExpandRound]
  have heq_2n2 : (List.range (2 * n + 2)).foldl (fun st _ ↦ tdExpandRound n w adj budget st) st0 =
      st2n := by
    have hsplit : List.range (2 * n + 2) = List.range (2 * n) ++ [2 * n, 2 * n + 1] := by
      rw [List.range_succ, List.range_succ, List.append_assoc]; rfl
    rw [hsplit, List.foldl_append]
    change tdExpandRound n w adj budget (tdExpandRound n w adj budget st2n) = st2n
    have hst_eq : st2n = (st2n.1, []) := Prod.ext rfl h2n_nil
    conv_lhs => rw [hst_eq, hround_nil, hround_nil]
    exact hst_eq.symm
  have hn_ne0 : n ≠ 0 := Nat.ne_of_gt hn
  have hbuild_eq : buildTD n w adj budget = st2n.1 := by
    simp only [buildTD, hn_ne0, ↓reduceIte]
    exact congrArg Prod.fst heq_2n2
  obtain ⟨hroot, hlen_bound, hnd, hrun, hvert, hedge, _, _, _, _⟩ := htd_2n
  rw [h2n_nil] at hroot hlen_bound hvert hedge
  rcases hroot with ⟨_, _, heq⟩ | ⟨hne_nodes, h0_eq⟩
  · exact absurd heq (by simp)
  · have hlen_le : st2n.1.length ≤ n * (2 * n + 2) := by
      simp only [List.length_nil, Nat.add_zero] at hlen_bound
      nlinarith
    have h0_map : st2n.1[0]?.map Prod.snd = some 0 := by
      rw [List.getElem?_eq_getElem hne_nodes, Option.map_some, h0_eq hne_nodes]
    have hres : ∀ nodes : List (List Bool × ℕ), nodes = st2n.1 →
        0 < nodes.length ∧ nodes.length ≤ n * (2 * n + 2) ∧
        nodes[0]?.map Prod.snd = some 0 ∧
        (∀ i : Fin nodes.length,
          nodes[i].1.length = n ∧ (0 < i.val → nodes[i].2 < i.val)) ∧
        G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
          (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) (4 * w + 3) := by
      rintro _ rfl
      refine ⟨hne_nodes, hlen_le, h0_map,
        fun i ↦ ⟨(hnd i).1, (hnd i).2.2⟩,
        ParentTree.isTreeDecompositionOfWidthLe G st2n.1 hne_nodes (h0_eq hne_nodes)
          (fun i ↦ (hnd i).2.2) (fun i ↦ (hnd i).1) (fun i ↦ (hnd i).2.1)
          (fun v ↦ by simpa using hvert v) (fun u v huv ↦ by simpa using hedge u v huv) hrun⟩
    exact hres (buildTD n w adj budget) hbuild_eq

end BuildTD

/-- Equation lemma for `tdExpandTask`. -/
theorem tdExpandTask_def (n w : ℕ) (adj : List (List Bool)) (budget : ℕ)
    (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))
    (t : (List Bool × List Bool) × ℕ) :
    tdExpandTask n w adj budget st t =
      let nodes := st.1
      let next := st.2
      let wMask := t.1.1
      let sMask := t.1.2
      let par := t.2
      let myIdx := nodes.length
      if maskCount n sMask < 3 * w + 3 then
        let un := maskOr n wMask sMask
        if maskCount n un ≤ 4 * w + 4 then
          (nodes ++ [(un, par)], next)
        else
          let v₀ := firstTrue n wMask
          let bag := maskSetBit n sMask v₀
          let w' := maskClearBit n wMask v₀
          let comps := splitComps n adj w'
          let kids := comps.map fun c ↦ ((c, bag), myIdx)
          (nodes ++ [(bag, par)], (next ++ kids).take n)
      else
        match findBalancedSep n w adj wMask sMask budget with
        | none => (nodes ++ [(sMask, par)], next)
        | some ((s1, s2), (srem, yMask)) =>
          let bag := maskOr n sMask yMask
          let w' := maskDiff n wMask yMask
          let comps := splitComps n adj w'
          let kids := comps.map fun c ↦
            let sChild := if touchesMask n adj c s1 then
              maskOr n (maskOr n s1 srem) yMask
            else
              maskOr n (maskOr n s2 srem) yMask
            ((c, sChild), myIdx)
          (nodes ++ [(bag, par)], (next ++ kids).take n) := rfl

/-- Equation lemma for `buildTD`. -/
theorem buildTD_def (n w : ℕ) (adj : List (List Bool)) (budget : ℕ) :
    buildTD n w adj budget =
      if n = 0 then []
      else
        let w0 := List.replicate n true
        let s0 := List.replicate n false
        let st0 : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ) :=
          ([], [((w0, s0), 0)])
        ((List.range (2 * n + 2)).foldl (fun st _ ↦ tdExpandRound n w adj budget st) st0).1 :=
  rfl

end Papers.arxiv_2111_06267
