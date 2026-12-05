module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Xue Zhu, "Quasi-Stirling
   Polynomials on Multisets", arXiv:2106.04347, https://arxiv.org/abs/2106.04347, DOI:
   https://doi.org/10.1016/j.aam.2022.102415. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04347.PruferPairs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Enum

/-!
# Prüfer Bijection for Block Trees

Formalization of Lemma `\ref{lemtheta}`, Theorem `\ref{thBT}`, and Figure `\ref{theta}` from
Sherry H. F. Yan and Xue Zhu, "Quasi-Stirling Polynomials on Multisets" (`arXiv:2106.04347`,
`multis.tex` L355-360, L445-492). All declarations reside in `namespace Papers.arxiv_2106_04347`
under standard Lean axioms.
-/

namespace Papers.arxiv_2106_04347

public section

/-! ### 3. Tree Assembly (`ValidTreeCode n k m → BlockTree M m`) -/

private def evenLabel {n : ℕ} {k : ℕ → ℕ} : EvenVertex n k → ℕ
  | none => 0 | some ⟨i, _⟩ => i.val + 1

private def assembleEven {n : ℕ} (k : ℕ → ℕ) (P : Multiset (EvenVertex n k))
    (par : Fin n → EvenVertex n k) (blk : Fin n → ℕ) (rank : Fin n → ℕ)
    (hrank : IsAcyclic k par rank) (v : EvenVertex n k) (bound : ℕ)
    (hv : ∀ j : Fin n, par j = v → rank j < bound) : EvenBlockTree :=
  .node (evenLabel v) <| (List.range (P.count v)).map fun idx ↦
    let children := Finset.univ.filter fun r : Fin n ↦ par r = v ∧ blk r = idx + 1
    if children.Nonempty then some <| (children.sort (· ≤ ·)).attach.map fun ⟨r, hr⟩ ↦
      have _hrb : rank r < bound :=
        hv r (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).2.1
      (r.val + 1, List.ofFn fun j : Fin (k (r.val + 1) - 1) ↦
        assembleEven k P par blk rank hrank (some ⟨r, j⟩) (rank r)
          (fun r' hr' ↦ hrank r r' j hr'))
    else none
termination_by bound

private lemma assembleEven_label {n : ℕ} (k : ℕ → ℕ) (P : Multiset (EvenVertex n k))
    (par : Fin n → EvenVertex n k) (blk : Fin n → ℕ) (rank : Fin n → ℕ)
    (hrank : IsAcyclic k par rank) (v : EvenVertex n k) (bound : ℕ)
    (hv : ∀ j : Fin n, par j = v → rank j < bound) :
    (assembleEven k P par blk rank hrank v bound hv).label = evenLabel v := by
  rw [assembleEven, EvenBlockTree.label_node]

private lemma pairwise_lt_of_pairwise_le_nodup {α : Type*} [PartialOrder α] :
    ∀ {l : List α}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => .nil
  | _ :: _, hp, hnd => by
    rw [List.pairwise_cons] at hp ⊢; rw [List.nodup_cons] at hnd
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hp.1 b hb) fun h ↦ hnd.1 (h ▸ hb),
      pairwise_lt_of_pairwise_le_nodup hp.2 hnd.2⟩

private lemma pairwise_lt_sort_fin {n : ℕ} (s : Finset (Fin n)) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  pairwise_lt_of_pairwise_le_nodup (Finset.pairwise_sort s (· ≤ ·)) (Finset.sort_nodup s (· ≤ ·))

private lemma assembleEven_hasValidBlockLevels {n : ℕ} {k : ℕ → ℕ}
    (P : Multiset (EvenVertex n k)) (par : Fin n → EvenVertex n k) (blk : Fin n → ℕ)
    (rank : Fin n → ℕ) (hrank : IsAcyclic k par rank) (v : EvenVertex n k) (bound : ℕ)
    (hv : ∀ j : Fin n, par j = v → rank j < bound) :
    HasValidBlockLevels (multisetOfMultiplicity n k)
      (assembleEven k P par blk rank hrank v bound hv) := by
  induction bound using Nat.strong_induction_on generalizing v with
  | ind bound ih =>
    rw [assembleEven, hasValidBlockLevels_node]; rintro block hblock cs rfl
    obtain ⟨idx, _, hidx⟩ := List.mem_map.mp hblock; dsimp only at hidx
    split_ifs at hidx with hne; cases hidx
    set s := Finset.univ.filter fun r : Fin n ↦ par r = v ∧ blk r = idx + 1
    refine ⟨?_, ?_, fun p hp ↦ ?_⟩
    · simp only [ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff]
      intro h; have hc := congrArg List.length h
      rw [Finset.length_sort, List.length_nil, Finset.card_eq_zero] at hc; exact hne.ne_empty hc
    · rw [List.map_map]; change ((s.sort (· ≤ ·)).attach.map fun x ↦ x.1.val + 1).Pairwise (· < ·)
      rw [List.map_attach_eq_pmap]; dsimp only; rw [List.pmap_eq_map, List.pairwise_map]
      exact (pairwise_lt_sort_fin s).imp fun h ↦ Nat.succ_lt_succ h
    · obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp hp
      have hr_lt := hv r (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).2.1
      refine ⟨Nat.succ_pos _, ?_, fun e he ↦ ?_⟩
      · rw [List.length_ofFn, count_multisetOfMultiplicity,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.succ_pos _, r.isLt⟩ h]
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
        exact ⟨assembleEven_label k P par blk rank hrank (some ⟨r, j⟩) (rank r) _,
          ih (rank r) hr_lt (some ⟨r, j⟩) fun r' hr' ↦ hrank r r' j hr'⟩

private inductive ReachesVertex {n : ℕ} {k : ℕ → ℕ} (par : Fin n → EvenVertex n k)
    (v : EvenVertex n k) : Fin n → Prop where
  | direct {w : Fin n} : par w = v → ReachesVertex par v w
  | step {w i : Fin n} {j : Fin (k (i.val + 1) - 1)} :
      par w = some ⟨i, j⟩ → ReachesVertex par v i → ReachesVertex par v w

private noncomputable def descFinset {n : ℕ} {k : ℕ → ℕ} (par : Fin n → EvenVertex n k)
    (v : EvenVertex n k) : Finset (Fin n) := by
  classical exact Finset.univ.filter (ReachesVertex par v)

private lemma mem_descFinset {n : ℕ} {k : ℕ → ℕ} {par : Fin n → EvenVertex n k}
    {v : EvenVertex n k} {w : Fin n} : w ∈ descFinset par v ↔ ReachesVertex par v w := by
  classical simp [descFinset]

private lemma reachesVertex_none {n : ℕ} {k : ℕ → ℕ} {par : Fin n → EvenVertex n k}
    {rank : Fin n → ℕ} (hrank : IsAcyclic k par rank) (top : ℕ)
    (htop : ∀ i : Fin n, rank i < top) (w : Fin n) : ReachesVertex par none w := by
  cases hpw : par w with
  | none => exact .direct hpw
  | some x => rcases x with ⟨i, _⟩; exact .step hpw (reachesVertex_none hrank top htop i)
termination_by top - rank w
decreasing_by have := hrank i w _ hpw; have := htop i; omega

private lemma reachesVertex_lt {n : ℕ} {k : ℕ → ℕ} {par : Fin n → EvenVertex n k}
    {rank : Fin n → ℕ} (hrank : IsAcyclic k par rank) {r : Fin n} {jr : Fin (k (r.val + 1) - 1)}
    {w : Fin n} (hw : ReachesVertex par (some ⟨r, jr⟩) w) : rank w < rank r := by
  induction hw with
  | direct hpar => exact hrank r _ jr hpar
  | step hpw _ ih => exact lt_trans (hrank _ _ _ hpw) ih

private lemma not_reachesVertex_of_par_eq {n : ℕ} {k : ℕ → ℕ} {par : Fin n → EvenVertex n k}
    {rank : Fin n → ℕ} (hrank : IsAcyclic k par rank) {v : EvenVertex n k} {r₁ r₂ : Fin n}
    {jr : Fin (k (r₂.val + 1) - 1)} (h1 : par r₁ = v) (h2 : par r₂ = v) :
    ¬ ReachesVertex par (some ⟨r₂, jr⟩) r₁ := by
  intro hreach; cases hreach with
  | direct hpar =>
    have heq : v = some ⟨r₂, jr⟩ := h1.symm.trans hpar; subst heq
    exact lt_irrefl (rank r₂) (hrank r₂ r₂ jr h2)
  | @step _ i j hpw hri =>
    have heq : v = some ⟨i, j⟩ := h1.symm.trans hpw; subst heq
    have := reachesVertex_lt hrank hri; have := hrank i r₂ j h2; omega

private lemma reachesVertex_unique_child {n : ℕ} {k : ℕ → ℕ} {par : Fin n → EvenVertex n k}
    {rank : Fin n → ℕ} (hrank : IsAcyclic k par rank) {v : EvenVertex n k} {r₁ r₂ : Fin n}
    {j₁ : Fin (k (r₁.val + 1) - 1)} {j₂ : Fin (k (r₂.val + 1) - 1)}
    (hr₁ : par r₁ = v) (hr₂ : par r₂ = v) {w : Fin n}
    (hw₁ : ReachesVertex par (some ⟨r₁, j₁⟩) w) (hw₂ : ReachesVertex par (some ⟨r₂, j₂⟩) w) :
    (some ⟨r₁, j₁⟩ : EvenVertex n k) = some ⟨r₂, j₂⟩ := by
  induction hw₁ with
  | direct hpw₁ => cases hw₂ with
    | direct hpw₂ => exact hpw₁.symm.trans hpw₂
    | @step _ _ _ hpw₂ hrec₂ =>
      cases hpw₁.symm.trans hpw₂; exact absurd hrec₂ (not_reachesVertex_of_par_eq hrank hr₁ hr₂)
  | @step _ _ _ hpw₁ _ ih => cases hw₂ with
    | direct hpw₂ =>
      cases hpw₂.symm.trans hpw₁; rename_i hrec₁
      exact absurd hrec₁ (not_reachesVertex_of_par_eq hrank hr₂ hr₁)
    | @step _ _ _ hpw₂ hrec₂ => cases hpw₁.symm.trans hpw₂; exact ih hrec₂

private lemma reachesVertex_iff {n : ℕ} {k : ℕ → ℕ} {par : Fin n → EvenVertex n k}
    {v : EvenVertex n k} {w : Fin n} :
    ReachesVertex par v w ↔
      par w = v ∨ ∃ r j, par r = v ∧ ReachesVertex par (some ⟨r, j⟩) w := by
  constructor
  · intro hw; induction hw with
    | direct hpw => exact Or.inl hpw
    | @step _ i j hpw _ ih =>
      rcases ih with hpi | ⟨r, jr, hpr, hri⟩
      · exact Or.inr ⟨i, j, hpi, .direct hpw⟩
      · exact Or.inr ⟨r, jr, hpr, .step hpw hri⟩
  · rintro (hpw | ⟨r, j, hpr, hw⟩)
    · exact .direct hpw
    · induction hw with
      | direct hpw => exact .step hpw (.direct hpr)
      | step _ _ ih => exact .step ‹_› ih

private lemma sum_descFinset {n : ℕ} {k : ℕ → ℕ} {M : Type*} [AddCommMonoid M]
    (par : Fin n → EvenVertex n k) {rank : Fin n → ℕ} (hrank : IsAcyclic k par rank)
    (f : Fin n → M) (v : EvenVertex n k) :
    ∑ w ∈ descFinset par v, f w = ∑ r ∈ Finset.univ.filter (fun r ↦ par r = v),
      (f r + ∑ j : Fin (k (r.val + 1) - 1), ∑ w ∈ descFinset par (some ⟨r, j⟩), f w) := by
  set direct := Finset.univ.filter fun r : Fin n ↦ par r = v
  have hpart : descFinset par v = direct ∪ direct.biUnion fun r ↦
      Finset.univ.biUnion fun j : Fin (k (r.val + 1) - 1) ↦ descFinset par (some ⟨r, j⟩) := by
    ext w; simp only [mem_descFinset, direct, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_biUnion]; rw [reachesVertex_iff]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨r, j, hr, hw⟩ ↦ Or.inr ⟨r, hr, j, hw⟩,
      fun h ↦ h.elim Or.inl fun ⟨r, hr, j, hw⟩ ↦ Or.inr ⟨r, j, hr, hw⟩⟩
  have hdisj0 : Disjoint direct (direct.biUnion fun r ↦
      Finset.univ.biUnion fun j : Fin (k (r.val + 1) - 1) ↦ descFinset par (some ⟨r, j⟩)) := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    simp only [Finset.mem_biUnion, mem_descFinset, Finset.mem_univ, true_and] at hw₂
    obtain ⟨r, hr, _, hw₂⟩ := hw₂
    exact not_reachesVertex_of_par_eq hrank (Finset.mem_filter.mp hw₁).2
      (Finset.mem_filter.mp hr).2 hw₂
  have hdisj1 : Set.PairwiseDisjoint (direct : Set (Fin n)) fun r ↦
      Finset.univ.biUnion fun j : Fin (k (r.val + 1) - 1) ↦ descFinset par (some ⟨r, j⟩) := by
    intro r₁ hr₁ r₂ hr₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_biUnion, mem_descFinset, Finset.mem_univ, true_and] at hw₁ hw₂
    obtain ⟨_, hw₁⟩ := hw₁; obtain ⟨_, hw₂⟩ := hw₂
    cases reachesVertex_unique_child hrank (Finset.mem_filter.mp hr₁).2
      (Finset.mem_filter.mp hr₂).2 hw₁ hw₂; exact hne rfl
  rw [hpart, Finset.sum_union hdisj0, Finset.sum_biUnion hdisj1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ congrArg (f r + ·) ?_
  exact Finset.sum_biUnion fun _ _ _ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
    simp only [mem_descFinset] at hw₁ hw₂
    cases reachesVertex_unique_child hrank (Finset.mem_filter.mp hr).2
      (Finset.mem_filter.mp hr).2 hw₁ hw₂; exact hne rfl

private lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ c : ℕ, ((List.range c).map f).sum = ∑ idx ∈ Finset.range c, f idx
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      list_sum_map_range f c, Finset.sum_range_succ]

private lemma sum_range_filter_blk {n : ℕ} {k : ℕ → ℕ} {M : Type*} [AddCommMonoid M]
    (P : Multiset (EvenVertex n k)) (par : Fin n → EvenVertex n k) (blk : Fin n → ℕ)
    (hpos : ∀ i, 1 ≤ blk i) (hle : ∀ i, blk i ≤ P.count (par i))
    (v : EvenVertex n k) (g : Fin n → M) :
    (∑ idx ∈ Finset.range (P.count v),
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ par r = v ∧ blk r = idx + 1), g r) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ par r = v), g r := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (P.count v) : Set ℕ)
      (fun idx ↦ Finset.univ.filter fun r : Fin n ↦ par r = v ∧ blk r = idx + 1) := by
    intro a _ b _ _; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro r ha hb; simp only [Finset.mem_filter] at ha hb; omega
  rw [← Finset.sum_biUnion hdisj]; congr 1; ext r
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, _, hpar, _⟩ ↦ hpar, fun hpar ↦ ?_⟩
  have := hpos r; have := hle r; rw [hpar] at this; exact ⟨blk r - 1, by omega, hpar, by omega⟩

private lemma list_attach_map_congr {α β : Type*} {l : List α} {f : {a // a ∈ l} → β}
    {g : α → β} (h : ∀ x, f x = g x.1) : l.attach.map f = l.map g := by
  rw [List.map_congr_left fun x _ ↦ h x, List.map_attach_eq_pmap, List.pmap_eq_map]

private lemma sum_assembleEven_blocks {n : ℕ} {k : ℕ → ℕ} {M : Type*} [AddCommMonoid M]
    (P : Multiset (EvenVertex n k)) (par : Fin n → EvenVertex n k) (blk : Fin n → ℕ)
    (rank : Fin n → ℕ) (hrank : IsAcyclic k par rank) (v : EvenVertex n k) (bound : ℕ)
    (hv : ∀ j : Fin n, par j = v → rank j < bound) (g : ℕ × List EvenBlockTree → M)
    (h : Fin n → M)
    (hgh : ∀ r : Fin n, par r = v → g (r.val + 1, List.ofFn fun j : Fin (k (r.val + 1) - 1) ↦
      assembleEven k P par blk rank hrank (some ⟨r, j⟩) (rank r)
        (fun r' hr' ↦ hrank r r' j hr')) = h r) :
    ((assembleEven k P par blk rank hrank v bound hv).blocks.map
      (Option.elim · (0 : M) fun cs ↦ (cs.map g).sum)).sum =
      ∑ idx ∈ Finset.range (P.count v),
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ par r = v ∧ blk r = idx + 1), h r := by
  rw [assembleEven, EvenBlockTree.blocks_node, List.map_map, list_sum_map_range]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; dsimp only [Function.comp_def]; split_ifs with hne
  · simp only [Option.elim_some, List.map_map]; dsimp only [Function.comp_def]
    rw [list_attach_map_congr (g := fun r ↦ g (r.val + 1, List.ofFn fun j ↦
      assembleEven k P par blk rank hrank (some ⟨r, j⟩) (rank r)
        (fun r' hr' ↦ hrank r r' j hr'))) fun _ ↦ rfl,
      ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sum_eq_multiset_sum]
    exact Finset.sum_congr rfl fun r hr ↦ hgh r (Finset.mem_filter.mp hr).2.1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma assembleEven_evenLabelsMultiset {n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (P : Multiset (EvenVertex n k))
    (par : Fin n → EvenVertex n k) (blk : Fin n → ℕ) (hpos : ∀ i, 1 ≤ blk i)
    (hle : ∀ i, blk i ≤ P.count (par i)) (rank : Fin n → ℕ) (hrank : IsAcyclic k par rank)
    (v : EvenVertex n k) (bound : ℕ) (hv : ∀ j : Fin n, par j = v → rank j < bound) :
    (assembleEven k P par blk rank hrank v bound hv).evenLabelsMultiset =
      evenLabel v ::ₘ ∑ w ∈ descFinset par v,
        Multiset.replicate (k (w.val + 1)) (w.val + 1) := by
  induction bound using Nat.strong_induction_on generalizing v with
  | ind bound ih =>
    have hb := sum_assembleEven_blocks P par blk rank hrank v bound hv
      (fun p ↦ p.1 ::ₘ (p.2.map EvenBlockTree.evenLabelsMultiset).sum)
      (fun r ↦ Multiset.replicate (k (r.val + 1)) (r.val + 1) +
        ∑ j : Fin (k (r.val + 1) - 1), ∑ w ∈ descFinset par (some ⟨r, j⟩),
          Multiset.replicate (k (w.val + 1)) (w.val + 1)) fun r hr ↦ by
      have hsub : (∑ j : Fin (k (r.val + 1) - 1),
          (assembleEven k P par blk rank hrank (some ⟨r, j⟩) (rank r)
            (fun r' hr' ↦ hrank r r' j hr')).evenLabelsMultiset) =
          ∑ j : Fin (k (r.val + 1) - 1), ((r.val + 1) ::ₘ
            ∑ w ∈ descFinset par (some ⟨r, j⟩),
              Multiset.replicate (k (w.val + 1)) (w.val + 1)) :=
        Finset.sum_congr rfl fun j _ ↦
          ih (rank r) (hv r hr) (some ⟨r, j⟩) (fun r' hr' ↦ hrank r r' j hr')
      rw [List.map_ofFn, List.sum_ofFn, Function.comp_def]; dsimp only; rw [hsub]
      simp only [← Multiset.singleton_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      have hkr : 1 ≤ k (r.val + 1) := hk _ (Finset.mem_Icc.mpr ⟨by omega, r.isLt⟩)
      have hrep : ({r.val + 1} : Multiset ℕ) + (k (r.val + 1) - 1) • ({r.val + 1} : Multiset ℕ) =
          Multiset.replicate (k (r.val + 1)) (r.val + 1) := by
        rw [Multiset.nsmul_singleton, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; omega
      rw [← add_assoc, hrep]
    rw [assembleEven, EvenBlockTree.blocks_node] at hb
    rw [assembleEven, EvenBlockTree.evenLabelsMultiset_node]
    exact congrArg (evenLabel v ::ₘ ·)
      (hb.trans (by rw [sum_range_filter_blk P par blk hpos hle v, ← sum_descFinset par hrank]))

private noncomputable def assembleTree {n m : ℕ} (k : ℕ → ℕ) (c : ValidTreeCode n k m) :
    EvenBlockTree :=
  let rank := c.hacyc.choose
  assembleEven k c.P c.par c.blk rank c.hacyc.choose_spec none (Finset.univ.sup rank + 1)
    (fun j _ ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))

/-! ### 4. Code Extraction (`BlockTree M m → ValidTreeCode n k m`) and Round-Trips -/

private abbrev ValidLabels (n : ℕ) (k : ℕ → ℕ) (t : EvenBlockTree) : Prop :=
  ∀ x ∈ t.evenLabelsMultiset, x = 0 ∨ x ∈ multisetOfMultiplicity n k

private lemma list_attach_flatMap_congr {α β : Type*} {l : List α} {f : {a // a ∈ l} → List β}
    {g : α → List β} (h : ∀ x, f x = g x.1) : l.attach.flatMap f = l.flatMap g := by
  simp only [List.flatMap_def, list_attach_map_congr h]

private lemma list_map_zipIdx_fst {α β : Type*} (l : List α) (s : ℕ) (f : α → β) :
    ((l.zipIdx s).map fun x ↦ f x.1) = l.map f := by
  induction l generalizing s with | nil => rfl | cons _ _ ih => simp [List.zipIdx_cons, ih]

private lemma list_sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun x ↦ ((f x).map g).sum).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma list_coe_map_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → γ) :
    (((l.flatMap f).map g : List γ) : Multiset γ) =
      (l.map fun x ↦ (((f x).map g : List γ) : Multiset γ)).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [← Multiset.coe_add, ih]

private lemma list_le_sum_of_mem {α β : Type*} {f : α → Multiset β} {a : α} :
    ∀ {l : List α}, a ∈ l → f a ≤ (l.map f).sum
  | [], h => by simp at h
  | _ :: _, h => (List.mem_cons.mp h).elim (fun e ↦ e ▸ le_self_add)
    fun hm ↦ le_trans (list_le_sum_of_mem hm) le_add_self

private lemma mem_zipIdx_of_getElem {α : Type*} {l : List α} {s j : ℕ} (hj : j < l.length) :
    (l[j], s + j) ∈ l.zipIdx s := by
  have h := List.getElem_mem (show j < (l.zipIdx s).length by rw [List.length_zipIdx]; exact hj)
  rwa [List.getElem_zipIdx] at h

private lemma mem_of_mem_zipIdx {α : Type*} {x : α} {i : ℕ} {xs : List α} {k : ℕ}
    (h : (x, i) ∈ xs.zipIdx k) : x ∈ xs := by
  have hz := List.mem_zipIdx h; rw [hz.2.2]; exact List.getElem_mem (by omega)

private lemma sum_map_cons_multiset {α β : Type*} (l : List α) (f : α → β) (g : α → Multiset β) :
    (l.map fun x ↦ f x ::ₘ g x).sum = ((l.map f : List β) : Multiset β) + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.map_cons, List.sum_cons,
      ← Multiset.cons_coe]; simp only [← Multiset.singleton_add]; abel

private def evenChildVertex (n : ℕ) (k : ℕ → ℕ) (x j : ℕ) : EvenVertex n k :=
  if h : 1 ≤ x ∧ x ≤ n ∧ j < k x - 1 then
    some ⟨⟨x - 1, by omega⟩, ⟨j, by rw [Nat.sub_add_cancel h.1]; exact h.2.2⟩⟩
  else none

private lemma evenChildVertex_fin {n : ℕ} {k : ℕ → ℕ} (r : Fin n)
    (j : Fin (k (r.val + 1) - 1)) : evenChildVertex n k (r.val + 1) j.val = some ⟨r, j⟩ := by
  dsimp only [evenChildVertex]
  split_ifs with h <;> [exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)));
    exact absurd ⟨Nat.succ_pos _, r.isLt, j.isLt⟩ h]

private lemma evenChildVertex_eq_some_iff {n : ℕ} {k : ℕ → ℕ} {x j : ℕ}
    {r : Fin n} {jf : Fin (k (r.val + 1) - 1)} :
    evenChildVertex n k x j = some ⟨r, jf⟩ ↔ x = r.val + 1 ∧ j = jf.val :=
  ⟨fun h ↦ by
    dsimp only [evenChildVertex] at h; split_ifs at h with hx; have hs := Option.some.inj h
    have h1 : x - 1 = r.val :=
      congrArg (fun p : Σ i : Fin n, Fin (k (i.val + 1) - 1) ↦ p.1.val) hs
    have h2 : j = jf.val :=
      congrArg (fun p : Σ i : Fin n, Fin (k (i.val + 1) - 1) ↦ p.2.val) hs
    exact ⟨by omega, h2⟩,
   fun ⟨hx, hj⟩ ↦ hx ▸ hj ▸ evenChildVertex_fin r jf⟩

private lemma evenChildVertex_ne_none {n : ℕ} {k : ℕ → ℕ} {x j : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ n) (hj : j < k x - 1) : evenChildVertex n k x j ≠ none := by
  dsimp only [evenChildVertex]; split_ifs with h <;> [simp; exact absurd ⟨hx1, hx2, hj⟩ h]

private lemma evenLabel_evenChildVertex {n : ℕ} {k : ℕ → ℕ} {x j : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ n) (hj : j < k x - 1) :
    evenLabel (evenChildVertex n k x j) = x := by
  dsimp only [evenChildVertex]
  split_ifs with h <;> [exact (by dsimp only [evenLabel]; omega); exact absurd ⟨hx1, hx2, hj⟩ h]

private def extractEvenNodes (n : ℕ) (k : ℕ → ℕ) (v : EvenVertex n k) :
    EvenBlockTree → List (EvenVertex n k × EvenBlockTree)
  | .node l bs => (v, .node l bs) :: bs.attach.flatMap fun ⟨b, _hb⟩ ↦ match b with
    | none => [] | some cs => cs.attach.flatMap fun ⟨p, _hp⟩ ↦
      p.2.zipIdx.attach.flatMap fun ⟨(e, j), _he⟩ ↦
        extractEvenNodes n k (evenChildVertex n k p.1 j) e
termination_by t => sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem (mem_of_mem_zipIdx _he)
  have h2 := List.sizeOf_lt_of_mem _hp; have h3 := List.sizeOf_lt_of_mem _hb
  cases p; simp_all; omega

private lemma extractEvenNodes_node (n : ℕ) (k : ℕ → ℕ) (v : EvenVertex n k) (l : ℕ)
    (bs : List (Option (List (ℕ × List EvenBlockTree)))) :
    extractEvenNodes n k v (.node l bs) =
      (v, .node l bs) :: bs.flatMap (Option.elim · [] fun cs ↦
        cs.flatMap fun p ↦ p.2.zipIdx.flatMap fun (e, j) ↦
          extractEvenNodes n k (evenChildVertex n k p.1 j) e) := by
  rw [extractEvenNodes]; congr 1; refine list_attach_flatMap_congr fun ⟨b, _⟩ ↦ ?_
  cases b with | none => rfl | some _ =>
    exact list_attach_flatMap_congr fun ⟨_, _⟩ ↦ list_attach_flatMap_congr fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma extractEvenNodes_self (n : ℕ) (k : ℕ → ℕ) (v : EvenVertex n k)
    (t : EvenBlockTree) : (v, t) ∈ extractEvenNodes n k v t := by
  cases t; rw [extractEvenNodes_node]; exact List.mem_cons_self

private lemma evenBlockTree_eta (t : EvenBlockTree) : t = .node t.label t.blocks := by
  cases t; rw [EvenBlockTree.label_node, EvenBlockTree.blocks_node]

private def extractOdds (n : ℕ) (k : ℕ → ℕ) (v : EvenVertex n k) :
    EvenBlockTree → List (ℕ × EvenVertex n k × ℕ × ℕ)
  | .node l bs =>
    let rk := (EvenBlockTree.node l bs).evenLabelsMultiset.card
    (bs.zipIdx 1).attach.flatMap fun ⟨(b, idx), _hb⟩ ↦ match b with
      | none => [] | some cs => cs.attach.flatMap fun ⟨p, _hp⟩ ↦
        (p.1, v, idx, rk) :: p.2.zipIdx.attach.flatMap fun ⟨(e, j), _he⟩ ↦
          extractOdds n k (evenChildVertex n k p.1 j) e
termination_by t => sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem (mem_of_mem_zipIdx _he)
  have h2 := List.sizeOf_lt_of_mem _hp; have h3 := List.sizeOf_lt_of_mem (mem_of_mem_zipIdx _hb)
  cases p; simp_all; omega

private lemma extractOdds_node (n : ℕ) (k : ℕ → ℕ) (v : EvenVertex n k) (l : ℕ)
    (bs : List (Option (List (ℕ × List EvenBlockTree)))) :
    extractOdds n k v (.node l bs) =
      (bs.zipIdx 1).flatMap fun (b, idx) ↦ Option.elim b [] fun cs ↦
        cs.flatMap fun p ↦ (p.1, v, idx, (EvenBlockTree.node l bs).evenLabelsMultiset.card) ::
          p.2.zipIdx.flatMap fun (e, j) ↦ extractOdds n k (evenChildVertex n k p.1 j) e := by
  rw [extractOdds]; refine list_attach_flatMap_congr fun ⟨⟨b, _⟩, _⟩ ↦ ?_
  cases b with | none => rfl | some _ =>
    exact list_attach_flatMap_congr fun ⟨_, _⟩ ↦
      congrArg (_ :: ·) (list_attach_flatMap_congr fun ⟨⟨_, _⟩, _⟩ ↦ rfl)

private def extractP (n : ℕ) (k : ℕ → ℕ) (v : EvenVertex n k) (t : EvenBlockTree) :
    Multiset (EvenVertex n k) :=
  ((extractEvenNodes n k v t).map fun q ↦ Multiset.replicate q.2.blocks.length q.1).sum

private lemma extractP_node (n : ℕ) (k : ℕ → ℕ) (v : EvenVertex n k) (l : ℕ)
    (bs : List (Option (List (ℕ × List EvenBlockTree)))) :
    extractP n k v (.node l bs) = Multiset.replicate bs.length v +
      (bs.map (Option.elim · (0 : Multiset _) fun cs ↦ (cs.map fun p ↦
        (p.2.zipIdx.map fun (e, j) ↦
          extractP n k (evenChildVertex n k p.1 j) e).sum).sum)).sum := by
  rw [extractP, extractEvenNodes_node, List.map_cons, List.sum_cons, EvenBlockTree.blocks_node,
    list_sum_map_flatMap]
  congr 1; refine congrArg List.sum (List.map_congr_left fun b _ ↦ ?_)
  cases b with | none => simp | some _ => simp only [Option.elim_some, list_sum_map_flatMap]; rfl

private lemma card_extractP (n : ℕ) (k : ℕ → ℕ) (v : EvenVertex n k) (t : EvenBlockTree) :
    (extractP n k v t).card = t.blockCount := by
  induction t using EvenBlockTree.ind generalizing v with
  | node l bs ih =>
    have hsum : ∀ xs : List (Multiset (EvenVertex n k)),
        xs.sum.card = (xs.map Multiset.card).sum := fun xs ↦ by
      induction xs with | nil => simp | cons _ _ h => simp [h]
    rw [extractP_node, EvenBlockTree.blockCount_node, Multiset.card_add, Multiset.card_replicate,
      hsum, List.map_map]
    congr 1; refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
    cases b with | none => simp | some cs =>
      simp only [Option.elim_some, Function.comp_def, hsum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
      have heq : (p.2.zipIdx.map fun x ↦ (extractP n k (evenChildVertex n k p.1 x.2) x.1).card) =
          p.2.zipIdx.map fun x ↦ x.1.blockCount :=
        List.map_congr_left fun ⟨e, j⟩ he ↦ ih cs hb p hp e (mem_of_mem_zipIdx he) _
      rw [heq, list_map_zipIdx_fst]

private lemma block_le_evenLabels {l : ℕ} {bs : List (Option (List (ℕ × List EvenBlockTree)))}
    {cs : List (ℕ × List EvenBlockTree)} {p : ℕ × List EvenBlockTree}
    (hb : some cs ∈ bs) (hp : p ∈ cs) : p.1 ::ₘ (p.2.map EvenBlockTree.evenLabelsMultiset).sum ≤
      ((EvenBlockTree.node l bs).evenLabelsMultiset) := by
  rw [EvenBlockTree.evenLabelsMultiset_node]
  exact le_trans (le_trans (list_le_sum_of_mem hp
    (f := fun q : ℕ × List EvenBlockTree ↦ q.1 ::ₘ (q.2.map EvenBlockTree.evenLabelsMultiset).sum))
    (list_le_sum_of_mem hb (f := fun b : Option (List (ℕ × List EvenBlockTree)) ↦
      Option.elim b (0 : Multiset ℕ) fun ds ↦ (ds.map fun q ↦
        q.1 ::ₘ (q.2.map EvenBlockTree.evenLabelsMultiset).sum).sum)))
    (Multiset.le_cons_self _ _)

private lemma evenLabels_sub_of_mem {l : ℕ} {bs : List (Option (List (ℕ × List EvenBlockTree)))}
    {cs : List (ℕ × List EvenBlockTree)} {p : ℕ × List EvenBlockTree} {e : EvenBlockTree}
    (hb : some cs ∈ bs) (hp : p ∈ cs) (he : e ∈ p.2) :
    e.evenLabelsMultiset ≤ (EvenBlockTree.node l bs).evenLabelsMultiset ∧
      e.evenLabelsMultiset.card < (EvenBlockTree.node l bs).evenLabelsMultiset.card := by
  rw [EvenBlockTree.evenLabelsMultiset_node]
  let g : ℕ × List EvenBlockTree → Multiset ℕ := fun q ↦
    q.1 ::ₘ (q.2.map EvenBlockTree.evenLabelsMultiset).sum
  let f : Option (List (ℕ × List EvenBlockTree)) → Multiset ℕ :=
    fun b ↦ b.elim (0 : Multiset ℕ) fun ds ↦ (ds.map g).sum
  have hle : e.evenLabelsMultiset ≤ (bs.map f).sum :=
    le_trans (list_le_sum_of_mem he) <| le_trans (Multiset.le_cons_self _ _) <|
      le_trans (list_le_sum_of_mem hp (f := g))
        (by simpa [f] using list_le_sum_of_mem hb (f := f))
  exact ⟨le_trans hle (Multiset.le_cons_self _ _),
    by rw [Multiset.card_cons]; exact Nat.lt_succ_of_le (Multiset.card_le_card hle)⟩

private lemma valid_odd_child {n : ℕ} {k : ℕ → ℕ} {l : ℕ}
    {bs : List (Option (List (ℕ × List EvenBlockTree)))}
    {cs : List (ℕ × List EvenBlockTree)} {p : ℕ × List EvenBlockTree}
    (ht : HasValidBlockLevels (multisetOfMultiplicity n k) (.node l bs))
    (hmem : ValidLabels n k (.node l bs)) (hb : some cs ∈ bs) (hp : p ∈ cs) :
    1 ≤ p.1 ∧ p.1 ≤ n ∧ p.2.length = k p.1 - 1 ∧
      ∀ e ∈ p.2, e.label = p.1 ∧ HasValidBlockLevels (multisetOfMultiplicity n k) e ∧
        ValidLabels n k e := by
  rw [hasValidBlockLevels_node] at ht
  obtain ⟨_, _, hcs⟩ := ht (some cs) hb cs rfl; obtain ⟨_, hplen, hpe⟩ := hcs p hp
  have hp_mem := (hmem p.1 (Multiset.mem_of_le (block_le_evenLabels (l := l) hb hp)
    (Multiset.mem_cons_self _ _))).resolve_left (by omega)
  obtain ⟨hx1, hx2, _⟩ := (mem_multisetOfMultiplicity n k p.1).mp hp_mem
  have hkp : (multisetOfMultiplicity n k).count p.1 = k p.1 := by
    rw [count_multisetOfMultiplicity, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx1, hx2⟩ h]
  refine ⟨hx1, hx2, hkp ▸ hplen, fun e he ↦ ⟨(hpe e he).1, (hpe e he).2, fun x hx ↦
    hmem x (Multiset.mem_of_le (evenLabels_sub_of_mem (l := l) hb hp he).1 hx)⟩⟩

private lemma extractOdds_mem_props {n : ℕ} {k : ℕ → ℕ} :
    ∀ (t : EvenBlockTree) (v : EvenVertex n k),
    HasValidBlockLevels (multisetOfMultiplicity n k) t → ValidLabels n k t →
    ∀ q ∈ extractOdds n k v t,
      1 ≤ q.1 ∧ q.1 ≤ n ∧ 1 ≤ q.2.2.1 ∧ q.2.2.2 ≤ t.evenLabelsMultiset.card ∧
        q.2.2.1 ≤ (extractP n k v t).count q.2.1 ∧
        (q.2.1 = v ∨ ∃ q' ∈ extractOdds n k v t, ∃ j,
          q.2.1 = evenChildVertex n k q'.1 j ∧ q.2.2.2 < q'.2.2.2) := by
  intro t; induction t using EvenBlockTree.ind with
  | node l bs ih =>
    intro v ht hmem q hq; rw [extractOdds_node, List.mem_flatMap] at hq
    obtain ⟨⟨b, idx⟩, hbi, hqb⟩ := hq
    have hzb := List.mem_zipIdx hbi; have hb_mem := mem_of_mem_zipIdx hbi
    cases b with | none => simp at hqb | some cs =>
      simp only [Option.elim_some, List.mem_flatMap] at hqb; obtain ⟨p, hp, hqp⟩ := hqb
      obtain ⟨hx1, hx2, _, hpe⟩ := valid_odd_child ht hmem hb_mem hp
      rcases List.mem_cons.mp hqp with rfl | hqsub
      · refine ⟨hx1, hx2, hzb.1, le_rfl, ?_, Or.inl rfl⟩
        rw [extractP_node, Multiset.count_add, Multiset.count_replicate,
          ite_eq_left_iff.mpr (by simp)]; dsimp only; omega
      · obtain ⟨⟨e, j⟩, hej, hqe⟩ := List.mem_flatMap.mp hqsub
        dsimp only at hqe; have he_mem := mem_of_mem_zipIdx hej
        have he_lt := (evenLabels_sub_of_mem (l := l) hb_mem hp he_mem).2
        have hrec := ih cs hb_mem p hp e he_mem (evenChildVertex n k p.1 j)
          (hpe e he_mem).2.1 (hpe e he_mem).2.2 q hqe
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, le_trans hrec.2.2.2.1 he_lt.le, ?_, Or.inr ?_⟩
        · have hleP : extractP n k (evenChildVertex n k p.1 j) e ≤
              extractP n k v (.node l bs) := by
            rw [extractP_node]
            exact le_trans (le_trans (le_trans (list_le_sum_of_mem hej
              (f := fun x : EvenBlockTree × ℕ ↦ extractP n k (evenChildVertex n k p.1 x.2) x.1))
              (list_le_sum_of_mem hp (f := fun q : ℕ × List EvenBlockTree ↦ (q.2.zipIdx.map
                fun x ↦ extractP n k (evenChildVertex n k q.1 x.2) x.1).sum)))
              (list_le_sum_of_mem hb_mem (f := fun b : Option (List (ℕ × List EvenBlockTree)) ↦
                Option.elim b (0 : Multiset _) fun ds ↦ (ds.map fun q ↦ (q.2.zipIdx.map
                  fun x ↦ extractP n k (evenChildVertex n k q.1 x.2) x.1).sum).sum))) le_add_self
          exact le_trans hrec.2.2.2.2.1 (Multiset.count_le_of_le q.2.1 hleP)
        · rcases hrec.2.2.2.2.2 with hpar | ⟨q', hq', j', hj', hlt⟩
          · refine ⟨(p.1, v, idx, (EvenBlockTree.node l bs).evenLabelsMultiset.card), ?_,
              j, hpar, lt_of_le_of_lt hrec.2.2.2.1 he_lt⟩
            rw [extractOdds_node, List.mem_flatMap]
            exact ⟨(some cs, idx), hbi, List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self⟩⟩
          · refine ⟨q', ?_, j', hj', hlt⟩; rw [extractOdds_node, List.mem_flatMap]
            exact ⟨(some cs, idx), hbi, List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨(e, j), hej, by dsimp only; exact hq'⟩)⟩⟩

private lemma sum_map_extractOdds_node {n : ℕ} {k : ℕ → ℕ} {M : Type*} [AddCommMonoid M]
    (v : EvenVertex n k) (l : ℕ) (bs : List (Option (List (ℕ × List EvenBlockTree))))
    (g : ℕ × EvenVertex n k × ℕ × ℕ → M)
    (hg : ∀ x v₁ i₁ r₁ v₂ i₂ r₂, g (x, v₁, i₁, r₁) = g (x, v₂, i₂, r₂)) :
    ((extractOdds n k v (.node l bs)).map g).sum =
      (bs.map fun b ↦ Option.elim b (0 : M) fun cs ↦ (cs.map fun p ↦ g (p.1, v, 0, 0) +
        (p.2.zipIdx.map fun x ↦
          ((extractOdds n k (evenChildVertex n k p.1 x.2) x.1).map g).sum).sum).sum).sum := by
  rw [extractOdds_node, list_sum_map_flatMap]
  let rhs : Option (List (ℕ × List EvenBlockTree)) → M := fun b ↦
    Option.elim b (0 : M) fun cs ↦ (cs.map fun p ↦ g (p.1, v, 0, 0) +
      (p.2.zipIdx.map fun x ↦
        ((extractOdds n k (evenChildVertex n k p.1 x.2) x.1).map g).sum).sum).sum
  have hmap : ((bs.zipIdx 1).map fun x ↦ ((Option.elim x.1 [] fun cs ↦ cs.flatMap fun p ↦
      (p.1, v, x.2, (EvenBlockTree.node l bs).evenLabelsMultiset.card) :: p.2.zipIdx.flatMap
        fun y ↦ extractOdds n k (evenChildVertex n k p.1 y.2) y.1).map g).sum) =
      (bs.zipIdx 1).map fun x ↦ rhs x.1 :=
    List.map_congr_left fun ⟨b, idx⟩ _ ↦ by
      cases b with | none => simp [rhs] | some cs =>
        simp only [rhs, Option.elim_some, list_sum_map_flatMap]
        congr 1; refine List.map_congr_left fun p _ ↦ ?_
        rw [List.map_cons, List.sum_cons, hg p.1 v idx _ v 0 0, list_sum_map_flatMap]
  rw [hmap]; exact congrArg List.sum (list_map_zipIdx_fst bs 1 rhs)

private lemma evenLabelsMultiset_eq_extractOdds {n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) : ∀ (t : EvenBlockTree) (v : EvenVertex n k),
    HasValidBlockLevels (multisetOfMultiplicity n k) t → ValidLabels n k t →
    t.evenLabelsMultiset = t.label ::ₘ
      ((extractOdds n k v t).map fun q ↦ Multiset.replicate (k q.1) q.1).sum := by
  intro t; induction t using EvenBlockTree.ind with
  | node l bs ih =>
    intro v ht hmem
    rw [EvenBlockTree.evenLabelsMultiset_node, EvenBlockTree.label_node,
      sum_map_extractOdds_node v l bs _ fun _ _ _ _ _ _ _ ↦ rfl]
    congr 1; refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
    cases b with | none => simp | some cs =>
      simp only [Option.elim_some]; refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
      obtain ⟨hx1, hx2, hplen, hpe⟩ := valid_odd_child ht hmem hb hp
      have hkp1 := hk p.1 (Finset.mem_Icc.mpr ⟨hx1, hx2⟩)
      have h1 : p.2.map EvenBlockTree.evenLabelsMultiset = p.2.zipIdx.map fun x ↦
          p.1 ::ₘ ((extractOdds n k (evenChildVertex n k p.1 x.2) x.1).map fun q ↦
            Multiset.replicate (k q.1) q.1).sum := by
        rw [← list_map_zipIdx_fst p.2 0 EvenBlockTree.evenLabelsMultiset]
        refine List.map_congr_left fun ⟨e, j⟩ he ↦ ?_
        have hm := mem_of_mem_zipIdx he
        have hih := ih cs hb p hp e hm (evenChildVertex n k p.1 j) (hpe e hm).2.1 (hpe e hm).2.2
        rwa [(hpe e hm).1] at hih
      rw [h1, sum_map_cons_multiset, List.map_const', List.length_zipIdx, hplen,
        Multiset.coe_replicate, ← Multiset.cons_add]
      have hrep : p.1 ::ₘ Multiset.replicate (k p.1 - 1) p.1 =
          Multiset.replicate (k p.1) p.1 := by
        rw [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
        congr 1; omega
      rw [hrep]

private lemma extractEvenNodes_fst_eq {n : ℕ} {k : ℕ → ℕ} :
    ∀ (t : EvenBlockTree) (v : EvenVertex n k),
    HasValidBlockLevels (multisetOfMultiplicity n k) t → ValidLabels n k t →
    ((extractEvenNodes n k v t).map Prod.fst : Multiset (EvenVertex n k)) =
      v ::ₘ ((extractOdds n k v t).map fun q ↦ ((List.ofFn fun j : Fin (k q.1 - 1) ↦
        evenChildVertex n k q.1 j.val : List _) : Multiset (EvenVertex n k))).sum := by
  intro t; induction t using EvenBlockTree.ind with
  | node l bs ih =>
    intro v ht hmem
    rw [extractEvenNodes_node, List.map_cons, ← Multiset.cons_coe, list_coe_map_flatMap,
      sum_map_extractOdds_node v l bs _ fun _ _ _ _ _ _ _ ↦ rfl]
    congr 1; refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
    cases b with | none => simp | some cs =>
      simp only [Option.elim_some, list_coe_map_flatMap]
      refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
      obtain ⟨_, _, hplen, hpe⟩ := valid_odd_child ht hmem hb hp
      have hsub : (p.2.zipIdx.map fun x ↦
          (((extractEvenNodes n k (evenChildVertex n k p.1 x.2) x.1).map Prod.fst :
            List _) : Multiset _)) =
          p.2.zipIdx.map fun x ↦ evenChildVertex n k p.1 x.2 ::ₘ ((extractOdds n k
            (evenChildVertex n k p.1 x.2) x.1).map fun q ↦ ((List.ofFn fun j : Fin (k q.1 - 1) ↦
              evenChildVertex n k q.1 j.val : List _) : Multiset _)).sum :=
        List.map_congr_left fun ⟨e, j⟩ he ↦ ih cs hb p hp e (mem_of_mem_zipIdx he) _
          (hpe e (mem_of_mem_zipIdx he)).2.1 (hpe e (mem_of_mem_zipIdx he)).2.2
      have hof : (p.2.zipIdx.map fun x ↦ evenChildVertex n k p.1 x.2) =
          List.ofFn fun j : Fin (k p.1 - 1) ↦ evenChildVertex n k p.1 j.val :=
        List.ext_getElem (by simp [hplen]) fun i hi _ ↦ by
          rw [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn]
      rw [hsub, sum_map_cons_multiset, hof]

private lemma count_sum_replicate_mul {α : Type*} (l : List (ℕ × α)) (f : ℕ → ℕ) (x : ℕ) :
    ((l.map fun q ↦ Multiset.replicate (f q.1) q.1).sum).count x =
      (l.map Prod.fst).count x * f x := by
  induction l with | nil => simp | cons a _ ih =>
    rw [List.map_cons, List.sum_cons, Multiset.count_add, Multiset.count_replicate, ih,
      List.map_cons, List.count_cons]
    by_cases h : a.1 = x <;> [(subst h; simp [add_mul, add_comm]); simp [h, beq_false_of_ne h]]

private lemma extractOdds_fst_eq_Icc {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (t : BlockTree (multisetOfMultiplicity n k) m) :
    ((extractOdds n k none t.1).map Prod.fst : Multiset ℕ) = (Finset.Icc 1 n).val := by
  have ht := isBlockTree_iff.mp t.2
  have hmem : ValidLabels n k t.1 := fun _ hx ↦ Multiset.mem_cons.mp (ht.2.2.1 ▸ hx)
  have hev := evenLabelsMultiset_eq_extractOdds hk t.1 none ht.2.2.2.2 hmem
  rw [ht.2.2.1, ht.2.1] at hev; have hms := (Multiset.cons_inj_right 0).mp hev
  refine Multiset.ext.mpr fun x ↦ ?_
  have hcnt := congrArg (Multiset.count x) hms
  rw [count_multisetOfMultiplicity, count_sum_replicate_mul] at hcnt
  by_cases hx : 1 ≤ x ∧ x ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hcnt
    have hkx := hk x (Finset.mem_Icc.mpr hx)
    have hfst : ((extractOdds n k none t.1).map Prod.fst).count x = 1 := by nlinarith
    rw [Multiset.coe_count, hfst,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup (Finset.mem_Icc.mpr hx)]
  · have hnot : x ∉ (extractOdds n k none t.1).map Prod.fst := fun hm ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      exact hx ⟨(extractOdds_mem_props t.1 none ht.2.2.2.2 hmem q hq).1,
        (extractOdds_mem_props t.1 none ht.2.2.2.2 hmem q hq).2.1⟩
    rw [Multiset.coe_count, List.count_eq_zero.mpr hnot,
      Multiset.count_eq_zero.mpr (by simp [hx])]

private lemma extractEvenNodes_fst_eq_univ {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (t : BlockTree (multisetOfMultiplicity n k) m) :
    ((extractEvenNodes n k none t.1).map Prod.fst : Multiset (EvenVertex n k)) =
      (Finset.univ : Finset (EvenVertex n k)).val := by
  have ht := isBlockTree_iff.mp t.2
  have hmem : ValidLabels n k t.1 := fun _ hx ↦ Multiset.mem_cons.mp (ht.2.2.1 ▸ hx)
  have h1 := extractEvenNodes_fst_eq t.1 none ht.2.2.2.2 hmem
  let g : ℕ → Multiset (EvenVertex n k) := fun x ↦
    ((List.ofFn fun j : Fin (k x - 1) ↦ evenChildVertex n k x j.val : List _) :
      Multiset (EvenVertex n k))
  have h2 : ((extractOdds n k none t.1).map fun q ↦ g q.1).sum = ∑ x ∈ Finset.Icc 1 n, g x := by
    change ((extractOdds n k none t.1).map (g ∘ Prod.fst)).sum = _
    rw [← List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe,
      extractOdds_fst_eq_Icc hk t, Finset.sum_eq_multiset_sum]
  rw [h2] at h1; rw [h1]; refine Multiset.ext.mpr fun v ↦ ?_
  rw [Multiset.count_cons, Multiset.count_sum', Multiset.count_eq_one_of_mem
    (Finset.univ : Finset (EvenVertex n k)).nodup (Finset.mem_univ v)]
  cases v with
  | none =>
    simp only [↓reduceIte, g, Multiset.coe_count, List.count_ofFn]
    have hz : ∑ x ∈ Finset.Icc 1 n, (Finset.univ.filter fun j : Fin (k x - 1) ↦
        evenChildVertex n k x j.val = none).card = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun j _ ↦ evenChildVertex_ne_none (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2
          j.isLt)
    rw [hz]
  | some p =>
    rcases p with ⟨r, jr⟩
    simp only [g, Multiset.coe_count, List.count_ofFn, Option.some_ne_none, ↓reduceIte]
    rw [Finset.sum_eq_single (r.val + 1)]
    · have hfilt : (Finset.univ.filter fun j : Fin (k (r.val + 1) - 1) ↦
          evenChildVertex n k (r.val + 1) j.val = some ⟨r, jr⟩) = {jr} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          evenChildVertex_eq_some_iff]
        exact ⟨fun h ↦ Fin.ext h, fun h ↦ h ▸ rfl⟩
      rw [hfilt, Finset.card_singleton]
    · intro _ _ hx; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h ↦
        hx (evenChildVertex_eq_some_iff.mp h).1)
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩) hnot

private lemma eq_of_mem_of_nodup_map {α β : Type*} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | _ :: _, hnd, _, _, hx, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (hxy ▸ List.mem_map_of_mem hy') hnd.1
    · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx') hnd.1
    · exact eq_of_mem_of_nodup_map hnd.2 hx' hy' hxy

private def lookupOdd {n : ℕ} {k : ℕ → ℕ}
    (odds : List (ℕ × EvenVertex n k × ℕ × ℕ)) (x : ℕ) : EvenVertex n k × ℕ × ℕ :=
  (odds.find? fun q ↦ q.1 == x).elim (none, 1, 0) Prod.snd

private lemma lookupOdd_eq_of_mem {n : ℕ} {k : ℕ → ℕ}
    {odds : List (ℕ × EvenVertex n k × ℕ × ℕ)} (hnd : (odds.map Prod.fst).Nodup)
    {q : ℕ × EvenVertex n k × ℕ × ℕ} (hq : q ∈ odds) : lookupOdd odds q.1 = q.2 := by
  have hsome : (odds.find? fun y ↦ y.1 == q.1).isSome :=
    List.find?_isSome.mpr ⟨q, hq, beq_self_eq_true q.1⟩
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hsome
  have hbeq := @List.find?_some _ (fun y : ℕ × EvenVertex n k × ℕ × ℕ ↦ y.1 == q.1) q' odds hq'
  have heq := eq_of_mem_of_nodup_map hnd (List.mem_of_find?_eq_some hq') hq (beq_iff_eq.mp hbeq)
  dsimp only [lookupOdd]; rw [hq', heq]; rfl

private lemma nodup_extractOdds_fst {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (t : BlockTree (multisetOfMultiplicity n k) m) :
    ((extractOdds n k none t.1).map Prod.fst).Nodup := by
  rw [← Multiset.coe_nodup, extractOdds_fst_eq_Icc hk t]; exact (Finset.Icc 1 n).nodup

private lemma nodup_extractEvenNodes_fst {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (t : BlockTree (multisetOfMultiplicity n k) m) :
    ((extractEvenNodes n k none t.1).map Prod.fst).Nodup := by
  rw [← Multiset.coe_nodup, extractEvenNodes_fst_eq_univ hk t]
  exact (Finset.univ : Finset (EvenVertex n k)).nodup

private lemma extractCode_lookup {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i)
    (t : BlockTree (multisetOfMultiplicity n k) m) (i : Fin n) :
    ∃ q ∈ extractOdds n k none t.1, q.1 = i.val + 1 ∧
      lookupOdd (extractOdds n k none t.1) (i.val + 1) = q.2 := by
  obtain ⟨q, hq, hq1⟩ := List.mem_map.mp (by
    rw [← Multiset.mem_coe, extractOdds_fst_eq_Icc hk t]
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.isLt⟩)
  exact ⟨q, hq, hq1, by simpa [hq1] using lookupOdd_eq_of_mem (nodup_extractOdds_fst hk t) hq⟩

private def extractCode {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i)
    (t : BlockTree (multisetOfMultiplicity n k) m) : ValidTreeCode n k m :=
  let odds := extractOdds n k none t.1
  let ht := isBlockTree_iff.mp t.2
  let hmem : ValidLabels n k t.1 := fun _ hx ↦ Multiset.mem_cons.mp (ht.2.2.1 ▸ hx)
  let hprops := extractOdds_mem_props t.1 none ht.2.2.2.2 hmem
  { P := extractP n k none t.1, hP := by rw [card_extractP, ht.2.2.2.1]
    par := fun i ↦ (lookupOdd odds (i.val + 1)).1
    blk := fun i ↦ (lookupOdd odds (i.val + 1)).2.1
    hpar_mem := fun i ↦ by
      obtain ⟨q, hq, _, hl⟩ := extractCode_lookup hk t i
      have hpos : 1 ≤ (extractP n k none t.1).count q.2.1 :=
        le_trans (hprops q hq).2.2.1 (hprops q hq).2.2.2.2.1
      rw [hl, ← Multiset.count_pos]; omega
    hblk_pos := fun i ↦ by
      obtain ⟨q, hq, _, hl⟩ := extractCode_lookup hk t i; rw [hl]; exact (hprops q hq).2.2.1
    hblk_le := fun i ↦ by
      obtain ⟨q, hq, _, hl⟩ := extractCode_lookup hk t i; rw [hl]; exact (hprops q hq).2.2.2.2.1
    hacyc := ⟨fun i ↦ (lookupOdd odds (i.val + 1)).2.2, fun i j _ hpar ↦ by
      obtain ⟨qi, hqi, hqi1, hli⟩ := extractCode_lookup hk t i
      obtain ⟨qj, hqj, _, hlj⟩ := extractCode_lookup hk t j
      dsimp only at hpar ⊢; rw [hlj] at hpar; rw [hli, hlj]
      rcases (hprops qj hqj).2.2.2.2.2 with hnone | ⟨q', hq', _, hpar', hlt⟩
      · rw [hnone] at hpar; cases hpar
      · rw [hpar] at hpar'
        have hx : q'.1 = i.val + 1 := (evenChildVertex_eq_some_iff.mp hpar'.symm).1
        exact (eq_of_mem_of_nodup_map (nodup_extractOdds_fst hk t)
          hq' hqi (hx.trans hqi1.symm)) ▸ hlt⟩ }

private lemma extractEvenNodes_mem_props {n : ℕ} {k : ℕ → ℕ} :
    ∀ (t : EvenBlockTree) (v : EvenVertex n k),
    HasValidBlockLevels (multisetOfMultiplicity n k) t → ValidLabels n k t →
    t.label = evenLabel v → ∀ w u, (w, u) ∈ extractEvenNodes n k v t →
      u.label = evenLabel w ∧ HasValidBlockLevels (multisetOfMultiplicity n k) u ∧
        ValidLabels n k u := by
  intro t; induction t using EvenBlockTree.ind with
  | node l bs ih =>
    intro v ht hmem hlab w u hwu; rw [extractEvenNodes_node, List.mem_cons] at hwu
    rcases hwu with h0 | htail
    · cases h0; exact ⟨hlab, ht, hmem⟩
    · obtain ⟨b, hb, hbu⟩ := List.mem_flatMap.mp htail; cases b with
      | none => simp at hbu | some cs =>
        simp only [Option.elim_some, List.mem_flatMap] at hbu
        obtain ⟨p, hp, ⟨e, j⟩, hej, heu⟩ := hbu
        obtain ⟨hx1, hx2, _, hpe⟩ := valid_odd_child ht hmem hb hp
        have hze := List.mem_zipIdx hej; have he_mem := mem_of_mem_zipIdx hej
        exact ih cs hb p hp e he_mem (evenChildVertex n k p.1 j) (hpe e he_mem).2.1
          (hpe e he_mem).2.2
          ((hpe e he_mem).1.trans (evenLabel_evenChildVertex hx1 hx2 (by omega)).symm) w u heu

private lemma extractEvenNodes_sub_of_mem {n : ℕ} {k : ℕ → ℕ} {v : EvenVertex n k} {l : ℕ}
    {bs : List (Option (List (ℕ × List EvenBlockTree)))} {cs : List (ℕ × List EvenBlockTree)}
    {p : ℕ × List EvenBlockTree} {e : EvenBlockTree} {j : ℕ} {q : EvenVertex n k × EvenBlockTree}
    (hb : some cs ∈ bs) (hp : p ∈ cs) (hej : (e, j) ∈ p.2.zipIdx)
    (hq : q ∈ extractEvenNodes n k (evenChildVertex n k p.1 j) e) :
    q ∈ extractEvenNodes n k v (.node l bs) := by
  rw [extractEvenNodes_node, List.mem_cons]
  exact Or.inr (List.mem_flatMap.mpr ⟨some cs, hb,
    List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨(e, j), hej, hq⟩⟩⟩)

private lemma extractEvenNodes_trans {n : ℕ} {k : ℕ → ℕ} :
    ∀ {t : EvenBlockTree} {v w : EvenVertex n k} {u : EvenBlockTree}
      {q : EvenVertex n k × EvenBlockTree},
    (w, u) ∈ extractEvenNodes n k v t → q ∈ extractEvenNodes n k w u →
    q ∈ extractEvenNodes n k v t := by
  intro t; induction t using EvenBlockTree.ind with
  | node l bs ih =>
    intro v w u q hwu hq; rw [extractEvenNodes_node, List.mem_cons] at hwu
    rcases hwu with h0 | htail
    · cases h0; exact hq
    · obtain ⟨b, hb, hbu⟩ := List.mem_flatMap.mp htail; cases b with
      | none => simp at hbu | some cs =>
        simp only [Option.elim_some, List.mem_flatMap] at hbu
        obtain ⟨p, hp, ⟨e, j⟩, hej, heu⟩ := hbu
        exact extractEvenNodes_sub_of_mem hb hp hej
          (ih cs hb p hp e (mem_of_mem_zipIdx hej) heu hq)

private lemma extractOdds_sub_of_mem {n : ℕ} {k : ℕ → ℕ} {v : EvenVertex n k} {l : ℕ}
    {bs : List (Option (List (ℕ × List EvenBlockTree)))} {idx : ℕ}
    {cs : List (ℕ × List EvenBlockTree)} {p : ℕ × List EvenBlockTree}
    {e : EvenBlockTree} {j : ℕ} {q : ℕ × EvenVertex n k × ℕ × ℕ}
    (hbi : (some cs, idx) ∈ bs.zipIdx 1) (hp : p ∈ cs) (hej : (e, j) ∈ p.2.zipIdx)
    (hq : q ∈ extractOdds n k (evenChildVertex n k p.1 j) e) :
    q ∈ extractOdds n k v (.node l bs) := by
  rw [extractOdds_node, List.mem_flatMap]
  exact ⟨(some cs, idx), hbi, List.mem_flatMap.mpr ⟨p, hp,
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(e, j), hej, hq⟩)⟩⟩

private lemma mem_extractOdds_iff {n : ℕ} {k : ℕ → ℕ} :
    ∀ (t : EvenBlockTree) (v : EvenVertex n k) (x : ℕ) (w : EvenVertex n k) (idx1 : ℕ),
    (∃ rk, (x, w, idx1, rk) ∈ extractOdds n k v t) ↔
      ∃ l bs, (w, EvenBlockTree.node l bs) ∈ extractEvenNodes n k v t ∧
        1 ≤ idx1 ∧ ∃ cs, bs[idx1 - 1]? = some (some cs) ∧ ∃ es, (x, es) ∈ cs := by
  intro t; induction t using EvenBlockTree.ind with
  | node l' bs' ih =>
    intro v x w idx1; constructor
    · rintro ⟨rk, hq⟩; rw [extractOdds_node, List.mem_flatMap] at hq
      obtain ⟨⟨b, idx⟩, hbi, hqb⟩ := hq
      have hzb := List.mem_zipIdx hbi; have hb_mem := mem_of_mem_zipIdx hbi
      cases b with | none => simp at hqb | some cs =>
        simp only [Option.elim_some, List.mem_flatMap] at hqb; obtain ⟨p, hp, hqp⟩ := hqb
        rcases List.mem_cons.mp hqp with h0 | hqsub
        · cases h0; exact ⟨l', bs', extractEvenNodes_self _ _ _ _, hzb.1, cs,
            by rw [List.getElem?_eq_getElem (by omega), ← hzb.2.2], p.2, hp⟩
        · obtain ⟨⟨e, j⟩, hej, hqe⟩ := List.mem_flatMap.mp hqsub
          obtain ⟨l, bs, hwu, h1, cs', hget, es, hes⟩ :=
            (ih cs hb_mem p hp e (mem_of_mem_zipIdx hej) _ x w idx1).mp ⟨rk, hqe⟩
          exact ⟨l, bs, extractEvenNodes_sub_of_mem hb_mem hp hej hwu, h1, cs', hget, es, hes⟩
    · rintro ⟨l, bs, hwu, h1, cs, hget, es, hes⟩
      rw [extractEvenNodes_node, List.mem_cons] at hwu
      rcases hwu with h0 | htail
      · cases h0
        have hlt : idx1 - 1 < bs'.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
        rw [List.getElem?_eq_getElem hlt] at hget
        have hbi : (some cs, idx1) ∈ bs'.zipIdx 1 := by
          have := mem_zipIdx_of_getElem (s := 1) (l := bs') hlt
          rwa [Option.some.inj hget, show 1 + (idx1 - 1) = idx1 by omega] at this
        refine ⟨(EvenBlockTree.node l' bs').evenLabelsMultiset.card, ?_⟩
        rw [extractOdds_node, List.mem_flatMap]
        exact ⟨(some cs, idx1), hbi, List.mem_flatMap.mpr ⟨(x, es), hes, List.mem_cons_self⟩⟩
      · obtain ⟨b, hb, hbu⟩ := List.mem_flatMap.mp htail; cases b with
        | none => simp at hbu | some cs' =>
          simp only [Option.elim_some, List.mem_flatMap] at hbu
          obtain ⟨p, hp, ⟨e, j⟩, hej, heu⟩ := hbu
          obtain ⟨rk, hrk⟩ := (ih cs' hb p hp e (mem_of_mem_zipIdx hej) _ x w idx1).mpr
            ⟨l, bs, heu, h1, cs, hget, es, hes⟩
          obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hb
          have hzi := mem_zipIdx_of_getElem (s := 1) hi; rw [hi_eq] at hzi
          exact ⟨rk, extractOdds_sub_of_mem hzi hp hej hrk⟩

private lemma count_extractP_eq_of_mem {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (t : BlockTree (multisetOfMultiplicity n k) m)
    {v : EvenVertex n k} {s : EvenBlockTree} (hvs : (v, s) ∈ extractEvenNodes n k none t.1) :
    (extractP n k none t.1).count v = s.blocks.length := by
  have hcnt : ∀ l : List (EvenVertex n k × EvenBlockTree),
      ((l.map fun q ↦ Multiset.replicate q.2.blocks.length q.1).sum).count v =
        (l.map fun q ↦ if q.1 = v then q.2.blocks.length else 0).sum := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [Multiset.count_replicate, ih, eq_comm]
  have aux : ∀ {l : List (EvenVertex n k × EvenBlockTree)}, (l.map Prod.fst).Nodup →
      (v, s) ∈ l → (l.map fun q ↦ if q.1 = v then q.2.blocks.length else 0).sum =
        s.blocks.length := by
    intro l hnd hmem; induction l with | nil => contradiction | cons a l ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hm
      · simp only [↓reduceIte]
        rw [List.sum_eq_zero_iff.mpr fun _ hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (List.mem_map.mpr ⟨q, hq, heq⟩) hnd.1,
          add_zero]
      · have hne : a.1 ≠ v := fun heq ↦ hnd.1 (List.mem_map.mpr ⟨(v, s), hm, heq.symm⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]; exact ih hnd.2 hm
  rw [extractP, hcnt]; exact aux (nodup_extractEvenNodes_fst hk t) hvs

private lemma assembleTree_extractCode {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i)
    (t : BlockTree (multisetOfMultiplicity n k) m) : assembleTree k (extractCode hk t) = t.1 := by
  set c := extractCode hk t; set rank := c.hacyc.choose
  set hrank := c.hacyc.choose_spec; set top := Finset.univ.sup rank + 1
  have ht := isBlockTree_iff.mp t.2
  have hmem_t : ValidLabels n k t.1 := fun _ hx ↦ Multiset.mem_cons.mp (ht.2.2.1 ▸ hx)
  have hnd_nodes := nodup_extractEvenNodes_fst hk t; have hnd_odds := nodup_extractOdds_fst hk t
  have hsub : ∀ (s : EvenBlockTree) (v : EvenVertex n k) (bound : ℕ)
      (hv : ∀ j : Fin n, c.par j = v → rank j < bound),
      (v, s) ∈ extractEvenNodes n k none t.1 →
      assembleEven k c.P c.par c.blk rank hrank v bound hv = s := by
    intro s; induction s using EvenBlockTree.ind with
    | node l bs ih =>
      intro v bound hv hvs
      have hprops := extractEvenNodes_mem_props t.1 none ht.2.2.2.2 hmem_t ht.2.1 v (.node l bs)
        hvs
      have hval := hprops.2.1; rw [hasValidBlockLevels_node] at hval
      have hPcnt : c.P.count v = bs.length := by
        change (extractP n k none t.1).count v = bs.length
        rw [count_extractP_eq_of_mem hk t hvs, EvenBlockTree.blocks_node]
      rw [EvenBlockTree.label_node] at hprops; rw [assembleEven, ← hprops.1]; congr 1
      refine List.ext_getElem (by simp [hPcnt]) fun idx hidx1 hidx2 ↦ ?_
      rw [List.length_map, List.length_range, hPcnt] at hidx1
      rw [List.getElem_map, List.getElem_range]
      set children := Finset.univ.filter fun r : Fin n ↦ c.par r = v ∧ c.blk r = idx + 1
      have hmem_ch : ∀ r : Fin n, r ∈ children ↔
          ∃ cs, bs[idx] = some cs ∧ ∃ es, (r.val + 1, es) ∈ cs := fun r ↦ by
        simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · rintro ⟨hpar, hblk⟩; obtain ⟨q, hq, hq1, hl⟩ := extractCode_lookup hk t r
          have hqpar : q.2.1 = v := (congrArg Prod.fst hl).symm.trans hpar
          have hqblk : q.2.2.1 = idx + 1 := (congrArg (Prod.fst ∘ Prod.snd) hl).symm.trans hblk
          have hmem_o : (r.val + 1, v, idx + 1, q.2.2.2) ∈ extractOdds n k none t.1 := by
            rcases q with ⟨_, _, _, _⟩; dsimp only at hq1 hqpar hqblk; subst hq1 hqpar hqblk
            exact hq
          obtain ⟨_, _, hvs', _, cs, hget, es, hes⟩ :=
            (mem_extractOdds_iff t.1 none (r.val + 1) v (idx + 1)).mp ⟨q.2.2.2, hmem_o⟩
          cases (Prod.mk.inj (eq_of_mem_of_nodup_map hnd_nodes hvs' hvs rfl)).2
          rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hidx1] at hget
          exact ⟨cs, Option.some.inj hget, es, hes⟩
        · rintro ⟨cs, hcs, es, hes⟩
          obtain ⟨_, hrk⟩ := (mem_extractOdds_iff t.1 none (r.val + 1) v (idx + 1)).mpr
            ⟨l, bs, hvs, Nat.succ_pos _, cs,
              by rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hidx1, hcs], es, hes⟩
          have hl := lookupOdd_eq_of_mem hnd_odds hrk; dsimp only at hl
          exact ⟨by change (lookupOdd (extractOdds n k none t.1) (r.val + 1)).1 = v; rw [hl],
            by change (lookupOdd (extractOdds n k none t.1) (r.val + 1)).2.1 = idx + 1; rw [hl]⟩
      dsimp only; cases hbs : bs[idx] with
      | none =>
        exact ite_eq_right_iff.mpr fun ⟨r, hr⟩ ↦ by
          obtain ⟨_, hcs, _⟩ := (hmem_ch r).mp hr; rw [hbs] at hcs; cases hcs
      | some cs =>
        have hcs_mem : some cs ∈ bs := hbs ▸ List.getElem_mem hidx1
        obtain ⟨hne, hpw, _⟩ := hval (some cs) hcs_mem cs rfl
        have hp_valid : ∀ p ∈ cs, 1 ≤ p.1 ∧ p.1 ≤ n ∧ p.2.length = k p.1 - 1 := fun p hp ↦
          let h := valid_odd_child hprops.2.1 hprops.2.2 hcs_mem hp; ⟨h.1, h.2.1, h.2.2.1⟩
        have hch_ne : children.Nonempty := by
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil cs hne; obtain ⟨_, _, _⟩ := hp_valid p hp
          exact ⟨⟨p.1 - 1, by omega⟩, (hmem_ch ⟨p.1 - 1, by omega⟩).mpr
            ⟨cs, hbs, p.2, by simpa [show p.1 - 1 + 1 = p.1 by omega] using hp⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hch_ne h]; congr 1
        rw [list_attach_map_congr (g := fun r : Fin n ↦
          (r.val + 1, List.ofFn fun j : Fin (k (r.val + 1) - 1) ↦
            assembleEven k c.P c.par c.blk rank hrank (some ⟨r, j⟩) (rank r)
              (fun r' hr' ↦ hrank r r' j hr'))) fun _ ↦ rfl]
        have hfst : ((children.sort (· ≤ ·)).map fun r : Fin n ↦ r.val + 1) =
            cs.map Prod.fst := by
          refine List.Pairwise.eq_of_mem_iff
            (List.pairwise_map.mpr ((pairwise_lt_sort_fin children).imp fun h ↦
              Nat.succ_lt_succ h)) hpw fun x ↦ ?_
          simp only [List.mem_map, Finset.mem_sort]; constructor
          · rintro ⟨r, hr, rfl⟩; obtain ⟨_, hcs', es, hes⟩ := (hmem_ch r).mp hr
            rw [hbs] at hcs'; cases hcs'; exact ⟨(r.val + 1, es), hes, rfl⟩
          · rintro ⟨p, hp, rfl⟩; obtain ⟨_, _, _⟩ := hp_valid p hp
            exact ⟨⟨p.1 - 1, by omega⟩, (hmem_ch ⟨p.1 - 1, by omega⟩).mpr
              ⟨cs, hbs, p.2, by simpa [show p.1 - 1 + 1 = p.1 by omega] using hp⟩,
              by dsimp; omega⟩
        have hlen : (children.sort (· ≤ ·)).length = cs.length := by
          simpa using congrArg List.length hfst
        refine List.ext_getElem (by simpa using hlen) fun i hi1 hi2 ↦ ?_
        rw [List.length_map] at hi1; rw [List.getElem_map]
        set r := (children.sort (· ≤ ·))[i]; set p := cs[i]; have hp_mem := List.getElem_mem hi2
        have hget := congrArg (fun l : List ℕ ↦ l[i]?) hfst
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi1,
          List.getElem?_eq_getElem hi2] at hget
        have hr_eq : r.val + 1 = p.1 := Option.some.inj hget
        refine Prod.ext hr_eq (List.ext_getElem (by simp [hr_eq, (hp_valid p hp_mem).2.2])
          fun j hj1 hj2 ↦ ?_)
        rw [List.length_ofFn] at hj1; rw [List.getElem_ofFn]
        have hev : evenChildVertex n k p.1 j = some ⟨r, ⟨j, hj1⟩⟩ :=
          hr_eq ▸ evenChildVertex_fin r ⟨j, hj1⟩
        have hchild_mem : (some ⟨r, ⟨j, hj1⟩⟩, p.2[j]) ∈ extractEvenNodes n k none t.1 := by
          refine extractEvenNodes_trans hvs (extractEvenNodes_sub_of_mem hcs_mem hp_mem
            (mem_zipIdx_of_getElem (s := 0) hj2) ?_)
          rw [zero_add, hev]; exact extractEvenNodes_self _ _ _ _
        exact ih cs hcs_mem p hp_mem p.2[j] (List.getElem_mem hj2) (some ⟨r, ⟨j, hj1⟩⟩)
          (rank r) (fun r' hr' ↦ hrank r r' ⟨j, hj1⟩ hr') hchild_mem
  exact hsub t.1 none top _ (extractEvenNodes_self _ _ _ _)

private lemma descFinset_none_univ {n m : ℕ} {k : ℕ → ℕ} (c : ValidTreeCode n k m) :
    descFinset c.par none = Finset.univ := by
  let rank := c.hacyc.choose
  ext w; simp [mem_descFinset, reachesVertex_none c.hacyc.choose_spec
    (Finset.univ.sup rank + 1) (fun i ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))) w]

private lemma extractP_assembleEven {n m : ℕ} {k : ℕ → ℕ} (c : ValidTreeCode n k m)
    (rank : Fin n → ℕ) (hrank : IsAcyclic k c.par rank) (v : EvenVertex n k) (bound : ℕ)
    (hv : ∀ j : Fin n, c.par j = v → rank j < bound) :
    extractP n k v (assembleEven k c.P c.par c.blk rank hrank v bound hv) =
      Multiset.replicate (c.P.count v) v + ∑ w ∈ descFinset c.par v,
        ∑ j : Fin (k (w.val + 1) - 1),
          Multiset.replicate (c.P.count (some ⟨w, j⟩)) (some ⟨w, j⟩) := by
  induction bound using Nat.strong_induction_on generalizing v with
  | ind bound ih =>
    have hb := sum_assembleEven_blocks c.P c.par c.blk rank hrank v bound hv
      (fun p ↦ (p.2.zipIdx.map fun x ↦ extractP n k (evenChildVertex n k p.1 x.2) x.1).sum)
      (fun r ↦ ∑ j : Fin (k (r.val + 1) - 1),
          Multiset.replicate (c.P.count (some ⟨r, j⟩)) (some ⟨r, j⟩) +
        ∑ j : Fin (k (r.val + 1) - 1), ∑ w ∈ descFinset c.par (some ⟨r, j⟩),
          ∑ j' : Fin (k (w.val + 1) - 1),
            Multiset.replicate (c.P.count (some ⟨w, j'⟩)) (some ⟨w, j'⟩)) fun r hr ↦ by
      have heq : (List.ofFn fun j : Fin (k (r.val + 1) - 1) ↦
          assembleEven k c.P c.par c.blk rank hrank (some ⟨r, j⟩) (rank r)
            (fun r' hr' ↦ hrank r r' j hr')).zipIdx =
          List.ofFn fun j : Fin (k (r.val + 1) - 1) ↦
            (assembleEven k c.P c.par c.blk rank hrank (some ⟨r, j⟩) (rank r)
              (fun r' hr' ↦ hrank r r' j hr'), j.val) :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          simp only [List.length_zipIdx, List.length_ofFn] at hi
          rw [List.getElem_zipIdx, List.getElem_ofFn, List.getElem_ofFn, zero_add]
      rw [heq, List.map_ofFn, List.sum_ofFn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Function.comp_def]; rw [evenChildVertex_fin]
      exact ih (rank r) (hv r hr) (some ⟨r, j⟩) fun r' hr' ↦ hrank r r' j hr'
    rw [assembleEven, EvenBlockTree.blocks_node] at hb
    rw [assembleEven, extractP_node, List.length_map, List.length_range]
    congr 1; rw [hb, sum_range_filter_blk c.P c.par c.blk c.hblk_pos c.hblk_le v,
      ← sum_descFinset c.par hrank]

private lemma extractP_assembleTree {n m : ℕ} {k : ℕ → ℕ} (c : ValidTreeCode n k m) :
    extractP n k none (assembleTree k c) = c.P := by
  change extractP n k none (assembleEven k c.P c.par c.blk _ c.hacyc.choose_spec none _ _) = c.P
  rw [extractP_assembleEven, descFinset_none_univ]; refine Multiset.ext.mpr fun u ↦ ?_
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_sum']
  cases u with
  | none =>
    simp only [↓reduceIte]; rw [Finset.sum_eq_zero, add_zero]; intro _ _; rw [Multiset.count_sum']
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [Multiset.count_replicate, ite_eq_right_iff.mpr (by simp)]
  | some p =>
    rcases p with ⟨w₀, j₀⟩
    rw [ite_eq_right_iff.mpr (by simp), zero_add, Finset.sum_eq_single w₀]
    · rw [Multiset.count_sum', Finset.sum_eq_single j₀]
      · simp
      · intro _ _ hj; rw [Multiset.count_replicate,
          ite_eq_right_iff.mpr fun h ↦ absurd (by cases h; rfl) hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro _ _ hw; rw [Multiset.count_sum']
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd (by cases h; rfl) hw]
    · intro h; exact absurd (Finset.mem_univ w₀) h

private lemma assembleTree_isBlockTree {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (c : ValidTreeCode n k m) :
    IsBlockTree (multisetOfMultiplicity n k) m (assembleTree k c) := by
  rw [isBlockTree_iff]
  refine ⟨fun _ hx ↦ pos_of_mem_multisetOfMultiplicity hx,
    assembleEven_label k c.P c.par c.blk _ _ none _ _, ?_,
    by rw [← card_extractP n k none, extractP_assembleTree, c.hP],
    assembleEven_hasValidBlockLevels c.P c.par c.blk _ _ none _ _⟩
  change (assembleEven k c.P c.par c.blk _ c.hacyc.choose_spec none _ _).evenLabelsMultiset = _
  rw [assembleEven_evenLabelsMultiset hk c.P c.par c.blk c.hblk_pos c.hblk_le _
    c.hacyc.choose_spec, descFinset_none_univ, evenLabel]
  congr 1; rw [multisetOfMultiplicity_def,
    Fin.sum_univ_eq_sum_range (fun x ↦ Multiset.replicate (k (x + 1)) (x + 1)),
    ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]; simp [add_comm]

private lemma mem_assembleEven_blocks_zipIdx {n : ℕ} {k : ℕ → ℕ} (P : Multiset (EvenVertex n k))
    (par : Fin n → EvenVertex n k) (blk : Fin n → ℕ) (rank : Fin n → ℕ)
    (hrank : IsAcyclic k par rank) (v : EvenVertex n k) (bound : ℕ)
    (hv : ∀ j : Fin n, par j = v → rank j < bound) {r : Fin n} (hpar : par r = v)
    (h1 : 1 ≤ blk r) (h2 : blk r ≤ P.count v) :
    ∃ cs, (some cs, blk r) ∈
      ((assembleEven k P par blk rank hrank v bound hv).blocks.zipIdx 1) ∧
      (r.val + 1, List.ofFn fun j : Fin (k (r.val + 1) - 1) ↦
        assembleEven k P par blk rank hrank (some ⟨r, j⟩) (rank r)
          (fun r' hr' ↦ hrank r r' j hr')) ∈ cs := by
  set idx := blk r - 1
  set s := Finset.univ.filter fun w : Fin n ↦ par w = v ∧ blk w = idx + 1
  have hrs : r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpar, by omega⟩
  let cs := (s.sort (· ≤ ·)).attach.map fun ⟨w, hw⟩ ↦
    have _hrb : rank w < bound :=
      hv w (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hw)).2.1
    (w.val + 1, List.ofFn fun j : Fin (k (w.val + 1) - 1) ↦
      assembleEven k P par blk rank hrank (some ⟨w, j⟩) (rank w) (fun r' hr' ↦ hrank w r' j hr'))
  refine ⟨cs, ?_,
    List.mem_map.mpr ⟨⟨r, (Finset.mem_sort (· ≤ ·)).mpr hrs⟩, List.mem_attach _ _, rfl⟩⟩
  have hget : (assembleEven k P par blk rank hrank v bound hv).blocks[idx]? = some (some cs) := by
    rw [assembleEven, EvenBlockTree.blocks_node, List.getElem?_map,
      List.getElem?_range (by omega)]
    dsimp only [Option.map_some]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨r, hrs⟩ h]
  obtain ⟨hlt, hge⟩ := List.getElem?_eq_some_iff.mp hget
  have hz := mem_zipIdx_of_getElem (s := 1) hlt; rwa [hge, show 1 + idx = blk r by omega] at hz

private lemma mem_extractOdds_assembleEven {n m : ℕ} {k : ℕ → ℕ} (c : ValidTreeCode n k m)
    (rank : Fin n → ℕ) (hrank : IsAcyclic k c.par rank) (v : EvenVertex n k) (bound : ℕ)
    (hv : ∀ j : Fin n, c.par j = v → rank j < bound) {r : Fin n} (hr : r ∈ descFinset c.par v) :
    ∃ rk, (r.val + 1, c.par r, c.blk r, rk) ∈
      extractOdds n k v (assembleEven k c.P c.par c.blk rank hrank v bound hv) := by
  induction bound using Nat.strong_induction_on generalizing v r with
  | ind bound ih =>
    rw [mem_descFinset, reachesVertex_iff] at hr
    rcases hr with hpar | ⟨r', j', hpar', hdesc⟩
    · obtain ⟨cs, hbi, hmem⟩ := mem_assembleEven_blocks_zipIdx c.P c.par c.blk rank hrank v
        bound hv hpar (c.hblk_pos r) (hpar ▸ c.hblk_le r)
      refine ⟨(assembleEven k c.P c.par c.blk rank hrank v bound hv).evenLabelsMultiset.card, ?_⟩
      rw [evenBlockTree_eta (assembleEven k c.P c.par c.blk rank hrank v bound hv),
        extractOdds_node, List.mem_flatMap, hpar]
      exact ⟨(some cs, c.blk r), hbi, List.mem_flatMap.mpr ⟨_, hmem, List.mem_cons_self⟩⟩
    · obtain ⟨rk, hrk⟩ := ih (rank r') (hv r' hpar') (some ⟨r', j'⟩)
        (fun x hx ↦ hrank r' x j' hx) (mem_descFinset.mpr hdesc)
      obtain ⟨cs, hbi, hmem⟩ := mem_assembleEven_blocks_zipIdx c.P c.par c.blk rank hrank v
        bound hv hpar' (c.hblk_pos r') (hpar' ▸ c.hblk_le r')
      refine ⟨rk, ?_⟩
      rw [evenBlockTree_eta (assembleEven k c.P c.par c.blk rank hrank v bound hv),
        extractOdds_node, List.mem_flatMap]
      let sub := List.ofFn fun j : Fin (k (r'.val + 1) - 1) ↦
        assembleEven k c.P c.par c.blk rank hrank (some ⟨r', j⟩) (rank r')
          (fun r'' hr'' ↦ hrank r' r'' j hr'')
      refine ⟨(some cs, c.blk r'), hbi, List.mem_flatMap.mpr ⟨(r'.val + 1, sub), hmem,
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(sub[j'.val]'(by simp [sub]), j'.val),
          ?_, ?_⟩)⟩⟩
      · have hj' : j'.val < sub.length := by simp [sub]
        have h := mem_zipIdx_of_getElem (s := 0) hj'; rwa [zero_add] at h
      · dsimp only
        rw [evenChildVertex_fin, List.getElem_ofFn]
        exact hrk

private lemma extractCode_assembleTree {n m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (c : ValidTreeCode n k m) :
    extractCode hk ⟨assembleTree k c, assembleTree_isBlockTree hk c⟩ = c := by
  have hnd := nodup_extractOdds_fst hk ⟨assembleTree k c, assembleTree_isBlockTree hk c⟩
  have hl : ∀ i : Fin n, lookupOdd (extractOdds n k none (assembleTree k c)) (i.val + 1) =
      (c.par i, c.blk i, (lookupOdd (extractOdds n k none (assembleTree k c)) (i.val + 1)).2.2) :=
    fun i ↦ by
      obtain ⟨rk, hrk⟩ := mem_extractOdds_assembleEven c c.hacyc.choose c.hacyc.choose_spec none _
        (fun j _ ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))
        (by rw [descFinset_none_univ]; exact Finset.mem_univ i)
      have h := lookupOdd_eq_of_mem hnd hrk; rw [h]
  refine ValidTreeCode.ext (extractP_assembleTree c)
    (funext fun i ↦ congrArg Prod.fst (hl i))
    (funext fun i ↦ congrArg (Prod.fst ∘ Prod.snd) (hl i))

/-! ### 5. Bijection `\theta`, Block Tree Cardinality (`\ref{thBT}`), and Figure `\ref{theta}` -/

/-- Forward Prüfer bijection `θ : BT_{M, m} → P_{M, m}` (`Lemma \ref{lemtheta}`). -/
def thetaCode {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i)
    (t : BlockTree (multisetOfMultiplicity n k) m) : PruferPair n k m :=
  codeToPrufer hn (extractCode hk t)

/-- Inverse Prüfer bijection `θ⁻¹ : P_{M, m} → BT_{M, m}`. -/
noncomputable def invThetaCode {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (p : PruferPair n k m) :
    BlockTree (multisetOfMultiplicity n k) m :=
  ⟨assembleTree k (pruferToCode hn p), assembleTree_isBlockTree hk (pruferToCode hn p)⟩

/-- Bijection `θ : BT_{M, m} ≃ P_{M, m}` (`Lemma \ref{lemtheta}`). -/
noncomputable def thetaEquiv {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (m : ℕ) :
    BlockTree (multisetOfMultiplicity n k) m ≃ PruferPair n k m where
  toFun := thetaCode hn hk
  invFun := invThetaCode hn hk
  left_inv t := Subtype.ext (by
    change assembleTree k (pruferToCode hn (codeToPrufer hn (extractCode hk t))) = t.1
    rw [pruferToCode_codeToPrufer hn, assembleTree_extractCode hk t])
  right_inv p := by
    change codeToPrufer hn (extractCode hk ⟨assembleTree k (pruferToCode hn p), _⟩) = p
    rw [extractCode_assembleTree hk (pruferToCode hn p), codeToPrufer_pruferToCode hn p]

@[simp] theorem thetaEquiv_apply {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (m : ℕ)
    (t : BlockTree (multisetOfMultiplicity n k) m) :
    thetaEquiv hn hk m t = thetaCode hn hk t := by rfl

@[simp] theorem thetaEquiv_symm_apply {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (m : ℕ) (p : PruferPair n k m) :
    (thetaEquiv hn hk m).symm p = invThetaCode hn hk p := by rfl

/-- Cardinality of `\mathcal{BT}_{\mathcal{M}, m}` (`Theorem \ref{thBT}`, eq `(\ref{eqBT})`). -/
theorem card_blockTree_mul {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    Fintype.card (BlockTree (multisetOfMultiplicity n k) m) *
        (∑ i ∈ Finset.Icc 1 n, k i - n + 1) =
      m ^ n * (∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m := by
  rw [Fintype.card_congr (thetaEquiv hn hk m)]; exact card_pruferPair_mul hn hk

/-- Field division form of `card_blockTree_mul` (`Theorem \ref{thBT}`, eq `(\ref{eqBT})`). -/
theorem card_blockTree_eq_div {F : Type*} [Field F] [CharZero F] {n m : ℕ} {k : ℕ → ℕ}
    (hn : 1 ≤ n) (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    (Fintype.card (BlockTree (multisetOfMultiplicity n k) m) : F) =
      (m : F) ^ n / ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) *
        ((∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m : F) := by
  rw [Fintype.card_congr (thetaEquiv hn hk m)]; exact card_pruferPair_eq_div hn hk

/-- Multiplicity function `k` for Figure `\ref{theta}` (`M = {1,2,3^2,4,5^3,6,7^2}`). -/
def figureK (i : ℕ) : ℕ := if i = 5 then 3 else if i = 3 ∨ i = 7 then 2 else 1

/-- Example block tree `T` in Figure `\ref{theta}` (`22.pdf`). -/
def figureThetaTree : EvenBlockTree :=
  .node 0
    [some [(2, []), (7, [.node 7 [some [(1, [])]]])],
     some [(5, [.node 5 [some [(3, [.node 3 [none]]), (6, [])], none],
       .node 5 [none, none, some [(4, [])]]])]]

/-- Verification that `figureThetaTree` belongs to `BT_{M_fig, 9}`. -/
theorem isBlockTree_figureThetaTree :
    IsBlockTree (multisetOfMultiplicity 7 figureK) 9 figureThetaTree := by
  have hM : multisetOfMultiplicity 7 figureK =
      ({1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7} : Multiset ℕ) := by
    simp only [multisetOfMultiplicity_succ, multisetOfMultiplicity_zero, figureK]; decide
  rw [isBlockTree_iff, hM, figureThetaTree]
  refine ⟨by decide, by rw [EvenBlockTree.label_node],
    by simp only [EvenBlockTree.evenLabelsMultiset_node, List.map_cons, List.map_nil,
      Option.elim_some, Option.elim_none, List.sum_cons, List.sum_nil]; decide,
    by simp only [EvenBlockTree.blockCount_node, List.map_cons, List.map_nil,
      Option.elim_some, Option.elim_none, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]; decide, ?_⟩
  simp only [hasValidBlockLevels_node, EvenBlockTree.label_node, List.mem_cons, List.not_mem_nil,
    or_false, or_imp, forall_and, forall_eq, forall_eq', Option.some.injEq, false_implies,
    implies_true, reduceCtorEq, List.pairwise_cons, ne_eq,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil]
  simp

/-- Example Prüfer pair `(P, S)` in Figure `\ref{theta}` (`22.pdf`). -/
def figureThetaPrufer : PruferPair 7 figureK 9 :=
  let v0 : EvenVertex 7 figureK := none
  let v31 : EvenVertex 7 figureK := some ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
  let v51 : EvenVertex 7 figureK := some ⟨⟨4, by decide⟩, ⟨0, by decide⟩⟩
  let v52 : EvenVertex 7 figureK := some ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩
  let v71 : EvenVertex 7 figureK := some ⟨⟨6, by decide⟩, ⟨0, by decide⟩⟩
  { P := {v0, v0, v31, v51, v51, v52, v52, v52, v71}, hP := by decide
    a := ![v51, v52, v51, v0, v0, v71, v0], b := ![1, 3, 1, 2, 1, 1, 1]
    ha_mem := fun i ↦ by fin_cases i <;> decide, hb_pos := fun i ↦ by fin_cases i <;> decide
    hb_le := fun i ↦ by fin_cases i <;> decide, ha_last := fun _ ↦ rfl }

private def figurePar : Fin 7 → EvenVertex 7 figureK :=
  ![some ⟨⟨6, by decide⟩, ⟨0, by decide⟩⟩, none,
    some ⟨⟨4, by decide⟩, ⟨0, by decide⟩⟩, some ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩,
    none, some ⟨⟨4, by decide⟩, ⟨0, by decide⟩⟩, none]

/-- Verification of `θ(T) = (P, S)` for Figure `\ref{theta}` (`22.pdf`). -/
theorem thetaEquiv_figureThetaTree :
    thetaEquiv (by decide : 1 ≤ 7)
        (fun i _ ↦ by dsimp [figureK]; split_ifs <;> omega) 9
        ⟨figureThetaTree, isBlockTree_figureThetaTree⟩ = figureThetaPrufer := by
  rw [thetaEquiv_apply]
  let hk : ∀ i ∈ Finset.Icc 1 7, 1 ≤ figureK i := fun i _ ↦ by
    dsimp [figureK]; split_ifs <;> omega
  let t : BlockTree (multisetOfMultiplicity 7 figureK) 9 :=
    ⟨figureThetaTree, isBlockTree_figureThetaTree⟩
  let v0 : EvenVertex 7 figureK := none
  let v51 : EvenVertex 7 figureK := some ⟨⟨4, by decide⟩, ⟨0, by decide⟩⟩
  let v52 : EvenVertex 7 figureK := some ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩
  let v71 : EvenVertex 7 figureK := some ⟨⟨6, by decide⟩, ⟨0, by decide⟩⟩
  have hP : (thetaCode (by decide : 1 ≤ 7) hk t).P = figureThetaPrufer.P := by
    rw [thetaCode, codeToPrufer_P]
    change extractP 7 figureK none figureThetaTree = figureThetaPrufer.P
    rw [figureThetaTree, figureThetaPrufer]
    simp only [extractP_node, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Option.elim_some, Option.elim_none, List.length_cons,
      List.length_nil]
    decide
  have hnd := nodup_extractOdds_fst hk t
  have hodds : extractOdds 7 figureK none figureThetaTree =
      [(2, v0, 1, 12), (7, v0, 1, 12), (1, v71, 1, 2), (5, v0, 2, 12),
       (3, v51, 1, 4), (6, v51, 1, 4), (4, v52, 3, 2)] := by
    rw [figureThetaTree]
    simp only [extractOdds_node, List.zipIdx_cons, List.zipIdx_nil, Option.elim_some,
      Option.elim_none, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      EvenBlockTree.evenLabelsMultiset_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Multiset.card_cons, Multiset.card_add, Multiset.card_zero, add_zero]
    decide
  let c := extractCode hk t
  have hc_pair : ∀ i : Fin 7,
      c.par i = figurePar i ∧ c.blk i = ![1, 1, 1, 3, 2, 1, 1] i := by
    have mk (rk : ℕ) {v : EvenVertex 7 figureK} {b : ℕ} {i : Fin 7}
        (h : (i.val + 1, v, b, rk) ∈ [(2, v0, 1, 12), (7, v0, 1, 12), (1, v71, 1, 2),
          (5, v0, 2, 12), (3, v51, 1, 4), (6, v51, 1, 4), (4, v52, 3, 2)]) :
        c.par i = v ∧ c.blk i = b := by
      have hl := lookupOdd_eq_of_mem hnd (hodds ▸ h)
      exact ⟨congrArg Prod.fst hl, congrArg (Prod.fst ∘ Prod.snd) hl⟩
    intro i; fin_cases i <;> first
      | exact mk 2 (by decide) | exact mk 4 (by decide) | exact mk 12 (by decide)
  have hc_par : c.par = figurePar := funext fun i ↦ (hc_pair i).1
  have hc_blk : c.blk = ![1, 1, 1, 3, 2, 1, 1] := funext fun i ↦ (hc_pair i).2
  let f := greedySeqAux (by decide : 1 ≤ 7) (peelCond figurePar)
  have hs : ∀ s (peeled : Finset (Fin 7)) res, (Finset.range s).image f = peeled →
      (let av := greedyAvail (peelCond figurePar) peeled s;
        if h : av.Nonempty then av.max' h else 0) = res →
      f s = res ∧ (Finset.range (s + 1)).image f = insert res peeled := fun s peeled res hp hr ↦
    have hf : f s = res := by dsimp only [f]; rw [greedySeqAux_eq, hp]; exact hr
    ⟨hf, by rw [Finset.range_add_one, Finset.image_insert, hp, hf]⟩
  obtain ⟨hs0, hi0⟩ := hs 0 ∅ 5 (by simp) (by decide)
  obtain ⟨hs1, hi1⟩ := hs 1 _ 3 hi0 (by decide)
  obtain ⟨hs2, hi2⟩ := hs 2 _ 2 hi1 (by decide)
  obtain ⟨hs3, hi3⟩ := hs 3 _ 4 hi2 (by decide)
  obtain ⟨hs4, hi4⟩ := hs 4 _ 1 hi3 (by decide)
  obtain ⟨hs5, hi5⟩ := hs 5 _ 0 hi4 (by decide)
  obtain ⟨hs6, _⟩ := hs 6 _ 6 hi5 (by decide)
  have hs_all : ∀ i : Fin 7, f i.val = ![(5 : Fin 7), 3, 2, 4, 1, 0, 6] i := fun i ↦ by
    fin_cases i <;> simp [hs0, hs1, hs2, hs3, hs4, hs5, hs6]
  refine PruferPair.ext hP (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [thetaCode, codeToPrufer_a, peelSeq_def, hc_par]
    change figurePar (f i.val) = figureThetaPrufer.a i
    rw [hs_all i]; fin_cases i <;> rfl
  · rw [thetaCode, codeToPrufer_b, peelSeq_def, hc_par, hc_blk]
    change ![1, 1, 1, 3, 2, 1, 1] (f i.val) = figureThetaPrufer.b i
    rw [hs_all i]; fin_cases i <;> rfl

end
end Papers.arxiv_2106_04347
