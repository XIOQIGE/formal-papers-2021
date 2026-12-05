module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar, Felipe Ferreira Santos,
   "Separating LREC from LFP", arXiv:2107.05296, https://arxiv.org/abs/2107.05296. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05296.SemiGraphIso
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Lemmas for Duplicator's Winning Strategy

This module provides reusable helper lemmas for the proof of Lemma `lem:main-game`
(`main-theorem.tex:107-130`, `arXiv:2107.05296`):
counter decay along graph-move paths, consistent extension by zero outside a closure,
and simultaneous zeroing of free frontier nodes.

## Main results

* `Papers.arxiv_2107_05296.counter_decay_le`: counter upper bound along a path with high
  in-degree steps.
* `Papers.arxiv_2107_05296.consistentOn_extend_by_zero`: extending a consistent offset function
  by `extendClosure` inside `closure X` and `0` outside.
* `Papers.arxiv_2107_05296.zero_free_nodes_props`: consistency, null-height monotonicity, and
  `G`-equivalence when zeroing all free frontier nodes.
-/

public section

namespace Papers.arxiv_2107_05296

open Cslib.Pebbling

/-- Counter decay along a graph-move path: if `ℓ (i + 1) = (ℓ i - 1) / deg (i + 1)`, then
`ℓ m ≤ ℓ 0 / p ^ |{i ≤ m | 0 < i ∧ p ≤ deg i}|`. -/
theorem counter_decay_le {p t : ℕ} (hp : 1 ≤ p) (deg : Fin t → ℕ)
    (ℓ : Fin t → ℕ) (hstep : ∀ (i : Fin t) (hi : i.val + 1 < t),
      ℓ ⟨i.val + 1, hi⟩ = (ℓ i - 1) / deg ⟨i.val + 1, hi⟩) :
    ∀ (m : ℕ) (hm : m < t),
      ℓ ⟨m, hm⟩ ≤ ℓ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩ /
        p ^ (Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val ≤ m ∧ p ≤ deg i)).card := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hemp : Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val ≤ 0 ∧ p ≤ deg i) = ∅ := by
      ext i; simp; omega
    rw [hemp]; simp
  | succ m ih =>
    intro hm
    have hm' : m < t := Nat.lt_of_succ_lt hm
    have hprev := ih hm'
    have hstepm := hstep ⟨m, hm'⟩ hm
    let S₁ := Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val ≤ m ∧ p ≤ deg i)
    let S₂ := Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val ≤ m + 1 ∧ p ≤ deg i)
    change ℓ ⟨m + 1, hm⟩ ≤ ℓ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hm⟩ / p ^ S₂.card
    by_cases hdeg : p ≤ deg ⟨m + 1, hm⟩
    · have hS₂ : S₂ = insert ⟨m + 1, hm⟩ S₁ := by
        ext i
        simp only [S₂, S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpos, hle, hd⟩
          by_cases heq : i.val = m + 1
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hpos, by omega, hd⟩
        · rintro (rfl | ⟨hpos, hle, hd⟩)
          · exact ⟨by dsimp only; omega, le_rfl, hdeg⟩
          · exact ⟨hpos, by omega, hd⟩
      have hnot : (⟨m + 1, hm⟩ : Fin t) ∉ S₁ := by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hS₂, Finset.card_insert_of_notMem hnot, pow_succ, ← Nat.div_div_eq_div_mul]
      calc ℓ ⟨m + 1, hm⟩ = (ℓ ⟨m, hm'⟩ - 1) / deg ⟨m + 1, hm⟩ := hstepm
        _ ≤ ℓ ⟨m, hm'⟩ / deg ⟨m + 1, hm⟩ := Nat.div_le_div_right (Nat.sub_le _ 1)
        _ ≤ ℓ ⟨m, hm'⟩ / p := Nat.div_le_div_left hdeg hp
        _ ≤ (ℓ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hm⟩ / p ^ S₁.card) / p :=
            Nat.div_le_div_right hprev
    · have hS₂ : S₂ = S₁ := by
        ext i
        simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpos, hle, hd⟩
          refine ⟨hpos, ?_, hd⟩
          by_contra hgt
          have heq : i = ⟨m + 1, hm⟩ := Fin.ext (by dsimp only; omega)
          exact hdeg (heq ▸ hd)
        · rintro ⟨hpos, hle, hd⟩
          exact ⟨hpos, by omega, hd⟩
      rw [hS₂]
      calc ℓ ⟨m + 1, hm⟩ = (ℓ ⟨m, hm'⟩ - 1) / deg ⟨m + 1, hm⟩ := hstepm
        _ ≤ ℓ ⟨m, hm'⟩ - 1 := Nat.div_le_self _ _
        _ ≤ ℓ ⟨m, hm'⟩ := Nat.sub_le _ 1
        _ ≤ ℓ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hm⟩ / p ^ S₁.card := hprev

/-- Extending a consistent function `ρ` on `X` to `insert v X` by `extendClosure X ρ` inside
`closure X` and `0` outside `closure X` yields a consistent function on `insert v X`. -/
theorem consistentOn_extend_by_zero {n p : ℕ} [Fact p.Prime]
    {X : Finset (TreeNode n)} {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ)
    (v : TreeNode n) :
    let σ : TreeNode n → ZMod p := by
      classical exact fun w => if w ∈ closure X then extendClosure X ρ w else 0
    ConsistentOn (insert v X) σ := by
  classical
  dsimp only
  set σ : TreeNode n → ZMod p := fun w => if w ∈ closure X then extendClosure X ρ w else 0
  by_cases hv : v ∈ closure X
  · have hsub : insert v X ⊆ closure X := Finset.insert_subset hv (subset_closure X)
    refine consistentOn_congr (fun w hw => ?_)
      (consistentOn_subset hsub (extendClosure_consistentOn hρ))
    have hwcl : w ∈ closure X := hsub hw
    simp only [σ, hwcl, ↓reduceIte]
  · obtain ⟨α, hα⟩ := consistentOn_iff_exists_leafSum.mp hρ
    have hvnot : v ∉ closure ((insert v X).erase v) := fun h =>
      hv (closure_mono (fun y hy =>
        (Finset.mem_insert.mp (Finset.mem_erase.mp hy).2).resolve_left
          (Finset.mem_erase.mp hy).1) h)
    have hsp := consistentOn_spike_of_not_mem_closure (X := insert v X) (u := v) hvnot
      (-leafSum α v)
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self v X)] at hsp
    have hls : ConsistentOn (insert v X) (leafSum α) :=
      consistentOn_iff_exists_leafSum.mpr ⟨α, Set.eqOn_refl _ _⟩
    have hsum := consistentOn_add hls hsp
    refine consistentOn_congr (fun w hw => ?_) hsum
    simp only [Pi.add_apply]
    by_cases hwv : w = v
    · subst hwv
      simp [σ, hv]
    · have hwX : w ∈ X := (Finset.mem_insert.mp hw).resolve_left hwv
      have hwcl : w ∈ closure X := subset_closure X hwX
      simp only [hwv, ↓reduceIte, add_zero, σ, hwcl]
      rw [hα hwX, extendClosure_eqOn hρ hwX]

/-- Zeroing all free nodes in `M \ β` preserves consistency on `β ∪ M`, keeps `β` fixed, does not
decrease null-height, and maps `a` to a `G`-equivalent tuple whenever `extendClosure` of each
free spike induces a partial isomorphism over `[G]`. -/
theorem zero_free_nodes_props {n p ce cn : ℕ} [Fact p.Prime]
    {G : SemiGraph (SgVertex n p ce cn)} {β : Finset (TreeNode n)}
    {a : SgVertex n p ce cn} {ρ : TreeNode n → ZMod p}
    (hcons : ConsistentOn (β ∪ frontier (closure (treeVerts a))) ρ)
    (hiso_spike : ∀ u ∈ frontier (closure (treeVerts a)), u ∉ β →
      IsFreeInClass G β a u →
      let μ : TreeNode n → ZMod p := by classical exact fun v => if v = u then -ρ u else 0
      IsQuotPartialIso G G (closure (β ∪ frontier (closure (treeVerts a))))
        (extendClosure (β ∪ frontier (closure (treeVerts a))) μ)) :
    let M := frontier (closure (treeVerts a))
    let σ : TreeNode n → ZMod p := by
      classical exact fun v => if v ∈ M ∧ v ∉ β ∧ IsFreeInClass G β a v then 0 else ρ v
    ConsistentOn (β ∪ M) σ ∧
    Set.EqOn σ ρ β ∧
    nullHeight (β ∪ M) ρ ≤ nullHeight (β ∪ M) σ ∧
    G.equivRel (applyOffset (extendClosure (β ∪ M) σ - extendClosure (β ∪ M) ρ) a) a := by
  classical
  let M := frontier (closure (treeVerts a))
  let F := M.filter (fun v => v ∉ β ∧ IsFreeInClass G β a v)
  let σ : TreeNode n → ZMod p := fun v => if v ∈ M ∧ v ∉ β ∧ IsFreeInClass G β a v then 0 else ρ v
  let μ (u : TreeNode n) : TreeNode n → ZMod p := fun v => if v = u then -ρ u else 0
  have hμ_cons : ∀ u ∈ F, ConsistentOn (β ∪ M) (μ u) := by
    intro u hu
    have huF := Finset.mem_filter.mp hu
    exact (huF.2.2.2.2 (μ u) (fun x _ hne => by simp [μ, hne])).1
  have hμ_eqv : ∀ u ∈ F,
      G.equivRel (applyOffset (extendClosure (β ∪ M) (μ u)) a) a := by
    intro u hu
    have huF := Finset.mem_filter.mp hu
    exact (huF.2.2.2.2 (μ u) (fun x _ hne => by simp [μ, hne])).2
  have hμ_iso : ∀ u ∈ F,
      IsQuotPartialIso G G (closure (β ∪ M)) (extendClosure (β ∪ M) (μ u)) := by
    intro u hu
    have huF := Finset.mem_filter.mp hu
    exact hiso_spike u huF.1 huF.2.1 huF.2.2
  have hsub_a : treeVerts a ⊆ closure (β ∪ M) := by
    calc treeVerts a ⊆ closure (treeVerts a) := subset_closure _
      _ = closure M := (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
      _ ⊆ closure (β ∪ M) := closure_mono Finset.subset_union_right
  have hsum_props : ∀ S : Finset (TreeNode n), S ⊆ F →
      let δ : TreeNode n → ZMod p := fun v => ∑ u ∈ S, μ u v
      ConsistentOn (β ∪ M) δ ∧
      G.equivRel (applyOffset (extendClosure (β ∪ M) δ) a) a := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h0 : (fun v : TreeNode n => ∑ u ∈ (∅ : Finset (TreeNode n)), μ u v) = 0 := by
        ext v; simp
      rw [h0]
      have h0cons : ConsistentOn (β ∪ M) (0 : TreeNode n → ZMod p) := consistentOn_zero (β ∪ M)
      refine ⟨h0cons, ?_⟩
      have heq0 : Set.EqOn (extendClosure (β ∪ M) 0) (0 : TreeNode n → ZMod p) (closure (β ∪ M)) :=
        eqOn_closure_of_isClosedConsistent (extendClosure_isClosedConsistent h0cons)
          (fun _ _ _ _ _ => by simp only [Pi.zero_apply, add_zero]) (extendClosure_eqOn h0cons)
      rw [applyOffset_congr (heq0.mono hsub_a) Finset.Subset.rfl, applyOffset_zero]
      exact Relation.EqvGen.refl _
    | @insert u S huS ih =>
      intro hSF
      have huF : u ∈ F := hSF (Finset.mem_insert_self u S)
      have hSsub : S ⊆ F := (Finset.subset_insert u S).trans hSF
      obtain ⟨hScons, hSeqv⟩ := ih hSsub
      let δS : TreeNode n → ZMod p := fun v => ∑ w ∈ S, μ w v
      have hδeq : (fun v => ∑ w ∈ insert u S, μ w v) = μ u + δS := by
        ext v; simp [δS, Finset.sum_insert huS]
      rw [hδeq]
      have hcons_add : ConsistentOn (β ∪ M) (μ u + δS) :=
        consistentOn_add (hμ_cons u huF) hScons
      refine ⟨hcons_add, ?_⟩
      have hcl_add : Set.EqOn (extendClosure (β ∪ M) (μ u + δS))
          (extendClosure (β ∪ M) (μ u) + extendClosure (β ∪ M) δS) (closure (β ∪ M)) := by
        refine eqOn_closure_of_isClosedConsistent (extendClosure_isClosedConsistent hcons_add)
          (fun v hv hvcl h0 h1 => by
            simp only [Pi.add_apply]
            rw [extendClosure_isClosedConsistent (hμ_cons u huF) v hv hvcl h0 h1,
              extendClosure_isClosedConsistent hScons v hv hvcl h0 h1]
            ring) fun v hv => ?_
        rw [extendClosure_eqOn hcons_add hv, Pi.add_apply, Pi.add_apply,
          extendClosure_eqOn (hμ_cons u huF) hv, extendClosure_eqOn hScons hv]
      rw [applyOffset_congr (hcl_add.mono hsub_a) Finset.Subset.rfl, applyOffset_add]
      have hstep := (hμ_iso u huF (applyOffset (extendClosure (β ∪ M) δS) a) a
        (by rwa [treeVerts_applyOffset]) hsub_a).2.mp hSeqv
      exact Relation.EqvGen.trans _ _ _ hstep (hμ_eqv u huF)
  obtain ⟨hδcons, hδeqv⟩ := hsum_props F Finset.Subset.rfl
  let δ : TreeNode n → ZMod p := fun v => ∑ u ∈ F, μ u v
  have hσ_eq : Set.EqOn σ (ρ + δ) (↑(β ∪ M) : Set (TreeNode n)) := by
    intro v _
    simp only [Pi.add_apply, δ, μ]
    by_cases hvF : v ∈ F
    · have hvM : v ∈ M ∧ v ∉ β ∧ IsFreeInClass G β a v := by
        have := Finset.mem_filter.mp hvF; exact ⟨this.1, this.2.1, this.2.2⟩
      have hσv : σ v = 0 := by dsimp only [σ]; split_ifs; rfl
      rw [hσv]
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [huv.symm]
      · intro h; exact absurd hvF h
    · have hnot : ¬ (v ∈ M ∧ v ∉ β ∧ IsFreeInClass G β a v) := fun h =>
        hvF (Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2⟩)
      simp only [σ, hnot, ↓reduceIte]
      have h0 : ∑ u ∈ F, (if v = u then -ρ u else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by
          have hne : v ≠ u := fun h => hvF (h ▸ hu)
          simp [hne]
      rw [h0, add_zero]
  have hσ_cons : ConsistentOn (β ∪ M) σ :=
    consistentOn_congr hσ_eq.symm (consistentOn_add hcons hδcons)
  have hσ_β : Set.EqOn σ ρ β := fun v hv => by simp [σ, Finset.mem_coe.mp hv]
  have hσ_nh : nullHeight (β ∪ M) ρ ≤ nullHeight (β ∪ M) σ :=
    nullHeight_mono_support fun v _ h => by
      by_cases hcond : v ∈ M ∧ v ∉ β ∧ IsFreeInClass G β a v
      · simp [σ, hcond] at h
      · simpa [σ, hcond] using h
  refine ⟨hσ_cons, hσ_β, hσ_nh, ?_⟩
  have hcl_diff : Set.EqOn (extendClosure (β ∪ M) σ - extendClosure (β ∪ M) ρ)
      (extendClosure (β ∪ M) δ) (closure (β ∪ M)) := by
    refine eqOn_closure_of_isClosedConsistent
      (fun v hv hvcl h0 h1 => by
        simp only [Pi.sub_apply]
        rw [extendClosure_isClosedConsistent hσ_cons v hv hvcl h0 h1,
          extendClosure_isClosedConsistent hcons v hv hvcl h0 h1]
        ring)
      (extendClosure_isClosedConsistent hδcons) fun v hv => ?_
    simp only [Pi.sub_apply]
    rw [extendClosure_eqOn hσ_cons hv, extendClosure_eqOn hcons hv, extendClosure_eqOn hδcons hv,
      hσ_eq hv, Pi.add_apply]
    ring
  rw [applyOffset_congr (hcl_diff.mono hsub_a) Finset.Subset.rfl]
  exact hδeqv

end Papers.arxiv_2107_05296
