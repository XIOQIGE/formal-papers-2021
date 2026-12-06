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

public import Papers.arxiv_2112_07524.UniversalObstructionsIncomp

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Section 5: Observation 1 (Tightness of the Exponential Gap in Theorem 7)

This module formalizes Observation 1 (`arXiv:2112.07524`, Section 5):

1. Constructs `tightObsGraph i` (`G_{3+i}`: two rooted `(i+1)`-ary trees of height `i` joined at
   their roots, plus an apex vertex `x` joined to all `2(i+1)^i` leaves, with every edge
   replicated `i + 2` times).
2. Proves `edeg (tightObsGraph i).graph (tightObsApex i) = 2 * (i + 2) * (i + 1) ^ i`,
   `biconnected_tightObsGraph`, `treewidth_tightObsGraph_le_two`, and
   `2 * (i + 2) * (i + 1) ^ i ≤ etw (tightObsGraph i).graph ^ 2`.
3. Proves `observation1_excludes_etwUnivObs`: `tightObsGraph i` excludes all five universal
   obstructions `etwUnivObs j i` (`j : Fin 5`) under `WeakTopMinor`, hence
   `familyParam WeakTopMinor etwUnivObs (tightObsGraph i) < i` for all `i ≥ 1`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 3. Observation 1: Tight Exponential-Gap Family `tightObsGraph i` (`G_{3+i}`) -/

section Observation1

/-- Vertex type of the tree `T_i` (`arXiv:2112.07524`, Observation 1): two rooted `(i + 1)`-ary
trees of height `i` (`Bool` selects the left/right tree, `d : Fin (i + 1)` is depth,
`Fin ((i + 1) ^ d.1)` indexes vertices at depth `d`). -/
abbrev TightTreeNode (i : ℕ) : Type :=
  Bool × (d : Fin (i + 1)) × Fin ((i + 1) ^ d.1)

/-- Root of half `b : Bool` in `TightTreeNode i`. -/
@[expose] def tightTreeRoot (i : ℕ) (b : Bool) : TightTreeNode i :=
  (b, ⟨⟨0, Nat.zero_lt_succ i⟩, ⟨0, by simp⟩⟩)

/-- Distance from `(false, root)` in `T_i`: `d` on the `false` side, `d + 1` on the `true` side. -/
@[expose] def tightTreeRootDist {i : ℕ} (v : TightTreeNode i) : ℕ :=
  if v.1 then v.2.1.1 + 1 else v.2.1.1

/-- Parent of `v` towards `(false, root)` (maps `(false, root)` to itself). -/
@[expose] def tightTreeParent {i : ℕ} (v : TightTreeNode i) : TightTreeNode i :=
  match v with
  | (_, ⟨⟨0, _⟩, _⟩) => tightTreeRoot i false
  | (b, ⟨⟨d + 1, hd⟩, idx⟩) =>
    (b, ⟨⟨d, by omega⟩, ⟨idx.1 / (i + 1), by
      have hlt : idx.1 < (i + 1) ^ d * (i + 1) := by
        simpa only [pow_succ] using idx.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩⟩)

private lemma tightTreeNode_eq_root {i : ℕ} {b : Bool} {hd : 0 < i + 1}
    (idx : Fin ((i + 1) ^ (⟨0, hd⟩ : Fin (i + 1)).1)) :
    (b, ⟨⟨0, hd⟩, idx⟩) = tightTreeRoot i b := by
  refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
  have hlt : idx.1 < 1 := by simpa only [pow_zero] using idx.isLt
  change idx.1 = 0; omega

private lemma card_option_tightTreeNode_zero :
    Fintype.card (Option (TightTreeNode 0)) = 3 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  have hsum : ∑ d : Fin 1, Fintype.card (Fin ((0 + 1) ^ d.1)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · simp
    · intro b _ hb; exact (hb (Fin.ext (by omega))).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]

/-- Adjacency in the tree `T_i`: `u` is the parent of `v` (with `v ≠ (false, root)`) or vice
versa. -/
@[expose] def tightTreeSimple (i : ℕ) : SimpleGraph (TightTreeNode i) where
  Adj u v :=
    (v ≠ tightTreeRoot i false ∧ tightTreeParent v = u) ∨
    (u ≠ tightTreeRoot i false ∧ tightTreeParent u = v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    have hlt : ∀ w : TightTreeNode i, w ≠ tightTreeRoot i false →
        tightTreeRootDist (tightTreeParent w) + 1 = tightTreeRootDist w := by
      rintro ⟨b, ⟨d, hd⟩, idx⟩ hne
      cases d with
      | zero =>
        cases b with
        | false => exact (hne (tightTreeNode_eq_root idx)).elim
        | true => simp [tightTreeParent, tightTreeRoot, tightTreeRootDist]
      | succ d =>
        cases b <;> simp [tightTreeParent, tightTreeRootDist]
    rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩
    · have := hlt v hne; rw [heq] at this; omega
    · have := hlt v hne; rw [heq] at this; omega⟩

private lemma tightTreeRootDist_parent {i : ℕ} {v : TightTreeNode i}
    (hne : v ≠ tightTreeRoot i false) :
    tightTreeRootDist (tightTreeParent v) + 1 = tightTreeRootDist v := by
  rcases v with ⟨b, ⟨d, hd⟩, idx⟩
  cases d with
  | zero =>
    cases b with
    | false => exact (hne (tightTreeNode_eq_root idx)).elim
    | true => simp [tightTreeParent, tightTreeRoot, tightTreeRootDist]
  | succ d => cases b <;> simp [tightTreeParent, tightTreeRootDist]

private lemma tightTreeSimple_connected (i : ℕ) : (tightTreeSimple i).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨tightTreeRoot i false, fun v ↦ ?_⟩
  suffices h : ∀ n (v : TightTreeNode i), tightTreeRootDist v = n →
      (tightTreeSimple i).Reachable (tightTreeRoot i false) v from h _ v rfl
  intro n
  induction n with
  | zero =>
    rintro ⟨b, ⟨d, hd⟩, idx⟩ h0
    cases b with
    | true => simp [tightTreeRootDist] at h0
    | false =>
      simp only [tightTreeRootDist, Bool.false_eq_true, ↓reduceIte] at h0
      subst h0; rw [tightTreeNode_eq_root idx]
  | succ n ih =>
    intro v hv
    have hne : v ≠ tightTreeRoot i false := fun h ↦ by
      rw [h] at hv; simp [tightTreeRoot, tightTreeRootDist] at hv
    have hpar_dist : tightTreeRootDist (tightTreeParent v) = n := by
      have := tightTreeRootDist_parent hne; omega
    have hadj : (tightTreeSimple i).Adj (tightTreeParent v) v := Or.inl ⟨hne, rfl⟩
    exact (ih (tightTreeParent v) hpar_dist).trans hadj.reachable

/-- In `tightTreeSimple i`, any edge `(u, v)` with `rootDist u < rootDist v` satisfies
`tightTreeParent v = u`. -/
private lemma tightTreeSimple_parent_of_adj {i : ℕ} {u v : TightTreeNode i}
    (hadj : (tightTreeSimple i).Adj u v) :
    (tightTreeRootDist u + 1 = tightTreeRootDist v ∧ tightTreeParent v = u) ∨
    (tightTreeRootDist v + 1 = tightTreeRootDist u ∧ tightTreeParent u = v) := by
  rcases hadj with ⟨hne, heq⟩ | ⟨hne, heq⟩
  · left; exact ⟨heq ▸ tightTreeRootDist_parent hne, heq⟩
  · right; exact ⟨heq ▸ tightTreeRootDist_parent hne, heq⟩

/-- Any simple path in `tightTreeSimple i` starting with an increasing step (`rootDist` goes up)
strictly increases `rootDist` at every step. -/
private lemma tightTreeSimple_strict_inc_of_first_inc {i : ℕ} {a b c : TightTreeNode i}
    (hab : (tightTreeSimple i).Adj a b) (hinc : tightTreeRootDist a + 1 = tightTreeRootDist b)
    (p : (tightTreeSimple i).Walk b c) (hp : (Walk.cons hab p).IsPath) :
    tightTreeRootDist a + (Walk.cons hab p).length = tightTreeRootDist c := by
  induction p generalizing a with
  | nil => rw [Walk.length_cons, Walk.length_nil]; omega
  | @cons b b' c hbb' rest ih =>
    have hpar_b : tightTreeParent b = a := by
      rcases tightTreeSimple_parent_of_adj hab with ⟨_, h⟩ | ⟨hdown, _⟩
      · exact h
      · omega
    have hb'_ne_a : b' ≠ a := fun h ↦ by
      have hnod := List.nodup_cons.mp hp.support_nodup
      exact hnod.1 (h ▸ List.mem_cons_of_mem b rest.start_mem_support)
    have hinc' : tightTreeRootDist b + 1 = tightTreeRootDist b' := by
      rcases tightTreeSimple_parent_of_adj hbb' with ⟨hup, _⟩ | ⟨_, hpar⟩
      · exact hup
      · exact (hb'_ne_a (hpar.symm.trans hpar_b)).elim
    have hrec := ih hbb' hinc' hp.of_cons
    rw [Walk.length_cons, Walk.length_cons]
    rw [Walk.length_cons] at hrec
    omega

/-- `tightTreeSimple i` is acyclic (hence a tree). -/
private lemma tightTreeSimple_isTree (i : ℕ) : (tightTreeSimple i).IsTree := by
  refine ⟨tightTreeSimple_connected i, fun u c hc ↦ ?_⟩
  -- Pick a vertex `w` of maximum `tightTreeRootDist` on the cycle `c`.
  have hne_s : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_max⟩ := c.support.toFinset.exists_max_image tightTreeRootDist hne_s
  have hw_supp : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' := c.rotate w hw_supp
  have hc' : c'.IsCycle := hc.rotate hw_supp
  obtain ⟨v1, hwv1, rest, hc'eq⟩ := walk_cons_decomp' c' (by have := hc'.three_le_length; omega)
  have hrest_len : 1 ≤ rest.length := by
    have := hc'.three_le_length; rw [hc'eq, Walk.length_cons] at this; omega
  obtain ⟨v2, hwv2, rest2, hreq⟩ :=
    walk_cons_decomp' rest.reverse (by rw [Walk.length_reverse]; exact hrest_len)
  have hv1_max : tightTreeRootDist v1 ≤ tightTreeRootDist w := by
    apply hw_max v1
    rw [List.mem_toFinset, ← Walk.mem_support_rotate_iff c w hw_supp]
    change v1 ∈ c'.support
    rw [hc'eq]; exact List.mem_cons_of_mem w rest.start_mem_support
  have hv2_max : tightTreeRootDist v2 ≤ tightTreeRootDist w := by
    apply hw_max v2
    rw [List.mem_toFinset, ← Walk.mem_support_rotate_iff c w hw_supp]
    have hv2_r : v2 ∈ rest.support := by
      have : v2 ∈ rest.reverse.support := by
        rw [hreq]; exact List.mem_cons_of_mem w rest2.start_mem_support
      rwa [Walk.support_reverse, List.mem_reverse] at this
    change v2 ∈ c'.support
    rw [hc'eq]; exact List.mem_cons_of_mem w hv2_r
  have hpar1 : tightTreeParent w = v1 := by
    rcases tightTreeSimple_parent_of_adj hwv1 with ⟨hup, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  have hpar2 : tightTreeParent w = v2 := by
    rcases tightTreeSimple_parent_of_adj hwv2 with ⟨hup, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  have hv12 : v1 = v2 := hpar1.symm.trans hpar2
  -- Contradicts `hc'.edges_nodup`: the first and last edges of `c'` are both `s(w, v1)`.
  have hedg := hc'.edges_nodup
  rw [hc'eq, Walk.edges_cons, List.nodup_cons] at hedg
  apply hedg.1
  have hmem_rev : s(w, v2) ∈ rest.reverse.edges := by
    rw [hreq, Walk.edges_cons]; exact List.mem_cons_self
  rw [Walk.edges_reverse, List.mem_reverse, ← hv12] at hmem_rev
  exact hmem_rev

/-- Every simple path in `tightTreeSimple i` has length at most `2 * i + 1`. -/
private lemma tightTreeSimple_path_length_le {i : ℕ} {a b : TightTreeNode i}
    (p : (tightTreeSimple i).Walk a b) (hp : p.IsPath) :
    p.length ≤ 2 * i + 1 := by
  classical
  have hne : p.support.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_min⟩ := p.support.toFinset.exists_min_image tightTreeRootDist hne
  have hw_supp : w ∈ p.support := List.mem_toFinset.mp hw_mem
  let p1 := (p.takeUntil w hw_supp).reverse
  let p2 := p.dropUntil w hw_supp
  have hp1 : p1.IsPath := (hp.takeUntil hw_supp).reverse
  have hp2 : p2.IsPath := hp.dropUntil hw_supp
  have hsum : p1.length + p2.length = p.length := by
    dsimp only [p1, p2]
    rw [Walk.length_reverse, ← Walk.length_append, Walk.take_spec p hw_supp]
  have hdist_le : ∀ v : TightTreeNode i, tightTreeRootDist v ≤ i + 1 := by
    rintro ⟨b, ⟨d, hd⟩, _⟩; cases b <;> simp [tightTreeRootDist] <;> omega
  have hdist_false_le : ∀ v : TightTreeNode i, v.1 = false → tightTreeRootDist v ≤ i := by
    rintro ⟨b, ⟨d, hd⟩, _⟩ hb; subst hb; simp [tightTreeRootDist]; omega
  -- Helper: any path `q` starting at `w` inside `p.support` has
  -- `rootDist w + q.length = rootDist end`.
  have hinc_path : ∀ {c : TightTreeNode i} (q : (tightTreeSimple i).Walk w c),
      q.IsPath → (∀ v ∈ q.support, v ∈ p.support) →
      tightTreeRootDist w + q.length = tightTreeRootDist c := by
    intro c q hq hsub
    cases q with
    | nil => simp
    | @cons _ w1 _ hw1 rest =>
      have hw1_min : tightTreeRootDist w ≤ tightTreeRootDist w1 :=
        hw_min w1 (List.mem_toFinset.mpr (hsub w1 (List.mem_cons_of_mem w rest.start_mem_support)))
      have hinc : tightTreeRootDist w + 1 = tightTreeRootDist w1 := by
        rcases tightTreeSimple_parent_of_adj hw1 with ⟨hup, _⟩ | ⟨hdown, _⟩
        · exact hup
        · omega
      exact tightTreeSimple_strict_inc_of_first_inc hw1 hinc rest hq
  have hlen1 : tightTreeRootDist w + p1.length = tightTreeRootDist a :=
    hinc_path p1 hp1 fun v hv ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact Walk.support_takeUntil_subset_support p hw_supp hv
  have hlen2 : tightTreeRootDist w + p2.length = tightTreeRootDist b :=
    hinc_path p2 hp2 fun v hv ↦ Walk.support_dropUntil_subset_support p hw_supp hv
  by_cases hw0 : tightTreeRootDist w = 0
  · -- `w = (false, root)`: at most one of `p1, p2` can cross to the `true` side!
    have hnot_both_true : ¬ (a.1 = true ∧ b.1 = true) := by
      rintro ⟨haT, hbT⟩
      -- If a path from `w` (`rootDist = 0`) ends in `true`, its first vertex is `(true, root)`.
      have hfirst_true : ∀ {c : TightTreeNode i} (q : (tightTreeSimple i).Walk w c),
          q.IsPath → (∀ v ∈ q.support, v ∈ p.support) → c.1 = true →
          tightTreeRoot i true ∈ q.support.tail := by
        intro c q hq hsub hcT
        have hlen_pos : 1 ≤ q.length := by
          have := hinc_path q hq hsub
          have hc_pos : 1 ≤ tightTreeRootDist c := by
            rcases c with ⟨bc, ⟨dc, _⟩, _⟩; cases bc <;> simp_all [tightTreeRootDist]
          omega
        obtain ⟨v1, hwv1, rest, hqeq⟩ := walk_cons_decomp' q hlen_pos
        -- Every step along `rest` preserves `.1` once `rootDist ≥ 1`!
        have hv1_dist : tightTreeRootDist v1 = 1 := by
          have hmin1 := hw_min v1 (List.mem_toFinset.mpr
            (hsub v1 (by rw [hqeq]; exact List.mem_cons_of_mem w rest.start_mem_support)))
          rcases tightTreeSimple_parent_of_adj hwv1 with ⟨hup, _⟩ | ⟨hdown, _⟩
          · omega
          · omega
        have hside_pres : ∀ {u1 u2 : TightTreeNode i} (r : (tightTreeSimple i).Walk u1 u2),
            (∀ u ∈ r.support, 1 ≤ tightTreeRootDist u) → u1.1 = u2.1 := by
          intro u1 u2 r
          induction r with
          | nil => intro _; rfl
          | @cons x1 x2 x3 hx12 r' ih =>
            intro hpos
            have hx1_pos : 1 ≤ tightTreeRootDist x1 := hpos x1 List.mem_cons_self
            have hx2_pos : 1 ≤ tightTreeRootDist x2 :=
              hpos x2 (List.mem_cons_of_mem _ r'.start_mem_support)
            have hsame : x1.1 = x2.1 := by
              rcases tightTreeSimple_parent_of_adj hx12 with ⟨_, hpar⟩ | ⟨_, hpar⟩
              · rcases x2 with ⟨b2, ⟨d2, hd2⟩, idx2⟩
                cases d2 with
                | zero =>
                  cases b2 with
                  | false => simp [tightTreeRootDist] at hx2_pos
                  | true =>
                    simp only [tightTreeParent] at hpar
                    rw [← hpar] at hx1_pos; simp [tightTreeRoot, tightTreeRootDist] at hx1_pos
                | succ d2 =>
                  simp only [tightTreeParent] at hpar; rw [← hpar]
              · rcases x1 with ⟨b1, ⟨d1, hd1⟩, idx1⟩
                cases d1 with
                | zero =>
                  cases b1 with
                  | false => simp [tightTreeRootDist] at hx1_pos
                  | true =>
                    simp only [tightTreeParent] at hpar
                    rw [← hpar] at hx2_pos; simp [tightTreeRoot, tightTreeRootDist] at hx2_pos
                | succ d1 =>
                  simp only [tightTreeParent] at hpar; rw [← hpar]
            exact hsame.trans (ih fun u hu ↦ hpos u (List.mem_cons_of_mem _ hu))
        have hrest_pos : ∀ u ∈ rest.support, 1 ≤ tightTreeRootDist u := by
          intro u hu
          have hwu : w ≠ u := fun h ↦
            (List.nodup_cons.mp (hqeq ▸ hq).support_nodup).1 (h ▸ hu)
          have htu_eq : (Walk.cons hwv1 rest).takeUntil u (List.mem_cons_of_mem w hu) =
              Walk.cons hwv1 (rest.takeUntil u hu) := by
            simp only [Walk.takeUntil, hwu, ↓reduceDIte]
          have htu_path : (Walk.cons hwv1 (rest.takeUntil u hu)).IsPath := by
            rw [← htu_eq]; exact (hqeq ▸ hq).takeUntil (List.mem_cons_of_mem w hu)
          have htake := tightTreeSimple_strict_inc_of_first_inc hwv1 (by omega)
            (rest.takeUntil u hu) htu_path
          rw [Walk.length_cons] at htake; omega
        have hv1T : v1.1 = true := (hside_pres rest hrest_pos).trans hcT
        have hv1_eq : v1 = tightTreeRoot i true := by
          rcases v1 with ⟨bv, ⟨dv, hdv⟩, idxv⟩
          dsimp only at hv1T; subst hv1T
          simp only [tightTreeRootDist, ↓reduceIte] at hv1_dist
          have hdv0 : dv = 0 := by omega
          subst hdv0
          exact tightTreeNode_eq_root idxv
        rw [hqeq, Walk.support_cons, List.tail_cons, ← hv1_eq]
        exact rest.start_mem_support
      have h1_mem := hfirst_true p1 hp1 (fun v hv ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hv
        exact Walk.support_takeUntil_subset_support p hw_supp hv) haT
      have h2_mem := hfirst_true p2 hp2
        (fun v hv ↦ Walk.support_dropUntil_subset_support p hw_supp hv) hbT
      have h1_take : tightTreeRoot i true ∈ (p.takeUntil w hw_supp).support := by
        have := List.mem_of_mem_tail h1_mem
        dsimp only [p1] at this
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have hnod := hp.support_nodup
      rw [← Walk.take_spec p hw_supp, Walk.support_append] at hnod
      exact (List.nodup_append.mp hnod).2.2 _ h1_take _ h2_mem rfl
    have ha_le := hdist_le a
    have hb_le := hdist_le b
    cases ha : a.1
    · have := hdist_false_le a ha; omega
    · cases hb : b.1
      · have := hdist_false_le b hb; omega
      · exact (hnot_both_true ⟨ha, hb⟩).elim
  · have ha_le := hdist_le a
    have hb_le := hdist_le b
    omega

/-- The simple graph underlying `G_{3+i}`: `tightTreeSimple i` plus an apex `none` joined to
every leaf `(b, ⟨i, _⟩, idx)`. -/
@[expose] def tightObsSimple (i : ℕ) : SimpleGraph (Option (TightTreeNode i)) where
  Adj u v :=
    match u, v with
    | none, some w => w.2.1.1 = i
    | some w, none => w.2.1.1 = i
    | some w₁, some w₂ => (tightTreeSimple i).Adj w₁ w₂
    | none, none => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some w => exact (tightTreeSimple i).loopless.irrefl w h⟩

/-- `tightObsSimple i` has treewidth at most `2`. -/
private lemma treewidth_tightObsSimple_le_two (i : ℕ) :
    (tightObsSimple i).treewidth ≤ 2 := by
  let T := tightTreeSimple i
  let X : TightTreeNode i → Set (Option (TightTreeNode i)) := fun v ↦
    {none, some v, some (tightTreeParent v)}
  have hTD : (tightObsSimple i).IsTreeDecomposition T X := by
    rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨tightTreeSimple_isTree i, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases x with
      | none => exact ⟨tightTreeRoot i false, by simp [X]⟩
      | some w => exact ⟨w, by simp [X]⟩
    · intro u v hadj
      cases u with
      | none =>
        cases v with
        | none => exact hadj.elim
        | some w => exact ⟨w, by simp [X], by simp [X]⟩
      | some w₁ =>
        cases v with
        | none => exact ⟨w₁, by simp [X], by simp [X]⟩
        | some w₂ =>
          dsimp only [tightObsSimple, tightTreeSimple] at hadj
          rcases hadj with ⟨_, hpar⟩ | ⟨_, hpar⟩
          · exact ⟨w₂, by simp [X, hpar], by simp [X]⟩
          · exact ⟨w₁, by simp [X], by simp [X, hpar]⟩
    · intro x a b
      cases x with
      | none =>
        obtain ⟨p⟩ := tightTreeSimple_connected i a.1 b.1
        let emb : T →g T.induce {t | none ∈ X t} :=
          { toFun := fun t ↦ ⟨t, by simp [X]⟩, map_rel' := fun h ↦ h }
        exact ⟨p.map emb⟩
      | some w =>
        suffices hreach : ∀ z : {t | some w ∈ X t},
            (T.induce {t | some w ∈ X t}).Reachable ⟨w, by simp [X]⟩ z from
          (hreach a).symm.trans (hreach b)
        intro z
        have hz : z.1 = w ∨ tightTreeParent z.1 = w := by
          have := z.2; simp only [Set.mem_ofPred_eq, X, Set.mem_insert_iff,
            Set.mem_singleton_iff, reduceCtorEq, Option.some.injEq, false_or] at this
          rcases this with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        rcases hz with h | h
        · have : z = ⟨w, by simp [X]⟩ := Subtype.ext h
          rw [this]
        · by_cases hwa : z.1 = tightTreeRoot i false
          · have hw_eq : w = tightTreeRoot i false := by
              rw [← h, hwa]; rfl
            have : z = ⟨w, by simp [X]⟩ := Subtype.ext (hwa.trans hw_eq.symm)
            rw [this]
          · have hadj : (T.induce {t | some w ∈ X t}).Adj ⟨w, by simp [X]⟩ z :=
              Or.inl ⟨hwa, h⟩
            exact hadj.reachable
  exact SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.hasTreewidthLe_iff.mpr
    ⟨Fintype.card (TightTreeNode i),
     T.comap (Fintype.equivFin (TightTreeNode i)).symm,
     X ∘ (Fintype.equivFin (TightTreeNode i)).symm,
     SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr
      ⟨by
        let e := (Fintype.equivFin (TightTreeNode i)).symm
        rw [SimpleGraph.isTreeDecomposition_iff] at hTD ⊢
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · refine (connected_iff _).mpr
            ⟨fun a b ↦ ?_, ⟨(Fintype.equivFin (TightTreeNode i)) (tightTreeRoot i false)⟩⟩
          obtain ⟨p⟩ := tightTreeSimple_connected i (e a) (e b)
          let emb : T →g T.comap e :=
            { toFun := e.symm, map_rel' := fun {x y} h ↦ by simpa [e] using h }
          exact ⟨(p.map emb).copy (e.symm_apply_apply a) (e.symm_apply_apply b)⟩
        · intro u c hc
          let emb : T.comap e →g T := { toFun := e, map_rel' := fun h ↦ h }
          exact hTD.1.isAcyclic (c.map emb) (hc.map e.injective)
        · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Function.comp_apply]
          have : x ∈ ⋃ t, X t := by rw [hTD.2.1]; trivial
          rcases Set.mem_iUnion.mp this with ⟨t, ht⟩
          exact ⟨e.symm t, by simpa [e] using ht⟩
        · intro u v huv
          rcases hTD.2.2.1 huv with ⟨t, hu, hv⟩
          exact ⟨e.symm t, by simpa [e] using hu, by simpa [e] using hv⟩
        · intro v a b
          obtain ⟨p⟩ := hTD.2.2.2 v ⟨e a.1, a.2⟩ ⟨e b.1, b.2⟩
          let emb : T.induce {t | v ∈ X t} →g (T.comap e).induce {t | v ∈ X (e t)} :=
            { toFun := fun t ↦ ⟨e.symm t.1, by
                change v ∈ X (e (e.symm t.1)); rw [e.apply_symm_apply]; exact t.2⟩
              map_rel' := fun h ↦ by simpa [e] using h }
          exact ⟨(p.map emb).copy (Subtype.ext (e.symm_apply_apply a.1))
            (Subtype.ext (e.symm_apply_apply b.1))⟩,
       fun t ↦ ⟨Set.toFinite _, by
         let e := (Fintype.equivFin (TightTreeNode i)).symm
         change ({none, some (e t), some (tightTreeParent (e t))} :
           Set (Option (TightTreeNode i))).ncard ≤ 2 + 1
         exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
           ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1)⟩⟩⟩)

/-- Every vertex of `tightTreeSimple i` can reach a leaf in `tightTreeSimple i` avoiding any single
other vertex `v` when `1 ≤ i`. -/
private lemma tightObsSimple_biconnected (i : ℕ) :
    (tightObsSimple i).Connected ∧ ∀ v, ¬ (tightObsSimple i).IsCutVertex v := by
  classical
  have hleaf_reach_apex : ∀ w : TightTreeNode i, w.2.1.1 = i →
      (tightObsSimple i).Adj none (some w) := fun _ h ↦ h
  have hconn : (tightObsSimple i).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨none, fun u ↦ ?_⟩
    cases u with
    | none => exact Reachable.refl _
    | some w =>
      let leaf0 : TightTreeNode i :=
        (false, ⟨⟨i, Nat.lt_succ_self i⟩, ⟨0, pow_pos (by omega) _⟩⟩)
      have h1 : (tightObsSimple i).Adj none (some leaf0) := rfl
      obtain ⟨p⟩ := tightTreeSimple_connected i leaf0 w
      let emb : tightTreeSimple i →g tightObsSimple i :=
        { toFun := some, map_rel' := fun h ↦ h }
      exact h1.reachable.trans ⟨p.map emb⟩
  refine ⟨hconn, fun v hv ↦ ?_⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv
  rcases hv with ⟨a, b, hav, hbv, _, hsep⟩
  suffices hno : ∃ p : (tightObsSimple i).Walk a b, v ∉ p.support from
    let ⟨p, hp⟩ := hno; hp (hsep p)
  cases v with
  | none =>
    cases a with
    | none => exact (hav rfl).elim
    | some wa =>
      cases b with
      | none => exact (hbv rfl).elim
      | some wb =>
        obtain ⟨p⟩ := tightTreeSimple_connected i wa wb
        let emb : tightTreeSimple i →g tightObsSimple i :=
          { toFun := some, map_rel' := fun h ↦ h }
        refine ⟨p.map emb, ?_⟩
        rw [Walk.support_map, List.mem_map]
        rintro ⟨_, _, h⟩; change some _ = none at h; cases h
  | some wv =>
    -- Prove every `u ≠ some wv` reaches `none` in `tightObsSimple i` avoiding `some wv`!
    have hto_none : ∀ u : Option (TightTreeNode i), u ≠ some wv →
        ∃ p : (tightObsSimple i).Walk u none, some wv ∉ p.support := by
      intro u hu
      cases u with
      | none => exact ⟨Walk.nil, by simp⟩
      | some wu =>
        have hwuv : wu ≠ wv := fun h ↦ hu (congrArg some h)
        -- Helper: walk straight down from any node `w` to a leaf along child `0` (strictly
        -- increasing `d` within the same `b`-half).
        have hdown : ∀ (k : ℕ) (w : TightTreeNode i), i - w.2.1.1 = k →
            ∃ (ℓ : TightTreeNode i) (p : (tightTreeSimple i).Walk w ℓ),
              ℓ.2.1.1 = i ∧ p.IsPath ∧ ∀ z ∈ p.support, z.1 = w.1 ∧ w.2.1.1 ≤ z.2.1.1 := by
          intro k
          induction k with
          | zero =>
            intro w hk
            exact ⟨w, Walk.nil, by have := w.2.1.isLt; omega, Walk.IsPath.nil,
              fun z hz ↦ by
                rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ⟨rfl, le_rfl⟩⟩
          | succ k ih =>
            rintro ⟨b, ⟨d, hd⟩, idx⟩ hk
            dsimp only at hk
            have hd_lt : d < i := by omega
            let c : TightTreeNode i :=
              (b, ⟨⟨d + 1, by omega⟩, ⟨idx.1 * (i + 1), by
                rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right idx.isLt (by omega)⟩⟩)
            have hc_par : tightTreeParent c = (b, ⟨⟨d, hd⟩, idx⟩) := by
              dsimp only [c, tightTreeParent]
              refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
              exact Nat.mul_div_cancel _ (by omega)
            have hc_ne : c ≠ tightTreeRoot i false := fun h ↦ by
              have := congrArg (fun z : TightTreeNode i ↦ z.2.1.1) h
              dsimp only [c, tightTreeRoot] at this; omega
            have hadj : (tightTreeSimple i).Adj (b, ⟨⟨d, hd⟩, idx⟩) c := Or.inl ⟨hc_ne, hc_par⟩
            obtain ⟨ℓ, p, hℓ, hp_path, hp⟩ := ih c (by dsimp only [c]; omega)
            have hnot_mem : (b, ⟨⟨d, hd⟩, idx⟩) ∉ p.support := fun h ↦ by
              have := (hp _ h).2; dsimp only [c] at this; omega
            refine ⟨ℓ, Walk.cons hadj p, hℓ, Walk.IsPath.cons hp_path hnot_mem, fun z hz ↦ ?_⟩
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact ⟨rfl, le_rfl⟩
            · have := hp z hz'; dsimp only [c] at this ⊢; exact ⟨this.1, by omega⟩
        by_cases hi0 : i = 0
        · have hleaf : wu.2.1.1 = i := by have := wu.2.1.isLt; omega
          refine ⟨Walk.cons (hleaf_reach_apex wu hleaf).symm Walk.nil, ?_⟩
          simp [hwuv.symm]
        · by_cases hwu_leaf : wu.2.1.1 = i
          · exact ⟨Walk.cons (hleaf_reach_apex wu hwu_leaf).symm Walk.nil, by simp [hwuv.symm]⟩
          · rcases wu with ⟨bu, ⟨du, hdu⟩, idxu⟩
            dsimp only at hwu_leaf
            have hdu_lt : du < i := by omega
            let child (r : Fin (i + 1)) : TightTreeNode i :=
              (bu, ⟨⟨du + 1, by omega⟩, ⟨idxu.1 * (i + 1) + r.1, by
                rw [pow_succ]
                calc idxu.1 * (i + 1) + r.1
                    < idxu.1 * (i + 1) + (i + 1) := Nat.add_lt_add_left r.isLt _
                  _ = (idxu.1 + 1) * (i + 1) := (Nat.succ_mul idxu.1 (i + 1)).symm
                  _ ≤ (i + 1) ^ du * (i + 1) := Nat.mul_le_mul_right _ idxu.isLt⟩⟩)
            have hchild_par : ∀ r : Fin (i + 1),
                tightTreeParent (child r) = (bu, ⟨⟨du, hdu⟩, idxu⟩) := fun r ↦ by
              dsimp only [child, tightTreeParent]
              refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
              change (idxu.1 * (i + 1) + r.1) / (i + 1) = idxu.1
              have h2 := r.isLt
              rw [Nat.mul_comm]
              exact (Nat.mul_add_div (by omega) idxu.1 r.1).trans
                (by rw [Nat.div_eq_of_lt h2, Nat.add_zero])
            have hchild_ne : ∀ r, child r ≠ tightTreeRoot i false := fun r h ↦ by
              have := congrArg (fun z : TightTreeNode i ↦ z.2.1.1) h
              dsimp only [child, tightTreeRoot] at this; omega
            have hchild_adj : ∀ r, (tightTreeSimple i).Adj (bu, ⟨⟨du, hdu⟩, idxu⟩) (child r) :=
              fun r ↦ Or.inl ⟨hchild_ne r, hchild_par r⟩
            have hchild_inj : Function.Injective child := by
              intro r1 r2 heq
              have hval := congrArg (fun z : TightTreeNode i ↦ z.2.2.1) heq
              dsimp only [child] at hval
              exact Fin.ext (by omega)
            let r0 : Fin (i + 1) := ⟨0, by omega⟩
            let r1 : Fin (i + 1) := ⟨1, by omega⟩
            obtain ⟨ℓ0, p0, hℓ0, hp0_path, hp0_ge⟩ := hdown (i - (child r0).2.1.1) (child r0) rfl
            obtain ⟨ℓ1, p1, hℓ1, hp1_path, hp1_ge⟩ := hdown (i - (child r1).2.1.1) (child r1) rfl
            have hnot0 : (bu, ⟨⟨du, hdu⟩, idxu⟩) ∉ p0.support := fun h ↦ by
              have := (hp0_ge _ h).2; dsimp only [child] at this; omega
            have hnot1 : (bu, ⟨⟨du, hdu⟩, idxu⟩) ∉ p1.support := fun h ↦ by
              have := (hp1_ge _ h).2; dsimp only [child] at this; omega
            have hdisj : ∀ z ∈ p0.support, z ∉ p1.support := by
              intro z hz0 hz1
              have hq0 : (Walk.cons (hchild_adj r0) p0).IsPath := Walk.IsPath.cons hp0_path hnot0
              have hq1 : (Walk.cons (hchild_adj r1) p1).IsPath := Walk.IsPath.cons hp1_path hnot1
              have hz_ne : z ≠ (bu, ⟨⟨du, hdu⟩, idxu⟩) := fun h ↦ hnot0 (h ▸ hz0)
              have ht0 : (Walk.cons (hchild_adj r0) p0).takeUntil z (List.mem_cons_of_mem _ hz0) =
                  Walk.cons (hchild_adj r0) (p0.takeUntil z hz0) := by
                simp only [Walk.takeUntil, hz_ne.symm, ↓reduceDIte]
              have ht1 : (Walk.cons (hchild_adj r1) p1).takeUntil z (List.mem_cons_of_mem _ hz1) =
                  Walk.cons (hchild_adj r1) (p1.takeUntil z hz1) := by
                simp only [Walk.takeUntil, hz_ne.symm, ↓reduceDIte]
              have hpeq := congrArg (fun p : (tightTreeSimple i).Path _ z ↦ p.1.getVert 1)
                (((tightTreeSimple_isTree i).isAcyclic.subsingleton_path _ z).elim
                  ⟨_, hq0.takeUntil (List.mem_cons_of_mem _ hz0)⟩
                  ⟨_, hq1.takeUntil (List.mem_cons_of_mem _ hz1)⟩)
              dsimp only at hpeq
              rw [ht0, ht1, Walk.getVert_cons_succ, Walk.getVert_zero,
                Walk.getVert_cons_succ, Walk.getVert_zero] at hpeq
              have hreq := congrArg Fin.val (hchild_inj hpeq)
              dsimp only [r0, r1] at hreq; omega
            let emb : tightTreeSimple i →g tightObsSimple i :=
              { toFun := some, map_rel' := fun h ↦ h }
            by_cases hwv0 : wv ∈ p0.support
            · have hwv1 : wv ∉ p1.support := hdisj wv hwv0
              let q := ((Walk.cons (hchild_adj r1) p1).map emb).append
                (Walk.cons (hleaf_reach_apex ℓ1 hℓ1).symm Walk.nil)
              refine ⟨q, fun hmem ↦ ?_⟩
              rcases (Walk.mem_support_append_iff _ _).mp hmem with hA | hB
              · rw [Walk.support_map, List.mem_map] at hA
                rcases hA with ⟨z, hz, hzeq⟩
                have hzv : z = wv := Option.some.inj hzeq
                subst hzv
                rw [Walk.support_cons, List.mem_cons] at hz
                exact hz.elim hwuv.symm hwv1
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false, reduceCtorEq] at hB
                exact hwv1 (Option.some.inj hB ▸ p1.end_mem_support)
            · let q := ((Walk.cons (hchild_adj r0) p0).map emb).append
                (Walk.cons (hleaf_reach_apex ℓ0 hℓ0).symm Walk.nil)
              refine ⟨q, fun hmem ↦ ?_⟩
              rcases (Walk.mem_support_append_iff _ _).mp hmem with hA | hB
              · rw [Walk.support_map, List.mem_map] at hA
                rcases hA with ⟨z, hz, hzeq⟩
                have hzv : z = wv := Option.some.inj hzeq
                subst hzv
                rw [Walk.support_cons, List.mem_cons] at hz
                exact hz.elim hwuv.symm hwv0
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false, reduceCtorEq] at hB
                exact hwv0 (Option.some.inj hB ▸ p0.end_mem_support)
    obtain ⟨pa, hpa⟩ := hto_none a hav
    obtain ⟨pb, hpb⟩ := hto_none b hbv
    refine ⟨pa.append pb.reverse, fun hmem ↦ ?_⟩
    rcases (Walk.mem_support_append_iff _ _).mp hmem with h1 | h2
    · exact hpa h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hpb h2

/-- Every non-apex vertex of `tightObsSimple i` has simple-graph degree at most `i + 2`. -/
private lemma vdeg_tightObsSimple_nonapex_le (i : ℕ) (w : TightTreeNode i) :
    ((tightObsSimple i).neighborSet (some w)).ncard ≤ i + 2 := by
  classical
  by_cases hi0 : i = 0
  · subst hi0
    have hcard : Fintype.card (Option (TightTreeNode 0)) = 3 := card_option_tightTreeNode_zero
    have hnot : some w ∉ (tightObsSimple 0).neighborSet (some w) := fun h ↦
      (tightObsSimple 0).loopless.irrefl (some w) ((SimpleGraph.mem_neighborSet _ _ _).mp h)
    have hsub : (tightObsSimple 0).neighborSet (some w) ⊆
        ((Finset.univ.erase (some w) : Finset (Option (TightTreeNode 0))) : Set _) := by
      intro x hx
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hx), Finset.mem_univ _⟩)
    calc ((tightObsSimple 0).neighborSet (some w)).ncard
        ≤ ((Finset.univ.erase (some w) : Finset (Option (TightTreeNode 0))) : Set _).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (Finset.univ.erase (some w) : Finset (Option (TightTreeNode 0))).card :=
          Set.ncard_coe_finset _
      _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  · rcases w with ⟨b, ⟨d, hd⟩, idx⟩
    by_cases hdi : d = i
    · -- Leaf (`d = i ≥ 1`): only neighbors are `none` and `some (tightTreeParent w)`.
      have hsub : (tightObsSimple i).neighborSet (some (b, ⟨⟨d, hd⟩, idx⟩)) ⊆
          {none, some (tightTreeParent (b, ⟨⟨d, hd⟩, idx⟩))} := by
        intro u hu
        rw [SimpleGraph.mem_neighborSet] at hu
        cases u with
        | none => exact Set.mem_insert _ _
        | some z =>
          right; rw [Set.mem_singleton_iff, Option.some.injEq]
          dsimp only [tightObsSimple, tightTreeSimple] at hu
          rcases hu with ⟨hne, hpar⟩ | ⟨_, hpar⟩
          · -- `z` cannot have `w` as parent since `w.2.1.1 = i` and `i ≥ 1`!
            exfalso
            rcases z with ⟨bz, ⟨dz, hdz⟩, idxz⟩
            cases dz with
            | zero =>
              cases bz with
              | false => exact hne (tightTreeNode_eq_root idxz)
              | true =>
                simp only [tightTreeParent] at hpar
                have := congrArg (fun v : TightTreeNode i ↦ v.2.1.1) hpar
                dsimp only [tightTreeRoot] at this; omega
            | succ dz =>
              simp only [tightTreeParent] at hpar
              have := congrArg (fun v : TightTreeNode i ↦ v.2.1.1) hpar
              dsimp only at this; omega
          · exact hpar.symm
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]; exact Nat.le_add_left 2 i))
    · -- Internal node (`d < i`): neighbors are `≤ 1` parent/other-root plus `i + 1` children.
      have hd_lt : d < i := by omega
      let child (r : Fin (i + 1)) : Option (TightTreeNode i) :=
        some (b, ⟨⟨d + 1, by omega⟩, ⟨idx.1 * (i + 1) + r.1, by
          rw [pow_succ]
          calc idx.1 * (i + 1) + r.1
              < idx.1 * (i + 1) + (i + 1) := Nat.add_lt_add_left r.isLt _
            _ = (idx.1 + 1) * (i + 1) := (Nat.succ_mul idx.1 (i + 1)).symm
            _ ≤ (i + 1) ^ d * (i + 1) := Nat.mul_le_mul_right _ idx.isLt⟩⟩)
      let extra : Option (TightTreeNode i) :=
        if (b, ⟨⟨d, hd⟩, idx⟩) = tightTreeRoot i false then some (tightTreeRoot i true)
        else some (tightTreeParent (b, ⟨⟨d, hd⟩, idx⟩))
      let S : Finset (Option (TightTreeNode i)) :=
        insert extra (Finset.univ.image child)
      have hsub : (tightObsSimple i).neighborSet (some (b, ⟨⟨d, hd⟩, idx⟩)) ⊆ (S : Set _) := by
        intro u hu
        rw [SimpleGraph.mem_neighborSet] at hu
        cases u with
        | none => exact (hdi hu).elim
        | some z =>
          refine Finset.mem_coe.mpr (Finset.mem_insert.mpr ?_)
          dsimp only [tightObsSimple, tightTreeSimple] at hu
          rcases hu with ⟨hne, hpar⟩ | ⟨hne, hpar⟩
          · -- `tightTreeParent z = (b, d, idx)`
            rcases z with ⟨bz, ⟨dz, hdz⟩, idxz⟩
            cases dz with
            | zero =>
              cases bz with
              | false => exact (hne (tightTreeNode_eq_root idxz)).elim
              | true =>
                left
                simp only [tightTreeParent] at hpar
                have hroot : (b, ⟨⟨d, hd⟩, idx⟩) = tightTreeRoot i false := hpar.symm
                dsimp only [extra]; simp only [hroot, ↓reduceIte]
                exact congrArg some (tightTreeNode_eq_root idxz)
            | succ dz =>
              right
              simp only [tightTreeParent] at hpar
              have hbz : bz = b := congrArg Prod.fst hpar
              have hdz_eq : dz = d := congrArg (fun v : TightTreeNode i ↦ v.2.1.1) hpar
              have hdiv : idxz.1 / (i + 1) = idx.1 := by
                have := congrArg (fun v : TightTreeNode i ↦ v.2.2.1) hpar
                exact this
              refine Finset.mem_image.mpr
                ⟨⟨idxz.1 % (i + 1), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
              dsimp only [child]
              congr 1
              subst hbz; subst hdz_eq
              refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
              dsimp only
              have hdm := Nat.div_add_mod idxz.1 (i + 1)
              rw [hdiv, Nat.mul_comm] at hdm; exact hdm
          · left
            dsimp only [extra]; simp only [hne, ↓reduceIte, hpar]
      have hcardS : S.card ≤ i + 2 := by
        calc S.card
            ≤ (Finset.univ.image child).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ : Finset (Fin (i + 1))).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
          _ = i + 2 := by rw [Finset.card_fin]
      calc ((tightObsSimple i).neighborSet (some (b, ⟨⟨d, hd⟩, idx⟩))).ncard
          ≤ (S : Set _).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = S.card := Set.ncard_coe_finset S
        _ ≤ i + 2 := hcardS

/-- The multigraph `tightObsGraph i` (`G_{3+i}` in `arXiv:2112.07524`, Observation 1): obtained
from `tightObsSimple i` by replicating every edge `i + 2` times. -/
noncomputable def tightObsGraph (i : ℕ) : FinMultigraph := by
  classical
  let V := Option (TightTreeNode i)
  let eqvV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E0 : Finset (Sym2 V) := (tightObsSimple i).edgeFinset
  let eqvE0 : E0 ≃ Fin E0.card := Fintype.equivFinOfCardEq (Fintype.card_coe E0)
  exact
    { n := Fintype.card V
      m := E0.card * (i + 2)
      graph := ⟨fun e : Fin (E0.card * (i + 2)) ↦
        (eqvE0.symm ⟨e.1 / (i + 2),
          Nat.div_lt_of_lt_mul (Nat.mul_comm E0.card (i + 2) ▸ e.isLt)⟩).1.map eqvV⟩
      loopless := by
        rw [Multigraph.isLoopless_iff]
        intro e hdiag
        let s := eqvE0.symm ⟨e.1 / (i + 2),
          Nat.div_lt_of_lt_mul (Nat.mul_comm E0.card (i + 2) ▸ e.isLt)⟩
        have hs_mem : s.1 ∈ (tightObsSimple i).edgeSet :=
          SimpleGraph.mem_edgeFinset.mp s.2
        have hdiag' : (s.1.map eqvV).IsDiag := hdiag
        rcases s with ⟨e0, he0⟩
        dsimp only at hs_mem hdiag'
        revert hs_mem hdiag'
        induction e0 using Sym2.ind with
        | _ a b =>
          intro hs_mem hdiag'
          rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag'
          have hab : a = b := eqvV.injective hdiag'
          subst hab
          exact (tightObsSimple i).loopless.irrefl a hs_mem }

/-- The apex vertex `x` of `tightObsGraph i`. -/
noncomputable def tightObsApex (i : ℕ) : Fin (tightObsGraph i).n :=
  Fintype.equivFin (Option (TightTreeNode i)) none

/-- Graph isomorphism between `(tightObsGraph i).graph.toSimpleGraph` and `tightObsSimple i`. -/
private noncomputable def tightObsGraph_toSimpleGraph_iso (i : ℕ) :
    (tightObsGraph i).graph.toSimpleGraph ≃g tightObsSimple i := by
  classical
  let V := Option (TightTreeNode i)
  let eqvV : V ≃ Fin (tightObsGraph i).n := Fintype.equivFin V
  let E0 : Finset (Sym2 V) := (tightObsSimple i).edgeFinset
  let eqvE0 : E0 ≃ Fin E0.card := Fintype.equivFinOfCardEq (Fintype.card_coe E0)
  refine ⟨eqvV.symm, fun {u v} ↦ ?_⟩
  rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
  constructor
  · intro hadj
    have hne : u ≠ v := fun h ↦ (tightObsSimple i).loopless.irrefl (eqvV.symm u) (h ▸ hadj)
    have hmem : s(eqvV.symm u, eqvV.symm v) ∈ E0 :=
      SimpleGraph.mem_edgeFinset.mpr hadj
    let idx := eqvE0 ⟨s(eqvV.symm u, eqvV.symm v), hmem⟩
    have hlt_m : idx.1 * (i + 2) < (tightObsGraph i).m := by
      change idx.1 * (i + 2) < E0.card * (i + 2)
      exact Nat.mul_lt_mul_of_pos_right idx.isLt (by omega)
    refine ⟨hne, ⟨idx.1 * (i + 2), hlt_m⟩, ?_⟩
    change (eqvE0.symm ⟨idx.1 * (i + 2) / (i + 2), _⟩).1.map eqvV = s(u, v)
    have hdiv : idx.1 * (i + 2) / (i + 2) = idx.1 := Nat.mul_div_cancel _ (by omega)
    have heq : eqvE0.symm ⟨idx.1 * (i + 2) / (i + 2),
        Nat.div_lt_of_lt_mul (Nat.mul_comm E0.card (i + 2) ▸
          Nat.mul_lt_mul_of_pos_right idx.isLt (by omega))⟩ =
        ⟨s(eqvV.symm u, eqvV.symm v), hmem⟩ := by
      have hfin : (⟨idx.1 * (i + 2) / (i + 2), hdiv.symm ▸ idx.isLt⟩ : Fin E0.card) = idx :=
        Fin.ext hdiv
      rw [hfin, Equiv.symm_apply_apply]
    rw [heq, Sym2.map_mk, eqvV.apply_symm_apply, eqvV.apply_symm_apply]
  · rintro ⟨_, e, he⟩
    have he_lt : e.1 < E0.card * (i + 2) := e.isLt
    let s := eqvE0.symm ⟨e.1 / (i + 2),
      Nat.div_lt_of_lt_mul (Nat.mul_comm E0.card (i + 2) ▸ he_lt)⟩
    have hmap : s.1.map eqvV = s(u, v) := he
    have hs_eq : s.1 = s(eqvV.symm u, eqvV.symm v) := by
      have := congrArg (Sym2.map eqvV.symm) hmap
      rw [Sym2.map_map, Sym2.map_mk] at this
      have hid : eqvV.symm ∘ eqvV = id := funext eqvV.symm_apply_apply
      rw [hid, congrFun Sym2.map_id _] at this
      exact this
    have hs_mem : s.1 ∈ (tightObsSimple i).edgeSet := SimpleGraph.mem_edgeFinset.mp s.2
    rw [hs_eq] at hs_mem
    exact hs_mem

/-- Every edge of `tightObsGraph i` has multiplicity at most `i + 2`. -/
private lemma edgeMultiplicity_tightObsGraph_le (i : ℕ) (u v : Fin (tightObsGraph i).n) :
    (tightObsGraph i).graph.edgeMultiplicity u v ≤ i + 2 := by
  classical
  let V := Option (TightTreeNode i)
  let eqvV : V ≃ Fin (tightObsGraph i).n := Fintype.equivFin V
  let E0 : Finset (Sym2 V) := (tightObsSimple i).edgeFinset
  let eqvE0 : E0 ≃ Fin E0.card := Fintype.equivFinOfCardEq (Fintype.card_coe E0)
  rw [Multigraph.edgeMultiplicity_def]
  by_cases hmem : s(eqvV.symm u, eqvV.symm v) ∈ E0
  · let idx := eqvE0 ⟨s(eqvV.symm u, eqvV.symm v), hmem⟩
    have hsub : (Finset.univ.filter fun e : Fin (tightObsGraph i).m ↦
        (tightObsGraph i).graph.ends e = s(u, v)) ⊆
        (Finset.univ : Finset (Fin (i + 2))).image (fun r : Fin (i + 2) ↦
          ⟨idx.1 * (i + 2) + r.1, by
            change idx.1 * (i + 2) + r.1 < E0.card * (i + 2)
            calc idx.1 * (i + 2) + r.1
                < idx.1 * (i + 2) + (i + 2) := Nat.add_lt_add_left r.isLt _
              _ = (idx.1 + 1) * (i + 2) := (Nat.succ_mul idx.1 (i + 2)).symm
              _ ≤ E0.card * (i + 2) := Nat.mul_le_mul_right _ idx.isLt⟩) := by
      intro e he
      have hends := (Finset.mem_filter.mp he).2
      have he_lt : e.1 < E0.card * (i + 2) := e.isLt
      let q : Fin E0.card := ⟨e.1 / (i + 2),
        Nat.div_lt_of_lt_mul (Nat.mul_comm E0.card (i + 2) ▸ he_lt)⟩
      have hmap : (eqvE0.symm q).1.map eqvV = s(u, v) := hends
      have hsq : (eqvE0.symm q).1 = s(eqvV.symm u, eqvV.symm v) := by
        have := congrArg (Sym2.map eqvV.symm) hmap
        rw [Sym2.map_map, Sym2.map_mk] at this
        have hid : eqvV.symm ∘ eqvV = id := funext eqvV.symm_apply_apply
        rw [hid, congrFun Sym2.map_id _] at this
        exact this
      have hq_eq : q = idx := by
        apply eqvE0.symm.injective
        rw [Equiv.symm_apply_apply]; exact Subtype.ext hsq
      have hdiv : e.1 / (i + 2) = idx.1 := congrArg Fin.val hq_eq
      refine Finset.mem_image.mpr ⟨⟨e.1 % (i + 2), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by
        dsimp only
        have hdm := Nat.div_add_mod e.1 (i + 2)
        rw [hdiv, Nat.mul_comm] at hdm; exact hdm)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · have hemp : (Finset.univ.filter fun e : Fin (tightObsGraph i).m ↦
        (tightObsGraph i).graph.ends e = s(u, v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ hends
      have he_lt : e.1 < E0.card * (i + 2) := e.isLt
      let q : Fin E0.card := ⟨e.1 / (i + 2),
        Nat.div_lt_of_lt_mul (Nat.mul_comm E0.card (i + 2) ▸ he_lt)⟩
      have hmap : (eqvE0.symm q).1.map eqvV = s(u, v) := hends
      have hsq : (eqvE0.symm q).1 = s(eqvV.symm u, eqvV.symm v) := by
        have := congrArg (Sym2.map eqvV.symm) hmap
        rw [Sym2.map_map, Sym2.map_mk] at this
        have hid : eqvV.symm ∘ eqvV = id := funext eqvV.symm_apply_apply
        rw [hid, congrFun Sym2.map_id _] at this
        exact this
      exact hmem (hsq ▸ (eqvE0.symm q).2)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- Exact edge-degree of the apex in `tightObsGraph i`: `edeg(x) = 2 * (i + 2) * (i + 1) ^ i`. -/
theorem edeg_tightObsGraph_apex (i : ℕ) :
    edeg (tightObsGraph i).graph (tightObsApex i) = 2 * (i + 2) * (i + 1) ^ i := by
  classical
  let V := Option (TightTreeNode i)
  let eqvV : V ≃ Fin (tightObsGraph i).n := Fintype.equivFin V
  let E0 : Finset (Sym2 V) := (tightObsSimple i).edgeFinset
  let eqvE0 : E0 ≃ Fin E0.card := Fintype.equivFinOfCardEq (Fintype.card_coe E0)
  let leafEdge (p : Bool × Fin ((i + 1) ^ i)) : E0 :=
    ⟨s(none, some (p.1, ⟨⟨i, Nat.lt_succ_self i⟩, p.2⟩)),
      SimpleGraph.mem_edgeFinset.mpr rfl⟩
  let φ : (Bool × Fin ((i + 1) ^ i)) × Fin (i + 2) → Fin (tightObsGraph i).m := fun ⟨p, r⟩ ↦
    ⟨(eqvE0 (leafEdge p)).1 * (i + 2) + r.1, by
      change (eqvE0 (leafEdge p)).1 * (i + 2) + r.1 < E0.card * (i + 2)
      calc (eqvE0 (leafEdge p)).1 * (i + 2) + r.1
          < (eqvE0 (leafEdge p)).1 * (i + 2) + (i + 2) := Nat.add_lt_add_left r.isLt _
        _ = ((eqvE0 (leafEdge p)).1 + 1) * (i + 2) := (Nat.succ_mul _ _).symm
        _ ≤ E0.card * (i + 2) := Nat.mul_le_mul_right _ (eqvE0 (leafEdge p)).isLt⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨p1, r1⟩ ⟨p2, r2⟩ h
    have hval := congrArg Fin.val h; dsimp only [φ] at hval
    have hr1 := r1.isLt; have hr2 := r2.isLt
    have hdiv : (eqvE0 (leafEdge p1)).1 = (eqvE0 (leafEdge p2)).1 := by
      have h1 := congrArg (· / (i + 2)) hval
      rw [Nat.mul_comm _ (i + 2), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, Nat.add_zero,
        Nat.mul_comm _ (i + 2), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hr2, Nat.add_zero] at h1
      exact h1
    have hr : r1 = r2 := Fin.ext (by
      have h1 := congrArg (· % (i + 2)) hval
      rw [Nat.mul_comm _ (i + 2), Nat.mul_add_mod, Nat.mod_eq_of_lt hr1,
        Nat.mul_comm _ (i + 2), Nat.mul_add_mod, Nat.mod_eq_of_lt hr2] at h1
      exact h1)
    have hle : leafEdge p1 = leafEdge p2 := eqvE0.injective (Fin.ext hdiv)
    have hs := congrArg Subtype.val hle; dsimp only [leafEdge] at hs
    rcases Sym2.eq_iff.mp hs with ⟨_, hsome⟩ | ⟨habs, _⟩
    · have h1 := Option.some.inj hsome
      have hb : p1.1 = p2.1 := (Prod.mk.inj h1).1
      rcases p1 with ⟨b1, j1⟩; rcases p2 with ⟨b2, j2⟩
      dsimp only at hb; subst hb
      have hj : j1 = j2 := eq_of_heq (Sigma.ext_iff.mp (Prod.mk.inj h1).2).2
      subst hj; subst hr; rfl
    · cases habs
  have hrange : {e : Fin (tightObsGraph i).m | (tightObsGraph i).graph.Inc e (tightObsApex i)} =
      Set.range φ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_range, Multigraph.inc_iff]
    constructor
    · intro hinc
      have he_lt : e.1 < E0.card * (i + 2) := e.isLt
      let q : Fin E0.card := ⟨e.1 / (i + 2),
        Nat.div_lt_of_lt_mul (Nat.mul_comm E0.card (i + 2) ▸ he_lt)⟩
      have hmem_map : eqvV none ∈ (eqvE0.symm q).1.map eqvV := hinc
      rw [Sym2.mem_map] at hmem_map
      rcases hmem_map with ⟨a, ha, haeq⟩
      have ha0 : a = none := eqvV.injective haeq
      subst ha0
      have hs_mem : (eqvE0.symm q).1 ∈ (tightObsSimple i).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp (eqvE0.symm q).2
      rcases Sym2.mem_iff_exists.mp ha with ⟨u, hu⟩
      rw [hu] at hs_mem
      cases u with
      | none => exact ((tightObsSimple i).loopless.irrefl none hs_mem).elim
      | some w =>
        rcases w with ⟨b, ⟨d, hd⟩, idx⟩
        have hdi : d = i := hs_mem
        subst d
        have hqe : eqvE0.symm q = leafEdge (b, idx) := Subtype.ext hu
        have hq_eq : q = eqvE0 (leafEdge (b, idx)) := by
          rw [← hqe, Equiv.apply_symm_apply]
        have hdiv : e.1 / (i + 2) = (eqvE0 (leafEdge (b, idx))).1 := congrArg Fin.val hq_eq
        refine ⟨((b, idx), ⟨e.1 % (i + 2), Nat.mod_lt _ (by omega)⟩), Fin.ext ?_⟩
        dsimp only [φ]
        have hdm := Nat.div_add_mod e.1 (i + 2)
        rw [hdiv, Nat.mul_comm] at hdm; exact hdm
    · rintro ⟨⟨p, r⟩, rfl⟩
      change eqvV none ∈ (eqvE0.symm ⟨(φ (p, r)).1 / (i + 2), _⟩).1.map eqvV
      have hdiv : (φ (p, r)).1 / (i + 2) = (eqvE0 (leafEdge p)).1 := by
        dsimp only [φ]
        have hr := r.isLt
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
      have hfin : (⟨(φ (p, r)).1 / (i + 2), hdiv.symm ▸ (eqvE0 (leafEdge p)).isLt⟩ : Fin E0.card) =
          eqvE0 (leafEdge p) :=
        Fin.ext hdiv
      rw [hfin, Equiv.symm_apply_apply]
      exact Sym2.mem_map.mpr ⟨none, Sym2.mem_mk_left _ _, rfl⟩
  rw [edeg_eq, hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.mul_right_comm]

/-- Every non-apex vertex of `tightObsGraph i` has vertex-degree at most `i + 2`. -/
private lemma vdeg_tightObsGraph_nonapex_le (i : ℕ) (v : Fin (tightObsGraph i).n)
    (hv : v ≠ tightObsApex i) : vdeg (tightObsGraph i).graph v ≤ i + 2 := by
  let iso := tightObsGraph_toSimpleGraph_iso i
  have hcard : vdeg (tightObsGraph i).graph v = ((tightObsSimple i).neighborSet (iso v)).ncard := by
    rw [vdeg_eq]
    have himg : (tightObsSimple i).neighborSet (iso v) =
        iso '' (tightObsGraph i).graph.toSimpleGraph.neighborSet v := by
      ext x
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro h; refine ⟨iso.symm x, ?_, iso.apply_symm_apply x⟩
        exact (iso.map_rel_iff).mp (by rwa [iso.apply_symm_apply])
      · rintro ⟨y, hy, rfl⟩; exact iso.map_rel_iff.mpr hy
    rw [himg, Set.ncard_image_of_injective _ iso.injective]
  rw [hcard]
  have hne : iso v ≠ none := fun h ↦ hv (iso.injective (h.trans (by
    dsimp only [iso, tightObsGraph_toSimpleGraph_iso, tightObsApex]
    exact ((Fintype.equivFin (Option (TightTreeNode i))).symm_apply_apply none).symm)))
  cases h : iso v with
  | none => exact (hne h).elim
  | some w => exact vdeg_tightObsSimple_nonapex_le i w

/-- `tightObsGraph i` has treewidth at most `2`. -/
theorem treewidth_tightObsGraph_le_two (i : ℕ) :
    (tightObsGraph i).graph.toSimpleGraph.treewidth ≤ 2 := by
  let iso := tightObsGraph_toSimpleGraph_iso i
  have h2 := treewidth_tightObsSimple_le_two i
  rw [SimpleGraph.treewidth_le_iff, SimpleGraph.hasTreewidthLe_iff] at h2 ⊢
  rcases h2 with ⟨k, T, X, hTD⟩
  rw [SimpleGraph.isTreeDecompositionOfWidthLe_iff, SimpleGraph.isTreeDecomposition_iff] at hTD
  refine ⟨k, T, fun t ↦ iso.symm '' X t, SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr ⟨?_, ?_⟩⟩
  · rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨hTD.1.1, ?_, ?_, ?_⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      have : iso x ∈ ⋃ t, X t := by rw [hTD.1.2.1]; trivial
      rcases Set.mem_iUnion.mp this with ⟨t, ht⟩
      exact ⟨t, iso x, ht, iso.symm_apply_apply x⟩
    · intro u v huv
      rcases hTD.1.2.2.1 (iso.map_rel_iff.mpr huv) with ⟨t, hu, hv⟩
      exact ⟨t, ⟨iso u, hu, iso.symm_apply_apply u⟩, ⟨iso v, hv, iso.symm_apply_apply v⟩⟩
    · intro v
      have heq : {t | v ∈ iso.symm '' X t} = {t | iso v ∈ X t} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, iso.apply_symm_apply]; exact hy,
          fun hv ↦ ⟨iso v, hv, iso.symm_apply_apply v⟩⟩
      rw [heq]; exact hTD.1.2.2.2 (iso v)
  · intro t
    refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_image_of_injective _ iso.symm.injective]
    exact (hTD.2 t).2

/-- `tightObsGraph i` is biconnected (connected with no cut vertex). -/
theorem biconnected_tightObsGraph (i : ℕ) :
    (tightObsGraph i).graph.toSimpleGraph.Connected ∧
    ∀ v : Fin (tightObsGraph i).n, ¬ (tightObsGraph i).graph.toSimpleGraph.IsCutVertex v := by
  let iso := tightObsGraph_toSimpleGraph_iso i
  obtain ⟨hconn, hncut⟩ := tightObsSimple_biconnected i
  refine ⟨?_, fun v hv ↦ hncut (iso v) ?_⟩
  · obtain ⟨u0⟩ := hconn.nonempty
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨iso.symm u0⟩⟩
    obtain ⟨p⟩ := hconn (iso a) (iso b)
    exact ⟨(p.map iso.symm.toHom).copy (iso.symm_apply_apply a) (iso.symm_apply_apply b)⟩
  · exact iso.isCutVertex_iff.mpr hv

/-- Exponential lower bound on `etw(G_{3+i})`:
`2 * (i + 2) * (i + 1) ^ i ≤ etw (tightObsGraph i).graph ^ 2` (hence also
`2 * (i + 1) ^ (i + 1) ≤ etw (tightObsGraph i).graph ^ 2`). -/
theorem etw_tightObsGraph_sq_ge (i : ℕ) :
    2 * (i + 2) * (i + 1) ^ i ≤ etw (tightObsGraph i).graph ^ 2 := by
  obtain ⟨hconn, hncut⟩ := biconnected_tightObsGraph i
  have hsq := biconnected_edeg_le_etw_sq (tightObsGraph i).loopless hconn hncut (tightObsApex i)
  rwa [edeg_tightObsGraph_apex] at hsq

/-- Any simple path in `tightObsSimple i` avoiding the apex `none` lifts to a simple path in
`tightTreeSimple i` of the same length. -/
private lemma lift_path_tightObsSimple_to_tree {i : ℕ} {w1 w2 : TightTreeNode i}
    (r : (tightObsSimple i).Walk (some w1) (some w2)) (hr : r.IsPath) (hno : none ∉ r.support) :
    ∃ r' : (tightTreeSimple i).Walk w1 w2, r'.IsPath ∧ r'.length = r.length := by
  suffices h : ∀ {u1 u2 : Option (TightTreeNode i)} (r : (tightObsSimple i).Walk u1 u2),
      r.IsPath → none ∉ r.support →
      ∀ (w1 w2 : TightTreeNode i), u1 = some w1 → u2 = some w2 →
        ∃ r' : (tightTreeSimple i).Walk w1 w2,
          r'.IsPath ∧ r'.length = r.length ∧ r'.support.map some = r.support from
    let ⟨r', hp', hl', _⟩ := h r hr hno w1 w2 rfl rfl; ⟨r', hp', hl'⟩
  intro u1 u2 r
  induction r with
  | @nil u =>
    intro _ _ w1 w2 h1 h2
    subst h1
    have h12 : w1 = w2 := Option.some.inj h2
    subst h12; exact ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
  | @cons u1 u2 u3 hadj rest ih =>
    intro hr hno w1 w3 h1 h3
    subst h1
    cases u2 with
    | none => exact (hno (List.mem_cons_of_mem _ rest.start_mem_support)).elim
    | some w2 =>
      obtain ⟨r', hr', hlen', hmap'⟩ :=
        ih hr.of_cons (fun h ↦ hno (List.mem_cons_of_mem _ h)) w2 w3 rfl h3
      have hw1_not : w1 ∉ r'.support := fun h ↦
        (List.nodup_cons.mp hr.support_nodup).1 (by
          rw [← hmap']; exact List.mem_map.mpr ⟨w1, h, rfl⟩)
      have hadj' : (tightTreeSimple i).Adj w1 w2 := hadj
      exact ⟨Walk.cons hadj' r', Walk.IsPath.cons hr' hw1_not,
        by rw [Walk.length_cons, Walk.length_cons, hlen'],
        by rw [Walk.support_cons, List.map_cons, hmap', Walk.support_cons]⟩

/-- For `t ≥ 4` and any `S ⊇ fanInteriorPathEdges t`, `subdivideEdges (fanGraph t) S` contains
a simple path avoiding vertex `0` of length at least `2 * t - 4`. -/
private lemma exists_path_avoiding_zero_subdivide_fan {t : ℕ} (ht : 4 ≤ t)
    (S : Finset (Fin (fanGraph t).m)) (hS : fanInteriorPathEdges t ⊆ S) :
    let D := subdivideEdges (fanGraph t) S
    ∃ (a b : Fin D.n) (p : D.graph.toSimpleGraph.Walk a b),
      p.IsPath ∧ (⟨0, by change 0 < t + 1 + S.card; omega⟩ : Fin D.n) ∉ p.support ∧
      2 * t - 4 ≤ p.length := by
  classical
  intro D
  let orig (v : ℕ) (hv : v < t + 1) : Fin D.n :=
    ⟨v, by change v < t + 1 + S.card; omega⟩
  have hpath_step : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j < t),
      ∃ p : D.graph.toSimpleGraph.Walk (orig j (by omega)) (orig (j + 1) (by omega)),
        p.IsPath ∧
        (∀ z ∈ p.support, z ≠ orig j (by omega) → z ≠ orig (j + 1) (by omega) →
          ∃ k : Fin S.card, z.1 = t + 1 + k.1 ∧ ((subdivEquiv S).symm k).1 = t + (j - 1)) ∧
        (if 2 ≤ j ∧ j + 1 < t then 2 else 1) ≤ p.length := by
    intro j hj1 hj
    let e : Fin (fanGraph t).m := ⟨t + (j - 1), by change t + (j - 1) < t + (t - 1); omega⟩
    have he_ends : (fanGraph t).graph.ends e =
        s((⟨j, by change j < t + 1; omega⟩ : Fin (fanGraph t).n),
          ⟨j + 1, by change j + 1 < t + 1; omega⟩) := by
      change fanEnds t ⟨e.1, e.isLt⟩ = _
      dsimp only [e]; rw [fanEnds_eq]
      have hge : ¬ t + (j - 1) < t := by omega
      simp only [hge, ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by dsimp only; omega)
    have hlink_e := edgeEnd_isLink (fanGraph t) e
    have hAB : s(edgeEndA (fanGraph t) e, edgeEndB (fanGraph t) e) =
        s((⟨j, by change j < t + 1; omega⟩ : Fin (fanGraph t).n),
          ⟨j + 1, by change j + 1 < t + 1; omega⟩) := by
      rw [← hlink_e.ends_eq, he_ends]
    by_cases heS : e ∈ S
    · let idx : Fin S.card := subdivEquiv S ⟨e, heS⟩
      let w : Fin D.n := ⟨t + 1 + idx.1, by change t + 1 + idx.1 < t + 1 + S.card; omega⟩
      let vA : Fin D.n := ⟨(edgeEndA (fanGraph t) e).1, by
        have hlt := (edgeEndA (fanGraph t) e).isLt
        change (edgeEndA (fanGraph t) e).1 < t + 1 at hlt
        change _ < t + 1 + S.card; omega⟩
      let vB : Fin D.n := ⟨(edgeEndB (fanGraph t) e).1, by
        have hlt := (edgeEndB (fanGraph t) e).isLt
        change (edgeEndB (fanGraph t) e).1 < t + 1 at hlt
        change _ < t + 1 + S.card; omega⟩
      have hlink1 : D.graph.ends ⟨e.1, by
          have := e.isLt; change e.1 < (fanGraph t).m + S.card; omega⟩ = s(vA, w) := by
        change subdivideEdgesEnds (fanGraph t) S ⟨e.1, by have := e.isLt; omega⟩ = s(vA, w)
        exact subdivideEdgesEnds_orig_mem (G := fanGraph t) (S := S) e.isLt heS
      have hlink2 : D.graph.ends ⟨(fanGraph t).m + idx.1, by
          change _ < (fanGraph t).m + S.card; omega⟩ = s(w, vB) := by
        change subdivideEdgesEnds (fanGraph t) S ⟨(fanGraph t).m + idx.1, by omega⟩ = s(w, vB)
        rw [subdivideEdgesEnds_second (by dsimp only; omega)]
        have hsub_eq : (⟨(fanGraph t).m + idx.1 - (fanGraph t).m, by omega⟩ : Fin S.card) = idx :=
          Fin.ext (by dsimp only; omega)
        congr 1
        · exact Fin.ext (by
            change t + 1 + ((fanGraph t).m + idx.1 - (fanGraph t).m) = t + 1 + idx.1; omega)
        · exact Fin.ext (by
            change (edgeEndB (fanGraph t) ((subdivEquiv S).symm _).1).1 =
              (edgeEndB (fanGraph t) e).1
            rw [hsub_eq, Equiv.symm_apply_apply])
      have hadjA : D.graph.toSimpleGraph.Adj vA w :=
        (Multigraph.toSimpleGraph_adj _).mpr ((D.graph.adj_iff).mpr
          ⟨fun h ↦ by
            have hv := congrArg Fin.val h; have hl := (edgeEndA (fanGraph t) e).isLt
            change (edgeEndA (fanGraph t) e).1 < t + 1 at hl; dsimp only [vA, w] at hv; omega,
           _, hlink1⟩)
      have hadjB : D.graph.toSimpleGraph.Adj w vB :=
        (Multigraph.toSimpleGraph_adj _).mpr ((D.graph.adj_iff).mpr
          ⟨fun h ↦ by
            have hv := congrArg Fin.val h; have hl := (edgeEndB (fanGraph t) e).isLt
            change (edgeEndB (fanGraph t) e).1 < t + 1 at hl; dsimp only [vB, w] at hv; omega,
           _, hlink2⟩)
      have hneAB : orig j (by omega) ≠ orig (j + 1) (by omega) := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [orig] at this; omega
      have hne_w1 : w ≠ orig j (by omega) := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [w, orig] at this; omega
      have hne_w2 : w ≠ orig (j + 1) (by omega) := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [w, orig] at this; omega
      have hpath2 : ∃ hadj1 : D.graph.toSimpleGraph.Adj (orig j (by omega)) w,
          ∃ hadj2 : D.graph.toSimpleGraph.Adj w (orig (j + 1) (by omega)), True := by
        rcases Sym2.eq_iff.mp hAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hAv : (edgeEndA (fanGraph t) e).1 = j := congrArg Fin.val hA
          have hBv : (edgeEndB (fanGraph t) e).1 = j + 1 := congrArg Fin.val hB
          have hA' : vA = orig j (by omega) := Fin.ext hAv
          have hB' : vB = orig (j + 1) (by omega) := Fin.ext hBv
          exact ⟨hA' ▸ hadjA, hB' ▸ hadjB, trivial⟩
        · have hAv : (edgeEndA (fanGraph t) e).1 = j + 1 := congrArg Fin.val hA
          have hBv : (edgeEndB (fanGraph t) e).1 = j := congrArg Fin.val hB
          have hA' : vA = orig (j + 1) (by omega) := Fin.ext hAv
          have hB' : vB = orig j (by omega) := Fin.ext hBv
          exact ⟨(hB' ▸ hadjB).symm, (hA' ▸ hadjA).symm, trivial⟩
      obtain ⟨h1, h2, _⟩ := hpath2
      refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
        Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hne_w2]))
          (by simp [hne_w1.symm, hneAB]),
        fun z hz hzj hzj1 ↦ ?_, by split_ifs <;> simp⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact (hzj rfl).elim
      · exact ⟨idx, rfl, by rw [Equiv.symm_apply_apply]⟩
      · exact (hzj1 rfl).elim
    · have hnot_int : ¬ (2 ≤ j ∧ j + 1 < t) := by
        rintro ⟨hj2, hjt⟩
        apply heS; apply hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [e]; omega⟩
      have hlink1 : D.graph.ends ⟨e.1, by
          have := e.isLt; change e.1 < (fanGraph t).m + S.card; omega⟩ =
          s(orig j (by omega), orig (j + 1) (by omega)) := by
        change subdivideEdgesEnds (fanGraph t) S ⟨e.1, by have := e.isLt; omega⟩ = _
        rw [subdivideEdgesEnds_orig_notMem e.isLt heS]
        let emb : Fin (fanGraph t).n → Fin D.n :=
          fun v ↦ ⟨v.1, by
            have hlt := v.isLt; change v.1 < t + 1 at hlt; change v.1 < t + 1 + S.card; omega⟩
        have hmap : Sym2.map emb ((fanGraph t).graph.ends e) =
            s(orig j (by omega), orig (j + 1) (by omega)) := by
          rw [he_ends, Sym2.map_mk]
        rw [← hmap, (edgeEnd_isLink (fanGraph t) e).ends_eq, Sym2.map_mk]; rfl
      have hadj : D.graph.toSimpleGraph.Adj (orig j (by omega)) (orig (j + 1) (by omega)) :=
        (Multigraph.toSimpleGraph_adj _).mpr ((D.graph.adj_iff).mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [orig] at this; omega, _, hlink1⟩)
      refine ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]),
        fun z hz hzj hzj1 ↦ ?_, by simp only [hnot_int, ↓reduceIte]; exact le_rfl⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact (hzj rfl).elim
      · exact (hzj1 rfl).elim
  have hbuild : ∀ (m : ℕ) (hm : m < t),
      ∃ p : D.graph.toSimpleGraph.Walk (orig 1 (by omega)) (orig (m + 1) (by omega)),
        p.IsPath ∧
        (∀ z ∈ p.support,
          (1 ≤ z.1 ∧ z.1 ≤ m + 1) ∨
          ∃ k : Fin S.card, z.1 = t + 1 + k.1 ∧
            t ≤ ((subdivEquiv S).symm k).1 ∧ ((subdivEquiv S).symm k).1 < t + m) ∧
        (if m = 0 then 0 else if m = 1 then 1
          else if m + 1 < t then 2 * m - 1 else 2 * m - 2) ≤ p.length := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Walk.nil, Walk.IsPath.nil, fun z hz ↦ ?_, by simp⟩
      rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; left; dsimp only [orig]; omega
    | succ m ih =>
      intro hm
      obtain ⟨p_prev, hp_prev, hsupp_prev, hlen_prev⟩ := ih (by omega)
      obtain ⟨p_step, hp_step, hsupp_step, hlen_step⟩ := hpath_step (m + 1) (by omega) hm
      have hdisj : ∀ z ∈ p_prev.support, z ∈ p_step.support.tail → False := by
        intro z hz1 hz2
        have hz_ne_start : z ≠ orig (m + 1) (by omega) := by
          have hnod := hp_step.support_nodup
          have hcons : p_step.support = orig (m + 1) (by omega) :: p_step.support.tail := by
            cases hs : p_step.support with
            | nil => exact (Walk.support_ne_nil _ hs).elim
            | cons hd tl =>
              have hhd : hd = orig (m + 1) (by omega) := by
                have := Walk.head_support p_step
                simp only [hs, List.head_cons] at this; exact this
              rw [hhd]; rfl
          rw [hcons, List.nodup_cons] at hnod
          intro h; rw [h] at hz2; exact hnod.1 hz2
        have hz_step := List.mem_of_mem_tail hz2
        by_cases hze : z = orig (m + 2) (by omega)
        · rcases hsupp_prev z hz1 with ⟨_, hle⟩ | ⟨k, hk, _, _⟩
          · rw [hze] at hle; dsimp only [orig] at hle; omega
          · rw [hze] at hk; dsimp only [orig] at hk; omega
        · obtain ⟨k2, hk2, he2⟩ := hsupp_step z hz_step hz_ne_start hze
          rcases hsupp_prev z hz1 with ⟨_, hle⟩ | ⟨k1, hk1, _, hlt1⟩
          · omega
          · have hk12 : k1 = k2 := Fin.ext (by omega)
            rw [hk12, he2] at hlt1; omega
      refine ⟨p_prev.append p_step, ?_, fun z hz ↦ ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_append]
        exact List.nodup_append.mpr ⟨hp_prev.support_nodup, hp_step.support_nodup.tail,
          fun a ha b hb heq ↦ hdisj a ha (heq ▸ hb)⟩
      · rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
        · rcases hsupp_prev z h1 with ⟨hlo, hhi⟩ | ⟨k, hk, hlo, hhi⟩
          · left; omega
          · right; exact ⟨k, hk, hlo, by omega⟩
        · by_cases hz1 : z = orig (m + 1) (by omega)
          · left; rw [hz1]; dsimp only [orig]; omega
          · by_cases hz2 : z = orig (m + 2) (by omega)
            · left; rw [hz2]; dsimp only [orig]; omega
            · obtain ⟨k, hk, he⟩ := hsupp_step z h2 hz1 hz2
              right; exact ⟨k, hk, by omega, by omega⟩
      · rw [Walk.length_append]
        split_ifs at hlen_step hlen_prev ⊢ <;> omega
  obtain ⟨p, hp, hsupp, hlen⟩ := hbuild (t - 1) (by omega)
  refine ⟨orig 1 (by omega), orig ((t - 1) + 1) (by omega), p, hp, fun h0 ↦ ?_, ?_⟩
  · rcases hsupp _ h0 with ⟨hlo, _⟩ | ⟨k, hk, _, _⟩
    · dsimp only at hlo; omega
    · dsimp only at hk; omega
  · have hne0 : ¬ t - 1 = 0 := by omega
    have hne1 : ¬ t - 1 = 1 := by omega
    have hnotLt : ¬ t - 1 + 1 < t := by omega
    simp only [hne0, hne1, hnotLt, ↓reduceIte] at hlen
    omega

/-- Shared exclusion argument for both `tildeFan (3 + i)` and `dotFan (3 + i)` inside
`tightObsGraph i`. -/
private lemma not_weakTopMinor_subdivide_fan_tightObsGraph (i : ℕ)
    (S : Finset (Fin (fanGraph (3 + i)).m))
    (hS : fanInteriorPathEdges (3 + i) ⊆ S) :
    ¬ WeakTopMinor (subdivideEdges (fanGraph (3 + i)) S) (tightObsGraph i) := by
  intro hwtp
  by_cases hi0 : i = 0
  · subst hi0
    have hn := hwtp.n_le
    have hcard : (tightObsGraph 0).n = 3 := card_option_tightTreeNode_zero
    have hge4 : 4 ≤ (subdivideEdges (fanGraph (3 + 0)) S).n := by
      change 4 ≤ 3 + 0 + 1 + S.card; omega
    omega
  · obtain ⟨a, b, p, hp, hno, hlen⟩ :=
      exists_path_avoiding_zero_subdivide_fan (t := 3 + i) (by omega) S hS
    let v0 : Fin (subdivideEdges (fanGraph (3 + i)) S).n :=
      ⟨0, by change 0 < 3 + i + 1 + S.card; omega⟩
    have hv0_deg : 3 + i ≤ vdeg (subdivideEdges (fanGraph (3 + i)) S).graph v0 := by
      rw [((isSimpleMultigraph_fanGraph (3 + i)).subdivideEdges S).vdeg_eq_edeg]
      have h1 := edeg_subdivideEdges_orig (fanGraph (3 + i)) S
        ⟨0, by change 0 < 3 + i + 1; omega⟩
      rw [edeg_fanGraph (by omega)] at h1; simp only [↓reduceIte] at h1
      exact ((congrArg (edeg (subdivideEdges (fanGraph (3 + i)) S).graph) (Fin.ext rfl)).trans
        h1).ge
    obtain ⟨x0, a', b', q, hx0_deg, hq_path, hq_no, hq_len⟩ :=
      hwtp.exists_path_avoiding_of_vdeg_ge (d := 3 + i) (L := 2 * (3 + i) - 4) (by omega)
        v0 hv0_deg p hp hno hlen
    have hx0_eq : x0 = tightObsApex i := by
      by_contra hne; have := vdeg_tightObsGraph_nonapex_le i x0 hne; omega
    subst hx0_eq
    let iso := tightObsGraph_toSimpleGraph_iso i
    have hq_no_none : none ∉ (q.map iso.toHom).support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨u, hu, hu_eq⟩
      have hueq : u = tightObsApex i := iso.injective (hu_eq.trans (by
        dsimp only [iso, tightObsGraph_toSimpleGraph_iso, tightObsApex]
        exact ((Fintype.equivFin (Option (TightTreeNode i))).symm_apply_apply none).symm))
      exact hq_no (hueq ▸ hu)
    cases ha : iso a' with
    | none => exact hq_no_none (ha ▸ (q.map iso.toHom).start_mem_support)
    | some wa =>
      cases hb : iso b' with
      | none => exact hq_no_none (hb ▸ (q.map iso.toHom).end_mem_support)
      | some wb =>
        let q' := (q.map iso.toHom).copy ha hb
        have hq'_path : q'.IsPath := by
          rw [Walk.isPath_def, Walk.support_copy]
          exact (hq_path.map iso.injective).support_nodup
        have hq'_no : none ∉ q'.support := by rw [Walk.support_copy]; exact hq_no_none
        obtain ⟨r', hr', hlen'⟩ := lift_path_tightObsSimple_to_tree q' hq'_path hq'_no
        have hbound := tightTreeSimple_path_length_le r' hr'
        have hql : q'.length = q.length := by rw [Walk.length_copy, Walk.length_map]
        omega

/-- **Observation 1** (`arXiv:2112.07524`, Section 5): for every `i : ℕ`, `tightObsGraph i`
(`G_{3+i}`) contains none of the five universal obstructions `etwUnivObs j i` (`j : Fin 5`)
as a weak topological minor. -/
theorem observation1_excludes_etwUnivObs (i : ℕ) (j : Fin 5) :
    ¬ WeakTopMinor (etwUnivObs j i) (tightObsGraph i) := by
  intro hwtp
  fin_cases j <;>
    simp only [etwUnivObs_mk_zero, etwUnivObs_mk_one, etwUnivObs_mk_two, etwUnivObs_mk_three,
      etwUnivObs_mk_four] at hwtp
  · have hex := hwtp.exists_edgeMultiplicity_ge (d := 3 + i) (by omega)
      ⟨⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, by rw [edgeMultiplicity_thetaGraph]⟩
    rcases hex with ⟨u, v, huv⟩
    have hle := edgeMultiplicity_tightObsGraph_le i u v
    omega
  · have hcnt := hwtp.count_vdeg_ge_le (d := 3 + i) (by omega)
    have hsimple := isSimpleMultigraph_dotTheta (k := 3 + i) (by omega)
    let v0 : Fin (dotTheta (3 + i)).n := ⟨0, by
      change 0 < (thetaGraph (3 + i)).n + _; have := thetaGraph_n (3 + i); omega⟩
    let v1 : Fin (dotTheta (3 + i)).n := ⟨1, by
      change 1 < (thetaGraph (3 + i)).n + _; have := thetaGraph_n (3 + i); omega⟩
    have hv0_deg : 3 + i ≤ vdeg (dotTheta (3 + i)).graph v0 := by
      rw [hsimple.vdeg_eq_edeg]
      have h1 := edeg_subdivideEdges_orig (thetaGraph (3 + i))
        (Finset.univ.filter fun e ↦ ∀ v ∈ (thetaGraph (3 + i)).graph.ends e,
          3 ≤ edeg (thetaGraph (3 + i)).graph v) ⟨0, Nat.zero_lt_two⟩
      rw [edeg_thetaGraph] at h1
      exact ((congrArg (edeg (dotTheta (3 + i)).graph) (Fin.ext rfl)).trans h1).ge
    have hv1_deg : 3 + i ≤ vdeg (dotTheta (3 + i)).graph v1 := by
      rw [hsimple.vdeg_eq_edeg]
      have h1 := edeg_subdivideEdges_orig (thetaGraph (3 + i))
        (Finset.univ.filter fun e ↦ ∀ v ∈ (thetaGraph (3 + i)).graph.ends e,
          3 ≤ edeg (thetaGraph (3 + i)).graph v) ⟨1, Nat.one_lt_two⟩
      rw [edeg_thetaGraph] at h1
      exact ((congrArg (edeg (dotTheta (3 + i)).graph) (Fin.ext rfl)).trans h1).ge
    have hge2 :
        2 ≤ {v : Fin (dotTheta (3 + i)).n | 3 + i ≤ vdeg (dotTheta (3 + i)).graph v}.ncard := by
      have hsub : ({v0, v1} : Set _) ⊆
          {v : Fin (dotTheta (3 + i)).n | 3 + i ≤ vdeg (dotTheta (3 + i)).graph v} := by
        rintro x (rfl | rfl)
        · exact hv0_deg
        · exact hv1_deg
      calc 2 = ({v0, v1} : Set _).ncard := (Set.ncard_pair (fun h ↦ by
            have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega)).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle1 :
        {v : Fin (tightObsGraph i).n | 3 + i ≤ vdeg (tightObsGraph i).graph v}.ncard ≤ 1 := by
      have hsub : {v : Fin (tightObsGraph i).n | 3 + i ≤ vdeg (tightObsGraph i).graph v} ⊆
          {tightObsApex i} := by
        intro v hv
        have hv' : 3 + i ≤ vdeg (tightObsGraph i).graph v := hv
        rw [Set.mem_singleton_iff]
        by_contra hne
        have := vdeg_tightObsGraph_nonapex_le i v hne
        omega
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
    omega
  · exact not_weakTopMinor_subdivide_fan_tightObsGraph i (fanInteriorPathEdges (3 + i))
      (Finset.Subset.refl _) hwtp
  · let S_dot : Finset (Fin (fanGraph (3 + i)).m) :=
      Finset.univ.filter fun e ↦
        ∀ v ∈ (fanGraph (3 + i)).graph.ends e, 3 ≤ edeg (fanGraph (3 + i)).graph v
    have hS : fanInteriorPathEdges (3 + i) ⊆ S_dot := by
      intro e he
      have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
      change v ∈ fanEnds (3 + i) ⟨e.1, e.isLt⟩ at hv
      rw [fanEnds_eq] at hv
      have hnot : ¬ e.1 < 3 + i := by omega
      simp only [hnot, ↓reduceDIte] at hv
      have hv' : (⟨v.1, v.isLt⟩ : Fin (3 + i + 1)) ∈
          s(⟨e.1 - (3 + i) + 1, by omega⟩, ⟨e.1 - (3 + i) + 2, by omega⟩) := hv
      rw [Sym2.mem_iff] at hv'
      rw [edeg_fanGraph (by omega)]
      rcases hv' with hv' | hv' <;>
        have hval := congrArg Fin.val hv' <;>
        dsimp only at hval <;>
        split_ifs <;> omega
    exact not_weakTopMinor_subdivide_fan_tightObsGraph i S_dot hS hwtp
  · have htw1 := le_treewidth_dotWall (r := 3 + i) (by omega)
    have htw2 := hwtp.treewidth_le
    have htw3 := treewidth_tightObsGraph_le_two i
    omega

/-- Consequence of Observation 1: for every `i ≥ 1`, `familyParam WeakTopMinor etwUnivObs
(tightObsGraph i) < i`, demonstrating that the exponential gap in Theorem 7 is tight. -/
theorem familyParam_tightObsGraph_lt {i : ℕ} (hi : 1 ≤ i) :
    familyParam WeakTopMinor etwUnivObs (tightObsGraph i) < i := by
  by_contra hge
  push Not at hge
  have hpos : 0 < familyParam WeakTopMinor etwUnivObs (tightObsGraph i) := by omega
  obtain ⟨j, hj⟩ := exists_of_pos_familyParam (bddAbove_etwUnivObs _) hpos
  have hmono : WeakTopMinor (etwUnivObs j i)
      (etwUnivObs j (familyParam WeakTopMinor etwUnivObs (tightObsGraph i))) := by
    have hrec : ∀ d : ℕ, WeakTopMinor (etwUnivObs j i) (etwUnivObs j (i + d)) := by
      intro d
      induction d with
      | zero => exact WeakTopMinor.refl _
      | succ d ih =>
        exact ih.trans ((isMonotoneFamily_iff.mp (claim1_etwUnivObs_monotone j)) (i + d))
    have hdiff : i + (familyParam WeakTopMinor etwUnivObs (tightObsGraph i) - i) =
        familyParam WeakTopMinor etwUnivObs (tightObsGraph i) := by omega
    exact hdiff ▸ hrec (familyParam WeakTopMinor etwUnivObs (tightObsGraph i) - i)
  exact observation1_excludes_etwUnivObs i j (hmono.trans hj)

end Observation1

end Papers.arxiv_2112_07524
