module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.BlossomDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blossom Base Rotation for Edmonds' Weighted Blossom Algorithm

This module implements and proves correctness of recursive base rotation `BlossomTree.rotateAux`
for nested odd-cycle blossom trees defined in `BlossomDefs.lean`. Given a valid, tight,
internally-matched blossom tree `B` whose base is currently unmatched and any target vertex
`u ∈ B.verts`, `rotateAux` flips the matching along the even-length cycle path from the old base
child to the child containing `u` (using `reverseNode` + iterated two-step shifts + recursion) so
that `u` becomes the new unmatched base while preserving validity, tightness, vertex set, height,
and the odd-set dual multiset.

## Main definitions

* `Papers.arxiv_2112_10199.BlossomTree.reverseNode`: cycle reversal keeping the base fixed.
* `Papers.arxiv_2112_10199.BlossomTree.findChildIdx`: locate the child containing `u`.
* `Papers.arxiv_2112_10199.BlossomTree.rotateAux`: height-bounded recursive blossom rotation.

## Main results

* `BlossomTree.reverseNode_spec`: invariants preserved by cycle reversal.
* `BlossomTree.rotateAux_spec`: full correctness of recursive blossom rotation.
-/

public section

namespace Papers.arxiv_2112_10199

namespace BlossomTree

/-! ### Cycle reversal -/

/-- Reverse the orientation of the odd cycle of a `node` while keeping its base child `cs[0]`
fixed (zero change to `mate`). -/
@[expose] def reverseNode {N : ℕ} : BlossomTree N → BlossomTree N
  | .leaf v => .leaf v
  | .node [] es z => .node [] es z
  | .node (c0 :: rest) es z => .node (c0 :: rest.reverse) (es.map Prod.swap).reverse z

/-- Unfolding `reverseNode` on a non-empty `node` blossom. -/
@[simp] theorem reverseNode_node_cons {N : ℕ} (c0 : BlossomTree N) (rest : List (BlossomTree N))
    (es : List (Fin N × Fin N)) (z : ℝ) :
    (BlossomTree.node (c0 :: rest) es z).reverseNode =
      .node (c0 :: rest.reverse) (es.map Prod.swap).reverse z := rfl

/-- `reverseNode` preserves vertex sets, base, height, odd-set duals (up to permutation),
validity, internal matching, and tightness. -/
theorem reverseNode_spec {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {blossoms : List (Finset (Fin N) × ℝ)} {mate : Fin N → Option (Fin N)} {dflt : Fin N}
    (hm : IsMatching mate) {B : BlossomTree N} (hval : B.Valid) (hmat : B.Matches mate dflt)
    (ht : B.Tight G y blossoms) :
    let B' := B.reverseNode
    B'.verts = B.verts ∧
    B'.base dflt = B.base dflt ∧
    B'.height = B.height ∧
    B'.oddDuals.Perm B.oddDuals ∧
    B'.Valid ∧
    B'.Matches mate dflt ∧
    B'.Tight G y blossoms := by
  cases B with
  | leaf v => exact ⟨rfl, rfl, rfl, List.Perm.refl _, hval, hmat, ht⟩
  | node cs es z =>
    cases cs with
    | nil =>
      rw [valid_node_iff] at hval; simp at hval
    | cons c0 rest =>
      dsimp only [reverseNode]
      have hlen : (c0 :: rest.reverse).length = (c0 :: rest).length := by simp
      have hperm_cs : (c0 :: rest.reverse).Perm (c0 :: rest) :=
        List.Perm.cons c0 (List.reverse_perm rest)
      have hverts : (BlossomTree.node (c0 :: rest.reverse) (es.map Prod.swap).reverse z).verts =
          (BlossomTree.node (c0 :: rest) es z).verts := by
        ext u
        rw [mem_verts_node_iff, mem_verts_node_iff]
        exact exists_congr fun c => by rw [hperm_cs.mem_iff]
      have hbase : (BlossomTree.node (c0 :: rest.reverse) (es.map Prod.swap).reverse z).base dflt =
          (BlossomTree.node (c0 :: rest) es z).base dflt := rfl
      have hheight : (BlossomTree.node (c0 :: rest.reverse) (es.map Prod.swap).reverse z).height =
          (BlossomTree.node (c0 :: rest) es z).height := by
        rw [height_node, height_node]; congr 1
        have hfold_max : ∀ (l₁ l₂ : List (BlossomTree N)) (acc : ℕ), l₁.Perm l₂ →
            l₁.foldl (fun a c => max a c.height) acc =
              l₂.foldl (fun a c => max a c.height) acc := by
          intro l₁ l₂ acc hp
          induction hp generalizing acc with
          | nil => rfl
          | cons x _ ih => simp only [List.foldl_cons]; exact ih _
          | swap x y l => simp only [List.foldl_cons]; congr 1; omega
          | trans _ _ ih1 ih2 => exact (ih1 acc).trans (ih2 acc)
        exact hfold_max _ _ 0 hperm_cs
      have hduals :
          (BlossomTree.node (c0 :: rest.reverse) (es.map Prod.swap).reverse z).oddDuals.Perm
            (BlossomTree.node (c0 :: rest) es z).oddDuals := by
        rw [oddDuals_node, oddDuals_node, hverts]
        exact List.Perm.cons _ (hperm_cs.flatMap fun _ _ => List.Perm.refl _)
      set L := (c0 :: rest).length
      have hL_eq : L = rest.length + 1 := rfl
      have hget_cs : ∀ (i : ℕ) (hi : i < L),
          (c0 :: rest.reverse)[i]'(by simp [hL_eq] at hi ⊢; omega) =
            (c0 :: rest)[if i = 0 then 0 else L - i]'(by split_ifs <;> omega) := by
        intro i hi
        cases i with
        | zero => simp
        | succ i' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, List.getElem_cons_succ, List.getElem_reverse]
          have hsub : L - (i' + 1) = (rest.length - 1 - i') + 1 := by omega
          have h1 : (c0 :: rest)[L - (i' + 1)]'(by omega) =
              (c0 :: rest)[(rest.length - 1 - i') + 1]'(by simp; omega) := by
            congr 1
          rw [h1, List.getElem_cons_succ]
      rw [valid_node_iff] at hval
      rcases hval with ⟨hodd_L, hlen3, helen, hz, hcs_val, hdisj, hed⟩
      rw [matches_node_iff] at hmat
      rw [tight_node_iff] at ht
      have hval' : (BlossomTree.node (c0 :: rest.reverse) (es.map Prod.swap).reverse z).Valid := by
        rw [valid_node_iff]
        refine ⟨by simpa [hlen], by omega, by simp [helen], hz,
          fun c hc => hcs_val c (hperm_cs.mem_iff.mp hc), ?_, ?_⟩
        · intro i j hi hj hne
          rw [hget_cs i (by omega), hget_cs j (by omega)]
          refine hdisj _ _ _ _ ?_
          split_ifs <;> omega
        · intro i hi he
          have hget_e : ((es.map Prod.swap).reverse[i]'he) =
              (es[L - 1 - i]'(by omega)).swap := by
            rw [List.getElem_reverse, List.getElem_map]
            congr 1; simp [helen, L]
          rw [hget_e, Prod.fst_swap, Prod.snd_swap]
          have hprev := hed (L - 1 - i) (by omega) (by omega)
          have hmod1 : (L - 1 - i + 1) % L = if i = 0 then 0 else L - i := by
            split_ifs with hi0
            · subst hi0; have : L - 1 - 0 + 1 = L := by omega
              rw [this, Nat.mod_self]
            · have : L - 1 - i + 1 = L - i := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : (if (i + 1) % L = 0 then 0 else L - (i + 1) % L) = L - 1 - i := by
            by_cases hil : i + 1 = L
            · rw [hil, Nat.mod_self, ite_eq_left rfl]; omega
            · have hlt : i + 1 < L := by omega
              rw [Nat.mod_eq_of_lt hlt, ite_eq_right (by omega)]; omega
          rw [hget_cs i (by omega), hget_cs ((i + 1) % (c0 :: rest.reverse).length) (by
            rw [hlen]; exact Nat.mod_lt _ (by omega))]
          refine ⟨?_, ?_⟩
          · simpa only [L, hmod1] using hprev.2
          · simpa only [L, hlen, hmod2] using hprev.1
      have hmat' : (BlossomTree.node (c0 :: rest.reverse) (es.map Prod.swap).reverse z).Matches
          mate dflt := by
        rw [matches_node_iff]
        refine ⟨fun c hc => hmat.1 c (hperm_cs.mem_iff.mp hc), ?_⟩
        intro i hi he hi_odd
        have hget_e : ((es.map Prod.swap).reverse[i]'he) = (es[L - 1 - i]'(by omega)).swap := by
          rw [List.getElem_reverse, List.getElem_map]
          congr 1; simp [helen, L]
        rw [hget_e, Prod.fst_swap, Prod.snd_swap]
        have hprev_odd : (L - 1 - i) % 2 = 1 := by
          obtain ⟨q, hq⟩ := hodd_L; omega
        obtain ⟨ha, hb, hme⟩ := hmat.2 (L - 1 - i) (by omega) (by omega) hprev_odd
        have hmod1 : (L - 1 - i + 1) % L = if i = 0 then 0 else L - i := by
          split_ifs with hi0
          · omega
          · have : L - 1 - i + 1 = L - i := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (if (i + 1) % L = 0 then 0 else L - (i + 1) % L) = L - 1 - i := by
          have hlt : i + 1 < L := by
            obtain ⟨q, hq⟩ := hodd_L; omega
          rw [Nat.mod_eq_of_lt hlt, ite_eq_right (by omega)]; omega
        rw [hget_cs i (by omega), hget_cs ((i + 1) % (c0 :: rest.reverse).length) (by
          rw [hlen]; exact Nat.mod_lt _ (by omega))]
        refine ⟨?_, ?_, (hm _ _ hme).2⟩
        · simpa only [L, hmod1] using hb
        · simpa only [L, hlen, hmod2] using ha
      have ht' : (BlossomTree.node (c0 :: rest.reverse) (es.map Prod.swap).reverse z).Tight
          G y blossoms := by
        rw [tight_node_iff]
        refine ⟨fun c hc => ht.1 c (hperm_cs.mem_iff.mp hc), fun e he => ?_⟩
        rw [List.mem_reverse, List.mem_map] at he
        obtain ⟨e0, he0, rfl⟩ := he
        rw [Prod.fst_swap, Prod.snd_swap, G.w_symm, edgeDual_symm]
        exact ht.2 e0 he0
      exact ⟨hverts, hbase, hheight, hduals, hval', hmat', ht'⟩

/-! ### Child lookup and recursive rotation -/

/-- Find the index of the child in `cs` containing vertex `u`. -/
@[expose] def findChildIdx {N : ℕ} (u : Fin N) : List (BlossomTree N) → ℕ
  | [] => 0
  | c :: rest => if u ∈ c.verts then 0 else 1 + findChildIdx u rest

/-- If `u` lies in some child of `cs`, `findChildIdx u cs` returns a valid index whose child
contains `u`. -/
theorem findChildIdx_spec {N : ℕ} {u : Fin N} :
    ∀ {cs : List (BlossomTree N)}, (∃ c ∈ cs, u ∈ c.verts) →
      ∃ h : findChildIdx u cs < cs.length, u ∈ (cs[findChildIdx u cs]'h).verts := by
  intro cs
  induction cs with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons c rest ih =>
    intro hex
    by_cases huc : u ∈ c.verts
    · have h0 : findChildIdx u (c :: rest) = 0 := by simp [findChildIdx, huc]
      refine ⟨by rw [h0]; exact Nat.zero_lt_succ _, ?_⟩
      simpa [h0] using huc
    · have hrest : ∃ c' ∈ rest, u ∈ c'.verts := by
        obtain ⟨c', hc', hu'⟩ := hex
        rcases List.mem_cons.mp hc' with rfl | hr
        · exact absurd hu' huc
        · exact ⟨c', hr, hu'⟩
      obtain ⟨hidx, hu_in⟩ := ih hrest
      have h1 : findChildIdx u (c :: rest) = 1 + findChildIdx u rest := by
        simp [findChildIdx, huc]
      refine ⟨by rw [h1]; simp; omega, ?_⟩
      have hget : (c :: rest)[findChildIdx u (c :: rest)]'(by rw [h1]; simp; omega) =
          rest[findChildIdx u rest]'hidx := by
        simp only [h1, Nat.one_add, List.getElem_cons_succ]
      rw [hget]; exact hu_in

/-- Advance `k` two-step rotations along a blossom cycle using child rotator `rot`. -/
private def rotateIterTwo {N : ℕ}
    (rot : BlossomTree N → (Fin N → Option (Fin N)) → Fin N →
      BlossomTree N × (Fin N → Option (Fin N))) :
    ℕ → BlossomTree N → (Fin N → Option (Fin N)) →
      BlossomTree N × (Fin N → Option (Fin N))
  | 0, cur, m => (cur, m)
  | k + 1, .node (c0 :: c1 :: rest) (e0 :: e1 :: erest) z', m =>
    let m1 := unlinkPair m e1.1 e1.2
    let (c0', m2) := rot c0 m1 e0.1
    let (c1', m3) := rot c1 m2 e0.2
    let m4 := linkPair m3 e0.1 e0.2
    rotateIterTwo rot k (.node (rest ++ [c0', c1']) (erest ++ [e0, e1]) z') m4
  | _ + 1, cur, m => (cur, m)

/-- Rotate a blossom tree `B` (with height bound `h`) so that vertex `u ∈ B.verts` becomes its
new base, updating `mate` strictly inside `B.verts` along the even-length cycle path from the old
base child to the child containing `u`. -/
def rotateAux {N : ℕ} (dflt : Fin N) :
    ℕ → BlossomTree N → (Fin N → Option (Fin N)) → Fin N →
      BlossomTree N × (Fin N → Option (Fin N))
  | 0, B, mate, _ => (B, mate)
  | _ + 1, .leaf v, mate, _ => (.leaf v, mate)
  | h + 1, .node cs es z, mate, u =>
    let idx := findChildIdx u cs
    let B₁ := if idx % 2 = 1 then (BlossomTree.node cs es z).reverseNode else .node cs es z
    let steps := if idx % 2 = 1 then (cs.length - idx) / 2 else idx / 2
    let (B₂, m₂) := rotateIterTwo (rotateAux dflt h) steps B₁ mate
    match B₂ with
    | .node (c0 :: rest) es' z' =>
      let (c0', m₃) := rotateAux dflt h c0 m₂ u
      (.node (c0' :: rest) es' z', m₃)
    | other => (other, m₂)

/-- Correctness of one two-step rotation on a `node` given an inductive hypothesis on height `h`. -/
private theorem stepRotateTwo_spec {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {blossoms : List (Finset (Fin N) × ℝ)} {dflt : Fin N} {h : ℕ}
    (ih : ∀ (B : BlossomTree N) (mate : Fin N → Option (Fin N)) (u : Fin N),
      B.height ≤ h → B.Valid → B.Matches mate dflt → B.Tight G y blossoms →
      IsMatching mate → mate (B.base dflt) = none → u ∈ B.verts →
      let (B', mate') := rotateAux dflt h B mate u
      B'.verts = B.verts ∧ B'.base dflt = u ∧ B'.height = B.height ∧
      B'.oddDuals.Perm B.oddDuals ∧ B'.Valid ∧ B'.Matches mate' dflt ∧
      B'.Tight G y blossoms ∧ IsMatching mate' ∧ mate' u = none ∧
      (∀ x ∉ B.verts, mate' x = mate x) ∧
      (∀ a b, mate' a = some b → mate a = some b ∨ G.w a b = edgeDual y blossoms a b))
    {c0 c1 : BlossomTree N} {rest : List (BlossomTree N)}
    {e0 e1 : Fin N × Fin N} {erest : List (Fin N × Fin N)} {z : ℝ}
    {mate : Fin N → Option (Fin N)}
    (hht : (BlossomTree.node (c0 :: c1 :: rest) (e0 :: e1 :: erest) z).height ≤ h + 1)
    (hval : (BlossomTree.node (c0 :: c1 :: rest) (e0 :: e1 :: erest) z).Valid)
    (hmat : (BlossomTree.node (c0 :: c1 :: rest) (e0 :: e1 :: erest) z).Matches mate dflt)
    (ht : (BlossomTree.node (c0 :: c1 :: rest) (e0 :: e1 :: erest) z).Tight G y blossoms)
    (hm : IsMatching mate)
    (hfree0 : mate (c0.base dflt) = none) :
    let m1 := unlinkPair mate e1.1 e1.2
    let (c0', m2) := rotateAux dflt h c0 m1 e0.1
    let (c1', m3) := rotateAux dflt h c1 m2 e0.2
    let m4 := linkPair m3 e0.1 e0.2
    let B' := BlossomTree.node (rest ++ [c0', c1']) (erest ++ [e0, e1]) z
    let B := BlossomTree.node (c0 :: c1 :: rest) (e0 :: e1 :: erest) z
    B'.verts = B.verts ∧
    B'.height = B.height ∧
    B'.oddDuals.Perm B.oddDuals ∧
    B'.Valid ∧
    B'.Matches m4 dflt ∧
    B'.Tight G y blossoms ∧
    IsMatching m4 ∧
    m4 (B'.base dflt) = none ∧
    (∀ x ∉ B.verts, m4 x = mate x) ∧
    (∀ a b, m4 a = some b → mate a = some b ∨ G.w a b = edgeDual y blossoms a b) := by
  set cs := c0 :: c1 :: rest
  set es := e0 :: e1 :: erest
  set B := BlossomTree.node cs es z
  rw [valid_node_iff] at hval
  rcases hval with ⟨hodd_L, hlen3, helen, hz, hcs_val, hdisj, hed⟩
  rw [matches_node_iff] at hmat
  rw [tight_node_iff] at ht
  have hrest_ne : rest ≠ [] := by intro h0; simp [cs, h0] at hlen3
  have hc0_val : c0.Valid := hcs_val c0 List.mem_cons_self
  have hc1_val : c1.Valid := hcs_val c1 (List.mem_cons_of_mem c0 List.mem_cons_self)
  have hc0_ht : c0.height ≤ h := by
    have hlt : c0.height < B.height :=
      height_lt_of_mem (es := es) (z := z) (List.mem_cons_self : c0 ∈ cs)
    omega
  have hc1_ht : c1.height ≤ h := by
    have hlt : c1.height < B.height :=
      height_lt_of_mem (es := es) (z := z)
        (List.mem_cons_of_mem c0 List.mem_cons_self : c1 ∈ cs)
    omega
  have hdisj_01 : Disjoint c0.verts c1.verts := by
    have hd := hdisj 0 1 (by simp [cs]) (by simp [cs]) (by omega)
    simpa only [cs, List.getElem_cons_zero, List.getElem_cons_succ] using hd
  have hdisj_0r : ∀ c ∈ rest, Disjoint c0.verts c.verts := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hd := hdisj 0 (j + 2) (by simp [cs]) (by simp [cs]; omega) (by omega)
    simpa only [cs, List.getElem_cons_zero, List.getElem_cons_succ] using hd
  have hdisj_1r : ∀ c ∈ rest, Disjoint c1.verts c.verts := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hd := hdisj 1 (j + 2) (by simp [cs]) (by simp [cs]; omega) (by omega)
    simpa only [cs, List.getElem_cons_zero, List.getElem_cons_succ] using hd
  have he0_mem : e0.1 ∈ c0.verts ∧ e0.2 ∈ c1.verts := by
    have h0 := hed 0 (by simp [cs]) (by simp [es])
    have hmod : (0 + 1) % cs.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at h0
    simpa only [cs, es, List.getElem_cons_zero, List.getElem_cons_succ] using h0
  have he1_mat : e1.1 = c1.base dflt ∧
      e1.2 = (rest[0]'(List.length_pos_of_ne_nil hrest_ne)).base dflt ∧
      mate e1.1 = some e1.2 := by
    have h1 := hmat.2 1 (by simp [cs]) (by simp [es]) (by omega)
    have hmod : (1 + 1) % cs.length = 2 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at h1
    simpa only [cs, es, List.getElem_cons_zero, List.getElem_cons_succ] using h1
  have he1_1_in : e1.1 ∈ c1.verts := he1_mat.1 ▸ base_mem_verts hc1_val
  have he1_2_in : e1.2 ∈ (rest[0]'(List.length_pos_of_ne_nil hrest_ne)).verts :=
    he1_mat.2.1 ▸ base_mem_verts (hcs_val _ (List.mem_cons_of_mem c0 (List.mem_cons_of_mem c1
      (List.getElem_mem _))))
  -- Step 1: `m1 = unlinkPair mate e1.1 e1.2`.
  set m1 := unlinkPair mate e1.1 e1.2
  have hm1 : IsMatching m1 := isMatching_unlinkPair hm he1_mat.2.2
  have hm1_c0 : ∀ x ∈ c0.verts, m1 x = mate x := fun x hx =>
    unlinkPair_of_ne mate (fun h => Finset.disjoint_left.mp hdisj_01 hx (h ▸ he1_1_in))
      (fun h => Finset.disjoint_left.mp (hdisj_0r _ (List.getElem_mem _)) hx (h ▸ he1_2_in))
  have hm1_c1_ne : ∀ x ∈ c1.verts, x ≠ e1.1 → m1 x = mate x := fun x hx hne =>
    unlinkPair_of_ne mate hne
      (fun h => Finset.disjoint_left.mp (hdisj_1r _ (List.getElem_mem _)) hx (h ▸ he1_2_in))
  have hm1_c0_base : m1 (c0.base dflt) = none := by
    rw [hm1_c0 _ (base_mem_verts hc0_val)]; exact hfree0
  have hm1_c1_base : m1 (c1.base dflt) = none := by
    rw [← he1_mat.1]; exact unlinkPair_left mate e1.1 e1.2
  have hm1_mat_c0 : c0.Matches m1 dflt :=
    matches_congr hc0_val (fun x hx => (hm1_c0 x hx).symm) (hmat.1 c0 List.mem_cons_self)
  have hm1_mat_c1 : c1.Matches m1 dflt := by
    have hnot_e1 : ∀ {T : BlossomTree N}, T.Valid → T.Matches mate dflt →
        (∀ x ∈ T.verts, x ≠ e1.1 → m1 x = mate x) →
        (mate e1.1 = some e1.2 → e1.2 ∉ T.verts) → T.Matches m1 dflt := by
      intro T
      induction T using BlossomTree.ind with
      | hleaf _ => intro _ _ _ _; exact matches_leaf _ _ _
      | hnode tcs tes tz tih =>
        intro htval htmat hteq hte2
        rw [valid_node_iff] at htval
        rw [matches_node_iff] at htmat ⊢
        refine ⟨fun tc htc => tih tc htc (htval.2.2.2.2.1 tc htc) (htmat.1 tc htc)
          (fun x hx hne => hteq x ((mem_verts_node_iff tcs tes tz x).mpr ⟨tc, htc, hx⟩) hne)
          (fun hm1e hmem => hte2 hm1e ((mem_verts_node_iff tcs tes tz _).mpr ⟨tc, htc, hmem⟩)), ?_⟩
        intro i hi he hodd
        obtain ⟨ha, hb, hme⟩ := htmat.2 i hi he hodd
        refine ⟨ha, hb, ?_⟩
        have ha_mem : (tes[i]'he).1 ∈ (BlossomTree.node tcs tes tz).verts :=
          (mem_verts_node_iff tcs tes tz _).mpr ⟨tcs[i]'hi, List.getElem_mem _,
            (htval.2.2.2.2.2.2 i hi he).1⟩
        have hb_mem : (tes[i]'he).2 ∈ (BlossomTree.node tcs tes tz).verts :=
          (mem_verts_node_iff tcs tes tz _).mpr
            ⟨tcs[(i + 1) % tcs.length]'(Nat.mod_lt _ (by omega)), List.getElem_mem _,
            (htval.2.2.2.2.2.2 i hi he).2⟩
        have hne : (tes[i]'he).1 ≠ e1.1 := by
          intro hEq; rw [hEq, he1_mat.2.2] at hme
          have h2 : e1.2 = (tes[i]'he).2 := Option.some.inj hme
          exact hte2 he1_mat.2.2 (h2 ▸ hb_mem)
        rw [hteq _ ha_mem hne]; exact hme
    exact hnot_e1 hc1_val (hmat.1 c1 (List.mem_cons_of_mem c0 List.mem_cons_self))
      hm1_c1_ne (fun _ hmem =>
        Finset.disjoint_left.mp (hdisj_1r _ (List.getElem_mem _)) hmem he1_2_in)
  -- Step 2: rotate `c0` to `e0.1`.
  set r0 := rotateAux dflt h c0 m1 e0.1
  set c0' := r0.1
  set m2 := r0.2
  obtain ⟨hc0'_v, hc0'_b, hc0'_h, hc0'_d, hc0'_val, hc0'_mat, hc0'_t, hm2, hm2_e01, hm2_out,
      hm2_tight⟩ :=
    ih c0 m1 e0.1 hc0_ht hc0_val hm1_mat_c0 (ht.1 c0 List.mem_cons_self) hm1 hm1_c0_base he0_mem.1
  have hm2_out' : ∀ x ∉ c0.verts, m2 x = m1 x := hm2_out
  -- Step 3: rotate `c1` to `e0.2`.
  have hm2_c1 : ∀ x ∈ c1.verts, m2 x = m1 x := fun x hx =>
    hm2_out' x (Finset.disjoint_right.mp hdisj_01 hx)
  have hm2_c1_base : m2 (c1.base dflt) = none := by
    rw [hm2_c1 _ (base_mem_verts hc1_val)]; exact hm1_c1_base
  have hm2_mat_c1 : c1.Matches m2 dflt :=
    matches_congr hc1_val (fun x hx => (hm2_c1 x hx).symm) hm1_mat_c1
  set r1 := rotateAux dflt h c1 m2 e0.2
  set c1' := r1.1
  set m3 := r1.2
  obtain ⟨hc1'_v, hc1'_b, hc1'_h, hc1'_d, hc1'_val, hc1'_mat, hc1'_t, hm3, hm3_e02, hm3_out,
      hm3_tight⟩ :=
    ih c1 m2 e0.2 hc1_ht hc1_val hm2_mat_c1 (ht.1 c1 (List.mem_cons_of_mem c0 List.mem_cons_self))
      hm2 hm2_c1_base he0_mem.2
  have hm3_out' : ∀ x ∉ c1.verts, m3 x = m2 x := hm3_out
  -- Step 4: link `(e0.1, e0.2)`.
  set m4 := linkPair m3 e0.1 e0.2
  have he0_ne : e0.1 ≠ e0.2 := fun hEq =>
    Finset.disjoint_left.mp hdisj_01 he0_mem.1 (hEq ▸ he0_mem.2)
  have hm3_e01 : m3 e0.1 = none := by
    rw [hm3_out' e0.1 (Finset.disjoint_left.mp hdisj_01 he0_mem.1)]; exact hm2_e01
  have hm4 : IsMatching m4 := isMatching_linkPair hm3 he0_ne hm3_e01 hm3_e02
  -- Step 5: verify all properties of `B' = node (rest ++ [c0', c1']) (erest ++ [e0, e1]) z`.
  set cs' := rest ++ [c0', c1']
  set es' := erest ++ [e0, e1]
  set B' := BlossomTree.node cs' es' z
  have hlen_cs' : cs'.length = cs.length := by simp [cs', cs]
  have hlen_es' : es'.length = es.length := by simp [es', es]
  have hverts' : B'.verts = B.verts := by
    ext u
    rw [mem_verts_node_iff, mem_verts_node_iff]
    simp only [cs', cs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨c, hrest | rfl | rfl, hu⟩
      · exact ⟨c, Or.inr (Or.inr hrest), hu⟩
      · exact ⟨c0, Or.inl rfl, hc0'_v ▸ hu⟩
      · exact ⟨c1, Or.inr (Or.inl rfl), hc1'_v ▸ hu⟩
    · rintro ⟨c, rfl | rfl | hrest, hu⟩
      · exact ⟨c0', Or.inr (Or.inl rfl), hc0'_v.symm ▸ hu⟩
      · exact ⟨c1', Or.inr (Or.inr rfl), hc1'_v.symm ▸ hu⟩
      · exact ⟨c, Or.inl hrest, hu⟩
  have hheight' : B'.height = B.height := by
    rw [height_node, height_node]; congr 1
    have h1 : ∀ (l : List (BlossomTree N)) (a : ℕ),
        l.foldl (fun x c => max x c.height) a = (l.map height).foldl max a := by
      intro l; induction l with | nil => intro _; rfl | cons c r ih_l => intro a; simp [ih_l]
    have hfold_max : ∀ (l₁ l₂ : List ℕ) (acc : ℕ), l₁.Perm l₂ →
        l₁.foldl max acc = l₂.foldl max acc := by
      intro l₁ l₂ acc hp
      induction hp generalizing acc with
      | nil => rfl
      | cons x _ ihp => simp only [List.foldl_cons]; exact ihp _
      | swap x y l => simp only [List.foldl_cons]; congr 1; omega
      | trans _ _ ih1 ih2 => exact (ih1 acc).trans (ih2 acc)
    rw [h1, h1]
    apply hfold_max
    have hperm1 : ((rest ++ [c0', c1']).map height).Perm
        ([c0', c1'].map height ++ rest.map height) := by
      rw [List.map_append]; exact List.perm_append_comm
    refine hperm1.trans ?_
    have hc0_eq : c0'.height = c0.height := hc0'_h
    have hc1_eq : c1'.height = c1.height := hc1'_h
    simp only [cs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, hc0_eq, hc1_eq]
    exact List.Perm.refl _
  have hduals' : B'.oddDuals.Perm B.oddDuals := by
    rw [oddDuals_node, oddDuals_node, hverts']
    refine List.Perm.cons _ ?_
    simp only [cs', cs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hp1 := List.perm_append_comm (l₁ := rest.flatMap oddDuals)
      (l₂ := c0'.oddDuals ++ c1'.oddDuals)
    exact hp1.trans (by
      rw [List.append_assoc]; exact hc0'_d.append (hc1'_d.append (List.Perm.refl _)))
  have hcs'_verts : ∀ (i : ℕ) (hi : i < cs'.length),
      (cs'[i]'hi).verts = (cs[(i + 2) % cs.length]'(Nat.mod_lt _ (by omega))).verts := by
    intro i hi
    by_cases hlt : i < rest.length
    · have h1 : (cs'[i]'hi) = rest[i]'hlt := List.getElem_append_left hlt
      have hmod : (i + 2) % cs.length = i + 2 := Nat.mod_eq_of_lt (by simp [cs]; omega)
      rw [h1]; simp only [hmod, cs, List.getElem_cons_succ]
    · by_cases hi1 : i = rest.length
      · have h1 : (cs'[i]'hi) = c0' := by
          dsimp only [cs']
          rw [List.getElem_append_right (by omega)]
          simp [hi1]
        have hmod : (i + 2) % cs.length = 0 := by
          have : i + 2 = cs.length := by simp [cs]; omega
          rw [this, Nat.mod_self]
        rw [h1, hc0'_v]; simp only [hmod, cs, List.getElem_cons_zero]
      · have hi2 : i = rest.length + 1 := by simp [cs'] at hi; omega
        have h1 : (cs'[i]'hi) = c1' := by
          dsimp only [cs']
          rw [List.getElem_append_right (by omega)]
          simp [hi2]
        have hmod : (i + 2) % cs.length = 1 := by
          have : i + 2 = cs.length + 1 := by simp [cs]; omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, hc1'_v]; simp only [hmod, cs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hes'_get : ∀ (i : ℕ) (hi : i < es'.length),
      es'[i]'hi = es[(i + 2) % es.length]'(Nat.mod_lt _ (by omega)) := by
    intro i hi
    have hre : erest.length = rest.length := by simp [cs, es] at helen; omega
    by_cases hlt : i < erest.length
    · rw [List.getElem_append_left hlt]
      have hmod : (i + 2) % es.length = i + 2 := Nat.mod_eq_of_lt (by simp [es]; omega)
      simp only [hmod, es, List.getElem_cons_succ]
    · by_cases hi1 : i = erest.length
      · dsimp only [es']
        rw [List.getElem_append_right (by omega)]
        have hmod : (i + 2) % es.length = 0 := by
          have : i + 2 = es.length := by simp [es]; omega
          rw [this, Nat.mod_self]
        simp only [hmod]
        simp only [hi1, Nat.sub_self, List.getElem_cons_zero, es]
      · have hi2 : i = erest.length + 1 := by simp [es'] at hi; omega
        dsimp only [es']
        rw [List.getElem_append_right (by omega)]
        have hmod : (i + 2) % es.length = 1 := by
          have : i + 2 = es.length + 1 := by simp [es]; omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]
        simp only [hi2, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, es]
  have hval' : B'.Valid := by
    rw [valid_node_iff]
    refine ⟨by rwa [hlen_cs'], by omega, by omega, hz, ?_, ?_, ?_⟩
    · intro c hc
      simp only [cs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hr | rfl | rfl
      · exact hcs_val c (List.mem_cons_of_mem c0 (List.mem_cons_of_mem c1 hr))
      · exact hc0'_val
      · exact hc1'_val
    · intro i j hi hj hne
      rw [hcs'_verts i hi, hcs'_verts j hj]
      refine hdisj _ _ _ _ ?_
      intro heq_mod
      have h1 : (i + 2) % cs.length = (j + 2) % cs.length := heq_mod
      by_cases hi2 : i + 2 < cs.length <;> by_cases hj2 : j + 2 < cs.length
      · rw [Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hj2] at h1; omega
      · rw [Nat.mod_eq_of_lt hi2] at h1
        have : (j + 2) % cs.length < 2 := by
          have : j + 2 = cs.length + (j + 2 - cs.length) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        omega
      · rw [Nat.mod_eq_of_lt hj2] at h1
        have : (i + 2) % cs.length < 2 := by
          have : i + 2 = cs.length + (i + 2 - cs.length) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        omega
      · have hi' : (i + 2) % cs.length = i + 2 - cs.length := by
          have hadd : i + 2 = cs.length + (i + 2 - cs.length) := by omega
          have hlt_i : i + 2 - cs.length < cs.length := by omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt_i]
        have hj' : (j + 2) % cs.length = j + 2 - cs.length := by
          have hadd : j + 2 = cs.length + (j + 2 - cs.length) := by omega
          have hlt_j : j + 2 - cs.length < cs.length := by omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt_j]
        omega
    · intro i hi he
      rw [hes'_get i he, hcs'_verts i hi,
        hcs'_verts ((i + 1) % cs'.length) (Nat.mod_lt _ (by omega))]
      have hprev := hed ((i + 2) % cs.length) (Nat.mod_lt _ (by omega))
        (by rw [helen]; exact Nat.mod_lt _ (by omega))
      have hmod_next : ((i + 1) % cs'.length + 2) % cs.length =
          ((i + 2) % cs.length + 1) % cs.length := by
        rw [hlen_cs', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i + 2) % cs.length) 1, Nat.mod_mod, ← Nat.add_mod]
      refine ⟨?_, ?_⟩
      · simpa only [helen] using hprev.1
      · simpa only [helen, hmod_next] using hprev.2
  have hm4_out_01 : ∀ x, x ∉ c0.verts → x ∉ c1.verts → m4 x = m1 x := fun x hx0 hx1 => by
    have hne1 : x ≠ e0.1 := fun h => hx0 (h ▸ he0_mem.1)
    have hne2 : x ≠ e0.2 := fun h => hx1 (h ▸ he0_mem.2)
    dsimp only [m4]
    rw [linkPair_of_ne m3 hne1 hne2, hm3_out' x hx1, hm2_out' x hx0]
  have hm4_out : ∀ x ∉ B.verts, m4 x = mate x := fun x hx => by
    have hx0 : x ∉ c0.verts := fun h =>
      hx ((mem_verts_node_iff cs es z x).mpr ⟨c0, List.mem_cons_self, h⟩)
    have hx1 : x ∉ c1.verts := fun h => hx ((mem_verts_node_iff cs es z x).mpr
      ⟨c1, List.mem_cons_of_mem c0 List.mem_cons_self, h⟩)
    have hxr : x ∉ (rest[0]'(List.length_pos_of_ne_nil hrest_ne)).verts := fun h =>
      hx ((mem_verts_node_iff cs es z x).mpr ⟨_, List.mem_cons_of_mem c0 (List.mem_cons_of_mem c1
        (List.getElem_mem _)), h⟩)
    rw [hm4_out_01 x hx0 hx1]
    exact unlinkPair_of_ne mate (fun h => hx1 (h ▸ he1_1_in)) (fun h => hxr (h ▸ he1_2_in))
  have hm4_base' : m4 (B'.base dflt) = none := by
    cases hrest_eq : rest with
    | nil => exact absurd hrest_eq hrest_ne
    | cons c2 r2 =>
      have hb' : B'.base dflt = c2.base dflt := by
        simp only [B', cs', hrest_eq, List.cons_append, base_node_cons]
      have he12 : e1.2 = c2.base dflt := by simpa [hrest_eq] using he1_mat.2.1
      have hc2_mem : c2 ∈ rest := by simp [hrest_eq]
      have hbm : c2.base dflt ∈ c2.verts :=
        base_mem_verts (hcs_val c2 (List.mem_cons_of_mem c0 (List.mem_cons_of_mem c1 hc2_mem)))
      rw [hb', hm4_out_01 _ (Finset.disjoint_right.mp (hdisj_0r c2 hc2_mem) hbm)
        (Finset.disjoint_right.mp (hdisj_1r c2 hc2_mem) hbm), ← he12]
      exact unlinkPair_right mate e1.1 e1.2
  have hmat' : B'.Matches m4 dflt := by
    have hnot_e0 : ∀ {T : BlossomTree N} {m_base : Fin N → Option (Fin N)},
        T.Valid → T.Matches m_base dflt →
        (∀ x ∈ T.verts, x ≠ T.base dflt → m4 x = m_base x) →
        (∀ x ∈ T.verts, m_base x = some (T.base dflt) → False) →
        T.Matches m4 dflt := by
      intro T m_base
      induction T using BlossomTree.ind with
      | hleaf _ => intro _ _ _ _; exact matches_leaf _ _ _
      | hnode tcs tes tz tih =>
        intro htval htmat hteq htnob
        rw [valid_node_iff] at htval
        rw [matches_node_iff] at htmat ⊢
        have htb_ne : ∀ (i : ℕ) (hi : i < tcs.length) (he : i < tes.length), i % 2 = 1 →
            (tes[i]'he).1 ≠ (BlossomTree.node tcs tes tz).base dflt := by
          intro i hi he hodd hEq
          cases tcs with
          | nil => simp at hi
          | cons tc0 tre =>
            rw [base_node_cons] at hEq
            have h0 : (tes[i]'he).1 ∈ tc0.verts :=
              hEq ▸ base_mem_verts (htval.2.2.2.2.1 tc0 List.mem_cons_self)
            have hi_in : (tes[i]'he).1 ∈ (tc0 :: tre)[i].verts :=
              (htval.2.2.2.2.2.2 i hi he).1
            exact Finset.disjoint_left.mp (htval.2.2.2.2.2.1 0 i (by simp) hi (by omega)) h0 hi_in
        refine ⟨fun tc htc => ?_, fun i hi he hodd => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem htc
          by_cases hj0 : j = 0
          · cases tcs with
            | nil => simp at hj
            | cons tc0 tre =>
              have hbase_eq :
                  (BlossomTree.node (tc0 :: tre) tes tz).base dflt = tc0.base dflt := rfl
              simp only [hj0, List.getElem_cons_zero] at htc ⊢
              exact tih tc0 List.mem_cons_self (htval.2.2.2.2.1 tc0 List.mem_cons_self)
                (htmat.1 tc0 List.mem_cons_self)
                (fun x hx hne => hteq x ((mem_verts_node_iff _ _ _ x).mpr
                  ⟨tc0, List.mem_cons_self, hx⟩) (hbase_eq ▸ hne))
                (fun x hx hmx => htnob x ((mem_verts_node_iff _ _ _ x).mpr
                  ⟨tc0, List.mem_cons_self, hx⟩) (hbase_eq ▸ hmx))
          · refine matches_congr (htval.2.2.2.2.1 _ htc) (fun x hx => ?_) (htmat.1 _ htc)
            have hxb : x ≠ (BlossomTree.node tcs tes tz).base dflt := by
              intro hEq
              cases tcs with
              | nil => simp at hj
              | cons tc0 tre =>
                rw [base_node_cons] at hEq
                have h0 : x ∈ tc0.verts :=
                  hEq ▸ base_mem_verts (htval.2.2.2.2.1 tc0 List.mem_cons_self)
                exact Finset.disjoint_left.mp
                  (htval.2.2.2.2.2.1 0 j (by simp) hj (by omega)) h0 hx
            exact (hteq x ((mem_verts_node_iff tcs tes tz x).mpr ⟨tcs[j]'hj, htc, hx⟩) hxb).symm
        · obtain ⟨ha, hb, hme⟩ := htmat.2 i hi he hodd
          refine ⟨ha, hb, ?_⟩
          have ha_mem : (tes[i]'he).1 ∈ (BlossomTree.node tcs tes tz).verts :=
            (mem_verts_node_iff tcs tes tz _).mpr ⟨tcs[i]'hi, List.getElem_mem _,
              (htval.2.2.2.2.2.2 i hi he).1⟩
          rw [hteq _ ha_mem (htb_ne i hi he hodd)]; exact hme
    rw [matches_node_iff]
    refine ⟨fun c hc => ?_, fun i hi he hi_odd => ?_⟩
    · simp only [cs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hcr | rfl | rfl
      · have hc_val := hcs_val c (List.mem_cons_of_mem c0 (List.mem_cons_of_mem c1 hcr))
        have hc_mat := hmat.1 c (List.mem_cons_of_mem c0 (List.mem_cons_of_mem c1 hcr))
        have hrest_eq : ∀ x ∈ c.verts, x ≠ e1.2 → m4 x = mate x := fun x hx hne => by
          rw [hm4_out_01 x (Finset.disjoint_right.mp (hdisj_0r c hcr) hx)
            (Finset.disjoint_right.mp (hdisj_1r c hcr) hx)]
          exact unlinkPair_of_ne mate
            (fun h => Finset.disjoint_right.mp (hdisj_1r c hcr) hx (h ▸ he1_1_in)) hne
        by_cases hbase_e12 : e1.2 = c.base dflt
        · exact hnot_e0 hc_val hc_mat (fun x hx hne => hrest_eq x hx (hbase_e12 ▸ hne))
            (fun x hx hmx => by
              rw [← hbase_e12] at hmx
              have := (hm x e1.2 hmx).2
              rw [(hm _ _ he1_mat.2.2).2] at this; cases this
              exact Finset.disjoint_right.mp (hdisj_1r c hcr) hx he1_1_in)
        · refine matches_congr hc_val (fun x hx => (hrest_eq x hx ?_).symm) hc_mat
          rintro rfl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcr
          have hj0 : j = 0 := by
            by_contra hne0
            have hd := hdisj 2 (j + 2) (by simp [cs]; omega) (by simp [cs]; omega) (by omega)
            exact Finset.disjoint_left.mp hd (by simpa [cs] using he1_2_in)
              (by simpa [cs] using hx)
          subst hj0; exact hbase_e12 he1_mat.2.1
      · exact hnot_e0 hc0'_val hc0'_mat
          (fun x hx hne => by
            have hx0 : x ∈ c0.verts := hc0'_v ▸ hx
            have hx1 : x ∉ c1.verts := Finset.disjoint_left.mp hdisj_01 hx0
            have hne1 : x ≠ e0.1 := hc0'_b ▸ hne
            have hne2 : x ≠ e0.2 := fun h => hx1 (h ▸ he0_mem.2)
            dsimp only [m4]
            rw [linkPair_of_ne m3 hne1 hne2, hm3_out' x hx1])
          (fun x _ hmx => by
            have := (hm2 x _ hmx).2
            rw [hc0'_b, hm2_e01] at this; cases this)
      · exact hnot_e0 hc1'_val hc1'_mat
          (fun x hx hne => by
            have hx1 : x ∈ c1.verts := hc1'_v ▸ hx
            have hne1 : x ≠ e0.1 := fun h => Finset.disjoint_right.mp hdisj_01 hx1 (h ▸ he0_mem.1)
            have hne2 : x ≠ e0.2 := hc1'_b ▸ hne
            exact linkPair_of_ne m3 hne1 hne2)
          (fun x _ hmx => by
            have := (hm3 x _ hmx).2
            rw [hc1'_b, hm3_e02] at this; cases this)
    · have hre : erest.length = rest.length := by simp [cs, es] at helen; omega
      by_cases hlt : i < rest.length
      · have hi2_lt : i + 2 < cs.length := by simp [cs]; omega
        have hi2_e : i + 2 < es.length := by omega
        have hi2_odd : (i + 2) % 2 = 1 := by omega
        have hi_lt_m1 : i + 1 < rest.length := by
          obtain ⟨q, hq⟩ := hodd_L; simp [cs] at hq; omega
        have hget_e : es'[i]'he = es[i + 2]'hi2_e := by
          rw [List.getElem_append_left (by omega)]; simp [es]
        have hget_c1 : cs'[i]'hi = cs[i + 2]'hi2_lt := by
          rw [List.getElem_append_left hlt]; simp [cs]
        have hget_c2 : cs'[(i + 1) % cs'.length]'(Nat.mod_lt _ (by omega)) =
            cs[(i + 2 + 1) % cs.length]'(Nat.mod_lt _ (by omega)) := by
          have hm1' : (i + 1) % cs'.length = i + 1 := Nat.mod_eq_of_lt (by simp [cs']; omega)
          have hm2' : (i + 2 + 1) % cs.length = i + 3 := Nat.mod_eq_of_lt (by simp [cs]; omega)
          simp only [hm1', hm2']
          rw [List.getElem_append_left hi_lt_m1]; simp [cs]
        obtain ⟨ha, hb, hme⟩ := hmat.2 (i + 2) hi2_lt hi2_e hi2_odd
        rw [hget_e, hget_c1, hget_c2]
        refine ⟨ha, hb, ?_⟩
        have ha_in : (es[i + 2]'hi2_e).1 ∈ (rest[i]'hlt).verts := by
          simpa [cs] using (hed (i + 2) hi2_lt hi2_e).1
        rw [hm4_out_01 _ (Finset.disjoint_right.mp (hdisj_0r _ (List.getElem_mem _)) ha_in)
          (Finset.disjoint_right.mp (hdisj_1r _ (List.getElem_mem _)) ha_in)]
        have hne1 : (es[i + 2]'hi2_e).1 ≠ e1.1 := fun hEq =>
          Finset.disjoint_right.mp (hdisj_1r _ (List.getElem_mem _)) ha_in (hEq ▸ he1_1_in)
        have hne2 : (es[i + 2]'hi2_e).1 ≠ e1.2 := fun hEq => by
          have hdi := hdisj 2 (i + 2) (by simp [cs]; omega) hi2_lt (by omega)
          exact Finset.disjoint_left.mp hdi (by simpa [cs] using he1_2_in)
            (by simpa [cs] using hEq ▸ ha_in)
        dsimp only [m1]
        rw [unlinkPair_of_ne mate hne1 hne2]
        exact hme
      · have hi_eq : i = rest.length := by
          obtain ⟨q, hq⟩ := hodd_L; simp [cs'] at hi; simp [cs] at hq; omega
        have hget_e : es'[i]'he = e0 := by
          rw [List.getElem_append_right (by omega)]; simp [hi_eq, hre]
        have hget_c1 : cs'[i]'hi = c0' := by
          rw [List.getElem_append_right (by omega)]; simp [hi_eq]
        have hget_c2 : cs'[(i + 1) % cs'.length]'(Nat.mod_lt _ (by omega)) = c1' := by
          have hm1' : (i + 1) % cs'.length = rest.length + 1 := by
            rw [hi_eq, Nat.mod_eq_of_lt (by simp [cs'])]
          simp only [hm1']
          rw [List.getElem_append_right (by omega)]; simp
        rw [hget_e, hget_c1, hget_c2, hc0'_b, hc1'_b]
        exact ⟨rfl, rfl, linkPair_left m3 e0.1 e0.2⟩
  have ht' : B'.Tight G y blossoms := by
    rw [tight_node_iff]
    refine ⟨fun c hc => ?_, fun e he => ?_⟩
    · simp only [cs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hcr | rfl | rfl
      · exact ht.1 c (List.mem_cons_of_mem c0 (List.mem_cons_of_mem c1 hcr))
      · exact hc0'_t
      · exact hc1'_t
    · simp only [es', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with her | heq | heq
      · exact ht.2 e (List.mem_cons_of_mem e0 (List.mem_cons_of_mem e1 her))
      · rw [heq]; exact ht.2 e0 List.mem_cons_self
      · rw [heq]; exact ht.2 e1 (List.mem_cons_of_mem e0 List.mem_cons_self)
  have hm4_tight : ∀ a b, m4 a = some b → mate a = some b ∨ G.w a b = edgeDual y blossoms a b := by
    intro a b hab
    dsimp only [m4] at hab
    by_cases ha1 : a = e0.1
    · subst ha1; rw [linkPair_left] at hab; cases hab
      exact Or.inr (ht.2 e0 List.mem_cons_self)
    · by_cases ha2 : a = e0.2
      · subst ha2; rw [linkPair_right m3 he0_ne] at hab; cases hab
        right; rw [G.w_symm, edgeDual_symm]; exact ht.2 e0 List.mem_cons_self
      · rw [linkPair_of_ne m3 ha1 ha2] at hab
        rcases hm3_tight a b hab with hm2_ab | ht_ab
        · rcases hm2_tight a b hm2_ab with hm1_ab | ht_ab
          · left
            dsimp only [m1] at hm1_ab
            by_cases h1 : a = e1.1
            · subst h1; rw [unlinkPair_left] at hm1_ab; cases hm1_ab
            · by_cases h2 : a = e1.2
              · subst h2; rw [unlinkPair_right] at hm1_ab; cases hm1_ab
              · rwa [unlinkPair_of_ne mate h1 h2] at hm1_ab
          · exact Or.inr ht_ab
        · exact Or.inr ht_ab
  exact ⟨hverts', hheight', hduals', hval', hmat', ht', hm4, hm4_base', hm4_out, hm4_tight⟩

/-- Full correctness of recursive blossom rotation `rotateAux`: for any valid, internally-matched,
tight blossom tree `B` with height `≤ h` and unmatched base, rotating `B` to `u ∈ B.verts` yields
a valid, internally-matched, tight blossom tree `B'` with base `u`, unchanged vertex set and
odd-set dual multiset, matching updated strictly inside `B.verts` using only tight edges. -/
theorem rotateAux_spec {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {blossoms : List (Finset (Fin N) × ℝ)} {dflt : Fin N} :
    ∀ (h : ℕ) (B : BlossomTree N) (mate : Fin N → Option (Fin N)) (u : Fin N),
      B.height ≤ h → B.Valid → B.Matches mate dflt → B.Tight G y blossoms →
      IsMatching mate → mate (B.base dflt) = none → u ∈ B.verts →
      let (B', mate') := rotateAux dflt h B mate u
      B'.verts = B.verts ∧
      B'.base dflt = u ∧
      B'.height = B.height ∧
      B'.oddDuals.Perm B.oddDuals ∧
      B'.Valid ∧
      B'.Matches mate' dflt ∧
      B'.Tight G y blossoms ∧
      IsMatching mate' ∧
      mate' u = none ∧
      (∀ x ∉ B.verts, mate' x = mate x) ∧
      (∀ a b, mate' a = some b → mate a = some b ∨ G.w a b = edgeDual y blossoms a b) := by
  intro h
  induction h with
  | zero =>
    intro B mate u hht hval hmat ht hm hfree hu
    cases B with
    | leaf v =>
      simp only [verts_leaf, Finset.mem_singleton] at hu
      subst hu
      unfold rotateAux; dsimp only
      exact ⟨rfl, rfl, rfl, List.Perm.refl _, hval, hmat, ht, hm, hfree, fun _ _ => rfl,
        fun _ _ h => Or.inl h⟩
    | node cs es z =>
      rw [height_node] at hht; omega
  | succ h ih =>
    intro B mate u hht hval hmat ht hm hfree hu
    cases B with
    | leaf v =>
      simp only [verts_leaf, Finset.mem_singleton] at hu
      subst hu
      unfold rotateAux; dsimp only
      exact ⟨rfl, rfl, rfl, List.Perm.refl _, hval, hmat, ht, hm, hfree, fun _ _ => rfl,
        fun _ _ h => Or.inl h⟩
    | node cs es z =>
      unfold rotateAux; dsimp only
      set B₀ := BlossomTree.node cs es z
      have hhex : ∃ c ∈ cs, u ∈ c.verts := (mem_verts_node_iff cs es z u).mp hu
      obtain ⟨hidx_lt, hu_idx⟩ := findChildIdx_spec hhex
      set idx := findChildIdx u cs
      set B₁ := if idx % 2 = 1 then B₀.reverseNode else B₀
      set steps := if idx % 2 = 1 then (cs.length - idx) / 2 else idx / 2
      have hB1 : B₁.verts = B₀.verts ∧ B₁.height = B₀.height ∧ B₁.oddDuals.Perm B₀.oddDuals ∧
          B₁.Valid ∧ B₁.Matches mate dflt ∧ B₁.Tight G y blossoms ∧ mate (B₁.base dflt) = none ∧
          ∃ cs₁ es₁, B₁ = .node cs₁ es₁ z ∧ cs₁.length = cs.length ∧
            ∃ (h2s : 2 * steps < cs₁.length), u ∈ (cs₁[2 * steps]'h2s).verts := by
        by_cases hodd_i : idx % 2 = 1
        · have hB1_eq : B₁ = B₀.reverseNode := ite_eq_left hodd_i
          have hst_eq : steps = (cs.length - idx) / 2 := ite_eq_left hodd_i
          rw [hB1_eq]
          obtain ⟨hv, hb, hh, hd, hvl, hmt, htt⟩ := reverseNode_spec hm hval hmat ht
          refine ⟨hv, hh, hd, hvl, hmt, htt, hb.symm ▸ hfree, ?_⟩
          cases hcs_eq : cs with
          | nil => simp [hcs_eq] at hidx_lt
          | cons c0 rest =>
            have hval_u := valid_node_iff.mp hval
            have hodd_L := hval_u.1
            have h2s_lt : 2 * steps < (c0 :: rest.reverse).length := by
              simp only [hcs_eq, List.length_cons, List.length_reverse] at hodd_L hst_eq ⊢
              obtain ⟨q, hq⟩ := hodd_L; omega
            refine ⟨c0 :: rest.reverse, (es.map Prod.swap).reverse,
              by simp [B₀, hcs_eq, reverseNode], by simp, h2s_lt, ?_⟩
            have h2s : 2 * steps = cs.length - idx := by
              obtain ⟨q, hq⟩ := hodd_L; omega
            have hidx_lt' : idx < (c0 :: rest).length := by simpa only [hcs_eq] using hidx_lt
            have hget : (c0 :: rest.reverse)[2 * steps]'h2s_lt =
                (c0 :: rest)[idx]'hidx_lt' := by
              have hidx_pos : 0 < idx := by omega
              have h2s_eq : 2 * steps = (rest.length - idx) + 1 := by
                simp only [hcs_eq, List.length_cons] at h2s hidx_lt ⊢; omega
              have h1 : (c0 :: rest.reverse)[(rest.length - idx) + 1]'(by
                  simp only [hcs_eq, List.length_cons, List.length_reverse] at hidx_lt ⊢; omega) =
                  rest[idx - 1]'(by simp only [hcs_eq, List.length_cons] at hidx_lt; omega) := by
                rw [List.getElem_cons_succ, List.getElem_reverse]
                congr 1; omega
              have h2 : (c0 :: rest)[idx]'hidx_lt' =
                  rest[idx - 1]'(by simp only [hcs_eq, List.length_cons] at hidx_lt; omega) := by
                obtain ⟨i', hi'⟩ : ∃ i', idx = i' + 1 := ⟨idx - 1, by omega⟩
                simp [hi']
              have h12 : (c0 :: rest.reverse)[(rest.length - idx) + 1]'(by
                  simp only [hcs_eq, List.length_cons, List.length_reverse] at hidx_lt ⊢; omega) =
                  (c0 :: rest)[idx]'hidx_lt' :=
                h1.trans h2.symm
              simpa only [h2s_eq] using h12
            rw [hget]
            have hu_idx' : u ∈ (cs[idx]'hidx_lt).verts := hu_idx
            simpa only [hcs_eq] using hu_idx'
        · have hB1_eq : B₁ = B₀ := ite_eq_right hodd_i
          have hst_eq : steps = idx / 2 := ite_eq_right hodd_i
          rw [hB1_eq]
          have h2s : 2 * steps = idx := by omega
          exact ⟨rfl, rfl, List.Perm.refl _, hval, hmat, ht, hfree,
            cs, es, rfl, rfl, by omega, by simpa [h2s] using hu_idx⟩
      obtain ⟨h1v, h1h, h1d, h1val, h1mat, h1t, h1free, cs₁, es₁, hB1_node, hlen1, h2s_lt,
          hu_2s⟩ := hB1
      have hiter : ∀ (k : ℕ) (cur : BlossomTree N) (m : Fin N → Option (Fin N))
          (cur_cs : List (BlossomTree N)) (cur_es : List (Fin N × Fin N)),
          cur = .node cur_cs cur_es z →
          cur.height ≤ h + 1 → cur.Valid → cur.Matches m dflt → cur.Tight G y blossoms →
          IsMatching m → m (cur.base dflt) = none →
          ∀ (h2k : 2 * k < cur_cs.length), u ∈ (cur_cs[2 * k]'h2k).verts →
          let (cur', m') := rotateIterTwo (rotateAux dflt h) k cur m
          cur'.verts = cur.verts ∧ cur'.height = cur.height ∧ cur'.oddDuals.Perm cur.oddDuals ∧
          cur'.Valid ∧ cur'.Matches m' dflt ∧ cur'.Tight G y blossoms ∧
          IsMatching m' ∧ m' (cur'.base dflt) = none ∧
          (∀ x ∉ cur.verts, m' x = m x) ∧
          (∀ a b, m' a = some b → m a = some b ∨ G.w a b = edgeDual y blossoms a b) ∧
          ∃ c0' rest' es', cur' = .node (c0' :: rest') es' z ∧ u ∈ c0'.verts := by
        intro k
        induction k with
        | zero =>
          intro cur m cur_cs cur_es hcur hch hcv hcm hct hcm_is hcf h2k hu0
          unfold rotateIterTwo
          dsimp only
          cases cur_cs with
          | nil => simp at h2k
          | cons c0 rest =>
            exact ⟨rfl, rfl, List.Perm.refl _, hcv, hcm, hct, hcm_is, hcf,
              fun _ _ => rfl, fun _ _ h => Or.inl h, c0, rest, cur_es, hcur, by simpa using hu0⟩
        | succ k ihk =>
          intro cur m cur_cs cur_es hcur hch hcv hcm hct hcm_is hcf h2k hu_k
          subst hcur
          cases cur_cs with
          | nil => simp at h2k
          | cons c0 tail1 =>
            cases tail1 with
            | nil => simp at h2k
            | cons c1 rest =>
              have hcv_u := valid_node_iff.mp hcv
              have he_len := hcv_u.2.2.1
              cases cur_es with
              | nil => simp at he_len
              | cons e0 etail1 =>
                cases etail1 with
                | nil => simp at he_len
                | cons e1 erest =>
                  unfold rotateIterTwo
                  dsimp only
                  have hst := stepRotateTwo_spec ih hch hcv hcm hct hcm_is hcf
                  obtain ⟨hsv, hsh, hsd, hsval, hsmat, hstight, hsm, hsfree, hsout, hst_edge⟩ := hst
                  set m1 := unlinkPair m e1.1 e1.2
                  set r0 := rotateAux dflt h c0 m1 e0.1
                  set r1 := rotateAux dflt h c1 r0.2 e0.2
                  set m4 := linkPair r1.2 e0.1 e0.2
                  set nextB := BlossomTree.node (rest ++ [r0.1, r1.1]) (erest ++ [e0, e1]) z
                  have h2k_next : 2 * k < (rest ++ [r0.1, r1.1]).length := by
                    simp at h2k ⊢; omega
                  have hu_next : u ∈ ((rest ++ [r0.1, r1.1])[2 * k]'h2k_next).verts := by
                    have hlt_r : 2 * k < rest.length := by simp at h2k; omega
                    rw [List.getElem_append_left hlt_r]
                    simpa [Nat.mul_succ] using hu_k
                  have ih_res := ihk nextB m4 (rest ++ [r0.1, r1.1]) (erest ++ [e0, e1]) rfl
                    (hsh.symm ▸ hch) hsval hsmat hstight hsm hsfree h2k_next hu_next
                  obtain ⟨hiv, hih, hid, hival, himat, hitight, him, hifree, hiout, hit_edge,
                    c0', rest', es', hnext_eq, huc0'⟩ := ih_res
                  refine ⟨hiv.trans hsv, hih.trans hsh, hid.trans hsd, hival, himat, hitight,
                    him, hifree, fun x hx => (hiout x (hsv.symm ▸ hx)).trans (hsout x hx),
                    fun a b hab => ?_, c0', rest', es', hnext_eq, huc0'⟩
                  rcases hit_edge a b hab with hm4_ab | ht_ab
                  · exact hst_edge a b hm4_ab
                  · exact Or.inr ht_ab
      obtain ⟨h2v, h2h, h2d, h2val, h2mat, h2t, h2m, h2free, h2out, h2tight,
          c0_2, rest_2, es_2, hB2_eq, hu_c02⟩ :=
        hiter steps B₁ mate cs₁ es₁ hB1_node (h1h.symm ▸ hht) h1val h1mat h1t hm h1free h2s_lt hu_2s
      set p2 := rotateIterTwo (rotateAux dflt h) steps B₁ mate
      have hp2_1 : p2.1 = .node (c0_2 :: rest_2) es_2 z := hB2_eq
      change let (B', mate') := match p2.1 with
          | BlossomTree.node (c0 :: rest) es' z' =>
            let (c0', m₃) := rotateAux dflt h c0 p2.2 u
            (BlossomTree.node (c0' :: rest) es' z', m₃)
          | other => (other, p2.2)
        B'.verts = B₀.verts ∧ B'.base dflt = u ∧ B'.height = B₀.height ∧
        B'.oddDuals.Perm B₀.oddDuals ∧ B'.Valid ∧ B'.Matches mate' dflt ∧
        B'.Tight G y blossoms ∧ IsMatching mate' ∧ mate' u = none ∧
        (∀ x ∉ B₀.verts, mate' x = mate x) ∧
        (∀ a b, mate' a = some b → mate a = some b ∨ G.w a b = edgeDual y blossoms a b)
      rw [hp2_1] at h2v h2h h2d h2val h2mat h2t h2free ⊢
      dsimp only
      have hc02_ht : c0_2.height ≤ h := by
        have := height_lt_of_mem (es := es_2) (z := z) (List.mem_cons_self : c0_2 ∈ c0_2 :: rest_2)
        omega
      have h2val_u := valid_node_iff.mp h2val
      have h2mat_u := matches_node_iff.mp h2mat
      have h2t_u := tight_node_iff.mp h2t
      have hc02_val : c0_2.Valid := h2val_u.2.2.2.2.1 c0_2 List.mem_cons_self
      have hc02_free : p2.2 (c0_2.base dflt) = none := h2free
      set r_fin := rotateAux dflt h c0_2 p2.2 u
      obtain ⟨hfv, hfb, hfh, hfd, hfval, hfmat, hft, hfm, hffree, hfout, hftight⟩ :=
        ih c0_2 p2.2 u hc02_ht hc02_val (h2mat_u.1 c0_2 List.mem_cons_self)
          (h2t_u.1 c0_2 List.mem_cons_self) h2m hc02_free hu_c02
      set B_fin := BlossomTree.node (r_fin.1 :: rest_2) es_2 z
      have hfin_verts : B_fin.verts = (BlossomTree.node (c0_2 :: rest_2) es_2 z).verts := by
        ext x; rw [mem_verts_node_iff, mem_verts_node_iff]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨c, rfl | hr, hx⟩
          · exact ⟨c0_2, Or.inl rfl, hfv ▸ hx⟩
          · exact ⟨c, Or.inr hr, hx⟩
        · rintro ⟨c, rfl | hr, hx⟩
          · exact ⟨r_fin.1, Or.inl rfl, hfv.symm ▸ hx⟩
          · exact ⟨c, Or.inr hr, hx⟩
      have hfin_ht : B_fin.height = (BlossomTree.node (c0_2 :: rest_2) es_2 z).height := by
        have hfh' : r_fin.1.height = c0_2.height := hfh
        rw [height_node, height_node]; simp [hfh']
      have hfin_duals :
          B_fin.oddDuals.Perm (BlossomTree.node (c0_2 :: rest_2) es_2 z).oddDuals := by
        rw [oddDuals_node, oddDuals_node, hfin_verts]
        exact List.Perm.cons _ (hfd.append (List.Perm.refl _))
      have hfin_get : ∀ (i : ℕ) (hi : i < (r_fin.1 :: rest_2).length),
          ((r_fin.1 :: rest_2)[i]'hi).verts = ((c0_2 :: rest_2)[i]'(by simpa using hi)).verts := by
        intro i hi
        cases i with
        | zero => exact hfv
        | succ i' => rfl
      have hfin_val : B_fin.Valid := by
        rcases h2val_u with ⟨ho, hl3, hel, hz', hcsv, hdj, he2⟩
        rw [valid_node_iff]
        refine ⟨by simpa using ho, by simpa using hl3, by simpa using hel, hz', ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hr
          · exact hfval
          · exact hcsv c (List.mem_cons_of_mem c0_2 hr)
        · intro i j hi hj hne
          rw [hfin_get i hi, hfin_get j hj]
          exact hdj i j (by simpa using hi) (by simpa using hj) hne
        · intro i hi he
          rw [hfin_get i hi,
            hfin_get ((i + 1) % (r_fin.1 :: rest_2).length) (Nat.mod_lt _ (by omega))]
          exact he2 i (by simpa using hi) he
      have hfin_mat : B_fin.Matches r_fin.2 dflt := by
        rcases h2val_u with ⟨ho, _, _, _, hcsv, hdj, he2⟩
        rw [matches_node_iff]
        refine ⟨fun c hc => ?_, fun i hi he hi_odd => ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hr
          · exact hfmat
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
            refine matches_congr (hcsv _ (List.mem_cons_of_mem c0_2 hr)) (fun x hx => ?_)
              (h2mat_u.1 _ (List.mem_cons_of_mem c0_2 hr))
            have hdis := hdj 0 (j + 1) (by simp) (by simp; omega) (by omega)
            exact (hfout x (Finset.disjoint_right.mp (by simpa using hdis) hx)).symm
        · have hi_pos : 0 < i := by omega
          have hi_lt' : i < (c0_2 :: rest_2).length := by simpa using hi
          have hmod_pos : (i + 1) % (r_fin.1 :: rest_2).length ≠ 0 := by
            obtain ⟨q, hq⟩ := ho
            have hlt_n : i + 1 < (r_fin.1 :: rest_2).length := by simp at hq hi ⊢; omega
            rw [Nat.mod_eq_of_lt hlt_n]; omega
          obtain ⟨ha, hb, hme⟩ := h2mat_u.2 i hi_lt' he hi_odd
          have hc1_eq : (r_fin.1 :: rest_2)[i]'hi = (c0_2 :: rest_2)[i]'hi_lt' := by
            cases i with | zero => omega | succ i' => rfl
          have hc2_eq :
              (r_fin.1 :: rest_2)[(i + 1) % (r_fin.1 :: rest_2).length]'(Nat.mod_lt _ (by omega)) =
              (c0_2 :: rest_2)[(i + 1) % (c0_2 :: rest_2).length]'(Nat.mod_lt _ (by omega)) := by
            have hlen_eq : (r_fin.1 :: rest_2).length = (c0_2 :: rest_2).length := by simp
            simp only [hlen_eq] at hmod_pos ⊢
            obtain ⟨m', hm'⟩ : ∃ m', (i + 1) % (c0_2 :: rest_2).length = m' + 1 :=
              ⟨(i + 1) % (c0_2 :: rest_2).length - 1, by omega⟩
            simp only [hm', List.getElem_cons_succ]
          rw [hc1_eq, hc2_eq]
          refine ⟨ha, hb, ?_⟩
          have ha_in : (es_2[i]'he).1 ∈ ((c0_2 :: rest_2)[i]'hi_lt').verts := (he2 i hi_lt' he).1
          have hdis := hdj 0 i (by simp) hi_lt' (by omega)
          rw [hfout _ (Finset.disjoint_right.mp (by simpa using hdis) ha_in)]
          exact hme
      have hfin_t : B_fin.Tight G y blossoms := by
        rw [tight_node_iff]
        refine ⟨fun c hc => ?_, h2t_u.2⟩
        rcases List.mem_cons.mp hc with rfl | hr
        · exact hft
        · exact h2t_u.1 c (List.mem_cons_of_mem c0_2 hr)
      refine ⟨hfin_verts.trans (h2v.trans h1v), hfb, hfin_ht.trans (h2h.trans h1h),
        hfin_duals.trans (h2d.trans h1d), hfin_val, hfin_mat, hfin_t, hfm, hffree,
        fun x hx => ?_, fun a b hab => ?_⟩
      · have hx_c02 : x ∉ c0_2.verts := fun hc =>
          hx (h1v ▸ h2v ▸ (mem_verts_node_iff (c0_2 :: rest_2) es_2 z x).mpr
            ⟨c0_2, List.mem_cons_self, hc⟩)
        exact (hfout x hx_c02).trans (h2out x (h1v.symm ▸ hx))
      · rcases hftight a b hab with hp2_ab | ht_ab
        · exact h2tight a b hp2_ab
        · exact Or.inr ht_ab

end BlossomTree

end Papers.arxiv_2112_10199
