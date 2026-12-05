module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.Defs
public import Papers.arxiv_2106_05638.LowerBoundKD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2106_05638.Chips
import Papers.arxiv_2106_05638.Geometry

/-!
# Adversary Execution and Amortized Potential (Section 3)

Implements the kd-tree adversary state, Steps 1–4 query resolution, and amortized free-capacity
imbalance potential `E(st) = D(st) + 2 Φ(st) - 2 B(st)` (`main.tex:300-317`).

## Main definitions

- `AdvState`, `AdvLe`, `AdvInv`, `ConformsToState`: adversary state and invariants.
- `totalDepth`, `nodeTerm`, `energy`: depth sum and amortized energy function.

## Main results

- `totalDepth_le_energy_add_two_n`: `D(st) ≤ E(st) + 2 n`.
- `exists_free_child_of_interior`, `exists_pushIndex`: single-step adversary transitions.
- `exists_runAdv`: runs any `FreeM (CompOp n)` program with `ΔE ≤ 8 * cmpCount`.
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib

/-! ### Adversary state, invariants, and amortized potential -/

/-- State of the Section 3 kd-tree adversary for `n` input indices. -/
structure AdvState (n : ℕ) where
  /-- Current binary path of each index in its monochromatic kd-tree. -/
  pos : Fin n → List Bool
  /-- Assigned point in `S` once an index reaches a leaf (`none` while floating). -/
  fixed : Fin n → Option ColoredPoint

/-- Monotone refinement relation between adversary states: boxes only shrink and fixed points
never change. -/
@[expose] def AdvLe {n : ℕ} (s₁ s₂ : AdvState n) : Prop :=
  ∀ i : Fin n, s₁.pos i <+: s₂.pos i ∧ ∀ p, s₁.fixed i = some p → s₂.fixed i = some p

theorem advLe_refl {n : ℕ} (s : AdvState n) : AdvLe s s :=
  fun _ ↦ ⟨List.prefix_refl _, fun _ h ↦ h⟩

theorem advLe_trans {n : ℕ} {s₁ s₂ s₃ : AdvState n}
    (h12 : AdvLe s₁ s₂) (h23 : AdvLe s₂ s₃) : AdvLe s₁ s₃ :=
  fun i ↦ ⟨(h12 i).1.trans (h23 i).1, fun p hp ↦ (h23 i).2 p ((h12 i).2 p hp)⟩

/-- Number of indices of color `c` currently mapped to node `u` or a descendant of `u`. -/
@[expose] def countSub {n : ℕ} (col : Fin n → Color) (st : AdvState n) (c : Color)
    (u : List Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ col i = c ∧ u <+: st.pos i)).card

/-- Number of points of `S` in subtree `u` of `T` (`0` if invalid). -/
@[expose] noncomputable def ptsCard (T : KDTree) (u : List Bool) : ℕ :=
  match T.sub u with
  | some subT => subT.pts.card
  | none => 0

/-- Remaining free capacity `|S_c ∩ B_u| - n(B_u)` of subtree `u` in `tree c`. -/
@[expose] noncomputable def freeCap {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color)
    (st : AdvState n) (c : Color) (u : List Bool) : ℕ :=
  ptsCard (tree c) u - countSub col st c u

/-- Adversary invariant `I` (`main.tex:300-302`). -/
@[expose] def AdvInv {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color)
    (st : AdvState n) : Prop :=
  (∀ i : Fin n, ((tree (col i)).sub (st.pos i)).isSome) ∧
  (∀ i : Fin n, ∀ B P, (tree (col i)).sub (st.pos i) = some (.leaf B P) →
    ∃ p ∈ P, st.fixed i = some p) ∧
  (∀ i : Fin n, ∀ B ax s l r, (tree (col i)).sub (st.pos i) = some (.node B ax s l r) →
    st.fixed i = none) ∧
  (∀ i j p, st.fixed i = some p → st.fixed j = some p → i = j) ∧
  (∀ c : Color, ∀ u : List Bool, ((tree c).sub u).isSome →
    countSub col st c u ≤ ptsCard (tree c) u)

/-- A concrete point sequence `τ` conforms to adversary state `st` if every fixed index equals
its assigned point and every index lies in the strict interior of its current node box. -/
@[expose] def ConformsToState {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color)
    (st : AdvState n) (τ : Fin n → ColoredPoint) : Prop :=
  (∀ i : Fin n, (τ i).color = col i) ∧
  (∀ i p, st.fixed i = some p → τ i = p) ∧
  (∀ i subT, (tree (col i)).sub (st.pos i) = some subT → subT.box.memInterior (τ i))

theorem sub_append {T subT : KDTree} {u v : List Bool}
    (h1 : T.sub u = some subT) : T.sub (u ++ v) = subT.sub v := by
  induction u generalizing T with
  | nil =>
    simp only [KDTree.sub_nil, Option.some.injEq] at h1
    subst h1; rfl
  | cons d ds ih =>
    cases T with
    | leaf _ _ => simp at h1
    | node _ _ _ l r =>
      cases d
      · simp only [KDTree.sub_node_false, List.cons_append] at h1 ⊢
        exact ih h1
      · simp only [KDTree.sub_node_true, List.cons_append] at h1 ⊢
        exact ih h1

theorem sub_child_some {T : KDTree} {B : Box} {ax : Axis} {s : ℝ} {l r : KDTree}
    {u : List Bool} (hsub : T.sub u = some (.node B ax s l r)) (dir : Bool) :
    T.sub (u ++ [dir]) = some (if dir then r else l) := by
  rw [sub_append hsub]
  cases dir <;> simp

theorem sub_length_le_height {T subT : KDTree} {u : List Bool}
    (hsub : T.sub u = some subT) : u.length ≤ T.height := by
  induction u generalizing T with
  | nil => simp
  | cons d ds ih =>
    cases T with
    | leaf _ _ => simp at hsub
    | node _ _ _ l r =>
      cases d
      · simp only [KDTree.sub_node_false] at hsub
        have h := ih hsub
        simp only [KDTree.height_node, List.length_cons]
        omega
      · simp only [KDTree.sub_node_true] at hsub
        have h := ih hsub
        simp only [KDTree.height_node, List.length_cons]
        omega

theorem conformsToState_of_advLe {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    {col : Fin n → Color} {s₁ s₂ : AdvState n} (hinv₂ : AdvInv tree col s₂)
    (hle : AdvLe s₁ s₂) {τ : Fin n → ColoredPoint} (hconf : ConformsToState tree col s₂ τ) :
    ConformsToState tree col s₁ τ := by
  refine ⟨hconf.1, fun i p hp ↦ hconf.2.1 i p ((hle i).2 p hp), fun i subT₁ hsub₁ ↦ ?_⟩
  rcases (hle i).1 with ⟨tail, htail⟩
  have hsub₂ : (tree (col i)).sub (s₂.pos i) = subT₁.sub tail := by
    rw [← htail]; exact sub_append hsub₁
  have hwf₁ := (KDTree.wellFormed_sub (hwf (col i)) hsub₁).1
  cases hsubT₂ : subT₁.sub tail with
  | none =>
    have hsome := hinv₂.1 i
    rw [hsub₂, hsubT₂] at hsome
    exact absurd hsome (by decide)
  | some subT₂ =>
    have hbox := (KDTree.wellFormed_sub hwf₁ hsubT₂).2
    have hint := hconf.2.2 i subT₂ (hsub₂.trans hsubT₂)
    exact ⟨lt_of_le_of_lt hbox.1 hint.1, lt_of_lt_of_le hint.2.1 hbox.2.1,
      lt_of_le_of_lt hbox.2.2.1 hint.2.2.1, lt_of_lt_of_le hint.2.2.2 hbox.2.2.2⟩

/-- Total depth `D(st) = ∑_i depth(pos i)`. -/
@[expose] def totalDepth {n : ℕ} (st : AdvState n) : ℤ :=
  ∑ i : Fin n, ((st.pos i).length : ℤ)

/-- Local potential term `max(|a - b| - 1, 0) - 1_{a = 0 ∧ b = 0}` at an interior node. -/
@[expose] def pairTerm (a b : ℕ) : ℤ :=
  ((Int.natAbs ((a : ℤ) - (b : ℤ)) - 1 : ℕ) : ℤ) - (if a = 0 ∧ b = 0 then 1 else 0)

private theorem pairTerm_step2_left {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a) :
    pairTerm (a - 1) b ≤ pairTerm a b := by
  unfold pairTerm; omega

private theorem pairTerm_step2_right {a b : ℕ} (hb : 1 ≤ b) (hab : a ≤ b) :
    pairTerm a (b - 1) ≤ pairTerm a b := by
  unfold pairTerm; omega

private theorem pairTerm_step3_left {a b : ℕ} (ha : 1 ≤ a) :
    pairTerm (a - 1) b ≤ pairTerm a b + 1 := by
  unfold pairTerm; omega

private theorem pairTerm_step3_right {a b : ℕ} (hb : 1 ≤ b) :
    pairTerm a (b - 1) ≤ pairTerm a b + 1 := by
  unfold pairTerm; omega

private theorem pairTerm_step4_left {a : ℕ} (ha : 1 ≤ a) :
    pairTerm (a - 1) 0 = pairTerm a 0 - 1 := by
  unfold pairTerm; omega

private theorem pairTerm_step4_right {b : ℕ} (hb : 1 ≤ b) :
    pairTerm 0 (b - 1) = pairTerm 0 b - 1 := by
  unfold pairTerm; omega

private theorem pairTerm_ge_neg_one (a b : ℕ) : (-1 : ℤ) ≤ pairTerm a b := by
  unfold pairTerm; omega

/-- Potential term of an interior path `u` in `tree c`. -/
@[expose] noncomputable def nodeTerm {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color)
    (st : AdvState n) (c : Color) (u : List Bool) : ℤ :=
  pairTerm (freeCap tree col st c (u ++ [false])) (freeCap tree col st c (u ++ [true]))

/-- Amortized energy `E(st) = D(st) + 2 Φ(st) - 2 B(st)`. -/
@[expose] noncomputable def energy {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color)
    (st : AdvState n) : ℤ :=
  totalDepth st +
    2 * (∑ u ∈ (tree .red).interiorPaths.toFinset, nodeTerm tree col st .red u) +
    2 * (∑ u ∈ (tree .blue).interiorPaths.toFinset, nodeTerm tree col st .blue u)

private theorem interiorPaths_length_le_card {S : Finset ColoredPoint} {c : Color} {d : ℕ}
    {T : KDTree} (hwf : T.WellFormed S c d) :
    T.interiorPaths.length ≤ T.pts.card := by
  classical
  have htight : ∀ (d' : ℕ) (U : KDTree), U.WellFormed S c d' → U.pts.Nonempty →
      U.interiorPaths.length + 1 ≤ U.pts.card := by
    intro d' U
    induction U generalizing d' with
    | leaf _ P =>
      intro _ hPne; simp; simpa using hPne.card_pos
    | node _ _ _ l' r' ihl' ihr' =>
      intro hwf' _
      have h2u : 2 ≤ (l'.pts ∪ r'.pts).card := hwf'.2.2.2.2.2.2.1
      have hdu : Disjoint l'.pts r'.pts := hwf'.2.2.2.2.2.2.2.1
      have hlc : l'.pts.card = (l'.pts ∪ r'.pts).card / 2 := hwf'.2.2.2.2.2.2.2.2.1
      have hrc : r'.pts.card = (l'.pts ∪ r'.pts).card - (l'.pts ∪ r'.pts).card / 2 :=
        hwf'.2.2.2.2.2.2.2.2.2.1
      have h1' := ihl' (d' + 1) hwf'.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.card_pos.mp (by omega))
      have h2'' := ihr' (d' + 1) hwf'.2.2.2.2.2.2.2.2.2.2.2.2 (Finset.card_pos.mp (by omega))
      have hun : (l'.pts ∪ r'.pts).card = l'.pts.card + r'.pts.card :=
        Finset.card_union_of_disjoint hdu
      simp only [KDTree.interiorPaths_node, List.length_cons, List.length_append, List.length_map,
        KDTree.pts_node]
      omega
  cases T with
  | leaf _ _ => simp
  | node B ax s l r =>
    have h2 : 2 ≤ (l.pts ∪ r.pts).card := hwf.2.2.2.2.2.2.1
    have hmain := htight d (.node B ax s l r) hwf
      (Finset.card_pos.mp (by change 0 < (l.pts ∪ r.pts).card; omega))
    omega

theorem totalDepth_le_energy_add_two_n {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    (hredPts : (tree .red).pts = S.filter (fun p ↦ p.color = .red))
    (hbluePts : (tree .blue).pts = S.filter (fun p ↦ p.color = .blue))
    (hn : n = S.card) {col : Fin n → Color} (st : AdvState n) :
    totalDepth st ≤ energy tree col st + 2 * (n : ℤ) := by
  classical
  have hsum_ge : ∀ c : Color,
      -(((tree c).interiorPaths.length : ℕ) : ℤ) ≤
        ∑ u ∈ (tree c).interiorPaths.toFinset, nodeTerm tree col st c u := by
    intro c
    have h1 : ∑ _u ∈ (tree c).interiorPaths.toFinset, (-1 : ℤ) ≤
        ∑ u ∈ (tree c).interiorPaths.toFinset, nodeTerm tree col st c u :=
      Finset.sum_le_sum fun u _ ↦ pairTerm_ge_neg_one _ _
    rw [Finset.sum_const, nsmul_eq_mul, mul_neg_one,
      List.toFinset_card_of_nodup (tree c).interiorPaths_nodup] at h1
    exact h1
  have hlenR : (tree .red).interiorPaths.length ≤ (tree .red).pts.card :=
    interiorPaths_length_le_card (hwf .red)
  have hlenB : (tree .blue).interiorPaths.length ≤ (tree .blue).pts.card :=
    interiorPaths_length_le_card (hwf .blue)
  have hdisj : Disjoint (S.filter (fun p ↦ p.color = .red))
      (S.filter (fun p ↦ p.color = .blue)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    rw [c1] at c2; exact Color.noConfusion c2
  have hunion : S.filter (fun p ↦ p.color = .red) ∪ S.filter (fun p ↦ p.color = .blue) = S := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
      cases hc : p.color <;> [exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨h, rfl⟩]⟩
  have hcards : (tree .red).pts.card + (tree .blue).pts.card = n := by
    rw [hredPts, hbluePts, ← Finset.card_union_of_disjoint hdisj, hunion, hn]
  have hsumR := hsum_ge .red
  have hsumB := hsum_ge .blue
  unfold energy
  omega

/-! ### Initial state and single-index push -/

/-- Any interior node hosting an index `i` has at least one non-full child (`main.tex:313`). -/
theorem exists_free_child_of_interior {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    {col : Fin n → Color} {st : AdvState n} (hinv : AdvInv tree col st)
    {i : Fin n} {B : Box} {ax : Axis} {s : ℝ} {l r : KDTree}
    (hsub : (tree (col i)).sub (st.pos i) = some (.node B ax s l r)) :
    1 ≤ freeCap tree col st (col i) (st.pos i ++ [false]) +
        freeCap tree col st (col i) (st.pos i ++ [true]) := by
  classical
  let c := col i
  let u := st.pos i
  let SL := Finset.univ.filter (fun j : Fin n ↦ col j = c ∧ (u ++ [false]) <+: st.pos j)
  let SR := Finset.univ.filter (fun j : Fin n ↦ col j = c ∧ (u ++ [true]) <+: st.pos j)
  let SU := Finset.univ.filter (fun j : Fin n ↦ col j = c ∧ u <+: st.pos j)
  have hdisjLR : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    rcases (Finset.mem_filter.mp hjL).2.2 with ⟨t1, ht1⟩
    rcases (Finset.mem_filter.mp hjR).2.2 with ⟨t2, ht2⟩
    have hEq := ht1.trans ht2.symm
    rw [List.append_assoc, List.append_assoc] at hEq
    have htail := List.append_cancel_left hEq
    simp only [List.singleton_append, List.cons.injEq] at htail
    exact Bool.false_ne_true htail.1
  have hi_notL : i ∉ SL := by
    intro hi
    have hlen := ((Finset.mem_filter.mp hi).2.2).length_le
    simp only [u, List.length_append, List.length_singleton] at hlen
    omega
  have hi_notR : i ∉ SR := by
    intro hi
    have hlen := ((Finset.mem_filter.mp hi).2.2).length_le
    simp only [u, List.length_append, List.length_singleton] at hlen
    omega
  have hsubSU : insert i (SL ∪ SR) ⊆ SU := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjLR
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, List.prefix_refl _⟩
    · rcases Finset.mem_union.mp hjLR with hL | hR
      · have hL' := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hL'.2.1, (List.prefix_append _ _).trans hL'.2.2⟩
      · have hR' := Finset.mem_filter.mp hR
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hR'.2.1, (List.prefix_append _ _).trans hR'.2.2⟩
  have hcard_ineq : SL.card + SR.card + 1 ≤ SU.card := by
    have h1 := Finset.card_le_card hsubSU
    rw [Finset.card_insert_of_notMem (by simp [hi_notL, hi_notR]),
      Finset.card_union_of_disjoint hdisjLR] at h1
    omega
  have hinvU := hinv.2.2.2.2 c u (by simp [c, u, hsub])
  have hinvL := hinv.2.2.2.2 c (u ++ [false]) (by simp [c, u, sub_child_some hsub false])
  have hinvR := hinv.2.2.2.2 c (u ++ [true]) (by simp [c, u, sub_child_some hsub true])
  have hwfN := (KDTree.wellFormed_sub (hwf c) hsub).1
  have hptsU : ptsCard (tree c) u = l.pts.card + r.pts.card := by
    simp only [ptsCard, c, u, hsub, KDTree.pts_node]
    exact Finset.card_union_of_disjoint hwfN.2.2.2.2.2.2.2.1
  have hptsL : ptsCard (tree c) (u ++ [false]) = l.pts.card := by
    simp [ptsCard, c, u, sub_child_some hsub false]
  have hptsR : ptsCard (tree c) (u ++ [true]) = r.pts.card := by
    simp [ptsCard, c, u, sub_child_some hsub true]
  unfold freeCap
  change ptsCard (tree c) (u ++ [false]) - SL.card +
    (ptsCard (tree c) (u ++ [true]) - SR.card) ≥ 1
  change SU.card ≤ ptsCard (tree c) u at hinvU
  change SL.card ≤ ptsCard (tree c) (u ++ [false]) at hinvL
  change SR.card ≤ ptsCard (tree c) (u ++ [true]) at hinvR
  omega

/-- Pushes a single floating index `i` from interior node `u = st.pos i` to child `u ++ [dir]`
with positive free capacity, assigning a free point if the child is a leaf. -/
theorem exists_pushIndex {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    {col : Fin n → Color} {st : AdvState n} (hinv : AdvInv tree col st)
    {i : Fin n} {B : Box} {ax : Axis} {s : ℝ} {l r : KDTree}
    (hsub : (tree (col i)).sub (st.pos i) = some (.node B ax s l r))
    (dir : Bool) (hfree : 0 < freeCap tree col st (col i) (st.pos i ++ [dir])) :
    ∃ st' : AdvState n,
      st'.pos = Function.update st.pos i (st.pos i ++ [dir]) ∧
      AdvInv tree col st' ∧
      AdvLe st st' ∧
      (∀ c' v, countSub col st' c' v =
        countSub col st c' v + if c' = col i ∧ v = st.pos i ++ [dir] then 1 else 0) ∧
      totalDepth st' = totalDepth st + 1 ∧
      energy tree col st' = energy tree col st + 1 +
        2 * (nodeTerm tree col st' (col i) (st.pos i) -
             nodeTerm tree col st (col i) (st.pos i)) := by
  classical
  let c := col i
  let u := st.pos i
  let u' := u ++ [dir]
  let child : KDTree := if dir then r else l
  have hsub' : (tree c).sub u' = some child := sub_child_some hsub dir
  let pos' : Fin n → List Bool := Function.update st.pos i u'
  have hcount_upd : ∀ c' v,
      (Finset.univ.filter (fun j : Fin n ↦ col j = c' ∧ v <+: pos' j)).card =
        countSub col st c' v + if c' = c ∧ v = u' then 1 else 0 := by
    intro c' v
    let A := Finset.univ.filter (fun j : Fin n ↦ col j = c' ∧ v <+: st.pos j)
    let A' := Finset.univ.filter (fun j : Fin n ↦ col j = c' ∧ v <+: pos' j)
    have hother : ∀ j : Fin n, j ≠ i → (j ∈ A' ↔ j ∈ A) := by
      intro j hji; simp [A, A', pos', Function.update_of_ne hji]
    by_cases hcv : c' = c ∧ v = u'
    · rcases hcv with ⟨rfl, rfl⟩
      have hiA' : i ∈ A' := by simp [A', pos', c]
      have hiA : i ∉ A := by
        intro hi
        have hlen := (Finset.mem_filter.mp hi).2.2.length_le
        simp only [u', u, List.length_append, List.length_singleton] at hlen; omega
      have hEq : A' = insert i A := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hiA']
        · simp [hji, hother j hji]
      change A'.card = A.card + if c = c ∧ u' = u' then 1 else 0
      simp only [and_self, ↓reduceIte, hEq, Finset.card_insert_of_notMem hiA]
    · have hi_iff : i ∈ A' ↔ i ∈ A := by
        simp only [A', A, Finset.mem_filter, Finset.mem_univ, true_and, pos', Function.update_self]
        by_cases hcc : col i = c'
        · simp only [hcc, true_and]
          have hvne : v ≠ u' := fun h ↦ hcv ⟨hcc.symm, h⟩
          constructor
          · intro hp
            rcases hp with ⟨t, ht⟩
            cases t with
            | nil => exact absurd (by simpa [u'] using ht) hvne
            | cons b bs =>
              have hdrop := congrArg List.dropLast ht
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b bs),
                List.dropLast_append_of_ne_nil (List.cons_ne_nil dir []),
                List.dropLast_singleton, List.append_nil] at hdrop
              exact ⟨(b :: bs).dropLast, hdrop⟩
          · intro hp; exact hp.trans (List.prefix_append _ _)
        · simp [hcc]
      have hEq : A' = A := by
        ext j
        by_cases hji : j = i
        · subst hji; exact hi_iff
        · exact hother j hji
      change A'.card = A.card + if c' = c ∧ v = u' then 1 else 0
      simp only [hcv, ↓reduceIte, hEq, add_zero]
  have hex_fixed : ∃ fixed' : Fin n → Option ColoredPoint,
      (∀ j, j ≠ i → fixed' j = st.fixed j) ∧
      (∀ B' P', child = .leaf B' P' → ∃ p ∈ P', fixed' i = some p) ∧
      (∀ B' ax' s' l' r', child = .node B' ax' s' l' r' → fixed' i = none) ∧
      (∀ j₁ j₂ p, fixed' j₁ = some p → fixed' j₂ = some p → j₁ = j₂) := by
    cases hch : child with
    | node B' ax' s' l' r' =>
      refine ⟨st.fixed, fun _ _ ↦ rfl, fun _ _ h ↦ KDTree.noConfusion h,
        fun _ _ _ _ _ _ ↦ hinv.2.2.1 i B ax s l r hsub, hinv.2.2.2.1⟩
    | leaf B' P' =>
      let usedIdx := Finset.univ.filter (fun j : Fin n ↦ ∃ p ∈ P', st.fixed j = some p)
      have hused_sub : usedIdx ⊆ Finset.univ.filter (fun j : Fin n ↦ col j = c ∧ u' <+: st.pos j)
          := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨p, hpP', hfj⟩
        have hwfP' := (KDTree.wellFormed_sub (hwf c) (hsub'.trans (congrArg some hch))).1
        have hpSc := (KDTree.pts_eq_filter hwfP' p).mp hpP'
        have hj_leaf : ∃ Bj Pj, (tree (col j)).sub (st.pos j) = some (.leaf Bj Pj) ∧ p ∈ Pj := by
          cases hjs : (tree (col j)).sub (st.pos j) with
          | none =>
            have := hinv.1 j; rw [hjs] at this; exact absurd this (by decide)
          | some t =>
            cases t with
            | leaf Bj Pj =>
              obtain ⟨q, hqPj, hqeq⟩ := hinv.2.1 j Bj Pj hjs
              rw [hfj] at hqeq; injection hqeq with hpq; subst q
              exact ⟨Bj, Pj, rfl, hqPj⟩
            | node Bj axj sj lj rj =>
              have hnone := hinv.2.2.1 j Bj axj sj lj rj hjs
              have hbad := hfj.symm.trans hnone; cases hbad
        rcases hj_leaf with ⟨Bj, Pj, hjsub, hpPj⟩
        have hwfPj := (KDTree.wellFormed_sub (hwf (col j)) hjsub).1
        have hpjC := ((KDTree.pts_eq_filter hwfPj p).mp hpPj).2.1
        have hjcol : col j = c := hpjC.symm.trans hpSc.2.1
        rw [hjcol] at hjsub
        have hpT : p ∈ (tree c).pts := by
          have hbox := (KDTree.wellFormed_sub (hwf c) (hsub'.trans (congrArg some hch))).2
          exact (KDTree.pts_eq_filter (hwf c) p).mpr ⟨hpSc.1, hpSc.2.1,
            le_trans hbox.1 hpSc.2.2.1, le_trans hpSc.2.2.2.1 hbox.2.1,
            le_trans hbox.2.2.1 hpSc.2.2.2.2.1, le_trans hpSc.2.2.2.2.2 hbox.2.2.2⟩
        obtain ⟨_, _, huniq⟩ := (tree c).exists_unique_leaf_mem (hwf c) hpT
        have hju' : st.pos j = u' :=
          (huniq (st.pos j) ⟨((tree c).mem_leafPaths_iff _).mpr ⟨Bj, Pj, hjsub⟩,
            Bj, Pj, hjsub, hpPj⟩).trans
          (huniq u' ⟨((tree c).mem_leafPaths_iff _).mpr ⟨B', P', hsub'.trans (congrArg some hch)⟩,
            B', P', hsub'.trans (congrArg some hch), hpP'⟩).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjcol, hju' ▸ List.prefix_refl _⟩
      let usedPts : Finset ColoredPoint := P'.filter (fun p ↦ ∃ j : Fin n, st.fixed j = some p)
      let defaultPt : ColoredPoint := ⟨0, 0, .red⟩
      have husedPts_sub : usedPts ⊆ usedIdx.image (fun j ↦ (st.fixed j).getD defaultPt) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        rcases hp'.2 with ⟨j, hfj⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp'.1, hfj⟩,
          by simp [hfj]⟩
      have hcard_lt : usedPts.card < P'.card := by
        have h1 : usedPts.card ≤ usedIdx.card :=
          le_trans (Finset.card_le_card husedPts_sub) Finset.card_image_le
        have h2 : usedIdx.card ≤ countSub col st c u' := Finset.card_le_card hused_sub
        have hptsEq : ptsCard (tree c) u' = P'.card := by
          simp [ptsCard, hsub', hch]
        unfold freeCap at hfree
        dsimp only [c, u', u] at h2 hptsEq ⊢
        rw [hptsEq] at hfree
        omega
      have hne_free : (P' \ usedPts).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hEmpty
        have hsubP : P' ⊆ usedPts := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
        have := Finset.card_le_card hsubP
        omega
      obtain ⟨pFree, hpFree⟩ := hne_free
      have hpFreeP : pFree ∈ P' := (Finset.mem_sdiff.mp hpFree).1
      have hpFreeNot : ∀ j : Fin n, st.fixed j ≠ some pFree := by
        intro j hfj
        exact (Finset.mem_sdiff.mp hpFree).2 (Finset.mem_filter.mpr ⟨hpFreeP, j, hfj⟩)
      refine ⟨Function.update st.fixed i (some pFree),
        fun j hji ↦ Function.update_of_ne hji _ _,
        fun B2 P2 heq ↦ by
          injection heq with _ hP2; subst hP2
          exact ⟨pFree, hpFreeP, Function.update_self _ _ _⟩,
        fun _ _ _ _ _ h ↦ KDTree.noConfusion h, ?_⟩
      intro j₁ j₂ p h1 h2
      by_cases hj1 : j₁ = i <;> by_cases hj2 : j₂ = i
      · exact hj1.trans hj2.symm
      · subst hj1
        rw [Function.update_self] at h1
        rw [Function.update_of_ne hj2] at h2
        injection h1 with hpEq; subst hpEq
        exact absurd h2 (hpFreeNot j₂)
      · subst hj2
        rw [Function.update_of_ne hj1] at h1
        rw [Function.update_self] at h2
        injection h2 with hpEq; subst hpEq
        exact absurd h1 (hpFreeNot j₁)
      · rw [Function.update_of_ne hj1] at h1
        rw [Function.update_of_ne hj2] at h2
        exact hinv.2.2.2.1 j₁ j₂ p h1 h2
  rcases hex_fixed with ⟨fixed', hfix_ne, hfix_leaf, hfix_node, hfix_inj⟩
  let st' : AdvState n := ⟨pos', fixed'⟩
  have hinv' : AdvInv tree col st' := by
    refine ⟨?_, ?_, ?_, hfix_inj, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j; simp [st', pos', c, hsub']
      · simpa [st', pos', Function.update_of_ne hji] using hinv.1 j
    · intro j B' P' hjs
      by_cases hji : j = i
      · subst j
        simp only [st', pos', Function.update_self] at hjs
        change (tree c).sub u' = some (.leaf B' P') at hjs
        rw [hsub'] at hjs; injection hjs with hch
        exact hfix_leaf B' P' hch
      · simp only [st', pos', Function.update_of_ne hji] at hjs
        obtain ⟨p, hpP, hfp⟩ := hinv.2.1 j B' P' hjs
        exact ⟨p, hpP, (hfix_ne j hji).trans hfp⟩
    · intro j B' ax' s' l' r' hjs
      by_cases hji : j = i
      · subst j
        simp only [st', pos', Function.update_self] at hjs
        change (tree c).sub u' = some (.node B' ax' s' l' r') at hjs
        rw [hsub'] at hjs; injection hjs with hch
        exact hfix_node B' ax' s' l' r' hch
      · simp only [st', pos', Function.update_of_ne hji] at hjs
        exact (hfix_ne j hji).trans (hinv.2.2.1 j B' ax' s' l' r' hjs)
    · intro c' v hv
      change (Finset.univ.filter (fun j : Fin n ↦ col j = c' ∧ v <+: pos' j)).card ≤ _
      rw [hcount_upd c' v]
      by_cases hcv : c' = c ∧ v = u'
      · rcases hcv with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        unfold freeCap at hfree
        dsimp only [c, u', u] at hfree ⊢
        omega
      · simp only [hcv, ↓reduceIte, add_zero]
        exact hinv.2.2.2.2 c' v hv
  have hle : AdvLe st st' := by
    intro j
    by_cases hji : j = i
    · subst j
      refine ⟨by simp [st', pos', u', u], fun p hp ↦ ?_⟩
      have hnone := hinv.2.2.1 i B ax s l r hsub
      have hbad := hp.symm.trans hnone; cases hbad
    · exact ⟨by simp [st', pos', Function.update_of_ne hji],
        fun p hp ↦ (hfix_ne j hji).trans hp⟩
  have hdepth : totalDepth st' = totalDepth st + 1 := by
    unfold totalDepth
    have hEq : (∑ j : Fin n, ((st'.pos j).length : ℤ)) -
        (∑ j : Fin n, ((st.pos j).length : ℤ)) = 1 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [st', pos', u', u]
      · intro j _ hji; simp [st', pos', Function.update_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    omega
  have hnode_other : ∀ c' v, ¬(c' = c ∧ v = u) →
      nodeTerm tree col st' c' v = nodeTerm tree col st c' v := by
    intro c' v hne
    have hneq_d : ∀ d : Bool, ¬(c' = c ∧ v ++ [d] = u') := by
      intro d ⟨hc, hv⟩
      have hv' : v = u := by
        have := congrArg List.dropLast hv
        simpa [u'] using this
      exact hne ⟨hc, hv'⟩
    unfold nodeTerm freeCap countSub
    simp only [st']
    rw [hcount_upd c' (v ++ [false]), hcount_upd c' (v ++ [true])]
    simp only [hneq_d false, hneq_d true, ↓reduceIte, add_zero]
    rfl
  have hu_mem : u ∈ (tree c).interiorPaths.toFinset :=
    List.mem_toFinset.mpr (((tree c).mem_interiorPaths_iff u).mpr ⟨B, ax, s, l, r, hsub⟩)
  have henergy : energy tree col st' = energy tree col st + 1 +
      2 * (nodeTerm tree col st' c u - nodeTerm tree col st c u) := by
    have hsum_diff : ∀ c' : Color,
        (∑ v ∈ (tree c').interiorPaths.toFinset, nodeTerm tree col st' c' v) -
        (∑ v ∈ (tree c').interiorPaths.toFinset, nodeTerm tree col st c' v) =
        if c' = c then nodeTerm tree col st' c u - nodeTerm tree col st c u else 0 := by
      intro c'
      rw [← Finset.sum_sub_distrib]
      by_cases hcc : c' = c
      · subst c'
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single u]
        · intro v _ hvu; rw [hnode_other c v (fun h ↦ hvu h.2), sub_self]
        · intro h; exact absurd hu_mem h
      · simp only [hcc, ↓reduceIte]
        exact Finset.sum_eq_zero fun v _ ↦ by rw [hnode_other c' v (fun h ↦ hcc h.1), sub_self]
    have hR := hsum_diff .red
    have hB := hsum_diff .blue
    unfold energy
    cases hc : c
    · simp only [hc, ↓reduceIte] at hR hB
      have hB' : (∑ v ∈ (tree .blue).interiorPaths.toFinset, nodeTerm tree col st' .blue v) -
          (∑ v ∈ (tree .blue).interiorPaths.toFinset, nodeTerm tree col st .blue v) = 0 := by
        simpa using hB
      omega
    · simp only [hc, ↓reduceIte] at hR hB
      have hR' : (∑ v ∈ (tree .red).interiorPaths.toFinset, nodeTerm tree col st' .red v) -
          (∑ v ∈ (tree .red).interiorPaths.toFinset, nodeTerm tree col st .red v) = 0 := by
        simpa using hR
      omega
  exact ⟨st', rfl, hinv', hle, hcount_upd, hdepth, henergy⟩

/-- Bound on `nodeTerm` change from `exists_pushIndex` in Step 2, Step 3, and Step 4. -/
private theorem pushIndex_freeCap_update {n : ℕ} {tree : Color → KDTree} {col : Fin n → Color}
    {st st' : AdvState n} {i : Fin n} {dir : Bool}
    (hcnt : ∀ c' v, countSub col st' c' v =
      countSub col st c' v + if c' = col i ∧ v = st.pos i ++ [dir] then 1 else 0) :
    freeCap tree col st' (col i) (st.pos i ++ [dir]) =
      freeCap tree col st (col i) (st.pos i ++ [dir]) - 1 ∧
    freeCap tree col st' (col i) (st.pos i ++ [!dir]) =
      freeCap tree col st (col i) (st.pos i ++ [!dir]) := by
  have hne : st.pos i ++ [!dir] ≠ st.pos i ++ [dir] := by
    intro h
    have := List.append_cancel_left h
    cases dir <;> simp at this
  constructor
  · unfold freeCap
    rw [hcnt (col i) (st.pos i ++ [dir])]
    simp only [and_self, ↓reduceIte]
    omega
  · unfold freeCap
    rw [hcnt (col i) (st.pos i ++ [!dir])]
    simp only [hne, and_false, ↓reduceIte, add_zero]

private theorem pushIndex_step3_energy {n : ℕ} {tree : Color → KDTree} {col : Fin n → Color}
    {st st' : AdvState n} {i : Fin n} {dir : Bool}
    (hfree : 0 < freeCap tree col st (col i) (st.pos i ++ [dir]))
    (hcnt : ∀ c' v, countSub col st' c' v =
      countSub col st c' v + if c' = col i ∧ v = st.pos i ++ [dir] then 1 else 0)
    (he : energy tree col st' = energy tree col st + 1 +
      2 * (nodeTerm tree col st' (col i) (st.pos i) -
           nodeTerm tree col st (col i) (st.pos i))) :
    energy tree col st' ≤ energy tree col st + 3 := by
  obtain ⟨h1, h2⟩ := pushIndex_freeCap_update (tree := tree) hcnt
  unfold nodeTerm at he
  cases dir
  · simp only [Bool.not_false] at h2
    rw [h1, h2] at he
    have := pairTerm_step3_left (b := freeCap tree col st (col i) (st.pos i ++ [true])) hfree
    omega
  · simp only [Bool.not_true] at h2
    rw [h1, h2] at he
    have := pairTerm_step3_right (a := freeCap tree col st (col i) (st.pos i ++ [false])) hfree
    omega

private theorem pushIndex_step2_energy {n : ℕ} {tree : Color → KDTree} {col : Fin n → Color}
    {st st' : AdvState n} {i : Fin n} {dir : Bool}
    (hfree : 0 < freeCap tree col st (col i) (st.pos i ++ [dir]))
    (hge : freeCap tree col st (col i) (st.pos i ++ [!dir]) ≤
      freeCap tree col st (col i) (st.pos i ++ [dir]))
    (hcnt : ∀ c' v, countSub col st' c' v =
      countSub col st c' v + if c' = col i ∧ v = st.pos i ++ [dir] then 1 else 0)
    (he : energy tree col st' = energy tree col st + 1 +
      2 * (nodeTerm tree col st' (col i) (st.pos i) -
           nodeTerm tree col st (col i) (st.pos i))) :
    energy tree col st' ≤ energy tree col st + 1 := by
  obtain ⟨h1, h2⟩ := pushIndex_freeCap_update (tree := tree) hcnt
  unfold nodeTerm at he
  cases dir
  · simp only [Bool.not_false] at h2 hge
    rw [h1, h2] at he
    have := pairTerm_step2_left hfree hge
    omega
  · simp only [Bool.not_true] at h2 hge
    rw [h1, h2] at he
    have := pairTerm_step2_right hfree hge
    omega

private theorem pushIndex_step4_energy {n : ℕ} {tree : Color → KDTree} {col : Fin n → Color}
    {st st' : AdvState n} {i : Fin n} {dir : Bool}
    (hfree : 0 < freeCap tree col st (col i) (st.pos i ++ [dir]))
    (hzero : freeCap tree col st (col i) (st.pos i ++ [!dir]) = 0)
    (hcnt : ∀ c' v, countSub col st' c' v =
      countSub col st c' v + if c' = col i ∧ v = st.pos i ++ [dir] then 1 else 0)
    (he : energy tree col st' = energy tree col st + 1 +
      2 * (nodeTerm tree col st' (col i) (st.pos i) -
           nodeTerm tree col st (col i) (st.pos i))) :
    energy tree col st' = energy tree col st - 1 := by
  obtain ⟨h1, h2⟩ := pushIndex_freeCap_update (tree := tree) hcnt
  unfold nodeTerm at he
  cases dir
  · simp only [Bool.not_false] at h2 hzero
    rw [h1, h2, hzero] at he
    have := pairTerm_step4_left hfree
    omega
  · simp only [Bool.not_true] at h2 hzero
    rw [h1, h2, hzero] at he
    have := pairTerm_step4_right hfree
    omega

/-! ### Query resolution (Steps 1–4) and execution on any `FreeM (CompOp n)` -/

/-- Index `i` is aligned with axis `ax` if it is either fixed or sits at an interior node whose
splitting axis equals `ax`. -/
private def AlignedWith {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color)
    (st : AdvState n) (ax : Axis) (i : Fin n) : Prop :=
  ∀ B ax' s l r, (tree (col i)).sub (st.pos i) = some (.node B ax' s l r) → ax' = ax

/-- Step 2: if `i` sits at an interior node with wrong parity, push it to the child with larger
free capacity (`Δenergy ≤ 1`), leaving all other indices unchanged. -/
private theorem exists_alignIndex {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    {col : Fin n → Color} {st : AdvState n} (hinv : AdvInv tree col st)
    (ax : Axis) (i : Fin n) :
    ∃ st' : AdvState n,
      AdvInv tree col st' ∧
      AdvLe st st' ∧
      (∀ j, j ≠ i → st'.pos j = st.pos j) ∧
      AlignedWith tree col st' ax i ∧
      energy tree col st' ≤ energy tree col st + 1 := by
  cases hsub : (tree (col i)).sub (st.pos i) with
  | none =>
    have := hinv.1 i; rw [hsub] at this; exact absurd this (by decide)
  | some subT =>
    cases subT with
    | leaf B P =>
      exact ⟨st, hinv, advLe_refl st, fun _ _ ↦ rfl,
        fun _ _ _ _ _ h ↦ by
          rw [hsub] at h; injection h with h2; exact KDTree.noConfusion h2, by omega⟩
    | node B ax' s l r =>
      by_cases hax : ax' = ax
      · exact ⟨st, hinv, advLe_refl st, fun _ _ ↦ rfl,
          fun _ ax2 _ _ _ h ↦ by
            rw [hsub] at h; injection h with h2; injection h2 with _ h3; exact h3 ▸ hax,
          by omega⟩
      · have htot := exists_free_child_of_interior hwf hinv hsub
        let fL := freeCap tree col st (col i) (st.pos i ++ [false])
        let fR := freeCap tree col st (col i) (st.pos i ++ [true])
        let dir : Bool := decide (fL < fR)
        have hfree : 0 < freeCap tree col st (col i) (st.pos i ++ [dir]) := by
          dsimp only [dir, fL, fR] at htot ⊢
          by_cases h : freeCap tree col st (col i) (st.pos i ++ [false]) <
              freeCap tree col st (col i) (st.pos i ++ [true])
          · simp only [h, decide_true]; omega
          · simp only [h, decide_false]; omega
        have hge : freeCap tree col st (col i) (st.pos i ++ [!dir]) ≤
            freeCap tree col st (col i) (st.pos i ++ [dir]) := by
          dsimp only [dir, fL, fR]
          by_cases h : freeCap tree col st (col i) (st.pos i ++ [false]) <
              freeCap tree col st (col i) (st.pos i ++ [true])
          · simp only [h, decide_true, Bool.not_true]; omega
          · simp only [h, decide_false, Bool.not_false]; omega
        obtain ⟨st', hpos', hinv', hle', hcnt', _, he'⟩ :=
          exists_pushIndex hwf hinv hsub dir hfree
        have he_le := pushIndex_step2_energy hfree hge hcnt' he'
        have halign : AlignedWith tree col st' ax i := by
          intro B2 ax2 s2 l2 r2 hsub2
          have hwf1 := (KDTree.wellFormed_sub (hwf (col i)) hsub).1
          have hwf2 := (KDTree.wellFormed_sub (hwf (col i)) hsub2).1
          have h1ax : ax' = (if (st.pos i).length % 2 = 0 then .x else .y) := by
            simpa using hwf1.2.2.1
          have h2ax : ax2 = (if (st'.pos i).length % 2 = 0 then .x else .y) := by
            simpa using hwf2.2.2.1
          have hlen2 : (st'.pos i).length = (st.pos i).length + 1 := by
            rw [hpos', Function.update_self, List.length_append, List.length_singleton]
          rw [hlen2] at h2ax
          by_cases hpar : (st.pos i).length % 2 = 0
          · have hpar' : ((st.pos i).length + 1) % 2 ≠ 0 := by omega
            simp only [hpar, ↓reduceIte] at h1ax
            simp only [hpar', ↓reduceIte] at h2ax
            rw [h1ax] at hax; rw [h2ax]
            cases ax <;> [exact absurd rfl hax; rfl]
          · have hpar' : ((st.pos i).length + 1) % 2 = 0 := by omega
            simp only [hpar, ↓reduceIte] at h1ax
            simp only [hpar', ↓reduceIte] at h2ax
            rw [h1ax] at hax; rw [h2ax]
            cases ax <;> [rfl; exact absurd rfl hax]
        exact ⟨st', hinv', hle', fun j hji ↦ by rw [hpos', Function.update_of_ne hji],
          halign, he_le⟩

/-- Step 4 + Step 2 combined on a single index `i` whose undesired child `!dir` is full:
strictly advances `i`'s depth while keeping `energy st' ≤ energy st` and restoring `AlignedWith`. -/
private theorem exists_step4_and_align {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    {col : Fin n → Color} {st : AdvState n} (hinv : AdvInv tree col st)
    (ax : Axis) {i : Fin n} {B : Box} {s : ℝ} {l r : KDTree}
    (hsub : (tree (col i)).sub (st.pos i) = some (.node B ax s l r))
    (dir : Bool) (hzero : freeCap tree col st (col i) (st.pos i ++ [!dir]) = 0) :
    ∃ st' : AdvState n,
      AdvInv tree col st' ∧
      AdvLe st st' ∧
      (∀ j, j ≠ i → st'.pos j = st.pos j) ∧
      (st.pos i).length < (st'.pos i).length ∧
      AlignedWith tree col st' ax i ∧
      energy tree col st' ≤ energy tree col st := by
  have htot := exists_free_child_of_interior hwf hinv hsub
  have hfree : 0 < freeCap tree col st (col i) (st.pos i ++ [dir]) := by
    cases dir <;> simp_all <;> omega
  obtain ⟨st₁, hpos₁, hinv₁, hle₁, hcnt₁, _, he₁⟩ := exists_pushIndex hwf hinv hsub dir hfree
  have he₁_eq := pushIndex_step4_energy hfree hzero hcnt₁ he₁
  obtain ⟨st₂, hinv₂, hle₂, hother₂, halign₂, he₂⟩ := exists_alignIndex hwf hinv₁ ax i
  have hlen_lt : (st.pos i).length < (st₂.pos i).length := by
    have h1 : (st₁.pos i).length = (st.pos i).length + 1 := by
      rw [hpos₁, Function.update_self, List.length_append, List.length_singleton]
    have h2 : (st₁.pos i).length ≤ (st₂.pos i).length := (hle₂ i).1.length_le
    omega
  exact ⟨st₂, hinv₂, advLe_trans hle₁ hle₂,
    fun j hji ↦ (hother₂ j hji).trans (by rw [hpos₁, Function.update_of_ne hji]),
    hlen_lt, halign₂, by omega⟩

/-- Resolves a single axis comparison `coord ax (τ i) ≤ coord ax (τ j)` with `Δenergy ≤ 8`. -/
private theorem exists_resolveCmpAxis {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    {col : Fin n → Color} (st₀ : AdvState n) (hinv₀ : AdvInv tree col st₀)
    (ax : Axis) (i j : Fin n) :
    ∃ (ans : Bool) (st' : AdvState n),
      AdvInv tree col st' ∧
      AdvLe st₀ st' ∧
      energy tree col st' ≤ energy tree col st₀ + 8 ∧
      (∀ τ : Fin n → ColoredPoint, ConformsToState tree col st' τ →
        decide ((τ i).coord ax ≤ (τ j).coord ax) = ans) := by
  classical
  -- Step 2 upfront on both `i` and `j` (Δenergy ≤ 2).
  obtain ⟨st1, hinv1, hle1, _, hal1_i, he1⟩ := exists_alignIndex hwf hinv₀ ax i
  obtain ⟨st2, hinv2, hle2, hoth2, hal2_j, he2⟩ := exists_alignIndex hwf hinv1 ax j
  have hal2_i : AlignedWith tree col st2 ax i := by
    by_cases hij : i = j
    · subst hij; exact hal2_j
    · intro B ax' s l r hsub
      rw [hoth2 i hij] at hsub
      exact hal1_i B ax' s l r hsub
  let H : ℕ := max (tree .red).height (tree .blue).height
  have hH_ge : ∀ (st : AdvState n) (k : Fin n), AdvInv tree col st → (st.pos k).length ≤ H := by
    intro st k hinv
    cases hsub : (tree (col k)).sub (st.pos k) with
    | none => have := hinv.1 k; rw [hsub] at this; exact absurd this (by decide)
    | some subT =>
      have h1 := sub_length_le_height hsub
      cases hc : col k
      · rw [hc] at h1; exact le_trans h1 (le_max_left _ _)
      · rw [hc] at h1; exact le_trans h1 (le_max_right _ _)
  -- Inner loop from aligned `(i, j)` with `Δenergy ≤ 6`, by induction on remaining height sum.
  have hloop : ∀ m (st : AdvState n),
      AdvInv tree col st →
      AlignedWith tree col st ax i →
      AlignedWith tree col st ax j →
      (H - (st.pos i).length) + (H - (st.pos j).length) ≤ m →
      ∃ (ans : Bool) (st' : AdvState n),
        AdvInv tree col st' ∧
        AdvLe st st' ∧
        energy tree col st' ≤ energy tree col st + 6 ∧
        (∀ τ : Fin n → ColoredPoint, ConformsToState tree col st' τ →
          decide ((τ i).coord ax ≤ (τ j).coord ax) = ans) := by
    intro m
    induction m with
    | zero =>
      intro st hinv hali halj hm
      by_cases hij : i = j
      · subst hij
        exact ⟨true, st, hinv, advLe_refl st, by omega, fun τ _ ↦ by simp⟩
      · -- Both `pos i` and `pos j` have length `H`, so neither can be an interior node.
        cases hsi : (tree (col i)).sub (st.pos i) with
        | none => have := hinv.1 i; rw [hsi] at this; exact absurd this (by decide)
        | some subI =>
          cases subI with
          | node Bi axi si li ri =>
            have h1 := sub_length_le_height (sub_child_some hsi false)
            have h2 : (st.pos i).length + 1 ≤ H := by
              cases hc : col i
              · rw [hc, List.length_append, List.length_singleton] at h1
                exact le_trans h1 (le_max_left _ _)
              · rw [hc, List.length_append, List.length_singleton] at h1
                exact le_trans h1 (le_max_right _ _)
            omega
          | leaf Bi Pi =>
            cases hsj : (tree (col j)).sub (st.pos j) with
            | none => have := hinv.1 j; rw [hsj] at this; exact absurd this (by decide)
            | some subJ =>
              cases subJ with
              | node Bj axj sj lj rj =>
                have h1 := sub_length_le_height (sub_child_some hsj false)
                have h2 : (st.pos j).length + 1 ≤ H := by
                  cases hc : col j
                  · rw [hc, List.length_append, List.length_singleton] at h1
                    exact le_trans h1 (le_max_left _ _)
                  · rw [hc, List.length_append, List.length_singleton] at h1
                    exact le_trans h1 (le_max_right _ _)
                omega
              | leaf Bj Pj =>
                obtain ⟨pi, _, hfi⟩ := hinv.2.1 i Bi Pi hsi
                obtain ⟨pj, _, hfj⟩ := hinv.2.1 j Bj Pj hsj
                refine ⟨decide (pi.coord ax ≤ pj.coord ax), st, hinv, advLe_refl st, by omega,
                  fun τ hconf ↦ ?_⟩
                rw [hconf.2.1 i pi hfi, hconf.2.1 j pj hfj]
    | succ m ih =>
      intro st hinv hali halj hm
      by_cases hij : i = j
      · subst hij
        exact ⟨true, st, hinv, advLe_refl st, by omega, fun τ _ ↦ by simp⟩
      cases hsi : (tree (col i)).sub (st.pos i) with
      | none => have := hinv.1 i; rw [hsi] at this; exact absurd this (by decide)
      | some subI =>
        cases hsj : (tree (col j)).sub (st.pos j) with
        | none => have := hinv.1 j; rw [hsj] at this; exact absurd this (by decide)
        | some subJ =>
          cases subI with
          | leaf Bi Pi =>
            obtain ⟨pi, hpiP, hfi⟩ := hinv.2.1 i Bi Pi hsi
            have hpiS : pi ∈ S :=
              ((KDTree.pts_eq_filter (KDTree.wellFormed_sub (hwf (col i)) hsi).1) pi).mp hpiP |>.1
            cases subJ with
            | leaf Bj Pj =>
              obtain ⟨pj, _, hfj⟩ := hinv.2.1 j Bj Pj hsj
              refine ⟨decide (pi.coord ax ≤ pj.coord ax), st, hinv, advLe_refl st, by omega,
                fun τ hconf ↦ ?_⟩
              rw [hconf.2.1 i pi hfi, hconf.2.1 j pj hfj]
            | node Bj axj sj lj rj =>
              have haxj : axj = ax := halj Bj axj sj lj rj hsj
              subst axj
              have hwfJ := (KDTree.wellFormed_sub (hwf (col j)) hsj).1
              have hne_s : pi.coord ax ≠ sj := by
                have hbdL := (KDTree.box_valid hwfJ.2.2.2.2.2.2.2.2.2.2.2.1).2.1 pi hpiS
                have hgeom := hwfJ.2.2.2.2.2.2.2.2.2.2.1
                cases ax
                · rcases hgeom with ⟨_, _, _, hl2, _, _, _, _, _, _⟩
                  simpa [hl2] using hbdL.2.1
                · rcases hgeom with ⟨_, _, _, _, _, hl4, _, _, _, _⟩
                  simpa [hl4] using hbdL.2.2.2
              rcases lt_or_gt_of_ne hne_s with hlt | hgt
              · by_cases hfreeR : 0 < freeCap tree col st (col j) (st.pos j ++ [true])
                · obtain ⟨st', hpos', hinv', hle', hcnt', _, he'⟩ :=
                    exists_pushIndex hwf hinv hsj true hfreeR
                  refine ⟨true, st', hinv', hle',
                    le_trans (pushIndex_step3_energy hfreeR hcnt' he') (by omega),
                    fun τ hconf ↦ ?_⟩
                  have hτi : τ i = pi := hconf.2.1 i pi ((hle' i).2 pi hfi)
                  have hτj_sub : (tree (col j)).sub (st'.pos j) = some rj := by
                    rw [hpos', Function.update_self]; exact sub_child_some hsj true
                  have hτj_int := hconf.2.2 j rj hτj_sub
                  have hgeom := hwfJ.2.2.2.2.2.2.2.2.2.2.1
                  have hτj_gt : sj < (τ j).coord ax := by
                    cases ax
                    · rcases hgeom with ⟨_, _, _, _, _, _, hr1, _, _, _⟩
                      simpa [hr1] using hτj_int.1
                    · rcases hgeom with ⟨_, _, _, _, _, _, _, _, hr3, _⟩
                      simpa [hr3] using hτj_int.2.2.1
                  rw [hτi]; exact decide_eq_true (le_of_lt (lt_trans hlt hτj_gt))
                · have hzeroR : freeCap tree col st (col j) (st.pos j ++ [!false]) = 0 := by
                    simp only [Bool.not_false]; omega
                  obtain ⟨st1, hinv1, hle1, hoth1, hlt1, hal1j, he1⟩ :=
                    exists_step4_and_align hwf hinv ax hsj false hzeroR
                  have hal1i : AlignedWith tree col st1 ax i := fun B' ax' s' l' r' hsub ↦ by
                    rw [hoth1 i hij] at hsub; exact hali B' ax' s' l' r' hsub
                  have hmeas : (H - (st1.pos i).length) + (H - (st1.pos j).length) ≤ m := by
                    have hHi := hH_ge st i hinv
                    have hHj1 := hH_ge st1 j hinv1
                    rw [hoth1 i hij]
                    omega
                  obtain ⟨ans, st', hinv', hle', he', hok⟩ := ih st1 hinv1 hal1i hal1j hmeas
                  exact ⟨ans, st', hinv', advLe_trans hle1 hle', by omega, hok⟩
              · by_cases hfreeL : 0 < freeCap tree col st (col j) (st.pos j ++ [false])
                · obtain ⟨st', hpos', hinv', hle', hcnt', _, he'⟩ :=
                    exists_pushIndex hwf hinv hsj false hfreeL
                  refine ⟨false, st', hinv', hle',
                    le_trans (pushIndex_step3_energy hfreeL hcnt' he') (by omega),
                    fun τ hconf ↦ ?_⟩
                  have hτi : τ i = pi := hconf.2.1 i pi ((hle' i).2 pi hfi)
                  have hτj_sub : (tree (col j)).sub (st'.pos j) = some lj := by
                    rw [hpos', Function.update_self]; exact sub_child_some hsj false
                  have hτj_int := hconf.2.2 j lj hτj_sub
                  have hgeom := hwfJ.2.2.2.2.2.2.2.2.2.2.1
                  have hτj_lt : (τ j).coord ax < sj := by
                    cases ax
                    · rcases hgeom with ⟨_, _, _, hl2, _, _, _, _, _, _⟩
                      simpa [hl2] using hτj_int.2.1
                    · rcases hgeom with ⟨_, _, _, _, _, hl4, _, _, _, _⟩
                      simpa [hl4] using hτj_int.2.2.2
                  rw [hτi]; exact decide_eq_false (not_le_of_gt (lt_trans hτj_lt hgt))
                · have hzeroL : freeCap tree col st (col j) (st.pos j ++ [!true]) = 0 := by
                    simp only [Bool.not_true]; omega
                  obtain ⟨st1, hinv1, hle1, hoth1, hlt1, hal1j, he1⟩ :=
                    exists_step4_and_align hwf hinv ax hsj true hzeroL
                  have hal1i : AlignedWith tree col st1 ax i := fun B' ax' s' l' r' hsub ↦ by
                    rw [hoth1 i hij] at hsub; exact hali B' ax' s' l' r' hsub
                  have hmeas : (H - (st1.pos i).length) + (H - (st1.pos j).length) ≤ m := by
                    have hHi := hH_ge st i hinv
                    have hHj1 := hH_ge st1 j hinv1
                    rw [hoth1 i hij]
                    omega
                  obtain ⟨ans, st', hinv', hle', he', hok⟩ := ih st1 hinv1 hal1i hal1j hmeas
                  exact ⟨ans, st', hinv', advLe_trans hle1 hle', by omega, hok⟩
          | node Bi axi si li ri =>
            have haxi : axi = ax := hali Bi axi si li ri hsi
            subst axi
            have hwfI := (KDTree.wellFormed_sub (hwf (col i)) hsi).1
            cases subJ with
            | leaf Bj Pj =>
              obtain ⟨pj, hpjP, hfj⟩ := hinv.2.1 j Bj Pj hsj
              have hpjS : pj ∈ S :=
                ((KDTree.pts_eq_filter (KDTree.wellFormed_sub (hwf (col j)) hsj).1) pj).mp hpjP |>.1
              have hne_s : pj.coord ax ≠ si := by
                have hbdL := (KDTree.box_valid hwfI.2.2.2.2.2.2.2.2.2.2.2.1).2.1 pj hpjS
                have hgeom := hwfI.2.2.2.2.2.2.2.2.2.2.1
                cases ax
                · rcases hgeom with ⟨_, _, _, hl2, _, _, _, _, _, _⟩
                  simpa [hl2] using hbdL.2.1
                · rcases hgeom with ⟨_, _, _, _, _, hl4, _, _, _, _⟩
                  simpa [hl4] using hbdL.2.2.2
              rcases lt_or_gt_of_ne hne_s with hlt | hgt
              · by_cases hfreeR : 0 < freeCap tree col st (col i) (st.pos i ++ [true])
                · obtain ⟨st', hpos', hinv', hle', hcnt', _, he'⟩ :=
                    exists_pushIndex hwf hinv hsi true hfreeR
                  refine ⟨false, st', hinv', hle',
                    le_trans (pushIndex_step3_energy hfreeR hcnt' he') (by omega),
                    fun τ hconf ↦ ?_⟩
                  have hτj : τ j = pj := hconf.2.1 j pj ((hle' j).2 pj hfj)
                  have hτi_sub : (tree (col i)).sub (st'.pos i) = some ri := by
                    rw [hpos', Function.update_self]; exact sub_child_some hsi true
                  have hτi_int := hconf.2.2 i ri hτi_sub
                  have hgeom := hwfI.2.2.2.2.2.2.2.2.2.2.1
                  have hτi_gt : si < (τ i).coord ax := by
                    cases ax
                    · rcases hgeom with ⟨_, _, _, _, _, _, hr1, _, _, _⟩
                      simpa [hr1] using hτi_int.1
                    · rcases hgeom with ⟨_, _, _, _, _, _, _, _, hr3, _⟩
                      simpa [hr3] using hτi_int.2.2.1
                  rw [hτj]; exact decide_eq_false (not_le_of_gt (lt_trans hlt hτi_gt))
                · have hzeroR : freeCap tree col st (col i) (st.pos i ++ [!false]) = 0 := by
                    simp only [Bool.not_false]; omega
                  obtain ⟨st1, hinv1, hle1, hoth1, hlt1, hal1i, he1⟩ :=
                    exists_step4_and_align hwf hinv ax hsi false hzeroR
                  have hal1j : AlignedWith tree col st1 ax j := fun B' ax' s' l' r' hsub ↦ by
                    rw [hoth1 j (Ne.symm hij)] at hsub; exact halj B' ax' s' l' r' hsub
                  have hmeas : (H - (st1.pos i).length) + (H - (st1.pos j).length) ≤ m := by
                    have hHj := hH_ge st j hinv
                    have hHi1 := hH_ge st1 i hinv1
                    rw [hoth1 j (Ne.symm hij)]
                    omega
                  obtain ⟨ans, st', hinv', hle', he', hok⟩ := ih st1 hinv1 hal1i hal1j hmeas
                  exact ⟨ans, st', hinv', advLe_trans hle1 hle', by omega, hok⟩
              · by_cases hfreeL : 0 < freeCap tree col st (col i) (st.pos i ++ [false])
                · obtain ⟨st', hpos', hinv', hle', hcnt', _, he'⟩ :=
                    exists_pushIndex hwf hinv hsi false hfreeL
                  refine ⟨true, st', hinv', hle',
                    le_trans (pushIndex_step3_energy hfreeL hcnt' he') (by omega),
                    fun τ hconf ↦ ?_⟩
                  have hτj : τ j = pj := hconf.2.1 j pj ((hle' j).2 pj hfj)
                  have hτi_sub : (tree (col i)).sub (st'.pos i) = some li := by
                    rw [hpos', Function.update_self]; exact sub_child_some hsi false
                  have hτi_int := hconf.2.2 i li hτi_sub
                  have hgeom := hwfI.2.2.2.2.2.2.2.2.2.2.1
                  have hτi_lt : (τ i).coord ax < si := by
                    cases ax
                    · rcases hgeom with ⟨_, _, _, hl2, _, _, _, _, _, _⟩
                      simpa [hl2] using hτi_int.2.1
                    · rcases hgeom with ⟨_, _, _, _, _, hl4, _, _, _, _⟩
                      simpa [hl4] using hτi_int.2.2.2
                  rw [hτj]; exact decide_eq_true (le_of_lt (lt_trans hτi_lt hgt))
                · have hzeroL : freeCap tree col st (col i) (st.pos i ++ [!true]) = 0 := by
                    simp only [Bool.not_true]; omega
                  obtain ⟨st1, hinv1, hle1, hoth1, hlt1, hal1i, he1⟩ :=
                    exists_step4_and_align hwf hinv ax hsi true hzeroL
                  have hal1j : AlignedWith tree col st1 ax j := fun B' ax' s' l' r' hsub ↦ by
                    rw [hoth1 j (Ne.symm hij)] at hsub; exact halj B' ax' s' l' r' hsub
                  have hmeas : (H - (st1.pos i).length) + (H - (st1.pos j).length) ≤ m := by
                    have hHj := hH_ge st j hinv
                    have hHi1 := hH_ge st1 i hinv1
                    rw [hoth1 j (Ne.symm hij)]
                    omega
                  obtain ⟨ans, st', hinv', hle', he', hok⟩ := ih st1 hinv1 hal1i hal1j hmeas
                  exact ⟨ans, st', hinv', advLe_trans hle1 hle', by omega, hok⟩
            | node Bj axj sj lj rj =>
              have haxj : axj = ax := halj Bj axj sj lj rj hsj
              subst axj
              have hwfJ := (KDTree.wellFormed_sub (hwf (col j)) hsj).1
              rcases le_or_gt si sj with hle_s | hgt_s
              · by_cases hfreeI : 0 < freeCap tree col st (col i) (st.pos i ++ [false])
                · by_cases hfreeJ : 0 < freeCap tree col st (col j) (st.pos j ++ [true])
                  · obtain ⟨st1, hpos1, hinv1, hle1, hcnt1, _, he1⟩ :=
                      exists_pushIndex hwf hinv hsi false hfreeI
                    have hpos1j : st1.pos j = st.pos j := by
                      rw [hpos1, Function.update_of_ne (Ne.symm hij)]
                    have hne_lr : st.pos j ++ [true] ≠ st.pos i ++ [false] := by
                      intro h
                      have := congrArg List.getLast? h
                      simp at this
                    have hfreeJ1 : 0 < freeCap tree col st1 (col j) (st1.pos j ++ [true]) := by
                      rw [hpos1j]; unfold freeCap
                      rw [hcnt1 (col j) (st.pos j ++ [true])]
                      have hnot : ¬(col j = col i ∧ st.pos j ++ [true] = st.pos i ++ [false]) :=
                        fun h ↦ hne_lr h.2
                      simp only [hnot, ↓reduceIte, add_zero]
                      exact hfreeJ
                    have hsj1 : (tree (col j)).sub (st1.pos j) = some (.node Bj ax sj lj rj) := by
                      rw [hpos1j]; exact hsj
                    obtain ⟨st2, hpos2, hinv2, hle2, hcnt2, _, he2⟩ :=
                      exists_pushIndex hwf hinv1 hsj1 true hfreeJ1
                    have he1' := pushIndex_step3_energy hfreeI hcnt1 he1
                    have he2' := pushIndex_step3_energy hfreeJ1 hcnt2 he2
                    refine ⟨true, st2, hinv2, advLe_trans hle1 hle2, by omega, fun τ hconf ↦ ?_⟩
                    have hτi_sub : (tree (col i)).sub (st2.pos i) = some li := by
                      rw [hpos2, Function.update_of_ne hij, hpos1, Function.update_self]
                      exact sub_child_some hsi false
                    have hτj_sub : (tree (col j)).sub (st2.pos j) = some rj := by
                      rw [hpos2, Function.update_self]; exact sub_child_some hsj1 true
                    have hτi_int := hconf.2.2 i li hτi_sub
                    have hτj_int := hconf.2.2 j rj hτj_sub
                    have hgi := hwfI.2.2.2.2.2.2.2.2.2.2.1
                    have hgj := hwfJ.2.2.2.2.2.2.2.2.2.2.1
                    have hτi_lt : (τ i).coord ax < si := by
                      cases ax
                      · rcases hgi with ⟨_, _, _, hl2, _, _, _, _, _, _⟩
                        simpa [hl2] using hτi_int.2.1
                      · rcases hgi with ⟨_, _, _, _, _, hl4, _, _, _, _⟩
                        simpa [hl4] using hτi_int.2.2.2
                    have hτj_gt : sj < (τ j).coord ax := by
                      cases ax
                      · rcases hgj with ⟨_, _, _, _, _, _, hr1, _, _, _⟩
                        simpa [hr1] using hτj_int.1
                      · rcases hgj with ⟨_, _, _, _, _, _, _, _, hr3, _⟩
                        simpa [hr3] using hτj_int.2.2.1
                    exact decide_eq_true (by linarith)
                  · have hzeroJ : freeCap tree col st (col j) (st.pos j ++ [!false]) = 0 := by
                      simp only [Bool.not_false]; omega
                    obtain ⟨st1, hinv1, hle1, hoth1, hlt1, hal1j, he1⟩ :=
                      exists_step4_and_align hwf hinv ax hsj false hzeroJ
                    have hal1i : AlignedWith tree col st1 ax i := fun B' ax' s' l' r' hsub ↦ by
                      rw [hoth1 i hij] at hsub; exact hali B' ax' s' l' r' hsub
                    have hmeas : (H - (st1.pos i).length) + (H - (st1.pos j).length) ≤ m := by
                      have hHj1 := hH_ge st1 j hinv1
                      rw [hoth1 i hij]; omega
                    obtain ⟨ans, st', hinv', hle', he', hok⟩ := ih st1 hinv1 hal1i hal1j hmeas
                    exact ⟨ans, st', hinv', advLe_trans hle1 hle', by omega, hok⟩
                · have hzeroI : freeCap tree col st (col i) (st.pos i ++ [!true]) = 0 := by
                    simp only [Bool.not_true]; omega
                  obtain ⟨st1, hinv1, hle1, hoth1, hlt1, hal1i, he1⟩ :=
                    exists_step4_and_align hwf hinv ax hsi true hzeroI
                  have hal1j : AlignedWith tree col st1 ax j := fun B' ax' s' l' r' hsub ↦ by
                    rw [hoth1 j (Ne.symm hij)] at hsub; exact halj B' ax' s' l' r' hsub
                  have hmeas : (H - (st1.pos i).length) + (H - (st1.pos j).length) ≤ m := by
                    have hHi1 := hH_ge st1 i hinv1
                    rw [hoth1 j (Ne.symm hij)]; omega
                  obtain ⟨ans, st', hinv', hle', he', hok⟩ := ih st1 hinv1 hal1i hal1j hmeas
                  exact ⟨ans, st', hinv', advLe_trans hle1 hle', by omega, hok⟩
              · by_cases hfreeJ : 0 < freeCap tree col st (col j) (st.pos j ++ [false])
                · by_cases hfreeI : 0 < freeCap tree col st (col i) (st.pos i ++ [true])
                  · obtain ⟨st1, hpos1, hinv1, hle1, hcnt1, _, he1⟩ :=
                      exists_pushIndex hwf hinv hsj false hfreeJ
                    have hpos1i : st1.pos i = st.pos i := by
                      rw [hpos1, Function.update_of_ne hij]
                    have hne_lr : st.pos i ++ [true] ≠ st.pos j ++ [false] := by
                      intro h
                      have := congrArg List.getLast? h
                      simp at this
                    have hfreeI1 : 0 < freeCap tree col st1 (col i) (st1.pos i ++ [true]) := by
                      rw [hpos1i]; unfold freeCap
                      rw [hcnt1 (col i) (st.pos i ++ [true])]
                      have hnot : ¬(col i = col j ∧ st.pos i ++ [true] = st.pos j ++ [false]) :=
                        fun h ↦ hne_lr h.2
                      simp only [hnot, ↓reduceIte, add_zero]
                      exact hfreeI
                    have hsi1 : (tree (col i)).sub (st1.pos i) = some (.node Bi ax si li ri) := by
                      rw [hpos1i]; exact hsi
                    obtain ⟨st2, hpos2, hinv2, hle2, hcnt2, _, he2⟩ :=
                      exists_pushIndex hwf hinv1 hsi1 true hfreeI1
                    have he1' := pushIndex_step3_energy hfreeJ hcnt1 he1
                    have he2' := pushIndex_step3_energy hfreeI1 hcnt2 he2
                    refine ⟨false, st2, hinv2, advLe_trans hle1 hle2, by omega, fun τ hconf ↦ ?_⟩
                    have hτj_sub : (tree (col j)).sub (st2.pos j) = some lj := by
                      rw [hpos2, Function.update_of_ne (Ne.symm hij), hpos1, Function.update_self]
                      exact sub_child_some hsj false
                    have hτi_sub : (tree (col i)).sub (st2.pos i) = some ri := by
                      rw [hpos2, Function.update_self]; exact sub_child_some hsi1 true
                    have hτj_int := hconf.2.2 j lj hτj_sub
                    have hτi_int := hconf.2.2 i ri hτi_sub
                    have hgi := hwfI.2.2.2.2.2.2.2.2.2.2.1
                    have hgj := hwfJ.2.2.2.2.2.2.2.2.2.2.1
                    have hτj_lt : (τ j).coord ax < sj := by
                      cases ax
                      · rcases hgj with ⟨_, _, _, hl2, _, _, _, _, _, _⟩
                        simpa [hl2] using hτj_int.2.1
                      · rcases hgj with ⟨_, _, _, _, _, hl4, _, _, _, _⟩
                        simpa [hl4] using hτj_int.2.2.2
                    have hτi_gt : si < (τ i).coord ax := by
                      cases ax
                      · rcases hgi with ⟨_, _, _, _, _, _, hr1, _, _, _⟩
                        simpa [hr1] using hτi_int.1
                      · rcases hgi with ⟨_, _, _, _, _, _, _, _, hr3, _⟩
                        simpa [hr3] using hτi_int.2.2.1
                    exact decide_eq_false (by linarith)
                  · have hzeroI : freeCap tree col st (col i) (st.pos i ++ [!false]) = 0 := by
                      simp only [Bool.not_false]; omega
                    obtain ⟨st1, hinv1, hle1, hoth1, hlt1, hal1i, he1⟩ :=
                      exists_step4_and_align hwf hinv ax hsi false hzeroI
                    have hal1j : AlignedWith tree col st1 ax j := fun B' ax' s' l' r' hsub ↦ by
                      rw [hoth1 j (Ne.symm hij)] at hsub; exact halj B' ax' s' l' r' hsub
                    have hmeas : (H - (st1.pos i).length) + (H - (st1.pos j).length) ≤ m := by
                      have hHi1 := hH_ge st1 i hinv1
                      rw [hoth1 j (Ne.symm hij)]; omega
                    obtain ⟨ans, st', hinv', hle', he', hok⟩ := ih st1 hinv1 hal1i hal1j hmeas
                    exact ⟨ans, st', hinv', advLe_trans hle1 hle', by omega, hok⟩
                · have hzeroJ : freeCap tree col st (col j) (st.pos j ++ [!true]) = 0 := by
                    simp only [Bool.not_true]; omega
                  obtain ⟨st1, hinv1, hle1, hoth1, hlt1, hal1j, he1⟩ :=
                    exists_step4_and_align hwf hinv ax hsj true hzeroJ
                  have hal1i : AlignedWith tree col st1 ax i := fun B' ax' s' l' r' hsub ↦ by
                    rw [hoth1 i hij] at hsub; exact hali B' ax' s' l' r' hsub
                  have hmeas : (H - (st1.pos i).length) + (H - (st1.pos j).length) ≤ m := by
                    have hHj1 := hH_ge st1 j hinv1
                    rw [hoth1 i hij]; omega
                  obtain ⟨ans, st', hinv', hle', he', hok⟩ := ih st1 hinv1 hal1i hal1j hmeas
                  exact ⟨ans, st', hinv', advLe_trans hle1 hle', by omega, hok⟩
  obtain ⟨ans, st', hinv', hle', he', hok⟩ :=
    hloop ((H - (st2.pos i).length) + (H - (st2.pos j).length)) st2 hinv2 hal2_i hal2_j le_rfl
  exact ⟨ans, st', hinv', advLe_trans (advLe_trans hle1 hle2) hle', by omega, hok⟩

/-- Executes any comparison-based program `m : FreeM (CompOp n) α` against the adversary. -/
theorem exists_runAdv {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    {col : Fin n → Color} {α : Type} (m : FreeM (CompOp n) α)
    (st₀ : AdvState n) (hinv₀ : AdvInv tree col st₀) :
    ∃ (out : α) (st_end : AdvState n),
      AdvInv tree col st_end ∧
      AdvLe st₀ st_end ∧
      ∀ τ : Fin n → ColoredPoint, ConformsToState tree col st_end τ →
        m.eval (compOracle τ) = out ∧
        energy tree col st_end ≤
          energy tree col st₀ + 8 * ((m.cost (compOracle τ) CompOp.cmpWeight : ℕ) : ℤ) := by
  induction m generalizing st₀ with
  | pure a =>
    exact ⟨a, st₀, hinv₀, advLe_refl st₀, fun τ _ ↦ ⟨rfl, by simp [FreeM.cost_pure]⟩⟩
  | lift_bind op cont ih =>
    cases op with
    | step =>
      obtain ⟨out, st_end, hinv', hle', hrun⟩ := ih () st₀ hinv₀
      refine ⟨out, st_end, hinv', hle', fun τ hconf ↦ ?_⟩
      obtain ⟨heval, hcost⟩ := hrun τ hconf
      constructor
      · change (FreeM.lift CompOp.step >>= cont).eval (compOracle τ) = out
        rw [FreeM.eval_liftBind]; exact heval
      · change energy tree col st_end ≤
          energy tree col st₀ + 8 * (((FreeM.lift CompOp.step >>= cont).cost (compOracle τ)
            CompOp.cmpWeight : ℕ) : ℤ)
        rw [FreeM.cost_liftBind]
        simp only [CompOp.cmpWeight_step, zero_add]
        exact hcost
    | cmpX i j =>
      obtain ⟨ans, st₁, hinv₁, hle₁, he₁, hok₁⟩ := exists_resolveCmpAxis hwf st₀ hinv₀ .x i j
      obtain ⟨out, st_end, hinv₂, hle₂, hrun⟩ := ih ans st₁ hinv₁
      refine ⟨out, st_end, hinv₂, advLe_trans hle₁ hle₂, fun τ hconf ↦ ?_⟩
      have hconf₁ := conformsToState_of_advLe hwf hinv₂ hle₂ hconf
      have horac : compOracle τ (CompOp.cmpX i j) = ans := by
        have h := hok₁ τ hconf₁
        by_cases hle : (τ i).x ≤ (τ j).x
        · have h1 : compOracle τ (CompOp.cmpX i j) = true := decide_eq_true hle
          have h2 : decide (ColoredPoint.coord .x (τ i) ≤ ColoredPoint.coord .x (τ j)) = true :=
            decide_eq_true hle
          exact h1.trans (h2.symm.trans h)
        · have h1 : compOracle τ (CompOp.cmpX i j) = false := decide_eq_false hle
          have h2 : decide (ColoredPoint.coord .x (τ i) ≤ ColoredPoint.coord .x (τ j)) = false :=
            decide_eq_false hle
          exact h1.trans (h2.symm.trans h)
      obtain ⟨heval, hcost⟩ := hrun τ hconf
      constructor
      · change (FreeM.lift (CompOp.cmpX i j) >>= cont).eval (compOracle τ) = out
        rw [FreeM.eval_liftBind, horac]; exact heval
      · change energy tree col st_end ≤
          energy tree col st₀ + 8 * (((FreeM.lift (CompOp.cmpX i j) >>= cont).cost (compOracle τ)
            CompOp.cmpWeight : ℕ) : ℤ)
        rw [FreeM.cost_liftBind, horac]
        simp only [CompOp.cmpWeight_cmpX, Nat.cast_add, Nat.cast_one]
        omega
    | cmpY i j =>
      obtain ⟨ans, st₁, hinv₁, hle₁, he₁, hok₁⟩ := exists_resolveCmpAxis hwf st₀ hinv₀ .y i j
      obtain ⟨out, st_end, hinv₂, hle₂, hrun⟩ := ih ans st₁ hinv₁
      refine ⟨out, st_end, hinv₂, advLe_trans hle₁ hle₂, fun τ hconf ↦ ?_⟩
      have hconf₁ := conformsToState_of_advLe hwf hinv₂ hle₂ hconf
      have horac : compOracle τ (CompOp.cmpY i j) = ans := by
        have h := hok₁ τ hconf₁
        by_cases hle : (τ i).y ≤ (τ j).y
        · have h1 : compOracle τ (CompOp.cmpY i j) = true := decide_eq_true hle
          have h2 : decide (ColoredPoint.coord .y (τ i) ≤ ColoredPoint.coord .y (τ j)) = true :=
            decide_eq_true hle
          exact h1.trans (h2.symm.trans h)
        · have h1 : compOracle τ (CompOp.cmpY i j) = false := decide_eq_false hle
          have h2 : decide (ColoredPoint.coord .y (τ i) ≤ ColoredPoint.coord .y (τ j)) = false :=
            decide_eq_false hle
          exact h1.trans (h2.symm.trans h)
      obtain ⟨heval, hcost⟩ := hrun τ hconf
      constructor
      · change (FreeM.lift (CompOp.cmpY i j) >>= cont).eval (compOracle τ) = out
        rw [FreeM.eval_liftBind, horac]; exact heval
      · change energy tree col st_end ≤
          energy tree col st₀ + 8 * (((FreeM.lift (CompOp.cmpY i j) >>= cont).cost (compOracle τ)
            CompOp.cmpWeight : ℕ) : ℤ)
        rw [FreeM.cost_liftBind, horac]
        simp only [CompOp.cmpWeight_cmpY, Nat.cast_add, Nat.cast_one]
        omega

theorem countSub_eq_card {n : ℕ} (col : Fin n → Color) (st : AdvState n) (c : Color)
    (u : List Bool) :
    countSub col st c u = (Finset.univ.filter (fun i : Fin n ↦ col i = c ∧ u <+: st.pos i)).card :=
  rfl
theorem ptsCard_eq_of_sub_some {T subT : KDTree} {u : List Bool} (h : T.sub u = some subT) :
    ptsCard T u = subT.pts.card := by simp [ptsCard, h]
theorem freeCap_eq_sub {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color)
    (st : AdvState n) (c : Color) (u : List Bool) :
    freeCap tree col st c u = ptsCard (tree c) u - countSub col st c u := rfl
theorem totalDepth_eq_sum {n : ℕ} (st : AdvState n) :
    totalDepth st = ∑ i : Fin n, ((st.pos i).length : ℤ) := rfl
theorem pairTerm_eq (a b : ℕ) :
    pairTerm a b =
      ((Int.natAbs ((a : ℤ) - (b : ℤ)) - 1 : ℕ) : ℤ) - (if a = 0 ∧ b = 0 then 1 else 0) := rfl
theorem nodeTerm_eq {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color) (st : AdvState n)
    (c : Color) (u : List Bool) :
    nodeTerm tree col st c u =
      pairTerm (freeCap tree col st c (u ++ [false])) (freeCap tree col st c (u ++ [true])) := rfl
theorem energy_eq_sum {n : ℕ} (tree : Color → KDTree) (col : Fin n → Color) (st : AdvState n) :
    energy tree col st = totalDepth st +
      2 * (∑ u ∈ (tree .red).interiorPaths.toFinset, nodeTerm tree col st .red u) +
      2 * (∑ u ∈ (tree .blue).interiorPaths.toFinset, nodeTerm tree col st .blue u) := rfl

end Papers.arxiv_2106_05638
