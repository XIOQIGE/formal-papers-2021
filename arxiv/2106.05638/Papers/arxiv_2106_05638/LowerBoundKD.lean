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

public import Papers.arxiv_2106_05638.Chips
public import Papers.arxiv_2106_05638.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2106_05638.Entropy
import Papers.arxiv_2106_05638.Geometry

/-!
# Monochromatic Median-Split KD-Trees for the Section 3 Adversary

Constructs the monochromatic median-split kd-trees `T_red` and `T_blue` used in the proof of
Theorem `thm:lower_bound` (`main.tex:298-326`), together with their node-count, depth-to-size,
respectful-partition, and entropy bounds.

## Main definitions

- `KDTree`: binary kd-tree on a monochromatic subset of `S` with safe/singleton leaves.
- `KDTree.WellFormed`: median-split, strict-interior, safe/singleton stopping invariant.
- `KDTree.leafPartition`: partition of `T.pts` into nonempty leaf subsets.

## Main results

- `exists_kdTree`: existence of well-formed `T_red` and `T_blue`.
- `KDTree.numNodes_add_one_le_two_mul_card`: `numNodes + 1 ≤ 2 * |pts|`.
- `KDTree.card_add_one_le_two_pow_mul`: `|T| + 1 ≤ 2^d * (|subT| + 1)`.
- `kdTree_partition_respectful`: combined leaves of `T_red` and `T_blue` are respectful.
- `kdTree_depth_entropy_bound`: `n * H(S) ≤ (∑ p ∈ S, depth(p)) + 3 * n`.
-/

public section

namespace Papers.arxiv_2106_05638

/-- Binary kd-tree on a monochromatic subset of `S` for the Section 3 adversary. -/
inductive KDTree : Type where
  /-- Leaf cell with enclosing box `box` and contained points `pts`. -/
  | leaf (box : Box) (pts : Finset ColoredPoint) : KDTree
  /-- Interior node splitting `box` along `axis` at coordinate `split`. -/
  | node (box : Box) (axis : Axis) (split : ℝ) (left right : KDTree) : KDTree

/-- Enclosing box of a `KDTree` node. -/
@[expose] def KDTree.box : KDTree → Box
  | .leaf b _ => b
  | .node b _ _ _ _ => b

/-- Point set stored in a `KDTree` (union of all leaves). -/
@[expose] noncomputable def KDTree.pts : KDTree → Finset ColoredPoint
  | .leaf _ P => P
  | .node _ _ _ l r => by classical exact l.pts ∪ r.pts

/-- Number of nodes in a `KDTree`. -/
@[expose] def KDTree.numNodes : KDTree → ℕ
  | .leaf _ _ => 1
  | .node _ _ _ l r => 1 + l.numNodes + r.numNodes

/-- Maximum height (longest root-to-leaf path length) of a `KDTree`. -/
@[expose] def KDTree.height : KDTree → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ l r => 1 + max l.height r.height

/-- Underlying `RootedTree` structure of a `KDTree`. -/
@[expose] def KDTree.toRootedTree : KDTree → RootedTree
  | .leaf _ _ => .node []
  | .node _ _ _ l r => .node [l.toRootedTree, r.toRootedTree]

/-- `KDTree.toRootedTree` preserves node count. -/
theorem KDTree.numNodes_toRootedTree (T : KDTree) : T.toRootedTree.numNodes = T.numNodes := by
  induction T with
  | leaf _ _ => simp [toRootedTree, numNodes, RootedTree.numNodes_node]
  | node _ _ _ l r ihl ihr =>
    simp [toRootedTree, numNodes, RootedTree.numNodes_node, ihl, ihr]
    omega

/-- Subtree of `T` addressed by a binary path `u : List Bool` (`false` = left, `true` = right). -/
@[expose] def KDTree.sub : KDTree → List Bool → Option KDTree
  | T, [] => some T
  | .leaf _ _, _ :: _ => none
  | .node _ _ _ l r, d :: ds => if d then r.sub ds else l.sub ds

/-- Converts a binary path `List Bool` into a `RootedTree` path `List ℕ`. -/
@[expose] def boolPathToNat : List Bool → List ℕ
  | [] => []
  | false :: ds => 0 :: boolPathToNat ds
  | true :: ds => 1 :: boolPathToNat ds

theorem boolPathToNat_length (u : List Bool) : (boolPathToNat u).length = u.length := by
  induction u with
  | nil => rfl
  | cons d ds ih => cases d <;> simp [boolPathToNat, ih]

theorem boolPathToNat_prefix_iff (u v : List Bool) :
    boolPathToNat u <+: boolPathToNat v ↔ u <+: v := by
  induction u generalizing v with
  | nil => simp [boolPathToNat]
  | cons a us ih =>
    cases v with
    | nil => cases a <;> simp [boolPathToNat]
    | cons b vs =>
      cases a <;> cases b <;> simp [boolPathToNat, ih]

/-- Valid paths in `T` match valid paths in `T.toRootedTree`. -/
theorem KDTree.sub_toRootedTree (T : KDTree) (u : List Bool) :
    T.toRootedTree.subtree (boolPathToNat u) = (T.sub u).map KDTree.toRootedTree := by
  induction T generalizing u with
  | leaf _ _ =>
    cases u with
    | nil => rfl
    | cons d ds => cases d <;> simp [toRootedTree, sub, boolPathToNat]
  | node _ _ _ l r ihl ihr =>
    cases u with
    | nil => rfl
    | cons d ds =>
      cases d <;> simp [toRootedTree, sub, boolPathToNat, ihl, ihr]

/-- Well-formedness invariant of a monochromatic median-split adversary kd-tree on `S` of color `c`
starting at depth `depth`. -/
@[expose] noncomputable def KDTree.WellFormed (S : Finset ColoredPoint) (c : Color) :
    ℕ → KDTree → Prop
  | _, .leaf B P =>
      B.IsNonDegenerate ∧ B.NoBoundaryPoints S ∧
      P = (by classical exact (S.filter (fun p ↦ p.color = c)).filter B.mem) ∧
      (∀ p ∈ P, B.memInterior p) ∧
      (P.card ≤ 1 ∨ IsSafeSubset S P)
  | depth, .node B ax s l r =>
      let _ : DecidableEq ColoredPoint := Classical.decEq ColoredPoint
      B.IsNonDegenerate ∧ B.NoBoundaryPoints S ∧
      ax = (if depth % 2 = 0 then .x else .y) ∧
      (l.pts ∪ r.pts) = (by classical exact (S.filter (fun p ↦ p.color = c)).filter B.mem) ∧
      (∀ p ∈ l.pts ∪ r.pts, B.memInterior p) ∧
      ¬IsSafeSubset S (l.pts ∪ r.pts) ∧
      2 ≤ (l.pts ∪ r.pts).card ∧
      Disjoint l.pts r.pts ∧
      l.pts.card = (l.pts ∪ r.pts).card / 2 ∧
      r.pts.card = (l.pts ∪ r.pts).card - (l.pts ∪ r.pts).card / 2 ∧
      (match ax with
        | .x => B.xMin < s ∧ s < B.xMax ∧
            l.box.xMin = B.xMin ∧ l.box.xMax = s ∧
            l.box.yMin = B.yMin ∧ l.box.yMax = B.yMax ∧
            r.box.xMin = s ∧ r.box.xMax = B.xMax ∧
            r.box.yMin = B.yMin ∧ r.box.yMax = B.yMax
        | .y => B.yMin < s ∧ s < B.yMax ∧
            l.box.xMin = B.xMin ∧ l.box.xMax = B.xMax ∧
            l.box.yMin = B.yMin ∧ l.box.yMax = s ∧
            r.box.xMin = B.xMin ∧ r.box.xMax = B.xMax ∧
            r.box.yMin = s ∧ r.box.yMax = B.yMax) ∧
      l.WellFormed S c (depth + 1) ∧
      r.WellFormed S c (depth + 1)

/-- Every well-formed `KDTree` has `T.pts = (S.filter (·.color = c)).filter T.box.mem`. -/
theorem KDTree.pts_eq_filter {S : Finset ColoredPoint} {c : Color} {d : ℕ} {T : KDTree}
    (hwf : T.WellFormed S c d) :
    ∀ p : ColoredPoint, p ∈ T.pts ↔ p ∈ S ∧ p.color = c ∧ T.box.mem p := by
  classical
  cases T with
  | leaf B P =>
    intro p
    rw [KDTree.pts, hwf.2.2.1]
    simp [Finset.mem_filter, KDTree.box, and_assoc]
  | node B ax s l r =>
    intro p
    have heq := hwf.2.2.2.1
    change p ∈ l.pts ∪ r.pts ↔ _
    rw [heq]
    simp [Finset.mem_filter, KDTree.box, and_assoc]

/-- Every well-formed `KDTree` has a non-degenerate box with no points of `S` on its boundaries. -/
theorem KDTree.box_valid {S : Finset ColoredPoint} {c : Color} {d : ℕ} {T : KDTree}
    (hwf : T.WellFormed S c d) :
    T.box.IsNonDegenerate ∧ T.box.NoBoundaryPoints S ∧ ∀ p ∈ T.pts, T.box.memInterior p := by
  classical
  cases T with
  | leaf B P => exact ⟨hwf.1, hwf.2.1, hwf.2.2.2.1⟩
  | node B ax s l r => exact ⟨hwf.1, hwf.2.1, hwf.2.2.2.2.1⟩

/-- Child boxes of a well-formed interior node are sub-boxes of the parent box. -/
theorem KDTree.child_subbox {S : Finset ColoredPoint} {c : Color} {d : ℕ}
    {B : Box} {ax : Axis} {s : ℝ} {l r : KDTree}
    (hwf : (KDTree.node B ax s l r).WellFormed S c d) :
    l.box.Subbox B ∧ r.box.Subbox B := by
  have hgeom := hwf.2.2.2.2.2.2.2.2.2.2.1
  cases ax
  · rcases hgeom with ⟨h1, h2, hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · rcases hgeom with ⟨h1, h2, hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Every subtree of a well-formed `KDTree` is well-formed at depth `d + u.length`. -/
theorem KDTree.wellFormed_sub {S : Finset ColoredPoint} {c : Color} {d : ℕ} {T subT : KDTree}
    {u : List Bool} (hwf : T.WellFormed S c d) (hsub : T.sub u = some subT) :
    subT.WellFormed S c (d + u.length) ∧ subT.box.Subbox T.box := by
  induction u generalizing T d with
  | nil =>
    simp only [sub, Option.some.injEq] at hsub
    subst hsub
    exact ⟨by simpa using hwf, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩⟩
  | cons dir ds ih =>
    cases T with
    | leaf _ _ => simp [sub] at hsub
    | node B ax s l r =>
      have hch := KDTree.child_subbox hwf
      have hwfl := hwf.2.2.2.2.2.2.2.2.2.2.2.1
      have hwfr := hwf.2.2.2.2.2.2.2.2.2.2.2.2
      cases dir
      · simp only [sub, Bool.false_eq_true, ↓reduceIte] at hsub
        obtain ⟨h1, h2⟩ := ih hwfl hsub
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1,
          ⟨le_trans hch.1.1 h2.1, le_trans h2.2.1 hch.1.2.1,
            le_trans hch.1.2.2.1 h2.2.2.1, le_trans h2.2.2.2 hch.1.2.2.2⟩⟩
      · simp only [sub, ↓reduceIte] at hsub
        obtain ⟨h1, h2⟩ := ih hwfr hsub
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1,
          ⟨le_trans hch.2.1 h2.1, le_trans h2.2.1 hch.2.2.1,
            le_trans hch.2.2.2.1 h2.2.2.1, le_trans h2.2.2.2 hch.2.2.2.2⟩⟩

/-- Node count bound: a well-formed `KDTree` with nonempty point set satisfies
`numNodes + 1 ≤ 2 * |pts|`. -/
theorem KDTree.numNodes_add_one_le_two_mul_card {S : Finset ColoredPoint} {c : Color} {d : ℕ}
    {T : KDTree} (hwf : T.WellFormed S c d) (hne : T.pts.Nonempty) :
    T.numNodes + 1 ≤ 2 * T.pts.card := by
  classical
  induction T generalizing d with
  | leaf B P =>
    have hpos : 1 ≤ P.card := hne.card_pos
    simp only [numNodes, pts]; omega
  | node B ax s l r ihl ihr =>
    have h2 : 2 ≤ (l.pts ∪ r.pts).card := hwf.2.2.2.2.2.2.1
    have hdisj : Disjoint l.pts r.pts := hwf.2.2.2.2.2.2.2.1
    have hlcard : l.pts.card = (l.pts ∪ r.pts).card / 2 := hwf.2.2.2.2.2.2.2.2.1
    have hrcard : r.pts.card = (l.pts ∪ r.pts).card - (l.pts ∪ r.pts).card / 2 :=
      hwf.2.2.2.2.2.2.2.2.2.1
    have hlne : l.pts.Nonempty := Finset.card_pos.mp (by omega)
    have hrne : r.pts.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := ihl hwf.2.2.2.2.2.2.2.2.2.2.2.1 hlne
    have h2' := ihr hwf.2.2.2.2.2.2.2.2.2.2.2.2 hrne
    have hunion : (l.pts ∪ r.pts).card = l.pts.card + r.pts.card :=
      Finset.card_union_of_disjoint hdisj
    simp only [numNodes, pts]
    omega

/-- Depth-to-size inequality: for every subtree `subT` at binary path `u` of a well-formed
`KDTree`, `T.pts.card + 1 ≤ 2 ^ u.length * (subT.pts.card + 1)`. -/
theorem KDTree.card_add_one_le_two_pow_mul {S : Finset ColoredPoint} {c : Color} {d : ℕ}
    {T subT : KDTree} {u : List Bool} (hwf : T.WellFormed S c d) (hsub : T.sub u = some subT) :
    T.pts.card + 1 ≤ 2 ^ u.length * (subT.pts.card + 1) := by
  classical
  induction u generalizing T d with
  | nil =>
    simp only [sub, Option.some.injEq] at hsub
    subst hsub; simp
  | cons dir ds ih =>
    cases T with
    | leaf _ _ => simp [sub] at hsub
    | node B ax s l r =>
      have hlcard : l.pts.card = (l.pts ∪ r.pts).card / 2 := hwf.2.2.2.2.2.2.2.2.1
      have hrcard : r.pts.card = (l.pts ∪ r.pts).card - (l.pts ∪ r.pts).card / 2 :=
        hwf.2.2.2.2.2.2.2.2.2.1
      cases dir
      · simp only [sub, Bool.false_eq_true, ↓reduceIte] at hsub
        have hstep := ih hwf.2.2.2.2.2.2.2.2.2.2.2.1 hsub
        have hhalf : (l.pts ∪ r.pts).card + 1 ≤ 2 * (l.pts.card + 1) := by omega
        calc (KDTree.node B ax s l r).pts.card + 1
            = (l.pts ∪ r.pts).card + 1 := rfl
          _ ≤ 2 * (l.pts.card + 1) := hhalf
          _ ≤ 2 * (2 ^ ds.length * (subT.pts.card + 1)) := Nat.mul_le_mul_left 2 hstep
          _ = 2 ^ (false :: ds).length * (subT.pts.card + 1) := by
              simp [pow_succ]; ring
      · simp only [sub, ↓reduceIte] at hsub
        have hstep := ih hwf.2.2.2.2.2.2.2.2.2.2.2.2 hsub
        have hhalf : (l.pts ∪ r.pts).card + 1 ≤ 2 * (r.pts.card + 1) := by omega
        calc (KDTree.node B ax s l r).pts.card + 1
            = (l.pts ∪ r.pts).card + 1 := rfl
          _ ≤ 2 * (r.pts.card + 1) := hhalf
          _ ≤ 2 * (2 ^ ds.length * (subT.pts.card + 1)) := Nat.mul_le_mul_left 2 hstep
          _ = 2 ^ (true :: ds).length * (subT.pts.card + 1) := by
              simp [pow_succ]; ring

/-- Every finite point set `S` is strictly contained in the interior of a non-degenerate box with
no points of `S` on its boundaries. -/
theorem exists_enclosing_box (S : Finset ColoredPoint) :
    ∃ B : Box, B.IsNonDegenerate ∧ B.NoBoundaryPoints S ∧ ∀ p ∈ S, B.memInterior p := by
  by_cases hne : S.Nonempty
  · obtain ⟨px1, hx1, hminX⟩ := Finset.exists_min_image S ColoredPoint.x hne
    obtain ⟨px2, hx2, hmaxX⟩ := Finset.exists_max_image S ColoredPoint.x hne
    obtain ⟨py1, hy1, hminY⟩ := Finset.exists_min_image S ColoredPoint.y hne
    obtain ⟨py2, hy2, hmaxY⟩ := Finset.exists_max_image S ColoredPoint.y hne
    refine ⟨⟨px1.x - 1, px2.x + 1, py1.y - 1, py2.y + 1,
      by linarith [hminX px2 hx2], by linarith [hminY py2 hy2]⟩,
      ⟨by linarith [hminX px2 hx2], by linarith [hminY py2 hy2]⟩, ?_, ?_⟩
    · intro p hp
      exact ⟨by linarith [hminX p hp], by linarith [hmaxX p hp],
        by linarith [hminY p hp], by linarith [hmaxY p hp]⟩
    · intro p hp
      exact ⟨by linarith [hminX p hp], by linarith [hmaxX p hp],
        by linarith [hminY p hp], by linarith [hmaxY p hp]⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨⟨0, 1, 0, 1, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- Existence of a strict median splitting coordinate `s` avoiding all coordinates of `S`. -/
private theorem exists_median_split {S T : Finset ColoredPoint} (hgp : IsGeneralPosition S)
    (hTS : T ⊆ S) (h2 : 2 ≤ T.card) (ax : Axis) {lo hi : ℝ}
    (hTint : ∀ p ∈ T, lo < p.coord ax ∧ p.coord ax < hi) :
    ∃ s : ℝ, lo < s ∧ s < hi ∧
      (∀ p ∈ S, p.coord ax ≠ s) ∧
      (by classical exact (T.filter (fun p ↦ p.coord ax < s)).card = T.card / 2) ∧
      (by classical exact (T.filter (fun p ↦ s < p.coord ax)).card = T.card - T.card / 2) := by
  classical
  have hinj : Set.InjOn (ColoredPoint.coord ax) T := by
    intro a ha b hb heq
    by_contra hab
    have hxy := hgp a (hTS ha) b (hTS hb) hab
    cases ax <;> simp only [ColoredPoint.coord_x, ColoredPoint.coord_y] at heq
    · exact hxy.1 heq
    · exact hxy.2 heq
  let vals : Finset ℝ := T.image (ColoredPoint.coord ax)
  have hvals_card : vals.card = T.card := Finset.card_image_of_injOn hinj
  let L : List ℝ := vals.sort (· ≤ ·)
  have hL_len : L.length = T.card := by
    rw [Finset.length_sort, hvals_card]
  have hL_nd : L.Nodup := vals.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort vals (· ≤ ·)
    exact (hle.and hL_nd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  let k : ℕ := T.card / 2
  have hk1 : 1 ≤ k := by omega
  have hk_lt : k < L.length := by omega
  have hk1_lt : k - 1 < L.length := by omega
  let a : ℝ := L[k - 1]'hk1_lt
  let b : ℝ := L[k]'hk_lt
  have hab : a < b := List.pairwise_iff_getElem.mp hL_sorted (k - 1) k hk1_lt hk_lt (by omega)
  have ha_mem : a ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk1_lt)
  have hb_mem : b ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk_lt)
  rcases Finset.mem_image.mp ha_mem with ⟨pa, hpaT, hpa⟩
  rcases Finset.mem_image.mp hb_mem with ⟨pb, hpbT, hpb⟩
  have hlo_a : lo < a := hpa ▸ (hTint pa hpaT).1
  have hb_hi : b < hi := hpb ▸ (hTint pb hpbT).2
  obtain ⟨s, has, hsb, hsS⟩ := exists_mem_Ioo_notMem (S.image (ColoredPoint.coord ax)) hab
  have hs_avoid : ∀ p ∈ S, p.coord ax ≠ s := fun p hp h ↦
    hsS (Finset.mem_image.mpr ⟨p, hp, h⟩)
  have hlt_iff : ∀ idx (hidx : idx < L.length), L[idx]'hidx < s ↔ idx < k := by
    intro idx hidx
    constructor
    · intro hlt
      by_contra hge
      have hkle : k ≤ idx := Nat.le_of_not_lt hge
      have hble : b ≤ L[idx]'hidx := by
        rcases eq_or_lt_of_le hkle with rfl | hgt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hL_sorted k idx hk_lt hidx hgt).le
      linarith
    · intro hidx_lt
      have hle : L[idx]'hidx ≤ a := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx_lt) with heq | hlt'
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hL_sorted idx (k - 1) hidx hk1_lt hlt').le
      linarith
  have hcard_lt : (T.filter (fun p ↦ p.coord ax < s)).card = k := by
    have hbij : (T.filter (fun p ↦ p.coord ax < s)).card = (vals.filter (· < s)).card := by
      rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      congr 1
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, vals]
      constructor
      · rintro ⟨p, ⟨hpT, hpv⟩, rfl⟩; exact ⟨⟨p, hpT, rfl⟩, hpv⟩
      · rintro ⟨⟨p, hpT, rfl⟩, hpv⟩; exact ⟨p, ⟨hpT, hpv⟩, rfl⟩
    rw [hbij]
    have hcnt : (vals.filter (· < s)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun v _ ↦ L.idxOf v) ?_ ?_ ?_
      · intro v hv
        have hvM : v ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hv).1
        have hlt : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hvM
        have heq : L[L.idxOf v]'hlt = v := List.getElem_idxOf hlt
        exact Finset.mem_range.mpr ((hlt_iff _ hlt).mp (heq.symm ▸ (Finset.mem_filter.mp hv).2))
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1M : v₁ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hv₁).1
        have h2M : v₂ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hv₂).1
        have h1lt : L.idxOf v₁ < L.length := List.idxOf_lt_length_of_mem h1M
        have h2lt : L.idxOf v₂ < L.length := List.idxOf_lt_length_of_mem h2M
        rw [← List.getElem_idxOf h1lt, ← List.getElem_idxOf h2lt]
        simp [heq]
      · intro idx hidx
        have hidx_k : idx < k := Finset.mem_range.mp hidx
        have hidx_L : idx < L.length := lt_trans hidx_k hk_lt
        refine ⟨L[idx]'hidx_L, Finset.mem_filter.mpr
          ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_L),
            (hlt_iff idx hidx_L).mpr hidx_k⟩, ?_⟩
        exact List.Nodup.idxOf_getElem hL_nd idx hidx_L
    rw [hcnt, Finset.card_range]
  have hcard_gt : (T.filter (fun p ↦ s < p.coord ax)).card = T.card - k := by
    have hdisj : Disjoint (T.filter (fun p ↦ p.coord ax < s))
        (T.filter (fun p ↦ s < p.coord ax)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : T.filter (fun p ↦ p.coord ax < s) ∪ T.filter (fun p ↦ s < p.coord ax) = T := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases lt_or_gt_of_ne (hs_avoid p (hTS hp)) with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_lt] at hsum
    omega
  exact ⟨s, lt_trans hlo_a has, lt_trans hsb hb_hi, hs_avoid, hcard_lt, hcard_gt⟩

/-- Existence of a well-formed monochromatic median-split kd-tree for color `c` on `S`. -/
theorem exists_kdTree {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (c : Color) :
    ∃ T : KDTree, T.WellFormed S c 0 ∧ T.pts = S.filter (fun p ↦ p.color = c) := by
  classical
  have hbuild : ∀ m (d : ℕ) (B : Box),
      B.IsNonDegenerate → B.NoBoundaryPoints S →
      (∀ p ∈ (S.filter (fun p ↦ p.color = c)).filter B.mem, B.memInterior p) →
      ((S.filter (fun p ↦ p.color = c)).filter B.mem).card ≤ m →
      ∃ T : KDTree, T.WellFormed S c d ∧ T.box = B := by
    intro m
    induction m with
    | zero =>
      intro d B hnd hbd hint hcard
      refine ⟨.leaf B ((S.filter (fun p ↦ p.color = c)).filter B.mem), ?_, rfl⟩
      exact ⟨hnd, hbd, rfl, hint, Or.inl (by omega)⟩
    | succ m ih =>
      intro d B hnd hbd hint hcard
      let P := (S.filter (fun p ↦ p.color = c)).filter B.mem
      have hPm : P.card ≤ m + 1 := hcard
      by_cases hstop : P.card ≤ 1 ∨ IsSafeSubset S P
      · exact ⟨.leaf B P, ⟨hnd, hbd, rfl, hint, hstop⟩, rfl⟩
      · push Not at hstop
        have hP2 : 2 ≤ P.card := by omega
        have hPS : P ⊆ S := fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        let ax : Axis := if d % 2 = 0 then .x else .y
        cases hax : ax
        · obtain ⟨s, hs1, hs2, hsAvoid, hcardL, hcardR⟩ :=
            exists_median_split hgp hPS hP2 .x (fun p hp ↦ ⟨(hint p hp).1, (hint p hp).2.1⟩)
          have hcardL' : (P.filter (fun p ↦ p.x < s)).card = P.card / 2 := by
            rw [← hcardL]; congr 1
          have hcardR' : (P.filter (fun p ↦ s < p.x)).card = P.card - P.card / 2 := by
            rw [← hcardR]; congr 1
          let BL : Box := ⟨B.xMin, s, B.yMin, B.yMax, hs1.le, B.yMin_le_yMax⟩
          let BR : Box := ⟨s, B.xMax, B.yMin, B.yMax, hs2.le, B.yMin_le_yMax⟩
          have hBL_pts : (S.filter (fun p ↦ p.color = c)).filter BL.mem =
              P.filter (fun p ↦ p.x < s) := by
            ext p
            simp only [Finset.mem_filter, P, BL, Box.mem_iff]
            constructor
            · rintro ⟨hpSc, h1, h2, h3, h4⟩
              have hne : p.x ≠ s := hsAvoid p hpSc.1
              exact ⟨⟨hpSc, h1, le_trans h2 hs2.le, h3, h4⟩, lt_of_le_of_ne h2 hne⟩
            · rintro ⟨⟨hpSc, h1, _, h3, h4⟩, hlt⟩
              exact ⟨hpSc, h1, hlt.le, h3, h4⟩
          have hBR_pts : (S.filter (fun p ↦ p.color = c)).filter BR.mem =
              P.filter (fun p ↦ s < p.x) := by
            ext p
            simp only [Finset.mem_filter, P, BR, Box.mem_iff]
            constructor
            · rintro ⟨hpSc, h1, h2, h3, h4⟩
              have hne : p.x ≠ s := hsAvoid p hpSc.1
              exact ⟨⟨hpSc, le_trans hs1.le h1, h2, h3, h4⟩, lt_of_le_of_ne h1 hne.symm⟩
            · rintro ⟨⟨hpSc, _, h2, h3, h4⟩, hgt⟩
              exact ⟨hpSc, hgt.le, h2, h3, h4⟩
          have hBL_int :
              ∀ p ∈ (S.filter (fun p ↦ p.color = c)).filter BL.mem, BL.memInterior p := by
            intro p hp
            rw [hBL_pts] at hp
            have hpP := (Finset.mem_filter.mp hp).1
            exact ⟨(hint p hpP).1, (Finset.mem_filter.mp hp).2, (hint p hpP).2.2.1,
              (hint p hpP).2.2.2⟩
          have hBR_int :
              ∀ p ∈ (S.filter (fun p ↦ p.color = c)).filter BR.mem, BR.memInterior p := by
            intro p hp
            rw [hBR_pts] at hp
            have hpP := (Finset.mem_filter.mp hp).1
            exact ⟨(Finset.mem_filter.mp hp).2, (hint p hpP).2.1, (hint p hpP).2.2.1,
              (hint p hpP).2.2.2⟩
          obtain ⟨l, hlWF, hlBox⟩ := ih (d + 1) BL ⟨hs1, hnd.2⟩
            (fun p hp ↦ ⟨(hbd p hp).1, hsAvoid p hp, (hbd p hp).2.2.1, (hbd p hp).2.2.2⟩)
            hBL_int (by rw [hBL_pts, hcardL']; omega)
          obtain ⟨r, hrWF, hrBox⟩ := ih (d + 1) BR ⟨hs2, hnd.2⟩
            (fun p hp ↦ ⟨hsAvoid p hp, (hbd p hp).2.1, (hbd p hp).2.2.1, (hbd p hp).2.2.2⟩)
            hBR_int (by rw [hBR_pts, hcardR']; omega)
          have hlpts : l.pts = P.filter (fun p ↦ p.x < s) := by
            rw [← hBL_pts]; ext p; simp [KDTree.pts_eq_filter hlWF, hlBox, and_assoc]
          have hrpts : r.pts = P.filter (fun p ↦ s < p.x) := by
            rw [← hBR_pts]; ext p; simp [KDTree.pts_eq_filter hrWF, hrBox, and_assoc]
          have hunion : l.pts ∪ r.pts = P := by
            rw [hlpts, hrpts]
            ext p
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
            · intro hp
              rcases lt_or_gt_of_ne (hsAvoid p (hPS hp)) with h | h
              · exact Or.inl ⟨hp, h⟩
              · exact Or.inr ⟨hp, h⟩
          have hdisj : Disjoint l.pts r.pts := by
            rw [hlpts, hrpts, Finset.disjoint_left]
            intro p h1 h2
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          refine ⟨.node B .x s l r, ?_, rfl⟩
          exact ⟨hnd, hbd, hax.symm, hunion, by rw [hunion]; exact hint,
            by rw [hunion]; exact hstop.2, by rw [hunion]; exact hP2, hdisj,
            by rw [hunion, hlpts]; exact hcardL', by rw [hunion, hrpts]; exact hcardR',
            ⟨hs1, hs2, by rw [hlBox], by rw [hlBox], by rw [hlBox], by rw [hlBox],
              by rw [hrBox], by rw [hrBox], by rw [hrBox], by rw [hrBox]⟩, hlWF, hrWF⟩
        · obtain ⟨s, hs1, hs2, hsAvoid, hcardL, hcardR⟩ :=
            exists_median_split hgp hPS hP2 .y (fun p hp ↦ ⟨(hint p hp).2.2.1, (hint p hp).2.2.2⟩)
          have hcardL' : (P.filter (fun p ↦ p.y < s)).card = P.card / 2 := by
            rw [← hcardL]; congr 1
          have hcardR' : (P.filter (fun p ↦ s < p.y)).card = P.card - P.card / 2 := by
            rw [← hcardR]; congr 1
          let BL : Box := ⟨B.xMin, B.xMax, B.yMin, s, B.xMin_le_xMax, hs1.le⟩
          let BR : Box := ⟨B.xMin, B.xMax, s, B.yMax, B.xMin_le_xMax, hs2.le⟩
          have hBL_pts : (S.filter (fun p ↦ p.color = c)).filter BL.mem =
              P.filter (fun p ↦ p.y < s) := by
            ext p
            simp only [Finset.mem_filter, P, BL, Box.mem_iff]
            constructor
            · rintro ⟨hpSc, h1, h2, h3, h4⟩
              have hne : p.y ≠ s := hsAvoid p hpSc.1
              exact ⟨⟨hpSc, h1, h2, h3, le_trans h4 hs2.le⟩, lt_of_le_of_ne h4 hne⟩
            · rintro ⟨⟨hpSc, h1, h2, h3, _⟩, hlt⟩
              exact ⟨hpSc, h1, h2, h3, hlt.le⟩
          have hBR_pts : (S.filter (fun p ↦ p.color = c)).filter BR.mem =
              P.filter (fun p ↦ s < p.y) := by
            ext p
            simp only [Finset.mem_filter, P, BR, Box.mem_iff]
            constructor
            · rintro ⟨hpSc, h1, h2, h3, h4⟩
              have hne : p.y ≠ s := hsAvoid p hpSc.1
              exact ⟨⟨hpSc, h1, h2, le_trans hs1.le h3, h4⟩, lt_of_le_of_ne h3 hne.symm⟩
            · rintro ⟨⟨hpSc, h1, h2, _, h4⟩, hgt⟩
              exact ⟨hpSc, h1, h2, hgt.le, h4⟩
          have hBL_int :
              ∀ p ∈ (S.filter (fun p ↦ p.color = c)).filter BL.mem, BL.memInterior p := by
            intro p hp
            rw [hBL_pts] at hp
            have hpP := (Finset.mem_filter.mp hp).1
            exact ⟨(hint p hpP).1, (hint p hpP).2.1, (hint p hpP).2.2.1,
              (Finset.mem_filter.mp hp).2⟩
          have hBR_int :
              ∀ p ∈ (S.filter (fun p ↦ p.color = c)).filter BR.mem, BR.memInterior p := by
            intro p hp
            rw [hBR_pts] at hp
            have hpP := (Finset.mem_filter.mp hp).1
            exact ⟨(hint p hpP).1, (hint p hpP).2.1, (Finset.mem_filter.mp hp).2,
              (hint p hpP).2.2.2⟩
          obtain ⟨l, hlWF, hlBox⟩ := ih (d + 1) BL ⟨hnd.1, hs1⟩
            (fun p hp ↦ ⟨(hbd p hp).1, (hbd p hp).2.1, (hbd p hp).2.2.1, hsAvoid p hp⟩)
            hBL_int (by rw [hBL_pts, hcardL']; omega)
          obtain ⟨r, hrWF, hrBox⟩ := ih (d + 1) BR ⟨hnd.1, hs2⟩
            (fun p hp ↦ ⟨(hbd p hp).1, (hbd p hp).2.1, hsAvoid p hp, (hbd p hp).2.2.2⟩)
            hBR_int (by rw [hBR_pts, hcardR']; omega)
          have hlpts : l.pts = P.filter (fun p ↦ p.y < s) := by
            rw [← hBL_pts]; ext p; simp [KDTree.pts_eq_filter hlWF, hlBox, and_assoc]
          have hrpts : r.pts = P.filter (fun p ↦ s < p.y) := by
            rw [← hBR_pts]; ext p; simp [KDTree.pts_eq_filter hrWF, hrBox, and_assoc]
          have hunion : l.pts ∪ r.pts = P := by
            rw [hlpts, hrpts]
            ext p
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
            · intro hp
              rcases lt_or_gt_of_ne (hsAvoid p (hPS hp)) with h | h
              · exact Or.inl ⟨hp, h⟩
              · exact Or.inr ⟨hp, h⟩
          have hdisj : Disjoint l.pts r.pts := by
            rw [hlpts, hrpts, Finset.disjoint_left]
            intro p h1 h2
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          refine ⟨.node B .y s l r, ?_, rfl⟩
          exact ⟨hnd, hbd, hax.symm, hunion, by rw [hunion]; exact hint,
            by rw [hunion]; exact hstop.2, by rw [hunion]; exact hP2, hdisj,
            by rw [hunion, hlpts]; exact hcardL', by rw [hunion, hrpts]; exact hcardR',
            ⟨hs1, hs2, by rw [hlBox], by rw [hlBox], by rw [hlBox], by rw [hlBox],
              by rw [hrBox], by rw [hrBox], by rw [hrBox], by rw [hrBox]⟩, hlWF, hrWF⟩
  obtain ⟨B₀, hnd₀, hbd₀, hint₀⟩ := exists_enclosing_box S
  have hfilt : (S.filter (fun p ↦ p.color = c)).filter B₀.mem = S.filter (fun p ↦ p.color = c) := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    have h := hint₀ p hp.1
    exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  obtain ⟨T, hWF, hBox⟩ := hbuild S.card 0 B₀ hnd₀ hbd₀
    (fun p hp ↦ hint₀ p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    (by rw [hfilt]; exact Finset.card_le_card (Finset.filter_subset _ _))
  refine ⟨T, hWF, ?_⟩
  ext p
  rw [KDTree.pts_eq_filter hWF, hBox]
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ by
    have h := hint₀ p h1
    exact ⟨h1, h2, h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩⟩

/-- Finite list of all leaf paths `List Bool` in a `KDTree`. -/
@[expose] def KDTree.leafPaths : KDTree → List (List Bool)
  | .leaf _ _ => [[]]
  | .node _ _ _ l r =>
      (l.leafPaths.map (false :: ·)) ++ (r.leafPaths.map (true :: ·))

/-- Finite list of all interior node paths `List Bool` in a `KDTree`. -/
@[expose] def KDTree.interiorPaths : KDTree → List (List Bool)
  | .leaf _ _ => []
  | .node _ _ _ l r =>
      [] :: ((l.interiorPaths.map (false :: ·)) ++ (r.interiorPaths.map (true :: ·)))

theorem KDTree.leafPaths_nodup (T : KDTree) : T.leafPaths.Nodup := by
  induction T with
  | leaf _ _ => simp [leafPaths]
  | node _ _ _ l r ihl ihr =>
    simp only [leafPaths, List.nodup_append]
    refine ⟨ihl.map (fun _ _ h ↦ by injection h), ihr.map (fun _ _ h ↦ by injection h), ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    injection hxy with h; exact Bool.false_ne_true h

theorem KDTree.interiorPaths_nodup (T : KDTree) : T.interiorPaths.Nodup := by
  induction T with
  | leaf _ _ => simp [interiorPaths]
  | node _ _ _ l r ihl ihr =>
    rw [interiorPaths, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun _ _ h ↦ List.cons_ne_nil _ _ h, fun _ _ h ↦ List.cons_ne_nil _ _ h⟩
    · rw [List.nodup_append]
      refine ⟨ihl.map (fun _ _ h ↦ by injection h), ihr.map (fun _ _ h ↦ by injection h), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      injection hxy with h; exact Bool.false_ne_true h

theorem KDTree.mem_leafPaths_iff (T : KDTree) (u : List Bool) :
    u ∈ T.leafPaths ↔ ∃ B P, T.sub u = some (.leaf B P) := by
  induction T generalizing u with
  | leaf B P =>
    cases u with
    | nil => simp [leafPaths, sub]
    | cons d ds => simp [leafPaths, sub]
  | node B ax s l r ihl ihr =>
    cases u with
    | nil => simp [leafPaths, sub]
    | cons d ds =>
      cases d
      · simp [leafPaths, sub, ihl]
      · simp [leafPaths, sub, ihr]

theorem KDTree.mem_interiorPaths_iff (T : KDTree) (u : List Bool) :
    u ∈ T.interiorPaths ↔ ∃ B ax s l r, T.sub u = some (.node B ax s l r) := by
  induction T generalizing u with
  | leaf B P =>
    cases u with
    | nil => simp [interiorPaths, sub]
    | cons d ds => simp [interiorPaths, sub]
  | node B ax s l r ihl ihr =>
    cases u with
    | nil => simp [interiorPaths, sub]
    | cons d ds =>
      cases d
      · simp [interiorPaths, sub, ihl]
      · simp [interiorPaths, sub, ihr]

theorem KDTree.interiorPaths_length_lt_numNodes (T : KDTree) :
    T.interiorPaths.length < T.numNodes := by
  induction T with
  | leaf _ _ => simp [interiorPaths, numNodes]
  | node _ _ _ l r ihl ihr =>
    simp [interiorPaths, numNodes]
    omega

/-- Leaf point-set partition extracted from a `KDTree` (all nonempty leaves). -/
noncomputable def KDTree.leafPartition (T : KDTree) : Finset (Finset ColoredPoint) := by
  classical
  exact (T.leafPaths.toFinset.image fun u ↦
    match T.sub u with
    | some subT => subT.pts
    | none => ∅).filter Finset.Nonempty

/-- Every point of `T.pts` belongs to a unique leaf of a well-formed `KDTree`. -/
theorem KDTree.exists_unique_leaf_mem {S : Finset ColoredPoint} {c : Color} {d : ℕ}
    {T : KDTree} (hwf : T.WellFormed S c d) {p : ColoredPoint} (hp : p ∈ T.pts) :
    ∃! u : List Bool, u ∈ T.leafPaths ∧ ∃ B P, T.sub u = some (.leaf B P) ∧ p ∈ P := by
  classical
  induction T generalizing d with
  | leaf B P =>
    refine ⟨[], ⟨by simp [leafPaths], B, P, rfl, hp⟩, ?_⟩
    rintro u ⟨hu, _⟩
    simpa [leafPaths] using hu
  | node B ax s l r ihl ihr =>
    have hdisj : Disjoint l.pts r.pts := hwf.2.2.2.2.2.2.2.1
    have hwfl := hwf.2.2.2.2.2.2.2.2.2.2.2.1
    have hwfr := hwf.2.2.2.2.2.2.2.2.2.2.2.2
    rcases Finset.mem_union.mp hp with hpl | hpr
    · obtain ⟨u, ⟨huL, B', P', hsub', hpP'⟩, huniq⟩ := ihl hwfl hpl
      refine ⟨false :: u, ⟨by simp [leafPaths, huL], B', P', by simpa [sub] using hsub', hpP'⟩,
        ?_⟩
      rintro v ⟨hv, B2, P2, hsub2, hpP2⟩
      cases v with
      | nil => simp [sub] at hsub2
      | cons dir ds =>
        cases dir
        · congr 1
          refine huniq ds ⟨by simpa [leafPaths] using hv, B2, P2, by simpa [sub] using hsub2, hpP2⟩
        · have hsubr : r.sub ds = some (.leaf B2 P2) := by simpa [sub] using hsub2
          have hpr' : p ∈ r.pts := by
            have hwf2 := (KDTree.wellFormed_sub hwfr hsubr).1
            have hbox2 := (KDTree.wellFormed_sub hwfr hsubr).2
            have hp2 := (KDTree.pts_eq_filter hwf2 p).mp hpP2
            exact (KDTree.pts_eq_filter hwfr p).mpr ⟨hp2.1, hp2.2.1,
              le_trans hbox2.1 hp2.2.2.1, le_trans hp2.2.2.2.1 hbox2.2.1,
              le_trans hbox2.2.2.1 hp2.2.2.2.2.1, le_trans hp2.2.2.2.2.2 hbox2.2.2.2⟩
          exact (Finset.disjoint_left.mp hdisj hpl hpr').elim
    · obtain ⟨u, ⟨huR, B', P', hsub', hpP'⟩, huniq⟩ := ihr hwfr hpr
      refine ⟨true :: u, ⟨by simp [leafPaths, huR], B', P', by simpa [sub] using hsub', hpP'⟩,
        ?_⟩
      rintro v ⟨hv, B2, P2, hsub2, hpP2⟩
      cases v with
      | nil => simp [sub] at hsub2
      | cons dir ds =>
        cases dir
        · have hsubl : l.sub ds = some (.leaf B2 P2) := by simpa [sub] using hsub2
          have hpl' : p ∈ l.pts := by
            have hwf2 := (KDTree.wellFormed_sub hwfl hsubl).1
            have hbox2 := (KDTree.wellFormed_sub hwfl hsubl).2
            have hp2 := (KDTree.pts_eq_filter hwf2 p).mp hpP2
            exact (KDTree.pts_eq_filter hwfl p).mpr ⟨hp2.1, hp2.2.1,
              le_trans hbox2.1 hp2.2.2.1, le_trans hp2.2.2.2.1 hbox2.2.1,
              le_trans hbox2.2.2.1 hp2.2.2.2.2.1, le_trans hp2.2.2.2.2.2 hbox2.2.2.2⟩
          exact (Finset.disjoint_left.mp hdisj hpl' hpr).elim
        · congr 1
          refine huniq ds ⟨by simpa [leafPaths] using hv, B2, P2, by simpa [sub] using hsub2, hpP2⟩

/-- The combined leaves of well-formed `T_red` and `T_blue` form a respectful partition of `S`. -/
theorem kdTree_partition_respectful {S : Finset ColoredPoint} {T_red T_blue : KDTree}
    (hred : T_red.WellFormed S .red 0) (hblue : T_blue.WellFormed S .blue 0)
    (hredPts : T_red.pts = S.filter (fun p ↦ p.color = .red))
    (hbluePts : T_blue.pts = S.filter (fun p ↦ p.color = .blue)) :
    IsRespectfulPartition S (by classical exact T_red.leafPartition ∪ T_blue.leafPartition) := by
  classical
  have hleaf_mem : ∀ {c : Color} {T : KDTree}, T.WellFormed S c 0 →
      ∀ A ∈ T.leafPartition, ∃ u ∈ T.leafPaths, ∃ B,
        T.sub u = some (.leaf B A) ∧ A.Nonempty ∧
        (A.card ≤ 1 ∨ IsSafeSubset S A) ∧ (∀ p ∈ A, p ∈ S ∧ p.color = c) := by
    intro c T hwf A hA
    have hA' := Finset.mem_filter.mp hA
    rcases Finset.mem_image.mp hA'.1 with ⟨u, hu, hAeq⟩
    have huL : u ∈ T.leafPaths := List.mem_toFinset.mp hu
    rcases (T.mem_leafPaths_iff u).mp huL with ⟨B, P, hsub⟩
    rw [hsub] at hAeq
    dsimp only [KDTree.pts] at hAeq
    subst hAeq
    have hwfP := (KDTree.wellFormed_sub hwf hsub).1
    refine ⟨u, huL, B, hsub, hA'.2, hwfP.2.2.2.2, fun p hp ↦ ?_⟩
    have h := (KDTree.pts_eq_filter hwfP p).mp hp
    exact ⟨h.1, h.2.1⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp h).2
  · intro A hA B hB hAB
    simp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_union.mp hA with hA' | hA' <;>
      rcases Finset.mem_union.mp hB with hB' | hB'
    · obtain ⟨u1, hu1, B1, hs1, _, _, hc1⟩ := hleaf_mem hred A hA'
      obtain ⟨u2, hu2, B2, hs2, _, _, _⟩ := hleaf_mem hred B hB'
      have hpT : p ∈ T_red.pts := by rw [hredPts]; exact Finset.mem_filter.mpr (hc1 p hpA)
      obtain ⟨_, _, huniq⟩ := T_red.exists_unique_leaf_mem hred hpT
      have hu12 : u1 = u2 := (huniq u1 ⟨hu1, B1, A, hs1, hpA⟩).trans
        (huniq u2 ⟨hu2, B2, B, hs2, hpB⟩).symm
      rw [hu12, hs2] at hs1
      injection hs1 with h1; injection h1 with _ h2
      exact hAB h2.symm
    · obtain ⟨_, _, _, _, _, _, hc1⟩ := hleaf_mem hred A hA'
      obtain ⟨_, _, _, _, _, _, hc2⟩ := hleaf_mem hblue B hB'
      have h1 := (hc1 p hpA).2
      have h2 := (hc2 p hpB).2
      rw [h1] at h2; exact Color.noConfusion h2
    · obtain ⟨_, _, _, _, _, _, hc1⟩ := hleaf_mem hblue A hA'
      obtain ⟨_, _, _, _, _, _, hc2⟩ := hleaf_mem hred B hB'
      have h1 := (hc1 p hpA).2
      have h2 := (hc2 p hpB).2
      rw [h1] at h2; exact Color.noConfusion h2
    · obtain ⟨u1, hu1, B1, hs1, _, _, hc1⟩ := hleaf_mem hblue A hA'
      obtain ⟨u2, hu2, B2, hs2, _, _, _⟩ := hleaf_mem hblue B hB'
      have hpT : p ∈ T_blue.pts := by rw [hbluePts]; exact Finset.mem_filter.mpr (hc1 p hpA)
      obtain ⟨_, _, huniq⟩ := T_blue.exists_unique_leaf_mem hblue hpT
      have hu12 : u1 = u2 := (huniq u1 ⟨hu1, B1, A, hs1, hpA⟩).trans
        (huniq u2 ⟨hu2, B2, B, hs2, hpB⟩).symm
      rw [hu12, hs2] at hs1
      injection hs1 with h1; injection h1 with _ h2
      exact hAB h2.symm
  · ext p
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨A, hA, hpA⟩
      rcases Finset.mem_union.mp hA with h | h
      · obtain ⟨_, _, _, _, _, _, hc⟩ := hleaf_mem hred A h
        exact (hc p hpA).1
      · obtain ⟨_, _, _, _, _, _, hc⟩ := hleaf_mem hblue A h
        exact (hc p hpA).1
    · intro hpS
      cases hc : p.color
      · have hpT : p ∈ T_red.pts := by rw [hredPts]; exact Finset.mem_filter.mpr ⟨hpS, hc⟩
        obtain ⟨u, ⟨huL, B, P, hsub, hpP⟩, _⟩ := T_red.exists_unique_leaf_mem hred hpT
        have hPmem : P ∈ T_red.leafPartition := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr huL, by simp [hsub, KDTree.pts]⟩,
            ⟨p, hpP⟩⟩
        exact ⟨P, Finset.mem_union_left _ hPmem, hpP⟩
      · have hpT : p ∈ T_blue.pts := by rw [hbluePts]; exact Finset.mem_filter.mpr ⟨hpS, hc⟩
        obtain ⟨u, ⟨huL, B, P, hsub, hpP⟩, _⟩ := T_blue.exists_unique_leaf_mem hblue hpT
        have hPmem : P ∈ T_blue.leafPartition := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr huL, by simp [hsub, KDTree.pts]⟩,
            ⟨p, hpP⟩⟩
        exact ⟨P, Finset.mem_union_right _ hPmem, hpP⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with h | h
    · obtain ⟨_, _, _, _, hne, hcardOrSafe, _⟩ := hleaf_mem hred A h
      rcases hcardOrSafe with hle1 | hsafe
      · exact Or.inl (Nat.le_antisymm hle1 hne.card_pos)
      · exact Or.inr hsafe
    · obtain ⟨_, _, _, _, hne, hcardOrSafe, _⟩ := hleaf_mem hblue A h
      rcases hcardOrSafe with hle1 | hsafe
      · exact Or.inl (Nat.le_antisymm hle1 hne.card_pos)
      · exact Or.inr hsafe

/-- Entropy-to-depth bound: if `depthOf p` is the depth of the unique leaf containing `p` in
`T_red` or `T_blue`, then `n * structuralEntropy S ≤ (∑ p ∈ S, depthOf p) + 3 * n`. -/
theorem kdTree_depth_entropy_bound {S : Finset ColoredPoint} {T_red T_blue : KDTree}
    (hred : T_red.WellFormed S .red 0) (hblue : T_blue.WellFormed S .blue 0)
    (hredPts : T_red.pts = S.filter (fun p ↦ p.color = .red))
    (hbluePts : T_blue.pts = S.filter (fun p ↦ p.color = .blue))
    (depthOf : ColoredPoint → ℕ)
    (hdepth : ∀ p ∈ S,
      (p.color = .red → ∃ u ∈ T_red.leafPaths, ∃ B P,
        T_red.sub u = some (.leaf B P) ∧ p ∈ P ∧ depthOf p = u.length) ∧
      (p.color = .blue → ∃ u ∈ T_blue.leafPaths, ∃ B P,
        T_blue.sub u = some (.leaf B P) ∧ p ∈ P ∧ depthOf p = u.length)) :
    (S.card : ℝ) * structuralEntropy S ≤ (∑ p ∈ S, (depthOf p : ℝ)) + 3 * (S.card : ℝ) := by
  classical
  by_cases hSempty : S = ∅
  · subst hSempty; simp
  have hn_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSempty).card_pos
  let P_kd := T_red.leafPartition ∪ T_blue.leafPartition
  have hP_resp : IsRespectfulPartition S P_kd :=
    kdTree_partition_respectful hred hblue hredPts hbluePts
  have hEnt_le : structuralEntropy S ≤ partitionEntropy S.card P_kd :=
    structuralEntropy_le hP_resp
  have hdisj_rb : Disjoint T_red.leafPartition T_blue.leafPartition := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    obtain ⟨p, hpA⟩ := (Finset.mem_filter.mp hA1).2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA1).1 with ⟨u1, hu1, h1⟩
    rcases (T_red.mem_leafPaths_iff u1).mp (List.mem_toFinset.mp hu1) with ⟨B1, P1, hs1⟩
    rw [hs1] at h1; dsimp only [KDTree.pts] at h1; subst h1
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA2).1 with ⟨u2, hu2, h2⟩
    rcases (T_blue.mem_leafPaths_iff u2).mp (List.mem_toFinset.mp hu2) with ⟨B2, P2, hs2⟩
    rw [hs2] at h2; dsimp only [KDTree.pts] at h2
    have hwf1 := (KDTree.wellFormed_sub hred hs1).1
    have hwf2 := (KDTree.wellFormed_sub hblue hs2).1
    have hp1 := ((KDTree.pts_eq_filter hwf1 p).mp hpA).2.1
    rw [← h2] at hpA
    have hp2 := ((KDTree.pts_eq_filter hwf2 p).mp hpA).2.1
    rw [hp1] at hp2; exact Color.noConfusion hp2
  have hcolor_bound : ∀ (c : Color) (T : KDTree),
      T.WellFormed S c 0 → T.pts = S.filter (fun p ↦ p.color = c) →
      (∀ p ∈ S, p.color = c → ∃ u ∈ T.leafPaths, ∃ B P,
        T.sub u = some (.leaf B P) ∧ p ∈ P ∧ depthOf p = u.length) →
      (∑ A ∈ T.leafPartition, (A.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ))) ≤
        (∑ p ∈ S.filter (fun p ↦ p.color = c), (depthOf p : ℝ)) +
          (T.pts.card : ℝ) + (S.card : ℝ) := by
    intro c T hwf hTpts hdp
    by_cases hTne : T.pts.Nonempty
    · have hTc_pos : (0 : ℝ) < (T.pts.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
      have hpart_le : ∀ A ∈ T.leafPartition,
          (A.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ)) ≤
            (∑ p ∈ A, (depthOf p : ℝ)) + (A.card : ℝ) +
              (A.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (T.pts.card : ℝ)) := by
        intro A hA
        have hAne : A.Nonempty := (Finset.mem_filter.mp hA).2
        have hAc_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨u, hu, hAeq⟩
        have huL := List.mem_toFinset.mp hu
        rcases (T.mem_leafPaths_iff u).mp huL with ⟨B, P, hsub⟩
        rw [hsub] at hAeq; dsimp only [KDTree.pts] at hAeq; subst hAeq
        have hpow_nat : T.pts.card + 1 ≤ 2 ^ u.length * (P.card + 1) :=
          T.card_add_one_le_two_pow_mul hwf hsub
        have hpow_real : (T.pts.card : ℝ) / (P.card : ℝ) ≤ (2 : ℝ) ^ (u.length + 1) := by
          have h1 : (T.pts.card : ℝ) ≤ (2 : ℝ) ^ (u.length + 1) * (P.card : ℝ) := by
            have h2 : T.pts.card ≤ 2 ^ (u.length + 1) * P.card := by
              have hP1 : 1 ≤ P.card := hAne.card_pos
              have : 2 ^ u.length * (P.card + 1) ≤ 2 ^ u.length * (2 * P.card) :=
                Nat.mul_le_mul_left _ (by omega)
              have hpow2 : 2 ^ u.length * (2 * P.card) = 2 ^ (u.length + 1) * P.card := by
                rw [pow_succ]; ring
              omega
            exact_mod_cast h2
          exact (div_le_iff₀ hAc_pos).mpr h1
        have hlog1 : Real.logb 2 ((T.pts.card : ℝ) / (P.card : ℝ)) ≤ (u.length : ℝ) + 1 := by
          calc Real.logb 2 ((T.pts.card : ℝ) / (P.card : ℝ))
              ≤ Real.logb 2 ((2 : ℝ) ^ (u.length + 1)) :=
                Real.logb_le_logb_of_le (by norm_num) (div_pos hTc_pos hAc_pos) hpow_real
            _ = ((u.length + 1 : ℕ) : ℝ) := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
            _ = (u.length : ℝ) + 1 := by push_cast; ring
        have hlog_split : Real.logb 2 ((S.card : ℝ) / (P.card : ℝ)) =
            Real.logb 2 ((T.pts.card : ℝ) / (P.card : ℝ)) +
              Real.logb 2 ((S.card : ℝ) / (T.pts.card : ℝ)) := by
          rw [← Real.logb_mul (div_pos hTc_pos hAc_pos).ne' (div_pos hn_pos hTc_pos).ne']
          congr 1; field_simp [hTc_pos.ne', hAc_pos.ne']
        have hsum_depth : ∑ p ∈ P, (depthOf p : ℝ) = (P.card : ℝ) * (u.length : ℝ) := by
          have hwfP := (KDTree.wellFormed_sub hwf hsub).1
          have hconst : ∀ p ∈ P, (depthOf p : ℝ) = (u.length : ℝ) := by
            intro p hp
            have hpSc := (KDTree.pts_eq_filter hwfP p).mp hp
            obtain ⟨u', hu'L, B', P', hsub', hpP', hdep'⟩ := hdp p hpSc.1 hpSc.2.1
            have hpT : p ∈ T.pts := by rw [hTpts]; exact Finset.mem_filter.mpr ⟨hpSc.1, hpSc.2.1⟩
            obtain ⟨_, _, huniq⟩ := T.exists_unique_leaf_mem hwf hpT
            have hu_eq : u' = u := (huniq u' ⟨hu'L, B', P', hsub', hpP'⟩).trans
              (huniq u ⟨huL, B, P, hsub, hp⟩).symm
            rw [hdep', hu_eq]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hlog_split, mul_add, hsum_depth]
        nlinarith [mul_le_mul_of_nonneg_left hlog1 hAc_pos.le]
      have hbi : T.leafPartition.biUnion id = S.filter (fun p ↦ p.color = c) := by
        ext p
        simp only [Finset.mem_biUnion, id_eq]
        constructor
        · rintro ⟨A, hA, hpA⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨u, hu, hAeq⟩
          rcases (T.mem_leafPaths_iff u).mp (List.mem_toFinset.mp hu) with ⟨B, P, hsub⟩
          rw [hsub] at hAeq; dsimp only [KDTree.pts] at hAeq; subst hAeq
          have hwfP := (KDTree.wellFormed_sub hwf hsub).1
          have h := (KDTree.pts_eq_filter hwfP p).mp hpA
          exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
        · intro hpSc
          have hpT : p ∈ T.pts := by rw [hTpts]; exact hpSc
          obtain ⟨u, ⟨huL, B, P, hsub, hpP⟩, _⟩ := T.exists_unique_leaf_mem hwf hpT
          exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨u, List.mem_toFinset.mpr huL, by simp [hsub, KDTree.pts]⟩, ⟨p, hpP⟩⟩, hpP⟩
      have hpw : (T.leafPartition : Set (Finset ColoredPoint)).PairwiseDisjoint id := by
        intro A hA B hB hAB
        simp only [Function.onFun, id_eq]
        rw [Finset.disjoint_left]
        intro p hpA hpB
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨u1, hu1, h1⟩
        rcases (T.mem_leafPaths_iff u1).mp (List.mem_toFinset.mp hu1) with ⟨B1, P1, hs1⟩
        rw [hs1] at h1; dsimp only [KDTree.pts] at h1; subst h1
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hB).1 with ⟨u2, hu2, h2⟩
        rcases (T.mem_leafPaths_iff u2).mp (List.mem_toFinset.mp hu2) with ⟨B2, P2, hs2⟩
        rw [hs2] at h2; dsimp only [KDTree.pts] at h2; subst h2
        have hwf1 := (KDTree.wellFormed_sub hwf hs1).1
        have h := (KDTree.pts_eq_filter hwf1 p).mp hpA
        have hpT : p ∈ T.pts := by rw [hTpts]; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
        obtain ⟨_, _, huniq⟩ := T.exists_unique_leaf_mem hwf hpT
        have hu12 := (huniq u1 ⟨List.mem_toFinset.mp hu1, B1, P1, hs1, hpA⟩).trans
          (huniq u2 ⟨List.mem_toFinset.mp hu2, B2, P2, hs2, hpB⟩).symm
        rw [hu12, hs2] at hs1
        injection hs1 with h1'; injection h1' with _ h2'
        exact hAB h2'.symm
      have hsum_Acard : ∑ A ∈ T.leafPartition, (A.card : ℝ) = (T.pts.card : ℝ) := by
        have hnat := Finset.card_biUnion hpw
        simp only [id_eq] at hnat
        rw [hbi, ← hTpts] at hnat
        rw [← Nat.cast_sum, ← hnat]
      have hsum_Adepth : ∑ A ∈ T.leafPartition, ∑ p ∈ A, (depthOf p : ℝ) =
          ∑ p ∈ S.filter (fun p ↦ p.color = c), (depthOf p : ℝ) := by
        have h := Finset.sum_biUnion (s := T.leafPartition) (t := id)
          (f := fun p ↦ (depthOf p : ℝ)) hpw
        simp only [id_eq] at h
        rw [← h, hbi]
      have hTc_inv : (T.pts.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (T.pts.card : ℝ)) ≤
          (S.card : ℝ) := by
        have h1 := mul_logb_inv_le_one (div_nonneg hTc_pos.le hn_pos.le)
        have hEq : (1 : ℝ) / ((T.pts.card : ℝ) / (S.card : ℝ)) =
            (S.card : ℝ) / (T.pts.card : ℝ) := by field_simp [hTc_pos.ne', hn_pos.ne']
        rw [hEq] at h1
        have hm := mul_le_mul_of_nonneg_left h1 hn_pos.le
        have hcancel : (S.card : ℝ) * ((T.pts.card : ℝ) / (S.card : ℝ) *
            Real.logb 2 ((S.card : ℝ) / (T.pts.card : ℝ))) =
            (T.pts.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (T.pts.card : ℝ)) := by
          field_simp [hn_pos.ne']
        linarith
      calc ∑ A ∈ T.leafPartition, (A.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ))
          ≤ ∑ A ∈ T.leafPartition, ((∑ p ∈ A, (depthOf p : ℝ)) + (A.card : ℝ) +
              (A.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (T.pts.card : ℝ))) :=
            Finset.sum_le_sum hpart_le
        _ = (∑ A ∈ T.leafPartition, ∑ p ∈ A, (depthOf p : ℝ)) +
            (∑ A ∈ T.leafPartition, (A.card : ℝ)) +
            (∑ A ∈ T.leafPartition, (A.card : ℝ)) *
              Real.logb 2 ((S.card : ℝ) / (T.pts.card : ℝ)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ p ∈ S.filter (fun p ↦ p.color = c), (depthOf p : ℝ)) +
            (T.pts.card : ℝ) +
            (T.pts.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (T.pts.card : ℝ)) := by
            rw [hsum_Adepth, hsum_Acard]
        _ ≤ _ := by linarith
    · have hTe : T.pts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
      have hLP : T.leafPartition = ∅ := by
        ext A
        simp only [Finset.notMem_empty, iff_false]
        intro hA
        obtain ⟨p, hpA⟩ := (Finset.mem_filter.mp hA).2
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨u, hu, hAeq⟩
        rcases (T.mem_leafPaths_iff u).mp (List.mem_toFinset.mp hu) with ⟨B, P, hsub⟩
        rw [hsub] at hAeq; dsimp only [KDTree.pts] at hAeq; subst hAeq
        have hwfP := (KDTree.wellFormed_sub hwf hsub).1
        have h := (KDTree.pts_eq_filter hwfP p).mp hpA
        have hpT : p ∈ T.pts := by rw [hTpts]; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
        rw [hTe] at hpT; exact Finset.notMem_empty p hpT
      rw [hLP, Finset.sum_empty, hTe, Finset.card_empty, Nat.cast_zero, add_zero]
      have hpos : 0 ≤ ∑ p ∈ S.filter (fun p ↦ p.color = c), (depthOf p : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
  have h1 := hcolor_bound .red T_red hred hredPts (fun p hp hc ↦ (hdepth p hp).1 hc)
  have h2 := hcolor_bound .blue T_blue hblue hbluePts (fun p hp hc ↦ (hdepth p hp).2 hc)
  have hsum_depth_split :
      (∑ p ∈ S.filter (fun p ↦ p.color = .red), (depthOf p : ℝ)) +
        (∑ p ∈ S.filter (fun p ↦ p.color = .blue), (depthOf p : ℝ)) =
        ∑ p ∈ S, (depthOf p : ℝ) := by
    have hdisj : Disjoint (S.filter (fun p ↦ p.color = .red))
        (S.filter (fun p ↦ p.color = .blue)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      rw [hc1] at hc2; exact Color.noConfusion hc2
    have hunion : S.filter (fun p ↦ p.color = .red) ∪ S.filter (fun p ↦ p.color = .blue) = S := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases hc : p.color <;> [exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨h, rfl⟩]
    rw [← Finset.sum_union hdisj, hunion]
  have hcard_split : (T_red.pts.card : ℝ) + (T_blue.pts.card : ℝ) = (S.card : ℝ) := by
    rw [hredPts, hbluePts]
    have hdisj : Disjoint (S.filter (fun p ↦ p.color = .red))
        (S.filter (fun p ↦ p.color = .blue)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      rw [hc1] at hc2; exact Color.noConfusion hc2
    have hunion : S.filter (fun p ↦ p.color = .red) ∪ S.filter (fun p ↦ p.color = .blue) = S := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases hc : p.color <;> [exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨h, rfl⟩]
    have hnat := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hnat
    exact_mod_cast hnat.symm
  have hP_ent : (S.card : ℝ) * partitionEntropy S.card P_kd =
      (∑ A ∈ T_red.leafPartition, (A.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ))) +
      (∑ A ∈ T_blue.leafPartition, (A.card : ℝ) * Real.logb 2 ((S.card : ℝ) / (A.card : ℝ))) := by
    rw [partitionEntropy_eq_sum, Finset.sum_union hdisj_rb, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun A _ ↦ by field_simp [hn_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hEnt_le hn_pos.le
  linarith

@[simp] theorem KDTree.pts_leaf (b : Box) (P : Finset ColoredPoint) :
    (KDTree.leaf b P).pts = P := rfl
@[simp] theorem KDTree.pts_node (b : Box) (ax : Axis) (s : ℝ) (l r : KDTree) :
    (KDTree.node b ax s l r).pts = (by classical exact l.pts ∪ r.pts) := rfl
@[simp] theorem KDTree.numNodes_leaf (b : Box) (P : Finset ColoredPoint) :
    (KDTree.leaf b P).numNodes = 1 := rfl
@[simp] theorem KDTree.numNodes_node (b : Box) (ax : Axis) (s : ℝ) (l r : KDTree) :
    (KDTree.node b ax s l r).numNodes = 1 + l.numNodes + r.numNodes := rfl
@[simp] theorem KDTree.height_leaf (b : Box) (P : Finset ColoredPoint) :
    (KDTree.leaf b P).height = 0 := rfl
@[simp] theorem KDTree.height_node (b : Box) (ax : Axis) (s : ℝ) (l r : KDTree) :
    (KDTree.node b ax s l r).height = 1 + max l.height r.height := rfl
@[simp] theorem KDTree.toRootedTree_leaf (b : Box) (P : Finset ColoredPoint) :
    (KDTree.leaf b P).toRootedTree = .node [] := rfl
@[simp] theorem KDTree.toRootedTree_node (b : Box) (ax : Axis) (s : ℝ) (l r : KDTree) :
    (KDTree.node b ax s l r).toRootedTree = .node [l.toRootedTree, r.toRootedTree] := rfl
@[simp] theorem KDTree.sub_nil (T : KDTree) : T.sub [] = some T := by cases T <;> rfl
@[simp] theorem KDTree.sub_leaf_cons (b : Box) (P : Finset ColoredPoint) (d : Bool)
    (ds : List Bool) : (KDTree.leaf b P).sub (d :: ds) = none := rfl
@[simp] theorem KDTree.sub_node_false (b : Box) (ax : Axis) (s : ℝ) (l r : KDTree)
    (ds : List Bool) : (KDTree.node b ax s l r).sub (false :: ds) = l.sub ds := rfl
@[simp] theorem KDTree.sub_node_true (b : Box) (ax : Axis) (s : ℝ) (l r : KDTree)
    (ds : List Bool) : (KDTree.node b ax s l r).sub (true :: ds) = r.sub ds := rfl
@[simp] theorem boolPathToNat_nil : boolPathToNat [] = [] := rfl
@[simp] theorem boolPathToNat_cons_false (ds : List Bool) :
    boolPathToNat (false :: ds) = 0 :: boolPathToNat ds := rfl
@[simp] theorem boolPathToNat_cons_true (ds : List Bool) :
    boolPathToNat (true :: ds) = 1 :: boolPathToNat ds := rfl
@[simp] theorem KDTree.leafPaths_leaf (b : Box) (P : Finset ColoredPoint) :
    (KDTree.leaf b P).leafPaths = [[]] := rfl
@[simp] theorem KDTree.leafPaths_node (b : Box) (ax : Axis) (s : ℝ) (l r : KDTree) :
    (KDTree.node b ax s l r).leafPaths =
      (l.leafPaths.map (false :: ·)) ++ (r.leafPaths.map (true :: ·)) := rfl
@[simp] theorem KDTree.interiorPaths_leaf (b : Box) (P : Finset ColoredPoint) :
    (KDTree.leaf b P).interiorPaths = [] := rfl
@[simp] theorem KDTree.interiorPaths_node (b : Box) (ax : Axis) (s : ℝ) (l r : KDTree) :
    (KDTree.node b ax s l r).interiorPaths =
      [] :: ((l.interiorPaths.map (false :: ·)) ++ (r.interiorPaths.map (true :: ·))) := rfl

end Papers.arxiv_2106_05638
