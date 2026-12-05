module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adam Buzzard, Nathan Shank,
"Vertex and Mixed $k$-Diameter Component Connectivity", arXiv:2111.04262 (v1),
https://arxiv.org/abs/2111.04262. Original paper copyright (c) 2021 Adam Buzzard, Nathan Shank,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree

/-!
# Perfect $r$-ary Trees, Induced Subtrees, and Level-Multiple Disconnecting Sets

Combinatorial, metric, and structural formalization of the perfect $r$-ary tree $T_{r, l}$ of
height $l \in \mathbb{N}$ inside the `SimpleGraph` namespace, together with the induced height-$h$
descendant subtrees $T_v^h$ and the level-multiple disconnecting sets $V'$ used to compute the
$k$-diameter component vertex connectivity of $T_{r, l}$.

## Main declarations

- `SimpleGraph.PerfectRAryTreeVertex`, `SimpleGraph.PerfectRAryTreeVertex.root`,
  `SimpleGraph.perfectRAryTreeVertexSigmaEquiv`,
  `SimpleGraph.instFintypePerfectRAryTreeVertex`,
  `SimpleGraph.card_perfectRAryTreeVertex`, `SimpleGraph.card_perfectRAryTreeVertex_one`
- `SimpleGraph.perfectRAryTree`, `SimpleGraph.instDecidableRelPerfectRAryTreeAdj`,
  `SimpleGraph.PerfectRAryTreeVertex.ancestor`, `SimpleGraph.PerfectRAryTreeVertex.lcaLevel`,
  `SimpleGraph.PerfectRAryTreeVertex.lca`, `SimpleGraph.PerfectRAryTreeVertex.treeDist`
- `SimpleGraph.connected_perfectRAryTree`, `SimpleGraph.isAcyclic_perfectRAryTree`,
  `SimpleGraph.isTree_perfectRAryTree`, `SimpleGraph.card_edgeFinset_perfectRAryTree`,
  `SimpleGraph.card_edgeFinset_perfectRAryTree_eq_mul_div`,
  `SimpleGraph.card_edgeFinset_perfectRAryTree_one`
- `SimpleGraph.edist_perfectRAryTree`, `SimpleGraph.dist_perfectRAryTree`,
  `SimpleGraph.diam_perfectRAryTree`, `SimpleGraph.diam_perfectRAryTree_one`
- `SimpleGraph.perfectRAryTreeOneIsoPathGraph`,
  `SimpleGraph.perfectRAryTreeTwoIsoPerfectBinaryTree`
- `SimpleGraph.perfectRArySubtreeSet`, `SimpleGraph.perfectRArySubtreeEquiv`,
  `SimpleGraph.perfectRArySubtreeIso`, `SimpleGraph.edist_induce_perfectRArySubtreeSet`,
  `SimpleGraph.dist_induce_perfectRArySubtreeSet`
- `SimpleGraph.perfectRAryTreeDisconnectingSet`,
  `SimpleGraph.card_perfectRAryTreeDisconnectingSet`,
  `SimpleGraph.card_perfectRAryTreeDisconnectingSet_one`,
  `SimpleGraph.le_levelIdx_of_mem_perfectRAryTreeDisconnectingSet`,
  `SimpleGraph.disjoint_perfectRArySubtreeSet_of_mem_disconnectingSet`,
  `SimpleGraph.edist_lt_of_induce_compl_disconnectingSet`,
  `SimpleGraph.dist_lt_of_induce_compl_disconnectingSet`

## Source correspondence

Corresponds to `Shank-Buzzard-May2021.tex` (`arXiv:2111.04262v1`),
Section 3.5 ("Perfect $r$-ary Trees", lines 243–327):
- Enumeration of $T_{r, l} = (V, E)$ by levels $1 \le i \le l + 1$ and positions
  $1 \le j \le r^{(l + 1) - i}$ (lines 246–255): `SimpleGraph.PerfectRAryTreeVertex`,
  `SimpleGraph.perfectRAryTree`, `SimpleGraph.card_perfectRAryTreeVertex`,
  `SimpleGraph.card_edgeFinset_perfectRAryTree`.
- Induced height-$h$ descendant subtree $T_{v_{i, j}}^h \cong T_{r, h}$ for $i > h$ (line 262):
  `SimpleGraph.perfectRArySubtreeSet`, `SimpleGraph.perfectRArySubtreeIso`,
  `SimpleGraph.edist_induce_perfectRArySubtreeSet`.
- `\label{cardvprimevertex}` (Lemma 3.1, lines 267–284):
  `SimpleGraph.perfectRAryTreeDisconnectingSet`,
  `SimpleGraph.card_perfectRAryTreeDisconnectingSet`,
  `SimpleGraph.card_perfectRAryTreeDisconnectingSet_one`.
- Tree metric, diameter $2l$ for $r \ge 2$, pairwise subtree disjointness, and component diameter
  bound in $T_{r, l} - V'$ for `\label{VertexTrees}` (lines 288–327):
  `SimpleGraph.diam_perfectRAryTree`,
  `SimpleGraph.disjoint_perfectRArySubtreeSet_of_mem_disconnectingSet`,
  `SimpleGraph.dist_lt_of_induce_compl_disconnectingSet`.

## Formalization notes

In Section 3.5 of `arXiv:2111.04262v1`:
1. The closed-form geometric-series quotients dividing by $r - 1$ (line 246) and by
   $r^{\lceil k / 2 \rceil + 1} - 1$ (`\label{cardvprimevertex}`, line 271; `\label{VertexTrees}`,
   line 294), together with the identity $\mathrm{diam}(T_{r, a}) = 2a$ invoked on line 302, require
   branching factor $r \ge 2$. At $r = 1$, $T_{1, l}$ is isomorphic to the path graph $P_{l + 1}$
   (`SimpleGraph.perfectRAryTreeOneIsoPathGraph`), which has $l + 1$ vertices, diameter $l$ rather
   than $2l$ (`SimpleGraph.diam_perfectRAryTree_one`), and $\lvert V' \rvert =
   \lfloor (l + 1) / (\lceil k / 2 \rceil + 1) \rfloor$
   (`SimpleGraph.card_perfectRAryTreeDisconnectingSet_one`).
2. On line 246, the background remark writes the edge count of $T_{r, l}$ as
   $\frac{r(r^{l + 1} - 1)}{r - 1} - r$, which simplifies to
   $r\left(\frac{r^{l + 1} - 1}{r - 1} - 1\right) = r \lvert E(T_{r, l}) \rvert$ and exceeds the
   actual edge count by a factor of $r$ whenever $r \ge 2$ and $l \ge 1$
   (`SimpleGraph.mul_card_edgeFinset_perfectRAryTree`,
   `SimpleGraph.card_edgeFinset_perfectRAryTree_ne_paper_formula`). The exact edge count for
   $r \ge 2$ is $\frac{r^{l + 1} - 1}{r - 1} - 1 = \frac{r(r^l - 1)}{r - 1}$
   (`SimpleGraph.card_edgeFinset_perfectRAryTree`,
   `SimpleGraph.card_edgeFinset_perfectRAryTree_eq_mul_div`).
-/

@[expose] public section

namespace Papers.arxiv_2111_04262

open SimpleGraph

/-! ## Vertex Type and Finite Enumeration -/

/-- Vertices of the perfect $r$-ary tree $T_{r, l}$ of height $l \in \mathbb{N}$, indexed by
`0`-based level `levelIdx : Fin (l + 1)` (leaves at `0`, root at `Fin.last l`) and horizontal
position `pos : Fin (r ^ (l - levelIdx.val))`. -/
@[ext]
structure PerfectRAryTreeVertex (r l : ℕ) where
  /-- Zero-based level index `0, …, l`, corresponding to `1`-indexed level `levelIdx.val + 1`. -/
  levelIdx : Fin (l + 1)
  /-- Zero-based horizontal position `0, …, r ^ (l - levelIdx.val) - 1` within the level. -/
  pos : Fin (r ^ (l - levelIdx.val))
  deriving DecidableEq

namespace PerfectRAryTreeVertex

/-- Extensionality of `PerfectRAryTreeVertex` by natural-valued `levelIdx` and `pos` coordinates. -/
theorem ext_val {r l : ℕ} {u v : PerfectRAryTreeVertex r l}
    (hl : u.levelIdx.val = v.levelIdx.val) (hp : u.pos.val = v.pos.val) : u = v := by
  cases u with | mk ul up =>
  cases v with | mk vl vp =>
  have hl' : ul = vl := Fin.ext hl
  subst hl'
  exact congrArg (PerfectRAryTreeVertex.mk ul) (Fin.ext hp)

/-- One-indexed level `i ∈ {1, …, l + 1}` of a vertex in $T_{r, l}$, with leaves on level `1` and
the root on level `l + 1`. -/
def level {r l : ℕ} (v : PerfectRAryTreeVertex r l) : ℕ := v.levelIdx.val + 1

theorem level_def {r l : ℕ} (v : PerfectRAryTreeVertex r l) : v.level = v.levelIdx.val + 1 := rfl

@[simp, grind =] theorem level_mk {r l : ℕ} (lvl : Fin (l + 1)) (pos : Fin (r ^ (l - lvl.val))) :
    (PerfectRAryTreeVertex.mk lvl pos).level = lvl.val + 1 := rfl

/-- Depth (distance from the root) `l - v.levelIdx.val` of a vertex in $T_{r, l}$. -/
def depth {r l : ℕ} (v : PerfectRAryTreeVertex r l) : ℕ := l - v.levelIdx.val

theorem depth_def {r l : ℕ} (v : PerfectRAryTreeVertex r l) : v.depth = l - v.levelIdx.val := rfl

@[simp, grind =] theorem depth_mk {r l : ℕ} (lvl : Fin (l + 1)) (pos : Fin (r ^ (l - lvl.val))) :
    (PerfectRAryTreeVertex.mk lvl pos).depth = l - lvl.val := rfl

/-- Every vertex in $T_{r, l}$ has depth at most $l$. -/
theorem depth_le {r l : ℕ} (v : PerfectRAryTreeVertex r l) : v.depth ≤ l :=
  Nat.sub_le l v.levelIdx.val

/-- The root vertex of $T_{r, l}$, located at `levelIdx = Fin.last l` and `pos = 0`. -/
def root (r l : ℕ) : PerfectRAryTreeVertex r l := ⟨Fin.last l, ⟨0, by simp⟩⟩

theorem root_def (r l : ℕ) : root r l = ⟨Fin.last l, ⟨0, by simp⟩⟩ := rfl

@[simp, grind =] theorem root_levelIdx (r l : ℕ) : (root r l).levelIdx = Fin.last l := rfl
@[simp, grind =] theorem root_levelIdx_val (r l : ℕ) : (root r l).levelIdx.val = l := rfl
@[simp, grind =] theorem root_pos_val (r l : ℕ) : (root r l).pos.val = 0 := rfl
@[simp, grind =] theorem root_level (r l : ℕ) : (root r l).level = l + 1 := rfl
@[simp, grind =] theorem root_depth (r l : ℕ) : (root r l).depth = 0 := Nat.sub_self l

/-- A vertex of $T_{r, l}$ equals `root r l` if and only if its zero-based level index is `l`. -/
@[simp] theorem eq_root_iff {r l : ℕ} {v : PerfectRAryTreeVertex r l} :
    v = root r l ↔ v.levelIdx.val = l := by
  refine ⟨fun h ↦ by rw [h, root_levelIdx_val], fun hl ↦ ext_val hl ?_⟩
  have hp : v.pos.val < 1 := lt_of_lt_of_eq v.pos.isLt (by rw [hl, Nat.sub_self, pow_zero])
  simp only [root_pos_val]; omega

/-- For any existing vertex `u` of $T_{r, l}$ and `d ≤ l - u.levelIdx.val`, `0 < r ^ d`. -/
theorem pow_pos_of_le_depth {r l : ℕ} (u : PerfectRAryTreeVertex r l)
    {d : ℕ} (hd : d ≤ l - u.levelIdx.val) : 0 < r ^ d := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos (l - u.levelIdx.val) with h0 | hpos
    · obtain rfl : d = 0 := by omega
      simp
    · exact (Nat.not_lt_zero _ (lt_of_lt_of_eq u.pos.isLt (zero_pow hpos.ne'))).elim
  · exact Nat.pow_pos hr

end PerfectRAryTreeVertex

/-- Canonical `Inhabited` instance on `PerfectRAryTreeVertex r l` with default `root r l`. -/
instance instInhabitedPerfectRAryTreeVertex (r l : ℕ) : Inhabited (PerfectRAryTreeVertex r l) :=
  ⟨.root r l⟩

/-- Canonical equivalence between `PerfectRAryTreeVertex r l` and the dependent pair of its level
index and horizontal position. -/
def perfectRAryTreeVertexSigmaEquiv (r l : ℕ) :
    PerfectRAryTreeVertex r l ≃ Sigma fun lvl : Fin (l + 1) ↦ Fin (r ^ (l - lvl.val)) where
  toFun v := ⟨v.levelIdx, v.pos⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem perfectRAryTreeVertexSigmaEquiv_apply (r l : ℕ)
    (v : PerfectRAryTreeVertex r l) :
    perfectRAryTreeVertexSigmaEquiv r l v = ⟨v.levelIdx, v.pos⟩ := rfl

@[simp, grind =] theorem perfectRAryTreeVertexSigmaEquiv_symm_apply (r l : ℕ)
    (p : Sigma fun lvl : Fin (l + 1) ↦ Fin (r ^ (l - lvl.val))) :
    (perfectRAryTreeVertexSigmaEquiv r l).symm p = ⟨p.1, p.2⟩ := rfl

/-- Canonical `Fintype` instance on `PerfectRAryTreeVertex r l`. -/
instance instFintypePerfectRAryTreeVertex (r l : ℕ) : Fintype (PerfectRAryTreeVertex r l) :=
  Fintype.ofEquiv _ (perfectRAryTreeVertexSigmaEquiv r l).symm

private theorem card_perfectRAryTreeVertex_eq_sum (r l : ℕ) :
    Fintype.card (PerfectRAryTreeVertex r l) = ∑ i ∈ Finset.range (l + 1), r ^ i := by
  rw [Fintype.card_congr (perfectRAryTreeVertexSigmaEquiv r l), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  refine Finset.sum_bij (fun (x : Fin (l + 1)) _ ↦ l - x.val)
    (fun x _ ↦ Finset.mem_range.mpr (by omega))
    (fun x _ y _ h ↦ Fin.ext (by have := x.isLt; have := y.isLt; omega))
    (fun i hi ↦ ⟨⟨l - i, by rw [Finset.mem_range] at hi; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_range] at hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private theorem geom_sum_mul_pred {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) * (r - 1) = r ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ, Nat.mul_sub_left_distrib, mul_one]
    have : 1 ≤ r ^ n := Nat.one_le_pow n r hr
    have : r ^ n ≤ r ^ n * r := Nat.le_mul_of_pos_right _ hr
    omega

/-- For $r \ge 2$, the perfect $r$-ary tree $T_{r, l}$ of height $l$ has
$\frac{r^{l + 1} - 1}{r - 1}$ vertices. -/
theorem card_perfectRAryTreeVertex {r : ℕ} (hr : 2 ≤ r) (l : ℕ) :
    Fintype.card (PerfectRAryTreeVertex r l) = (r ^ (l + 1) - 1) / (r - 1) := by
  rw [card_perfectRAryTreeVertex_eq_sum, ← geom_sum_mul_pred (by omega) (l + 1),
    Nat.mul_div_cancel _ (by omega : 0 < r - 1)]

/-- At branching factor $r = 1$, $T_{1, l}$ has exactly $l + 1$ vertices. -/
theorem card_perfectRAryTreeVertex_one (l : ℕ) :
    Fintype.card (PerfectRAryTreeVertex 1 l) = l + 1 := by
  simp [card_perfectRAryTreeVertex_eq_sum]

/-! ## Perfect $r$-ary Tree `SimpleGraph` and Ancestor Navigation -/

/-- The perfect $r$-ary tree $T_{r, l}$ of height $l$ as a simple graph on
`PerfectRAryTreeVertex r l`, where `u` and `v` are adjacent iff one lies one level above the other
and its horizontal position equals the child's horizontal position divided by `r`. -/
def perfectRAryTree (r l : ℕ) : SimpleGraph (PerfectRAryTreeVertex r l) where
  Adj u v :=
    (u.levelIdx.val = v.levelIdx.val + 1 ∧ v.pos.val / r = u.pos.val) ∨
    (v.levelIdx.val = u.levelIdx.val + 1 ∧ u.pos.val / r = v.pos.val)
  symm := ⟨fun _ _ huv ↦ huv.symm⟩
  loopless := ⟨fun _ hu ↦ by rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

theorem perfectRAryTree_def (r l : ℕ) :
    perfectRAryTree r l =
      { Adj := fun u v ↦
          (u.levelIdx.val = v.levelIdx.val + 1 ∧ v.pos.val / r = u.pos.val) ∨
          (v.levelIdx.val = u.levelIdx.val + 1 ∧ u.pos.val / r = v.pos.val)
        symm := ⟨fun _ _ huv ↦ huv.symm⟩
        loopless := ⟨fun _ hu ↦ by rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩ } := rfl

@[simp, grind =]
theorem perfectRAryTree_adj {r l : ℕ} {u v : PerfectRAryTreeVertex r l} :
    (perfectRAryTree r l).Adj u v ↔
      (u.levelIdx.val = v.levelIdx.val + 1 ∧ v.pos.val / r = u.pos.val) ∨
      (v.levelIdx.val = u.levelIdx.val + 1 ∧ u.pos.val / r = v.pos.val) :=
  Iff.rfl

/-- Computable decidability of adjacency in `perfectRAryTree r l`. -/
instance instDecidableRelPerfectRAryTreeAdj (r l : ℕ) :
    DecidableRel (perfectRAryTree r l).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.levelIdx.val = v.levelIdx.val + 1 ∧ v.pos.val / r = u.pos.val) ∨
     (v.levelIdx.val = u.levelIdx.val + 1 ∧ u.pos.val / r = v.pos.val)))

/-- For $r \ge 1$, the child-position condition `m / r = j` is equivalent to the interval bound
`j * r ≤ m ∧ m < (j + 1) * r` (matching `(j - 1)r + 1 ≤ m ≤ jr` in `1`-indexed coordinates). -/
theorem div_eq_iff_mul_le_and_lt {r m j : ℕ} (hr : 1 ≤ r) :
    m / r = j ↔ j * r ≤ m ∧ m < (j + 1) * r := by
  have := Nat.le_div_iff_mul_le (x := j) (y := m) hr
  have := Nat.div_lt_iff_lt_mul (x := m) (y := j + 1) hr
  omega

namespace PerfectRAryTreeVertex

/-- Dividing a vertex's horizontal position by `r ^ s` stays within the position bound of level
`u.levelIdx.val + s`. -/
theorem div_pow_lt {r l : ℕ} (u : PerfectRAryTreeVertex r l) {s : ℕ}
    (hs : u.levelIdx.val + s ≤ l) :
    u.pos.val / r ^ s < r ^ (l - (u.levelIdx.val + s)) := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos_of_le_depth u (by omega)), ← pow_add]
  exact lt_of_lt_of_eq u.pos.isLt (by congr 1; omega)

/-- The ancestor of `u` obtained by taking `s` steps toward the root of $T_{r, l}$, clamping at
`root r l` when `l < u.levelIdx.val + s`. -/
def ancestor {r l : ℕ} (u : PerfectRAryTreeVertex r l) (s : ℕ) : PerfectRAryTreeVertex r l :=
  if hs : u.levelIdx.val + s ≤ l then
    ⟨⟨u.levelIdx.val + s, by omega⟩, ⟨u.pos.val / r ^ s, u.div_pow_lt hs⟩⟩
  else
    root r l

theorem ancestor_def {r l : ℕ} (u : PerfectRAryTreeVertex r l) (s : ℕ) :
    u.ancestor s =
      if hs : u.levelIdx.val + s ≤ l then
        ⟨⟨u.levelIdx.val + s, by omega⟩, ⟨u.pos.val / r ^ s, u.div_pow_lt hs⟩⟩
      else
        root r l := rfl

@[simp, grind =]
theorem ancestor_zero {r l : ℕ} (u : PerfectRAryTreeVertex r l) : u.ancestor 0 = u := by
  have hs : u.levelIdx.val + 0 ≤ l := by have := u.levelIdx.isLt; omega
  simp only [ancestor_def, hs, ↓reduceDIte]
  exact ext_val (by simp) (by simp)

@[simp, grind =]
theorem root_ancestor {r l : ℕ} (s : ℕ) : (root r l).ancestor s = root r l := by
  rw [ancestor_def]
  split_ifs with hs
  · obtain rfl : s = 0 := by simp at hs; omega
    exact ext_val (by simp) (by simp)
  · rfl

/-- Level index of `u.ancestor s` when `u.levelIdx.val + s ≤ l`. -/
theorem ancestor_levelIdx_val_of_le {r l : ℕ} {u : PerfectRAryTreeVertex r l} {s : ℕ}
    (hs : u.levelIdx.val + s ≤ l) : (u.ancestor s).levelIdx.val = u.levelIdx.val + s := by
  simp only [ancestor_def, hs, ↓reduceDIte]

/-- Horizontal position of `u.ancestor s` when `u.levelIdx.val + s ≤ l`. -/
theorem ancestor_pos_val_of_le {r l : ℕ} {u : PerfectRAryTreeVertex r l} {s : ℕ}
    (hs : u.levelIdx.val + s ≤ l) : (u.ancestor s).pos.val = u.pos.val / r ^ s := by
  have heq : u.ancestor s =
      ⟨⟨u.levelIdx.val + s, by omega⟩, ⟨u.pos.val / r ^ s, u.div_pow_lt hs⟩⟩ := by
    simp only [ancestor_def, hs, ↓reduceDIte]
  rw [heq]

/-- Once `l ≤ u.levelIdx.val + s`, `u.ancestor s` equals `root r l`. -/
theorem ancestor_eq_root_of_le {r l : ℕ} {u : PerfectRAryTreeVertex r l} {s : ℕ}
    (hs : l ≤ u.levelIdx.val + s) : u.ancestor s = root r l := by
  rw [ancestor_def]; split_ifs with hle
  · exact eq_root_iff.mpr (by dsimp; omega)
  · rfl

@[simp, grind =] theorem ancestor_depth {r l : ℕ} (u : PerfectRAryTreeVertex r l) :
    u.ancestor (l - u.levelIdx.val) = root r l :=
  ancestor_eq_root_of_le (by omega)

/-- Stepping upward `s` steps and then `t` steps equals stepping upward `s + t` steps. -/
@[simp, grind =]
theorem ancestor_ancestor {r l : ℕ} (u : PerfectRAryTreeVertex r l) (s t : ℕ) :
    (u.ancestor s).ancestor t = u.ancestor (s + t) := by
  by_cases hst : u.levelIdx.val + (s + t) ≤ l
  · have hs : u.levelIdx.val + s ≤ l := by omega
    have ht : (u.ancestor s).levelIdx.val + t ≤ l := by
      rw [ancestor_levelIdx_val_of_le hs]; omega
    exact ext_val
      (by rw [ancestor_levelIdx_val_of_le ht, ancestor_levelIdx_val_of_le hs,
            ancestor_levelIdx_val_of_le hst, add_assoc])
      (by rw [ancestor_pos_val_of_le ht, ancestor_pos_val_of_le hs,
            ancestor_pos_val_of_le hst, Nat.div_div_eq_div_mul, ← pow_add])
  · rw [ancestor_eq_root_of_le (by omega : l ≤ u.levelIdx.val + (s + t))]
    by_cases hs : u.levelIdx.val + s ≤ l
    · exact ancestor_eq_root_of_le (by rw [ancestor_levelIdx_val_of_le hs]; omega)
    · rw [ancestor_eq_root_of_le (by omega : l ≤ u.levelIdx.val + s), root_ancestor]

/-- Every vertex below the root is adjacent to its immediate parent `u.ancestor 1`. -/
theorem adj_ancestor_one {r l : ℕ} {u : PerfectRAryTreeVertex r l} (hu : u.levelIdx.val < l) :
    (perfectRAryTree r l).Adj u (u.ancestor 1) :=
  Or.inr ⟨ancestor_levelIdx_val_of_le hu, by rw [ancestor_pos_val_of_le hu, pow_one]⟩

/-- Characterization of adjacency in `perfectRAryTree r l` via `ancestor 1`. -/
theorem adj_iff_ancestor_one {r l : ℕ} {u v : PerfectRAryTreeVertex r l} :
    (perfectRAryTree r l).Adj u v ↔
      (v.levelIdx.val + 1 = u.levelIdx.val ∧ v.ancestor 1 = u) ∨
      (u.levelIdx.val + 1 = v.levelIdx.val ∧ u.ancestor 1 = v) := by
  rw [perfectRAryTree_adj]
  constructor
  · rintro (⟨hl, hp⟩ | ⟨hl, hp⟩)
    · have hv : v.levelIdx.val + 1 ≤ l := by have := u.levelIdx.isLt; omega
      exact Or.inl ⟨hl.symm, ext_val (by rw [ancestor_levelIdx_val_of_le hv]; omega)
        (by rw [ancestor_pos_val_of_le hv, pow_one, hp])⟩
    · have hu : u.levelIdx.val + 1 ≤ l := by have := v.levelIdx.isLt; omega
      exact Or.inr ⟨hl.symm, ext_val (by rw [ancestor_levelIdx_val_of_le hu]; omega)
        (by rw [ancestor_pos_val_of_le hu, pow_one, hp])⟩
  · rintro (⟨hl, rfl⟩ | ⟨hl, rfl⟩)
    · have hv : v.levelIdx.val + 1 ≤ l := by have := (v.ancestor 1).levelIdx.isLt; omega
      exact Or.inl ⟨hl.symm, by rw [ancestor_pos_val_of_le hv, pow_one]⟩
    · have hu : u.levelIdx.val + 1 ≤ l := by have := (u.ancestor 1).levelIdx.isLt; omega
      exact Or.inr ⟨hl.symm, by rw [ancestor_pos_val_of_le hu, pow_one]⟩

/-- Existence of a common ancestor level (at most `l`) for any two vertices in $T_{r, l}$. -/
theorem exists_common_ancestor_level {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    ∃ L, max u.levelIdx.val v.levelIdx.val ≤ L ∧ L ≤ l ∧
      u.ancestor (L - u.levelIdx.val) = v.ancestor (L - v.levelIdx.val) :=
  ⟨l, by have := u.levelIdx.isLt; have := v.levelIdx.isLt; omega, le_rfl,
    by rw [ancestor_depth, ancestor_depth]⟩

/-- Zero-based level index of the lowest common ancestor of `u` and `v` in $T_{r, l}$. -/
def lcaLevel {r l : ℕ} (u v : PerfectRAryTreeVertex r l) : ℕ :=
  Nat.find (exists_common_ancestor_level u v)

/-- The lowest common ancestor level is at least `max u.levelIdx.val v.levelIdx.val`. -/
theorem max_levelIdx_le_lcaLevel {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    max u.levelIdx.val v.levelIdx.val ≤ u.lcaLevel v := by
  rw [lcaLevel]; exact (Nat.find_spec (exists_common_ancestor_level u v)).1

/-- The lowest common ancestor level is at least `u.levelIdx.val`. -/
theorem left_levelIdx_le_lcaLevel {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    u.levelIdx.val ≤ u.lcaLevel v :=
  le_trans (le_max_left _ _) (max_levelIdx_le_lcaLevel u v)

/-- The lowest common ancestor level is at least `v.levelIdx.val`. -/
theorem right_levelIdx_le_lcaLevel {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    v.levelIdx.val ≤ u.lcaLevel v :=
  le_trans (le_max_right _ _) (max_levelIdx_le_lcaLevel u v)

/-- The lowest common ancestor level is at most `l`. -/
theorem lcaLevel_le {r l : ℕ} (u v : PerfectRAryTreeVertex r l) : u.lcaLevel v ≤ l := by
  rw [lcaLevel]; exact (Nat.find_spec (exists_common_ancestor_level u v)).2.1

/-- Ascending from `u` and from `v` to `u.lcaLevel v` reaches the same vertex. -/
theorem ancestor_lcaLevel_eq {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    u.ancestor (u.lcaLevel v - u.levelIdx.val) = v.ancestor (u.lcaLevel v - v.levelIdx.val) := by
  rw [lcaLevel]; exact (Nat.find_spec (exists_common_ancestor_level u v)).2.2

/-- Minimality of `u.lcaLevel v` among common ancestor levels of `u` and `v`. -/
theorem lcaLevel_le_of_common_ancestor {r l : ℕ} {u v : PerfectRAryTreeVertex r l} {L : ℕ}
    (hmax : max u.levelIdx.val v.levelIdx.val ≤ L) (hL : L ≤ l)
    (heq : u.ancestor (L - u.levelIdx.val) = v.ancestor (L - v.levelIdx.val)) :
    u.lcaLevel v ≤ L := by
  rw [lcaLevel]; exact Nat.find_min' (exists_common_ancestor_level u v) ⟨hmax, hL, heq⟩

@[simp, grind =] theorem lcaLevel_self {r l : ℕ} (u : PerfectRAryTreeVertex r l) :
    u.lcaLevel u = u.levelIdx.val :=
  le_antisymm
    (lcaLevel_le_of_common_ancestor (by simp) (by have := u.levelIdx.isLt; omega) (by simp))
    (left_levelIdx_le_lcaLevel u u)

/-- Symmetry of `lcaLevel`. -/
theorem lcaLevel_comm {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    u.lcaLevel v = v.lcaLevel u :=
  le_antisymm
    (lcaLevel_le_of_common_ancestor (by rw [max_comm]; exact max_levelIdx_le_lcaLevel v u)
      (lcaLevel_le v u) (ancestor_lcaLevel_eq v u).symm)
    (lcaLevel_le_of_common_ancestor (by rw [max_comm]; exact max_levelIdx_le_lcaLevel u v)
      (lcaLevel_le u v) (ancestor_lcaLevel_eq u v).symm)

/-- Lowest common ancestor of `u` and `v` in $T_{r, l}$. -/
def lca {r l : ℕ} (u v : PerfectRAryTreeVertex r l) : PerfectRAryTreeVertex r l :=
  u.ancestor (u.lcaLevel v - u.levelIdx.val)

theorem lca_def {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    u.lca v = u.ancestor (u.lcaLevel v - u.levelIdx.val) := rfl

/-- Combinatorial tree distance between `u` and `v` in $T_{r, l}$ via their lowest common
ancestor. -/
def treeDist {r l : ℕ} (u v : PerfectRAryTreeVertex r l) : ℕ :=
  (u.lcaLevel v - u.levelIdx.val) + (u.lcaLevel v - v.levelIdx.val)

theorem treeDist_def {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    u.treeDist v = (u.lcaLevel v - u.levelIdx.val) + (u.lcaLevel v - v.levelIdx.val) := rfl

@[simp, grind =] theorem treeDist_self {r l : ℕ} (u : PerfectRAryTreeVertex r l) :
    u.treeDist u = 0 := by simp [treeDist_def]

/-- Symmetry of `treeDist`. -/
theorem treeDist_comm {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    u.treeDist v = v.treeDist u := by
  rw [treeDist_def, treeDist_def, lcaLevel_comm u v, add_comm]

/-- Any two vertices in $T_{r, l}$ have combinatorial tree distance at most $2l$. -/
theorem treeDist_le_two_mul {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    u.treeDist v ≤ 2 * l := by
  have := lcaLevel_le u v; rw [treeDist_def]; omega

end PerfectRAryTreeVertex

/-! ## Canonical Walks, Tree Structure, Edge Count, Metric, and Diameter -/

/-- Canonical upward walk of length `s` from `u` to `u.ancestor s` when `u.levelIdx.val + s ≤ l`. -/
def walkToAncestor {r l : ℕ} (u : PerfectRAryTreeVertex r l) :
    (s : ℕ) → (hs : u.levelIdx.val + s ≤ l) → (perfectRAryTree r l).Walk u (u.ancestor s)
  | 0, _ => Walk.nil.copy rfl (PerfectRAryTreeVertex.ancestor_zero u).symm
  | s + 1, hs =>
    have hlt : u.levelIdx.val < l := by omega
    have hs' : (u.ancestor 1).levelIdx.val + s ≤ l := by
      rw [u.ancestor_levelIdx_val_of_le hlt]; omega
    (Walk.cons (u.adj_ancestor_one hlt) (walkToAncestor (u.ancestor 1) s hs')).copy
      rfl (by rw [u.ancestor_ancestor 1 s, add_comm])

@[simp, grind =] theorem walkToAncestor_length {r l : ℕ} (u : PerfectRAryTreeVertex r l)
    (s : ℕ) (hs : u.levelIdx.val + s ≤ l) : (walkToAncestor u s hs).length = s := by
  induction s generalizing u with
  | zero => simp [walkToAncestor]
  | succ s ih => simp [walkToAncestor, ih]

private theorem mem_support_walkToAncestor_iff {r l : ℕ} (u : PerfectRAryTreeVertex r l)
    (s : ℕ) (hs : u.levelIdx.val + s ≤ l) (z : PerfectRAryTreeVertex r l) :
    z ∈ (walkToAncestor u s hs).support ↔ ∃ i, i ≤ s ∧ z = u.ancestor i := by
  induction s generalizing u with
  | zero => simp [walkToAncestor]
  | succ s ih =>
    simp only [walkToAncestor, Walk.support_copy, Walk.support_cons, List.mem_cons, ih]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, Nat.zero_le _, (PerfectRAryTreeVertex.ancestor_zero z).symm⟩
      · exact ⟨i + 1, Nat.succ_le_succ hi, by rw [u.ancestor_ancestor 1 i, add_comm]⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl (PerfectRAryTreeVertex.ancestor_zero u)
      | succ i => exact Or.inr ⟨i, by omega, by rw [u.ancestor_ancestor 1 i, add_comm]⟩

private theorem isPath_walkToAncestor {r l : ℕ} (u : PerfectRAryTreeVertex r l)
    (s : ℕ) (hs : u.levelIdx.val + s ≤ l) : (walkToAncestor u s hs).IsPath := by
  induction s generalizing u with
  | zero => simp [walkToAncestor]
  | succ s ih =>
    simp only [walkToAncestor, Walk.isPath_copy, Walk.cons_isPath_iff]
    refine ⟨ih _ _, fun hmem ↦ ?_⟩
    obtain ⟨i, _, heq⟩ := (mem_support_walkToAncestor_iff _ _ _ _).mp hmem
    have h1 := congrArg (fun x ↦ x.levelIdx.val) heq
    rw [PerfectRAryTreeVertex.ancestor_ancestor,
      PerfectRAryTreeVertex.ancestor_levelIdx_val_of_le (by omega : u.levelIdx.val + (1 + i) ≤ l)]
      at h1
    omega

/-- Canonical path in `perfectRAryTree r l` from `u` to `v` ascending to `u.lca v` and descending
to `v`. -/
def treeWalk {r l : ℕ} (u v : PerfectRAryTreeVertex r l) : (perfectRAryTree r l).Walk u v :=
  have hu : u.levelIdx.val + (u.lcaLevel v - u.levelIdx.val) ≤ l := by
    have := u.left_levelIdx_le_lcaLevel v; have := u.lcaLevel_le v; omega
  have hv : v.levelIdx.val + (u.lcaLevel v - v.levelIdx.val) ≤ l := by
    have := u.right_levelIdx_le_lcaLevel v; have := u.lcaLevel_le v; omega
  (walkToAncestor u (u.lcaLevel v - u.levelIdx.val) hu).append
    ((walkToAncestor v (u.lcaLevel v - v.levelIdx.val) hv).reverse.copy
      (u.ancestor_lcaLevel_eq v).symm rfl)

@[simp, grind =] theorem treeWalk_length {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    (treeWalk u v).length = u.treeDist v := by
  simp [treeWalk, PerfectRAryTreeVertex.treeDist_def]

theorem mem_support_treeWalk_iff {r l : ℕ} {u v z : PerfectRAryTreeVertex r l} :
    z ∈ (treeWalk u v).support ↔
      (∃ i, i ≤ u.lcaLevel v - u.levelIdx.val ∧ z = u.ancestor i) ∨
      (∃ j, j ≤ u.lcaLevel v - v.levelIdx.val ∧ z = v.ancestor j) := by
  rw [treeWalk, Walk.mem_support_append_iff]; simp [mem_support_walkToAncestor_iff]

/-- The canonical walk `treeWalk u v` is a simple path in `perfectRAryTree r l`. -/
theorem isPath_treeWalk {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    (treeWalk u v).IsPath := by
  have hu : u.levelIdx.val + (u.lcaLevel v - u.levelIdx.val) ≤ l := by
    have := u.left_levelIdx_le_lcaLevel v; have := u.lcaLevel_le v; omega
  have hv : v.levelIdx.val + (u.lcaLevel v - v.levelIdx.val) ≤ l := by
    have := u.right_levelIdx_le_lcaLevel v; have := u.lcaLevel_le v; omega
  let p₁ := walkToAncestor u (u.lcaLevel v - u.levelIdx.val) hu
  let p₂ := (walkToAncestor v (u.lcaLevel v - v.levelIdx.val) hv).reverse.copy
    (u.ancestor_lcaLevel_eq v).symm rfl
  change (p₁.append p₂).IsPath
  have hp₁ : p₁.IsPath := isPath_walkToAncestor _ _ _
  have hp₂ : p₂.IsPath := by
    simp only [p₂, Walk.isPath_copy, Walk.isPath_reverse_iff]; exact isPath_walkToAncestor _ _ _
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := (mem_support_walkToAncestor_iff _ _ _ _).mp hz₁
  have hp₂_eq : p₂.support =
      (walkToAncestor v (u.lcaLevel v - v.levelIdx.val) hv).support.reverse := by simp [p₂]
  have hlen : (walkToAncestor v (u.lcaLevel v - v.levelIdx.val) hv).support =
      (walkToAncestor v (u.lcaLevel v - v.levelIdx.val) hv).support.dropLast ++
        [v.ancestor (u.lcaLevel v - v.levelIdx.val)] := by
    have hne := Walk.support_ne_nil (walkToAncestor v (u.lcaLevel v - v.levelIdx.val) hv)
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    simp [Walk.getLast_support]
  rw [hp₂_eq, hlen, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.tail_cons, List.mem_reverse] at hz₂
  obtain ⟨j, hj, heq⟩ :=
    (mem_support_walkToAncestor_iff _ _ _ _).mp (List.mem_of_mem_dropLast hz₂)
  have hlvl := congrArg (fun x ↦ x.levelIdx.val) heq
  rw [u.ancestor_levelIdx_val_of_le (by omega), v.ancestor_levelIdx_val_of_le (by omega)] at hlvl
  have hmin : u.lcaLevel v ≤ u.levelIdx.val + i :=
    PerfectRAryTreeVertex.lcaLevel_le_of_common_ancestor (by omega) (by omega) (by
      rw [show u.levelIdx.val + i - u.levelIdx.val = i by omega,
        show u.levelIdx.val + i - v.levelIdx.val = j by omega, heq])
  obtain rfl : j = u.lcaLevel v - v.levelIdx.val := by omega
  rw [heq] at hz₂
  have hnd := (isPath_walkToAncestor v (u.lcaLevel v - v.levelIdx.val) hv).support_nodup
  rw [hlen, List.nodup_append'] at hnd
  exact hnd.2.2 hz₂ (List.mem_singleton_self _)

/-- The perfect $r$-ary tree $T_{r, l}$ is connected for all $r, l \in \mathbb{N}$. -/
theorem connected_perfectRAryTree (r l : ℕ) : (perfectRAryTree r l).Connected :=
  ⟨fun u v ↦ (treeWalk u v).reachable⟩

/-- The perfect $r$-ary tree $T_{r, l}$ is acyclic for all $r, l \in \mathbb{N}$. -/
theorem isAcyclic_perfectRAryTree (r l : ℕ) : (perfectRAryTree r l).IsAcyclic := by
  intro v c hc
  classical
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_fin, hw_min⟩ := c.support.toFinset.exists_min_image
    (fun x : PerfectRAryTreeVertex r l ↦ x.levelIdx.val) hne
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_fin
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have nbr_eq : ∀ {x}, x ∈ c'.support → (perfectRAryTree r l).Adj w x → x = w.ancestor 1 :=
    fun {x} hx hadj ↦ by
      have hmem : x ∈ c.support := by
        rcases List.mem_cons.mp (c'.cons_tail_support ▸ hx) with rfl | htail
        · exact hw
        · exact List.mem_of_mem_tail ((c.support_rotate w hw).perm.mem_iff.mp htail)
      have hge : w.levelIdx.val ≤ x.levelIdx.val := hw_min _ (List.mem_toFinset.mpr hmem)
      rcases PerfectRAryTreeVertex.adj_iff_ancestor_one.mp hadj with ⟨hl, _⟩ | ⟨_, heq⟩
      · omega
      · exact heq.symm
  exact hc'.snd_ne_penultimate
    ((nbr_eq (c'.getVert_mem_support 1) (c'.adj_snd hc'.not_nil)).trans
      (nbr_eq (c'.getVert_mem_support (c'.length - 1))
        (c'.adj_penultimate hc'.not_nil).symm).symm)

/-- The perfect $r$-ary tree $T_{r, l}$ is a tree for all $r, l \in \mathbb{N}$. -/
theorem isTree_perfectRAryTree (r l : ℕ) : (perfectRAryTree r l).IsTree :=
  ⟨connected_perfectRAryTree r l, isAcyclic_perfectRAryTree r l⟩

/-- Any path from `u` to `v` in `perfectRAryTree r l` coincides with `treeWalk u v`. -/
theorem eq_treeWalk_of_isPath {r l : ℕ} {u v : PerfectRAryTreeVertex r l}
    {p : (perfectRAryTree r l).Walk u v} (hp : p.IsPath) : p = treeWalk u v :=
  Subtype.mk.inj <| (isAcyclic_perfectRAryTree r l).subsingleton_path u v |>.elim
    ⟨p, hp⟩ ⟨treeWalk u v, isPath_treeWalk u v⟩

/-- Every walk from `u` to `v` in `perfectRAryTree r l` visits every vertex on `treeWalk u v`. -/
theorem support_treeWalk_subset_support {r l : ℕ} {u v : PerfectRAryTreeVertex r l}
    (q : (perfectRAryTree r l).Walk u v) : (treeWalk u v).support ⊆ q.support := by
  rw [← eq_treeWalk_of_isPath q.bypass_isPath]
  exact q.support_bypass_subset_support

/-- Extended shortest-path distance in `perfectRAryTree r l` equals `treeDist`. -/
theorem edist_perfectRAryTree {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    (perfectRAryTree r l).edist u v = u.treeDist v := by
  apply le_antisymm
  · simpa [treeWalk_length] using (treeWalk u v).edist_le
  · refine le_iInf fun q ↦ ?_
    have hlen : u.treeDist v ≤ q.length := by
      rw [← treeWalk_length u v, ← eq_treeWalk_of_isPath q.bypass_isPath]
      exact q.length_bypass_le_length
    exact_mod_cast hlen

/-- Natural-valued shortest-path distance in `perfectRAryTree r l` equals `treeDist`. -/
theorem dist_perfectRAryTree {r l : ℕ} (u v : PerfectRAryTreeVertex r l) :
    (perfectRAryTree r l).dist u v = u.treeDist v := by
  simp [SimpleGraph.dist, edist_perfectRAryTree]

/-- For $r \ge 2$, the perfect $r$-ary tree $T_{r, l}$ has
$\frac{r^{l + 1} - 1}{r - 1} - 1$ edges. -/
theorem card_edgeFinset_perfectRAryTree {r : ℕ} (hr : 2 ≤ r) (l : ℕ) :
    (perfectRAryTree r l).edgeFinset.card = (r ^ (l + 1) - 1) / (r - 1) - 1 := by
  have htree := (isTree_perfectRAryTree r l).card_edgeFinset
  rw [card_perfectRAryTreeVertex hr l] at htree; omega

/-- Equivalent closed form $\frac{r(r^l - 1)}{r - 1}$ for the edge count of $T_{r, l}$ when
$r \ge 2$. -/
theorem card_edgeFinset_perfectRAryTree_eq_mul_div {r : ℕ} (hr : 2 ≤ r) (l : ℕ) :
    (perfectRAryTree r l).edgeFinset.card = r * (r ^ l - 1) / (r - 1) := by
  rw [card_edgeFinset_perfectRAryTree hr l, ← geom_sum_mul_pred (by omega) (l + 1),
    ← geom_sum_mul_pred (by omega) l, Nat.mul_div_cancel _ (by omega : 0 < r - 1),
    ← mul_assoc, Nat.mul_div_cancel _ (by omega : 0 < r - 1), Finset.sum_range_succ',
    pow_zero, Finset.mul_sum]
  have hsum : ∑ x ∈ Finset.range l, r ^ (x + 1) = ∑ x ∈ Finset.range l, r * r ^ x :=
    Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _
  rw [hsum]; omega

/-- At branching factor $r = 1$, $T_{1, l}$ has $l$ edges. -/
theorem card_edgeFinset_perfectRAryTree_one (l : ℕ) :
    (perfectRAryTree 1 l).edgeFinset.card = l := by
  have htree := (isTree_perfectRAryTree 1 l).card_edgeFinset
  rw [card_perfectRAryTreeVertex_one l] at htree; omega

/-- For $r \ge 2$, the expression $\frac{r(r^{l + 1} - 1)}{r - 1} - r$ equals $r$ times the edge
count of $T_{r, l}$. -/
theorem mul_card_edgeFinset_perfectRAryTree {r : ℕ} (hr : 2 ≤ r) (l : ℕ) :
    r * (perfectRAryTree r l).edgeFinset.card = r * (r ^ (l + 1) - 1) / (r - 1) - r := by
  rw [card_edgeFinset_perfectRAryTree hr l, ← geom_sum_mul_pred (by omega) (l + 1),
    Nat.mul_div_cancel _ (by omega : 0 < r - 1), ← mul_assoc,
    Nat.mul_div_cancel _ (by omega : 0 < r - 1), Nat.mul_sub_left_distrib, mul_one]

/-- For $r \ge 2$ and $l \ge 1$, the actual edge count of $T_{r, l}$ is strictly smaller than (and
in particular unequal to) $\frac{r(r^{l + 1} - 1)}{r - 1} - r$. -/
theorem card_edgeFinset_perfectRAryTree_ne_paper_formula {r l : ℕ} (hr : 2 ≤ r) (hl : 1 ≤ l) :
    (perfectRAryTree r l).edgeFinset.card ≠ r * (r ^ (l + 1) - 1) / (r - 1) - r := by
  rw [← mul_card_edgeFinset_perfectRAryTree hr l]
  have hpos : 0 < (perfectRAryTree r l).edgeFinset.card := by
    rw [card_edgeFinset_perfectRAryTree_eq_mul_div hr l, ← geom_sum_mul_pred (by omega) l,
      ← mul_assoc, Nat.mul_div_cancel _ (by omega : 0 < r - 1)]
    exact Nat.mul_pos (by omega)
      (Finset.sum_pos (fun _ _ ↦ Nat.pow_pos (by omega)) ⟨0, Finset.mem_range.mpr hl⟩)
  have := Nat.mul_lt_mul_of_pos_right hr hpos
  omega

/-- For $r \ge 2$, the extended diameter of $T_{r, l}$ equals $2l$. -/
theorem ediam_perfectRAryTree {r : ℕ} (hr : 2 ≤ r) (l : ℕ) :
    (perfectRAryTree r l).ediam = ↑(2 * l) := by
  apply le_antisymm
  · rw [ediam_le_iff]; intro u v; rw [edist_perfectRAryTree]
    exact_mod_cast u.treeDist_le_two_mul v
  · cases l with
    | zero => simp
    | succ m =>
      let u₀ : PerfectRAryTreeVertex r (m + 1) :=
        ⟨⟨0, by omega⟩, ⟨0, by simpa using Nat.pow_pos (by omega : 0 < r)⟩⟩
      let u₁ : PerfectRAryTreeVertex r (m + 1) :=
        ⟨⟨0, by omega⟩, ⟨r ^ m, by
          simp only [Nat.sub_zero, pow_succ]
          have := Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos (by omega : 0 < r) : 0 < r ^ m)
          omega⟩⟩
      have hlca : u₀.lcaLevel u₁ = m + 1 := by
        apply le_antisymm (u₀.lcaLevel_le u₁)
        by_contra hlt
        have hle : u₀.lcaLevel u₁ ≤ m := by omega
        have hp := congrArg (fun x ↦ x.pos.val) (u₀.ancestor_lcaLevel_eq u₁)
        change (u₀.ancestor (u₀.lcaLevel u₁)).pos.val =
          (u₁.ancestor (u₀.lcaLevel u₁)).pos.val at hp
        rw [u₀.ancestor_pos_val_of_le (by change 0 + _ ≤ _; omega),
          u₁.ancestor_pos_val_of_le (by change 0 + _ ≤ _; omega)] at hp
        change 0 / r ^ u₀.lcaLevel u₁ = r ^ m / r ^ u₀.lcaLevel u₁ at hp
        have hpow : r ^ m = r ^ (m - u₀.lcaLevel u₁) * r ^ u₀.lcaLevel u₁ := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.zero_div, hpow, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))] at hp
        have := Nat.one_le_pow (m - u₀.lcaLevel u₁) r (by omega)
        omega
      have hdist : u₀.treeDist u₁ = 2 * (m + 1) := by
        rw [PerfectRAryTreeVertex.treeDist_def, hlca]
        change (m + 1 - 0) + (m + 1 - 0) = 2 * (m + 1); omega
      simpa [edist_perfectRAryTree, hdist] using
        (perfectRAryTree r (m + 1)).edist_le_ediam (u := u₀) (v := u₁)

/-- For $r \ge 2$, the diameter of $T_{r, l}$ equals $2l$. -/
theorem diam_perfectRAryTree {r : ℕ} (hr : 2 ≤ r) (l : ℕ) :
    (perfectRAryTree r l).diam = 2 * l := by
  simp [SimpleGraph.diam, ediam_perfectRAryTree hr l]

/-- At branching factor $r = 1$, the extended diameter of $T_{1, l}$ equals $l$. -/
theorem ediam_perfectRAryTree_one (l : ℕ) : (perfectRAryTree 1 l).ediam = ↑l := by
  apply le_antisymm
  · rw [ediam_le_iff]; intro u v; rw [edist_perfectRAryTree]
    have hlca : u.lcaLevel v ≤ max u.levelIdx.val v.levelIdx.val := by
      have := u.levelIdx.isLt; have := v.levelIdx.isLt
      refine PerfectRAryTreeVertex.lcaLevel_le_of_common_ancestor le_rfl (by omega)
        (PerfectRAryTreeVertex.ext_val (by
          rw [u.ancestor_levelIdx_val_of_le (by omega),
            v.ancestor_levelIdx_val_of_le (by omega)]; omega) ?_)
      have hp1 := (u.ancestor (max u.levelIdx.val v.levelIdx.val - u.levelIdx.val)).pos.isLt
      have hp2 := (v.ancestor (max u.levelIdx.val v.levelIdx.val - v.levelIdx.val)).pos.isLt
      simp only [one_pow] at hp1 hp2; omega
    have := u.left_levelIdx_le_lcaLevel v; have := u.right_levelIdx_le_lcaLevel v
    have := u.levelIdx.isLt; have := v.levelIdx.isLt
    exact_mod_cast (by rw [PerfectRAryTreeVertex.treeDist_def]; omega : u.treeDist v ≤ l)
  · let leaf : PerfectRAryTreeVertex 1 l := ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩
    let rt : PerfectRAryTreeVertex 1 l := .root 1 l
    have hlca : leaf.lcaLevel rt = l :=
      le_antisymm (leaf.lcaLevel_le rt) (by simpa [rt] using leaf.right_levelIdx_le_lcaLevel rt)
    have hdist : leaf.treeDist rt = l := by
      rw [PerfectRAryTreeVertex.treeDist_def, hlca]; change (l - 0) + (l - l) = l; omega
    simpa [edist_perfectRAryTree, hdist] using
      (perfectRAryTree 1 l).edist_le_ediam (u := leaf) (v := rt)

/-- At branching factor $r = 1$, the diameter of $T_{1, l}$ equals $l$. -/
theorem diam_perfectRAryTree_one (l : ℕ) : (perfectRAryTree 1 l).diam = l := by
  simp [SimpleGraph.diam, ediam_perfectRAryTree_one l]

/-! ## Canonical Graph Isomorphisms with `pathGraph` and `perfectBinaryTree` -/

/-- Canonical bijection between `PerfectRAryTreeVertex 1 l` and `Fin (l + 1)` via `levelIdx`. -/
def perfectRAryTreeOneVertexEquiv (l : ℕ) : PerfectRAryTreeVertex 1 l ≃ Fin (l + 1) where
  toFun v := v.levelIdx
  invFun i := ⟨i, ⟨0, by simp⟩⟩
  left_inv v := PerfectRAryTreeVertex.ext_val rfl (by
    dsimp only; have hp := v.pos.isLt; simp only [one_pow] at hp; omega)
  right_inv _ := rfl

/-- Canonical graph isomorphism between the unary tree `perfectRAryTree 1 l` and
`pathGraph (l + 1)` via zero-based level index. -/
def perfectRAryTreeOneIsoPathGraph (l : ℕ) : perfectRAryTree 1 l ≃g pathGraph (l + 1) :=
  { perfectRAryTreeOneVertexEquiv l with
    map_rel_iff' := fun {u v} ↦ by
      change (pathGraph (l + 1)).Adj u.levelIdx v.levelIdx ↔ (perfectRAryTree 1 l).Adj u v
      rw [pathGraph_adj, perfectRAryTree_adj]
      have hu : u.pos.val = 0 := by have hp := u.pos.isLt; simp only [one_pow] at hp; omega
      have hv : v.pos.val = 0 := by have hp := v.pos.isLt; simp only [one_pow] at hp; omega
      rw [hu, hv]; simp only [Nat.zero_div, and_true]; omega }

@[simp, grind =]
theorem perfectRAryTreeOneIsoPathGraph_apply (l : ℕ) (v : PerfectRAryTreeVertex 1 l) :
    perfectRAryTreeOneIsoPathGraph l v = v.levelIdx := rfl

@[simp, grind =]
theorem perfectRAryTreeOneIsoPathGraph_symm_apply (l : ℕ) (i : Fin (l + 1)) :
    (perfectRAryTreeOneIsoPathGraph l).symm i = ⟨i, ⟨0, by simp⟩⟩ := rfl

/-- Left-branch embedding of `PerfectRAryTreeVertex 2 l` into `PerfectRAryTreeVertex 2 (l + 1)`. -/
def binaryLeftVertex {l : ℕ} (c : PerfectRAryTreeVertex 2 l) :
    PerfectRAryTreeVertex 2 (l + 1) :=
  ⟨⟨c.levelIdx.val, by have := c.levelIdx.isLt; omega⟩,
   ⟨c.pos.val, lt_of_lt_of_le c.pos.isLt (Nat.pow_le_pow_right (by omega) (by dsimp; omega))⟩⟩

/-- Right-branch embedding of `PerfectRAryTreeVertex 2 l` into `PerfectRAryTreeVertex 2 (l + 1)`. -/
def binaryRightVertex {l : ℕ} (c : PerfectRAryTreeVertex 2 l) :
    PerfectRAryTreeVertex 2 (l + 1) :=
  ⟨⟨c.levelIdx.val, by have := c.levelIdx.isLt; omega⟩,
   ⟨2 ^ (l - c.levelIdx.val) + c.pos.val, by
     dsimp only
     have hexp : l + 1 - c.levelIdx.val = (l - c.levelIdx.val) + 1 := by
       have := c.levelIdx.isLt; omega
     rw [hexp, pow_succ]; have := c.pos.isLt; omega⟩⟩

@[simp] theorem binaryLeftVertex_levelIdx_val {l : ℕ} (c : PerfectRAryTreeVertex 2 l) :
    (binaryLeftVertex c).levelIdx.val = c.levelIdx.val := rfl
@[simp] theorem binaryLeftVertex_pos_val {l : ℕ} (c : PerfectRAryTreeVertex 2 l) :
    (binaryLeftVertex c).pos.val = c.pos.val := rfl
@[simp] theorem binaryRightVertex_levelIdx_val {l : ℕ} (c : PerfectRAryTreeVertex 2 l) :
    (binaryRightVertex c).levelIdx.val = c.levelIdx.val := rfl
@[simp] theorem binaryRightVertex_pos_val {l : ℕ} (c : PerfectRAryTreeVertex 2 l) :
    (binaryRightVertex c).pos.val = 2 ^ (l - c.levelIdx.val) + c.pos.val := rfl

/-- Step-`(l + 1)` forward map from `PerfectRAryTreeVertex 2 (l + 1)` to
`PerfectBinaryTreeVertex (l + 1)` given the height-`l` equivalence. -/
def toBinarySucc {l : ℕ} (e : PerfectRAryTreeVertex 2 l ≃ PerfectBinaryTreeVertex l)
    (v : PerfectRAryTreeVertex 2 (l + 1)) : PerfectBinaryTreeVertex (l + 1) :=
  if hv : v.levelIdx.val = l + 1 then .root
  else
    let child : PerfectRAryTreeVertex 2 l :=
      ⟨⟨v.levelIdx.val, by have := v.levelIdx.isLt; omega⟩,
       ⟨v.pos.val % 2 ^ (l - v.levelIdx.val), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩⟩
    if v.pos.val < 2 ^ (l - v.levelIdx.val) then .left (e child) else .right (e child)

/-- Step-`(l + 1)` inverse map from `PerfectBinaryTreeVertex (l + 1)` to
`PerfectRAryTreeVertex 2 (l + 1)` given the height-`l` equivalence. -/
def ofBinarySucc {l : ℕ} (e : PerfectRAryTreeVertex 2 l ≃ PerfectBinaryTreeVertex l) :
    PerfectBinaryTreeVertex (l + 1) → PerfectRAryTreeVertex 2 (l + 1)
  | .root => .root 2 (l + 1)
  | .left u => binaryLeftVertex (e.symm u)
  | .right u => binaryRightVertex (e.symm u)

/-- Canonical bijection between `PerfectRAryTreeVertex 2 l` and `PerfectBinaryTreeVertex l`,
splitting non-root vertices by the most significant bit of their horizontal position. -/
def perfectRAryTreeTwoVertexEquiv : (l : ℕ) →
    PerfectRAryTreeVertex 2 l ≃ PerfectBinaryTreeVertex l
  | 0 =>
    { toFun := fun _ ↦ .root
      invFun := fun _ ↦ .root 2 0
      left_inv := fun v ↦
        (PerfectRAryTreeVertex.eq_root_iff.mpr (by have := v.levelIdx.isLt; omega)).symm
      right_inv := fun u ↦ by cases u; rfl }
  | l + 1 =>
    let e := perfectRAryTreeTwoVertexEquiv l
    { toFun := toBinarySucc e
      invFun := ofBinarySucc e
      left_inv := fun v ↦ by
        simp only [toBinarySucc]
        split_ifs with hv hlt
        · exact (PerfectRAryTreeVertex.eq_root_iff.mpr hv).symm
        · simp only [ofBinarySucc, Equiv.symm_apply_apply]
          exact PerfectRAryTreeVertex.ext_val rfl (Nat.mod_eq_of_lt hlt)
        · simp only [ofBinarySucc, Equiv.symm_apply_apply]
          refine PerfectRAryTreeVertex.ext_val rfl ?_
          have hvp : v.pos.val < 2 ^ (l - v.levelIdx.val) * 2 :=
            lt_of_lt_of_eq v.pos.isLt (by
              rw [show l + 1 - v.levelIdx.val = (l - v.levelIdx.val) + 1 by
                have := v.levelIdx.isLt; omega, pow_succ])
          have hdiv : v.pos.val / 2 ^ (l - v.levelIdx.val) = 1 := by
            have := (Nat.le_div_iff_mul_le (x := 1) (y := v.pos.val)
              (Nat.pow_pos (by omega) : 0 < 2 ^ (l - v.levelIdx.val))).mpr (by omega)
            have := (Nat.div_lt_iff_lt_mul (x := v.pos.val) (y := 2)
              (Nat.pow_pos (by omega) : 0 < 2 ^ (l - v.levelIdx.val))).mpr (by omega)
            omega
          have hdm := Nat.div_add_mod v.pos.val (2 ^ (l - v.levelIdx.val))
          rw [hdiv, mul_one] at hdm; exact hdm
      right_inv := fun w ↦ by
        cases w with
        | root => simp [ofBinarySucc, toBinarySucc]
        | left u =>
          set c := e.symm u
          change toBinarySucc e (binaryLeftVertex c) = .left u
          have hne : c.levelIdx.val ≠ l + 1 := by have := c.levelIdx.isLt; omega
          simp only [toBinarySucc, binaryLeftVertex_levelIdx_val, binaryLeftVertex_pos_val,
            hne, ↓reduceDIte, c.pos.isLt, ↓reduceIte, PerfectBinaryTreeVertex.left.injEq]
          rw [show (⟨⟨c.levelIdx.val, _⟩, ⟨c.pos.val % 2 ^ (l - c.levelIdx.val), _⟩⟩ :
              PerfectRAryTreeVertex 2 l) = c from
            PerfectRAryTreeVertex.ext_val rfl (Nat.mod_eq_of_lt c.pos.isLt)]
          exact e.apply_symm_apply u
        | right u =>
          set c := e.symm u
          change toBinarySucc e (binaryRightVertex c) = .right u
          have hne : c.levelIdx.val ≠ l + 1 := by have := c.levelIdx.isLt; omega
          have hnlt : ¬ (2 ^ (l - c.levelIdx.val) + c.pos.val < 2 ^ (l - c.levelIdx.val)) :=
            by omega
          have hmod : (2 ^ (l - c.levelIdx.val) + c.pos.val) % 2 ^ (l - c.levelIdx.val) =
              c.pos.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt c.pos.isLt]
          simp only [toBinarySucc, binaryRightVertex_levelIdx_val, binaryRightVertex_pos_val,
            hne, ↓reduceDIte, hnlt, ↓reduceIte, PerfectBinaryTreeVertex.right.injEq]
          rw [show (⟨⟨c.levelIdx.val, _⟩, ⟨(2 ^ (l - c.levelIdx.val) + c.pos.val) %
                2 ^ (l - c.levelIdx.val), _⟩⟩ : PerfectRAryTreeVertex 2 l) = c from
            PerfectRAryTreeVertex.ext_val rfl hmod]
          exact e.apply_symm_apply u }

@[simp]
theorem perfectRAryTreeTwoVertexEquiv_symm_root :
    (l : ℕ) → (perfectRAryTreeTwoVertexEquiv l).symm .root = .root 2 l
  | 0 => rfl
  | _ + 1 => rfl

@[simp]
theorem perfectRAryTreeTwoVertexEquiv_symm_left (l : ℕ) (u : PerfectBinaryTreeVertex l) :
    (perfectRAryTreeTwoVertexEquiv (l + 1)).symm (.left u) =
      binaryLeftVertex ((perfectRAryTreeTwoVertexEquiv l).symm u) := rfl

@[simp]
theorem perfectRAryTreeTwoVertexEquiv_symm_right (l : ℕ) (u : PerfectBinaryTreeVertex l) :
    (perfectRAryTreeTwoVertexEquiv (l + 1)).symm (.right u) =
      binaryRightVertex ((perfectRAryTreeTwoVertexEquiv l).symm u) := rfl

@[simp]
theorem perfectRAryTreeTwoVertexEquiv_root (l : ℕ) :
    perfectRAryTreeTwoVertexEquiv l (.root 2 l) = .root := by
  rw [← perfectRAryTreeTwoVertexEquiv_symm_root l, Equiv.apply_symm_apply]

private theorem adj_root_binaryLeft_iff {l : ℕ} (c : PerfectRAryTreeVertex 2 l) :
    (perfectRAryTree 2 (l + 1)).Adj (.root 2 (l + 1)) (binaryLeftVertex c) ↔ c = .root 2 l := by
  rw [perfectRAryTree_adj, PerfectRAryTreeVertex.eq_root_iff]
  simp only [PerfectRAryTreeVertex.root_levelIdx_val, PerfectRAryTreeVertex.root_pos_val,
    binaryLeftVertex_levelIdx_val, binaryLeftVertex_pos_val]
  have hclt := c.levelIdx.isLt
  refine ⟨fun h ↦ by rcases h with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega, fun hl ↦ Or.inl ⟨by omega, ?_⟩⟩
  have hp : c.pos.val < 1 := lt_of_lt_of_eq c.pos.isLt (by rw [hl, Nat.sub_self, pow_zero])
  omega

private theorem mul_pow_succ_add_div {a r d₁ d₂ p : ℕ} (hr : 0 < r) (hd : d₂ = d₁ + 1) :
    (a * r ^ d₂ + p) / r = a * r ^ d₁ + p / r := by
  rw [hd, pow_succ, ← mul_assoc, mul_comm _ r, Nat.mul_add_div hr]

private theorem two_pow_succ_add_div {d₁ d₂ p : ℕ} (hd : d₂ = d₁ + 1) :
    (2 ^ d₂ + p) / 2 = 2 ^ d₁ + p / 2 := by
  simpa using mul_pow_succ_add_div (a := 1) (by omega : 0 < 2) hd

private theorem adj_root_binaryRight_iff {l : ℕ} (c : PerfectRAryTreeVertex 2 l) :
    (perfectRAryTree 2 (l + 1)).Adj (.root 2 (l + 1)) (binaryRightVertex c) ↔ c = .root 2 l := by
  rw [perfectRAryTree_adj, PerfectRAryTreeVertex.eq_root_iff]
  simp only [PerfectRAryTreeVertex.root_levelIdx_val, PerfectRAryTreeVertex.root_pos_val,
    binaryRightVertex_levelIdx_val, binaryRightVertex_pos_val]
  have hclt := c.levelIdx.isLt
  refine ⟨fun h ↦ by rcases h with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega, fun hl ↦ Or.inl ⟨by omega, ?_⟩⟩
  have hp : c.pos.val < 1 := lt_of_lt_of_eq c.pos.isLt (by rw [hl, Nat.sub_self, pow_zero])
  have hpow : 2 ^ (l - c.levelIdx.val) = 1 := by rw [hl, Nat.sub_self, pow_zero]
  omega

private theorem not_adj_binaryLeft_binaryRight {l : ℕ} (cu cv : PerfectRAryTreeVertex 2 l) :
    ¬ (perfectRAryTree 2 (l + 1)).Adj (binaryLeftVertex cu) (binaryRightVertex cv) := by
  rw [perfectRAryTree_adj]
  simp only [binaryLeftVertex_levelIdx_val, binaryLeftVertex_pos_val,
    binaryRightVertex_levelIdx_val, binaryRightVertex_pos_val]
  rintro (⟨hl, hp⟩ | ⟨hl, hp⟩)
  · rw [two_pow_succ_add_div (d₁ := l - cu.levelIdx.val)
      (by have := cu.levelIdx.isLt; omega)] at hp
    have := cu.pos.isLt; omega
  · have hcu : cu.pos.val < 2 ^ (l - cv.levelIdx.val) * 2 :=
      lt_of_lt_of_eq cu.pos.isLt (by
        rw [show l - cu.levelIdx.val = (l - cv.levelIdx.val) + 1 by
          have := cv.levelIdx.isLt; omega, pow_succ])
    omega

private theorem adj_binaryRight_binaryRight_iff {l : ℕ} (cu cv : PerfectRAryTreeVertex 2 l) :
    (perfectRAryTree 2 (l + 1)).Adj (binaryRightVertex cu) (binaryRightVertex cv) ↔
      (perfectRAryTree 2 l).Adj cu cv := by
  have step_iff : ∀ a b : PerfectRAryTreeVertex 2 l,
      ((binaryRightVertex a).levelIdx.val = (binaryRightVertex b).levelIdx.val + 1 ∧
        (binaryRightVertex b).pos.val / 2 = (binaryRightVertex a).pos.val) ↔
      (a.levelIdx.val = b.levelIdx.val + 1 ∧ b.pos.val / 2 = a.pos.val) := fun a b ↦ by
    simp only [binaryRightVertex_levelIdx_val, binaryRightVertex_pos_val]
    refine ⟨fun ⟨hl, hp⟩ ↦ ⟨hl, ?_⟩, fun ⟨hl, hp⟩ ↦ ⟨hl, ?_⟩⟩
    · rw [two_pow_succ_add_div (d₁ := l - a.levelIdx.val)
        (by have := a.levelIdx.isLt; omega)] at hp; omega
    · rw [two_pow_succ_add_div (d₁ := l - a.levelIdx.val)
        (by have := a.levelIdx.isLt; omega), hp]
  rw [perfectRAryTree_adj, perfectRAryTree_adj]
  exact or_congr (step_iff cu cv) (step_iff cv cu)

private theorem perfectRAryTreeTwoVertexEquiv_symm_eq_root_iff {l : ℕ}
    {u : PerfectBinaryTreeVertex l} :
    (perfectRAryTreeTwoVertexEquiv l).symm u = .root 2 l ↔ u = .root :=
  ⟨fun h ↦ by rw [← (perfectRAryTreeTwoVertexEquiv l).apply_symm_apply u, h]; simp,
   fun h ↦ by subst h; simp⟩

private theorem perfectRAryTreeTwoVertexEquiv_symm_adj :
    (l : ℕ) → (x y : PerfectBinaryTreeVertex l) →
      (perfectRAryTree 2 l).Adj
        ((perfectRAryTreeTwoVertexEquiv l).symm x)
        ((perfectRAryTreeTwoVertexEquiv l).symm y) ↔
      (perfectBinaryTree l).Adj x y
  | 0, x, y => by cases x; cases y; simp
  | l + 1, .root, .root => by simp
  | l + 1, .root, .left _ => by
    rw [perfectRAryTreeTwoVertexEquiv_symm_root, perfectRAryTreeTwoVertexEquiv_symm_left,
      adj_root_binaryLeft_iff, perfectRAryTreeTwoVertexEquiv_symm_eq_root_iff]; simp
  | l + 1, .root, .right _ => by
    rw [perfectRAryTreeTwoVertexEquiv_symm_root, perfectRAryTreeTwoVertexEquiv_symm_right,
      adj_root_binaryRight_iff, perfectRAryTreeTwoVertexEquiv_symm_eq_root_iff]; simp
  | l + 1, .left _, .root => by
    rw [adj_comm, perfectRAryTreeTwoVertexEquiv_symm_root, perfectRAryTreeTwoVertexEquiv_symm_left,
      adj_root_binaryLeft_iff, perfectRAryTreeTwoVertexEquiv_symm_eq_root_iff]; simp
  | l + 1, .right _, .root => by
    rw [adj_comm, perfectRAryTreeTwoVertexEquiv_symm_root, perfectRAryTreeTwoVertexEquiv_symm_right,
      adj_root_binaryRight_iff, perfectRAryTreeTwoVertexEquiv_symm_eq_root_iff]; simp
  | l + 1, .left u, .left v => by
    rw [perfectBinaryTree_adj_left_left, ← perfectRAryTreeTwoVertexEquiv_symm_adj l u v]
    simp [perfectRAryTree_adj]
  | l + 1, .left _, .right _ => by
    simp only [perfectRAryTreeTwoVertexEquiv_symm_left, perfectRAryTreeTwoVertexEquiv_symm_right,
      not_perfectBinaryTree_adj_left_right, iff_false]
    exact not_adj_binaryLeft_binaryRight _ _
  | l + 1, .right _, .left _ => by
    rw [adj_comm]
    simp only [perfectRAryTreeTwoVertexEquiv_symm_left, perfectRAryTreeTwoVertexEquiv_symm_right,
      not_perfectBinaryTree_adj_right_left, iff_false]
    exact not_adj_binaryLeft_binaryRight _ _
  | l + 1, .right u, .right v => by
    rw [perfectBinaryTree_adj_right_right, ← perfectRAryTreeTwoVertexEquiv_symm_adj l u v]
    exact adj_binaryRight_binaryRight_iff _ _

/-- Canonical graph isomorphism between `perfectRAryTree 2 l` and `perfectBinaryTree l`. -/
def perfectRAryTreeTwoIsoPerfectBinaryTree (l : ℕ) :
    perfectRAryTree 2 l ≃g perfectBinaryTree l :=
  { perfectRAryTreeTwoVertexEquiv l with
    map_rel_iff' := fun {u v} ↦ by
      have h := perfectRAryTreeTwoVertexEquiv_symm_adj l
        (perfectRAryTreeTwoVertexEquiv l u) (perfectRAryTreeTwoVertexEquiv l v)
      simp only [Equiv.symm_apply_apply] at h; exact h.symm }

@[simp, grind =] theorem perfectRAryTreeTwoIsoPerfectBinaryTree_apply (l : ℕ)
    (v : PerfectRAryTreeVertex 2 l) :
    perfectRAryTreeTwoIsoPerfectBinaryTree l v = perfectRAryTreeTwoVertexEquiv l v := rfl

@[simp, grind =] theorem perfectRAryTreeTwoIsoPerfectBinaryTree_symm_apply (l : ℕ)
    (w : PerfectBinaryTreeVertex l) :
    (perfectRAryTreeTwoIsoPerfectBinaryTree l).symm w =
      (perfectRAryTreeTwoVertexEquiv l).symm w := rfl

/-! ## Induced Height-$h$ Descendant Subtrees $T_v^h$ -/

/-- Vertex set of the height-$h$ descendant subtree $T_v^h \subseteq V(T_{r, l})$, consisting of
`v` and all descendants of `v` within `h` levels below `v`. -/
def perfectRArySubtreeSet {r l : ℕ} (v : PerfectRAryTreeVertex r l) (h : ℕ) :
    Set (PerfectRAryTreeVertex r l) :=
  {w | v.levelIdx.val - h ≤ w.levelIdx.val ∧ w.levelIdx.val ≤ v.levelIdx.val ∧
    w.pos.val / r ^ (v.levelIdx.val - w.levelIdx.val) = v.pos.val}

theorem perfectRArySubtreeSet_def {r l : ℕ} (v : PerfectRAryTreeVertex r l) (h : ℕ) :
    perfectRArySubtreeSet v h =
      {w | v.levelIdx.val - h ≤ w.levelIdx.val ∧ w.levelIdx.val ≤ v.levelIdx.val ∧
        w.pos.val / r ^ (v.levelIdx.val - w.levelIdx.val) = v.pos.val} := rfl

@[simp, grind =]
theorem mem_perfectRArySubtreeSet_iff {r l : ℕ} {v w : PerfectRAryTreeVertex r l} {h : ℕ} :
    w ∈ perfectRArySubtreeSet v h ↔
      v.levelIdx.val - h ≤ w.levelIdx.val ∧ w.levelIdx.val ≤ v.levelIdx.val ∧
      w.pos.val / r ^ (v.levelIdx.val - w.levelIdx.val) = v.pos.val :=
  Iff.rfl

/-- Characterization of `perfectRArySubtreeSet v h` via `ancestor`. -/
theorem mem_perfectRArySubtreeSet_iff_ancestor {r l : ℕ} {v w : PerfectRAryTreeVertex r l}
    {h : ℕ} :
    w ∈ perfectRArySubtreeSet v h ↔
      v.levelIdx.val - h ≤ w.levelIdx.val ∧ w.levelIdx.val ≤ v.levelIdx.val ∧
      w.ancestor (v.levelIdx.val - w.levelIdx.val) = v := by
  rw [mem_perfectRArySubtreeSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hle ↦ ?_
  have hs : w.levelIdx.val + (v.levelIdx.val - w.levelIdx.val) ≤ l := by
    have := v.levelIdx.isLt; omega
  refine ⟨fun hp ↦ PerfectRAryTreeVertex.ext_val
      (by rw [w.ancestor_levelIdx_val_of_le hs]; omega)
      (by rw [w.ancestor_pos_val_of_le hs, hp]),
    fun heq ↦ ?_⟩
  have hp := congrArg (fun x ↦ x.pos.val) heq
  rwa [w.ancestor_pos_val_of_le hs] at hp

/-- Every vertex belongs to its own height-`h` descendant subtree. -/
theorem self_mem_perfectRArySubtreeSet {r l : ℕ} (v : PerfectRAryTreeVertex r l) (h : ℕ) :
    v ∈ perfectRArySubtreeSet v h := by
  simp [mem_perfectRArySubtreeSet_iff]

/-- Canonical vertex bijection between `perfectRArySubtreeSet v h` and `PerfectRAryTreeVertex r h`
when `h ≤ v.levelIdx.val`. -/
def perfectRArySubtreeEquiv {r l : ℕ} {v : PerfectRAryTreeVertex r l} {h : ℕ}
    (hh : h ≤ v.levelIdx.val) :
    perfectRArySubtreeSet v h ≃ PerfectRAryTreeVertex r h where
  toFun w :=
    let i' := w.1.levelIdx.val - (v.levelIdx.val - h)
    ⟨⟨i', by have := w.2.2.1; omega⟩,
     ⟨w.1.pos.val % r ^ (h - i'),
      Nat.mod_lt _ (PerfectRAryTreeVertex.pow_pos_of_le_depth w.1
        (by have := w.2.1; have := w.2.2.1; have := v.levelIdx.isLt; omega))⟩⟩
  invFun u :=
    let k := (v.levelIdx.val - h) + u.levelIdx.val
    ⟨⟨⟨k, by have := u.levelIdx.isLt; have := v.levelIdx.isLt; omega⟩,
      ⟨v.pos.val * r ^ (h - u.levelIdx.val) + u.pos.val, by
        dsimp only
        have hexp : l - k = (l - v.levelIdx.val) + (h - u.levelIdx.val) := by
          have := u.levelIdx.isLt; have := v.levelIdx.isLt; omega
        rw [hexp, pow_add]
        calc v.pos.val * r ^ (h - u.levelIdx.val) + u.pos.val
            < (v.pos.val + 1) * r ^ (h - u.levelIdx.val) := by
              rw [add_mul, one_mul]; have := u.pos.isLt; omega
          _ ≤ r ^ (l - v.levelIdx.val) * r ^ (h - u.levelIdx.val) :=
              Nat.mul_le_mul_right _ v.pos.isLt⟩⟩, by
      rw [mem_perfectRArySubtreeSet_iff]
      have := u.levelIdx.isLt
      refine ⟨by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
      dsimp only [k]
      have hsub : v.levelIdx.val - ((v.levelIdx.val - h) + u.levelIdx.val) =
          h - u.levelIdx.val := by omega
      rw [hsub, mul_comm v.pos.val,
        Nat.mul_add_div (PerfectRAryTreeVertex.pow_pos_of_le_depth u le_rfl),
        Nat.div_eq_of_lt u.pos.isLt, add_zero]⟩
  left_inv w := by
    ext1
    refine PerfectRAryTreeVertex.ext_val (by dsimp; have := w.2.1; omega) ?_
    dsimp only
    have hd : h - (w.1.levelIdx.val - (v.levelIdx.val - h)) =
        v.levelIdx.val - w.1.levelIdx.val := by have := w.2.1; have := w.2.2.1; omega
    rw [hd, ← w.2.2.2, mul_comm]
    exact Nat.div_add_mod _ _
  right_inv u := PerfectRAryTreeVertex.ext_val (by dsimp; omega) (by
    dsimp only
    have hd : h - ((v.levelIdx.val - h + u.levelIdx.val) - (v.levelIdx.val - h)) =
        h - u.levelIdx.val := by omega
    rw [hd, mul_comm v.pos.val, Nat.mul_add_mod, Nat.mod_eq_of_lt u.pos.isLt])

@[simp]
theorem perfectRArySubtreeEquiv_symm_levelIdx_val {r l : ℕ} {v : PerfectRAryTreeVertex r l}
    {h : ℕ} (hh : h ≤ v.levelIdx.val) (u : PerfectRAryTreeVertex r h) :
    ((perfectRArySubtreeEquiv hh).symm u).1.levelIdx.val = (v.levelIdx.val - h) + u.levelIdx.val :=
  rfl

@[simp]
theorem perfectRArySubtreeEquiv_symm_pos_val {r l : ℕ} {v : PerfectRAryTreeVertex r l}
    {h : ℕ} (hh : h ≤ v.levelIdx.val) (u : PerfectRAryTreeVertex r h) :
    ((perfectRArySubtreeEquiv hh).symm u).1.pos.val =
      v.pos.val * r ^ (h - u.levelIdx.val) + u.pos.val := rfl

/-- When `h ≤ v.levelIdx.val` (meaning `1`-indexed level `i = v.levelIdx.val + 1 > h`), the
subgraph of `perfectRAryTree r l` induced by `perfectRArySubtreeSet v h` is canonically isomorphic
to `perfectRAryTree r h`. -/
def perfectRArySubtreeIso {r l : ℕ} {v : PerfectRAryTreeVertex r l} {h : ℕ}
    (hh : h ≤ v.levelIdx.val) :
    (perfectRAryTree r l).induce (perfectRArySubtreeSet v h) ≃g perfectRAryTree r h :=
  { perfectRArySubtreeEquiv hh with
    map_rel_iff' := fun {x y} ↦ by
      let e := perfectRArySubtreeEquiv hh
      change (perfectRAryTree r h).Adj (e x) (e y) ↔ (perfectRAryTree r l).Adj x.1 y.1
      conv_rhs => rw [← e.symm_apply_apply x, ← e.symm_apply_apply y]
      generalize e x = u₁, e y = u₂
      rw [perfectRAryTree_adj, perfectRAryTree_adj]
      have step_iff : ∀ a b : PerfectRAryTreeVertex r h,
          (a.levelIdx.val = b.levelIdx.val + 1 ∧ b.pos.val / r = a.pos.val) ↔
            (((e.symm a).1.levelIdx.val = (e.symm b).1.levelIdx.val + 1) ∧
              (e.symm b).1.pos.val / r = (e.symm a).1.pos.val) := fun a b ↦ by
        simp only [e, perfectRArySubtreeEquiv_symm_levelIdx_val,
          perfectRArySubtreeEquiv_symm_pos_val]
        refine ⟨fun ⟨hl, hp⟩ ↦ ⟨by omega, ?_⟩, fun ⟨hl, hp⟩ ↦ ⟨by omega, ?_⟩⟩
        · have hr0 : 0 < r := by
            simpa using PerfectRAryTreeVertex.pow_pos_of_le_depth b (d := 1)
              (by have := a.levelIdx.isLt; omega)
          rw [mul_pow_succ_add_div hr0 (d₁ := h - a.levelIdx.val)
            (by have := a.levelIdx.isLt; omega), hp]
        · have hr0 : 0 < r := by
            simpa using PerfectRAryTreeVertex.pow_pos_of_le_depth b (d := 1)
              (by have := a.levelIdx.isLt; omega)
          rw [mul_pow_succ_add_div hr0 (d₁ := h - a.levelIdx.val)
            (by have := a.levelIdx.isLt; omega)] at hp; omega
      exact or_congr (step_iff u₁ u₂) (step_iff u₂ u₁) }

@[simp, grind =]
theorem perfectRArySubtreeIso_apply {r l : ℕ} {v : PerfectRAryTreeVertex r l} {h : ℕ}
    (hh : h ≤ v.levelIdx.val) (w : perfectRArySubtreeSet v h) :
    perfectRArySubtreeIso hh w = perfectRArySubtreeEquiv hh w := rfl

@[simp, grind =]
theorem perfectRArySubtreeIso_symm_apply {r l : ℕ} {v : PerfectRAryTreeVertex r l} {h : ℕ}
    (hh : h ≤ v.levelIdx.val) (u : PerfectRAryTreeVertex r h) :
    (perfectRArySubtreeIso hh).symm u = (perfectRArySubtreeEquiv hh).symm u := rfl

private theorem support_treeWalk_subset_perfectRArySubtreeSet {r l : ℕ}
    {v : PerfectRAryTreeVertex r l} {h : ℕ} (x y : perfectRArySubtreeSet v h) :
    ∀ z ∈ (treeWalk x.1 y.1).support, z ∈ perfectRArySubtreeSet v h := by
  obtain ⟨hx_lo, hx_hi, hx_anc⟩ := mem_perfectRArySubtreeSet_iff_ancestor.mp x.2
  obtain ⟨hy_lo, hy_hi, hy_anc⟩ := mem_perfectRArySubtreeSet_iff_ancestor.mp y.2
  have hlca_le : x.1.lcaLevel y.1 ≤ v.levelIdx.val :=
    PerfectRAryTreeVertex.lcaLevel_le_of_common_ancestor
      (max_le hx_hi hy_hi) (by have := v.levelIdx.isLt; omega) (hx_anc.trans hy_anc.symm)
  have arm_mem : ∀ {w : PerfectRAryTreeVertex r l} {i : ℕ},
      v.levelIdx.val - h ≤ w.levelIdx.val → w.ancestor (v.levelIdx.val - w.levelIdx.val) = v →
      w.levelIdx.val + i ≤ v.levelIdx.val → w.ancestor i ∈ perfectRArySubtreeSet v h := by
    intro w i hlo hanc hhi
    have his : w.levelIdx.val + i ≤ l := by have := v.levelIdx.isLt; omega
    have hlvl := w.ancestor_levelIdx_val_of_le his
    refine mem_perfectRArySubtreeSet_iff_ancestor.mpr ⟨by omega, by omega, ?_⟩
    rw [w.ancestor_ancestor,
      show i + (v.levelIdx.val - (w.ancestor i).levelIdx.val) =
        v.levelIdx.val - w.levelIdx.val by omega]
    exact hanc
  intro z hz
  rcases mem_support_treeWalk_iff.mp hz with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact arm_mem hx_lo hx_anc (by omega)
  · exact arm_mem hy_lo hy_anc (by omega)

private def liftWalkInduce {V : Type*} {G : SimpleGraph V} {s : Set V} :
    {a b : V} → (p : G.Walk a b) → (hp : ∀ z ∈ p.support, z ∈ s) →
      (ha : a ∈ s) → (hb : b ∈ s) → (G.induce s).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, ha, hb => Walk.nil.copy rfl (Subtype.ext rfl)
  | a, b, @Walk.cons _ _ _ c _ hadj q, hp, ha, hb =>
    have hc : c ∈ s := hp c (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ q.start_mem_support)
    have hadj' : (G.induce s).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hadj
    Walk.cons hadj' (liftWalkInduce q (fun z hz ↦ hp z (by simp [hz])) hc hb)

private theorem liftWalkInduce_length {V : Type*} {G : SimpleGraph V} {s : Set V} :
    {a b : V} → (p : G.Walk a b) → (hp : ∀ z ∈ p.support, z ∈ s) →
      (ha : a ∈ s) → (hb : b ∈ s) → (liftWalkInduce p hp ha hb).length = p.length
  | _, _, .nil, _, _, _ => by simp [liftWalkInduce]
  | _, _, .cons _ q, hp, _, hb =>
    congrArg (· + 1) (liftWalkInduce_length q (fun z hz ↦ hp z (by simp [hz])) _ hb)

/-- Extended shortest-path distance in the induced subtree on `perfectRArySubtreeSet v h` equals
the ambient tree distance in `perfectRAryTree r l`. -/
theorem edist_induce_perfectRArySubtreeSet {r l : ℕ} (v : PerfectRAryTreeVertex r l) (h : ℕ)
    (x y : perfectRArySubtreeSet v h) :
    ((perfectRAryTree r l).induce (perfectRArySubtreeSet v h)).edist x y =
      (perfectRAryTree r l).edist x.1 y.1 := by
  apply le_antisymm
  · let p' := liftWalkInduce (treeWalk x.1 y.1)
      (support_treeWalk_subset_perfectRArySubtreeSet x y) x.2 y.2
    have hle := p'.edist_le
    rw [liftWalkInduce_length, treeWalk_length, ← edist_perfectRAryTree] at hle
    exact hle
  · refine le_iInf fun q' ↦ ?_
    have hle := (q'.map (Embedding.induce (perfectRArySubtreeSet v h)).toHom).edist_le
    rwa [Walk.length_map] at hle

/-- Natural-valued shortest-path distance in the induced subtree on `perfectRArySubtreeSet v h`
equals the ambient tree distance in `perfectRAryTree r l`. -/
theorem dist_induce_perfectRArySubtreeSet {r l : ℕ} (v : PerfectRAryTreeVertex r l) (h : ℕ)
    (x y : perfectRArySubtreeSet v h) :
    ((perfectRAryTree r l).induce (perfectRArySubtreeSet v h)).dist x y =
      (perfectRAryTree r l).dist x.1 y.1 := by
  simp [SimpleGraph.dist, edist_induce_perfectRArySubtreeSet]

/-! ## Level-Multiple Disconnecting Set $V'$ and Component Decomposition -/

/-- The level-multiple disconnecting vertex set $V' \subseteq V(T_{r, l})$, consisting of all
vertices whose `1`-indexed level `v.levelIdx.val + 1` is divisible by `⌈k / 2⌉ + 1` (written in
natural arithmetic as `(k + 1) / 2 + 1`). -/
def perfectRAryTreeDisconnectingSet (r l k : ℕ) : Finset (PerfectRAryTreeVertex r l) :=
  Finset.univ.filter fun v ↦ ((k + 1) / 2 + 1) ∣ (v.levelIdx.val + 1)

theorem perfectRAryTreeDisconnectingSet_def (r l k : ℕ) :
    perfectRAryTreeDisconnectingSet r l k =
      Finset.univ.filter fun v ↦ ((k + 1) / 2 + 1) ∣ (v.levelIdx.val + 1) := rfl

@[simp, grind =]
theorem mem_perfectRAryTreeDisconnectingSet_iff {r l k : ℕ} {v : PerfectRAryTreeVertex r l} :
    v ∈ perfectRAryTreeDisconnectingSet r l k ↔ ((k + 1) / 2 + 1) ∣ (v.levelIdx.val + 1) := by
  simp [perfectRAryTreeDisconnectingSet_def]

/-- Explicit level-multiplier characterization of `perfectRAryTreeDisconnectingSet r l k`,
matching $1 \le m \le \lfloor (l + 1) / (\lceil k / 2 \rceil + 1) \rfloor$. -/
theorem mem_perfectRAryTreeDisconnectingSet_iff_exists {r l k : ℕ}
    {v : PerfectRAryTreeVertex r l} :
    v ∈ perfectRAryTreeDisconnectingSet r l k ↔
      ∃ m, 1 ≤ m ∧ m ≤ (l + 1) / ((k + 1) / 2 + 1) ∧
        v.levelIdx.val + 1 = m * ((k + 1) / 2 + 1) := by
  rw [mem_perfectRAryTreeDisconnectingSet_iff]
  set s := (k + 1) / 2 + 1
  have hs : 0 < s := by omega
  constructor
  · rintro ⟨m, hm⟩
    rw [mul_comm] at hm
    have hm1 : 1 ≤ m := by
      rcases m with _ | m
      · simp at hm
      · omega
    have hm2 : m ≤ (l + 1) / s :=
      (Nat.le_div_iff_mul_le hs).mpr (by have := v.levelIdx.isLt; omega)
    exact ⟨m, hm1, hm2, hm⟩
  · rintro ⟨m, _, _, hm⟩
    exact ⟨m, by rw [hm, mul_comm]⟩

private theorem card_perfectRAryTreeDisconnectingSet_eq_sum (r l k : ℕ) :
    (perfectRAryTreeDisconnectingSet r l k).card =
      ∑ t ∈ Finset.range ((l + 1) / ((k + 1) / 2 + 1)),
        r ^ (l + 1 - (t + 1) * ((k + 1) / 2 + 1)) := by
  set s := (k + 1) / 2 + 1
  have hs : 0 < s := by omega
  have hpart : (perfectRAryTreeDisconnectingSet r l k).card =
      ∑ lvl ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ s ∣ (i.val + 1)), r ^ (l - lvl.val) := by
    rw [perfectRAryTreeDisconnectingSet_def]
    let e := perfectRAryTreeVertexSigmaEquiv r l
    have hmap : (Finset.univ.filter fun v : PerfectRAryTreeVertex r l ↦
          s ∣ (v.levelIdx.val + 1)).card =
        (Finset.univ.filter fun p : Sigma (fun lvl : Fin (l + 1) ↦ Fin (r ^ (l - lvl.val))) ↦
          s ∣ (p.1.val + 1)).card :=
      Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ by simpa [e] using hv)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ⟨e.symm p, by simpa [e] using hp, e.apply_symm_apply p⟩)
    have hsig : (Finset.univ.filter
          fun p : Sigma (fun lvl : Fin (l + 1) ↦ Fin (r ^ (l - lvl.val))) ↦ s ∣ (p.1.val + 1)) =
        (Finset.univ.filter (fun lvl : Fin (l + 1) ↦ s ∣ (lvl.val + 1))).sigma
          (fun lvl ↦ (Finset.univ : Finset (Fin (r ^ (l - lvl.val))))) := by ext p; simp
    rw [hmap, hsig, Finset.card_sigma]; simp
  rw [hpart]
  have lvl_div : ∀ lvl ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ s ∣ i.val + 1),
      1 ≤ (lvl.val + 1) / s ∧ (lvl.val + 1) / s ≤ (l + 1) / s ∧
      ((lvl.val + 1) / s) * s = lvl.val + 1 := fun lvl hlvl ↦ by
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hlvl).2; rw [mul_comm] at hm
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hdiv : (lvl.val + 1) / s = m := by rw [hm, Nat.mul_div_cancel _ hs]
    exact ⟨by omega,
      (Nat.le_div_iff_mul_le hs).mpr (by rw [hdiv]; have := lvl.isLt; omega),
      by rw [hdiv, ← hm]⟩
  refine Finset.sum_bij' (fun lvl _ ↦ (lvl.val + 1) / s - 1)
    (fun t ht ↦ ⟨(t + 1) * s - 1, by
      have := (Nat.le_div_iff_mul_le (x := t + 1) (y := l + 1) hs).mp
        (by have := Finset.mem_range.mp ht; omega)
      have := Nat.mul_pos (by omega : 0 < t + 1) hs; omega⟩)
    (fun lvl hlvl ↦ by obtain ⟨h1, h2, _⟩ := lvl_div lvl hlvl; rw [Finset.mem_range]; omega)
    (fun t _ ↦ by
      have := Nat.mul_pos (by omega : 0 < t + 1) hs
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, t + 1, by dsimp only; rw [mul_comm s (t + 1)]; omega⟩)
    (fun lvl hlvl ↦ Fin.ext (by
      obtain ⟨h1, _, h3⟩ := lvl_div lvl hlvl; dsimp only; rw [Nat.sub_add_cancel h1]; omega))
    (fun t _ ↦ by
      have := Nat.mul_pos (by omega : 0 < t + 1) hs; dsimp only
      rw [show (t + 1) * s - 1 + 1 = (t + 1) * s by omega,
        Nat.mul_div_cancel _ hs, Nat.add_sub_cancel])
    (fun lvl hlvl ↦ by
      obtain ⟨h1, _, h3⟩ := lvl_div lvl hlvl; rw [Nat.sub_add_cancel h1, h3]; congr 1; omega)

private theorem mul_sum_step_pow {r N s : ℕ} (hr : 1 ≤ r) :
    ∀ q, q * s ≤ N →
      (∑ t ∈ Finset.range q, r ^ (N - (t + 1) * s)) * (r ^ s - 1) = r ^ N - r ^ (N - q * s)
  | 0, _ => by simp
  | q + 1, hq => by
    rw [Finset.sum_range_succ, add_mul, mul_sum_step_pow hr q (by rw [add_mul] at hq; omega)]
    set a := N - (q + 1) * s
    have hqs : N - q * s = a + s := by dsimp [a]; rw [add_mul, one_mul] at hq ⊢; omega
    rw [hqs, Nat.mul_sub_left_distrib, mul_one, ← pow_add]
    have ha_le : a + s ≤ N := by dsimp [a]; rw [add_mul, one_mul] at hq ⊢; omega
    have := Nat.pow_le_pow_right hr (by omega : a ≤ a + s)
    have := Nat.pow_le_pow_right hr ha_le
    omega

/-- Cardinality of the level-multiple disconnecting set $V' \subseteq V(T_{r, l})$ for $r \ge 2$:
$$\lvert V' \rvert =
  \frac{r^{l + 1} - r^{l + 1 - \lfloor (l + 1) / (\lceil k / 2 \rceil + 1) \rfloor
    (\lceil k / 2 \rceil + 1)}}{r^{\lceil k / 2 \rceil + 1} - 1}.$$ -/
theorem card_perfectRAryTreeDisconnectingSet {r : ℕ} (hr : 2 ≤ r) (l k : ℕ) :
    (perfectRAryTreeDisconnectingSet r l k).card =
      (r ^ (l + 1) - r ^ (l + 1 - (l + 1) / ((k + 1) / 2 + 1) * ((k + 1) / 2 + 1))) /
        (r ^ ((k + 1) / 2 + 1) - 1) := by
  rw [card_perfectRAryTreeDisconnectingSet_eq_sum]
  set s := (k + 1) / 2 + 1
  set q := (l + 1) / s
  have hmul := mul_sum_step_pow (r := r) (N := l + 1) (s := s) (by omega) q
    (Nat.div_mul_le_self _ _)
  have hden : 0 < r ^ s - 1 := by
    have hs1 : 1 ≤ s := Nat.le_add_left 1 _
    have h2 : 2 ≤ r ^ s :=
      by simpa using le_trans (Nat.pow_le_pow_left hr 1) (Nat.pow_le_pow_right (by omega) hs1)
    omega
  rw [← hmul, Nat.mul_div_cancel _ hden]

/-- At branching factor $r = 1$, the disconnecting set $V'$ has cardinality
$\lfloor (l + 1) / (\lceil k / 2 \rceil + 1) \rfloor$. -/
theorem card_perfectRAryTreeDisconnectingSet_one (l k : ℕ) :
    (perfectRAryTreeDisconnectingSet 1 l k).card = (l + 1) / ((k + 1) / 2 + 1) := by
  simp [card_perfectRAryTreeDisconnectingSet_eq_sum]

/-- Every vertex in `perfectRAryTreeDisconnectingSet r l k` lies at zero-based level index at least
`(k + 1) / 2`, so its height-`⌈k / 2⌉` descendant subtree has full height inside $T_{r, l}$. -/
theorem le_levelIdx_of_mem_perfectRAryTreeDisconnectingSet {r l k : ℕ}
    {u : PerfectRAryTreeVertex r l} (hu : u ∈ perfectRAryTreeDisconnectingSet r l k) :
    (k + 1) / 2 ≤ u.levelIdx.val := by
  obtain ⟨m, hm1, _, hm_eq⟩ := mem_perfectRAryTreeDisconnectingSet_iff_exists.mp hu
  have := Nat.mul_le_mul_right ((k + 1) / 2 + 1) hm1
  omega

/-- Distinct vertices `u ≠ v` in `perfectRAryTreeDisconnectingSet r l k` have pairwise disjoint
height-`⌈k / 2⌉` descendant subtrees inside $T_{r, l}$. -/
theorem disjoint_perfectRArySubtreeSet_of_mem_disconnectingSet {r l k : ℕ}
    {u v : PerfectRAryTreeVertex r l}
    (hu : u ∈ perfectRAryTreeDisconnectingSet r l k)
    (hv : v ∈ perfectRAryTreeDisconnectingSet r l k)
    (huv : u ≠ v) :
    Disjoint (perfectRArySubtreeSet u ((k + 1) / 2))
      (perfectRArySubtreeSet v ((k + 1) / 2)) := by
  rw [Set.disjoint_left]
  intro w hwu hwv
  set h := (k + 1) / 2
  obtain ⟨hwu_lo, hwu_hi, hwu_anc⟩ := mem_perfectRArySubtreeSet_iff_ancestor.mp hwu
  obtain ⟨hwv_lo, hwv_hi, hwv_anc⟩ := mem_perfectRArySubtreeSet_iff_ancestor.mp hwv
  obtain ⟨mu, _, _, hmu⟩ := mem_perfectRAryTreeDisconnectingSet_iff_exists.mp hu
  obtain ⟨mv, _, _, hmv⟩ := mem_perfectRAryTreeDisconnectingSet_iff_exists.mp hv
  change u.levelIdx.val + 1 = mu * (h + 1) at hmu
  change v.levelIdx.val + 1 = mv * (h + 1) at hmv
  have hlvl : u.levelIdx.val = v.levelIdx.val := by
    rcases lt_trichotomy mu mv with hlt | heq | hgt
    · have h1 : (mu + 1) * (h + 1) ≤ mv * (h + 1) := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul, ← hmu, ← hmv] at h1; omega
    · rw [heq] at hmu; omega
    · have h1 : (mv + 1) * (h + 1) ≤ mu * (h + 1) := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul, ← hmu, ← hmv] at h1; omega
  exact huv (by rw [← hwu_anc, ← hwv_anc, hlvl])

private theorem sub_le_pred_of_forall_not_dvd {a b s : ℕ} (hs : 2 ≤ s) (hab : a ≤ b)
    (hnd : ∀ c, a ≤ c → c ≤ b → ¬ s ∣ c) : b - a ≤ s - 2 := by
  have hs0 : 0 < s := by omega
  have hdiv_eq : a / s = b / s := by
    apply le_antisymm (Nat.div_le_div_right hab)
    by_contra hlt
    push Not at hlt
    let m := (a / s + 1) * s
    have hma : a < m := by
      have hdm := Nat.div_add_mod a s
      rw [mul_comm] at hdm
      have hmod := Nat.mod_lt a hs0
      dsimp [m]; rw [add_mul, one_mul]; omega
    have hmb : m ≤ b :=
      le_trans (Nat.mul_le_mul_right s hlt) (Nat.div_mul_le_self b s)
    exact hnd m (by omega) hmb ⟨a / s + 1, mul_comm _ _⟩
  have hmoda : 1 ≤ a % s := by
    rcases Nat.eq_zero_or_pos (a % s) with h0 | hpos
    · exact (hnd a le_rfl hab (Nat.dvd_of_mod_eq_zero h0)).elim
    · exact hpos
  have hmodb : b % s ≤ s - 1 := by have := Nat.mod_lt b hs0; omega
  have ha_eq := Nat.div_add_mod a s
  have hb_eq := Nat.div_add_mod b s
  rw [hdiv_eq] at ha_eq
  omega

/-- After deleting `perfectRAryTreeDisconnectingSet r l k` from `perfectRAryTree r l` ($k \ge 1$),
every pair of reachable vertices in the remaining induced subgraph has extended distance strictly
less than $k$. -/
theorem edist_lt_of_induce_compl_disconnectingSet {r l k : ℕ} (hk : 1 ≤ k)
    {x y : {v : PerfectRAryTreeVertex r l | v ∉ perfectRAryTreeDisconnectingSet r l k}}
    (hreach : ((perfectRAryTree r l).induce
      {v | v ∉ perfectRAryTreeDisconnectingSet r l k}).Reachable x y) :
    ((perfectRAryTree r l).induce
      {v | v ∉ perfectRAryTreeDisconnectingSet r l k}).edist x y < k := by
  let S : Set (PerfectRAryTreeVertex r l) := {v | v ∉ perfectRAryTreeDisconnectingSet r l k}
  obtain ⟨q'⟩ := hreach
  let q := q'.map (Embedding.induce S).toHom
  have hq_sub : ∀ z ∈ (treeWalk x.1 y.1).support, z ∈ S := by
    intro z hz
    have hzq : z ∈ q.support := support_treeWalk_subset_support q hz
    rw [Walk.support_map, List.mem_map] at hzq
    obtain ⟨w, _, rfl⟩ := hzq
    exact w.2
  have arm_bound : ∀ {z : PerfectRAryTreeVertex r l} {L : ℕ},
      z.levelIdx.val ≤ L → L ≤ l →
      (∀ i ≤ L - z.levelIdx.val, z.ancestor i ∈ S) →
      L - z.levelIdx.val ≤ ((k + 1) / 2 + 1) - 2 := by
    intro z L hzL hLl hmem
    have hb : (L + 1) - (z.levelIdx.val + 1) ≤ ((k + 1) / 2 + 1) - 2 := by
      refine sub_le_pred_of_forall_not_dvd (by omega) (Nat.succ_le_succ hzL) fun c hca hcb hdvd ↦ ?_
      let i := c - (z.levelIdx.val + 1)
      have hnotS := hmem i (by omega)
      simp only [S, Set.mem_ofPred_eq, mem_perfectRAryTreeDisconnectingSet_iff] at hnotS
      apply hnotS
      rw [z.ancestor_levelIdx_val_of_le (by omega), show z.levelIdx.val + i + 1 = c by omega]
      exact hdvd
    omega
  have hleft_arm := arm_bound (x.1.left_levelIdx_le_lcaLevel y.1) (x.1.lcaLevel_le y.1)
    fun i hi ↦ hq_sub _ (mem_support_treeWalk_iff.mpr (Or.inl ⟨i, hi, rfl⟩))
  have hright_arm := arm_bound (x.1.right_levelIdx_le_lcaLevel y.1) (x.1.lcaLevel_le y.1)
    fun j hj ↦ hq_sub _ (mem_support_treeWalk_iff.mpr (Or.inr ⟨j, hj, rfl⟩))
  let p' := liftWalkInduce (treeWalk x.1 y.1) hq_sub x.2 y.2
  have hplen : p'.length < k := by
    rw [liftWalkInduce_length, treeWalk_length, PerfectRAryTreeVertex.treeDist_def]; omega
  exact lt_of_le_of_lt p'.edist_le (by exact_mod_cast hplen)

/-- After deleting `perfectRAryTreeDisconnectingSet r l k` from `perfectRAryTree r l` ($k \ge 1$),
every pair of reachable vertices in the remaining induced subgraph has natural-valued distance
strictly less than $k$. -/
theorem dist_lt_of_induce_compl_disconnectingSet {r l k : ℕ} (hk : 1 ≤ k)
    {x y : {v : PerfectRAryTreeVertex r l | v ∉ perfectRAryTreeDisconnectingSet r l k}}
    (hreach : ((perfectRAryTree r l).induce
      {v | v ∉ perfectRAryTreeDisconnectingSet r l k}).Reachable x y) :
    ((perfectRAryTree r l).induce
      {v | v ∉ perfectRAryTreeDisconnectingSet r l k}).dist x y < k := by
  have hed := edist_lt_of_induce_compl_disconnectingSet hk hreach
  have hne : ((perfectRAryTree r l).induce
      {v | v ∉ perfectRAryTreeDisconnectingSet r l k}).edist x y ≠ ⊤ := (lt_top_of_lt hed).ne
  rw [SimpleGraph.dist, ← Nat.cast_lt (α := ℕ∞), ENat.natCast_toNat hne]
  exact hed

end Papers.arxiv_2111_04262
