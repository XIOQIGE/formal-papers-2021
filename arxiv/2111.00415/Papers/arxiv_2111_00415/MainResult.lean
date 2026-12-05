module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelly Guest, Andrew Johnson, Peter Johnson,
   William Jones, Yuki Takahashi, Zhichun (Joy) Zhang, "Graphs with prescribed radius, diameter,
   and center", arXiv:2111.00415 (v1), https://arxiv.org/abs/2111.00415. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2111_00415.Extremes
public import Papers.arxiv_2111_00415.StandardMethod

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Hub-and-Ladder Base Family, Main Realization Theorem, and Full Center Classification

This module formalizes under standard Lean axioms the general hub-and-ladder single-center graph
family, the main existence theorem for prescribed radius, diameter, and center across the entire
strict interior parameter range $2 \le r < d \le 2r$, and the complete necessary-and-sufficient
synthesis across all $1 \le r \le d \le 2r$:

1. **Hub-and-ladder base graph (`fig5Graph r n`) and metric structure**:
   construction of the $(4r + 4n + 1)$-vertex simple graph consisting of a central hub adjacent
   to the four corner vertices of a $2r \times 2$ ladder together with four pendant paths of
   length $n$ attached to those corners, closed-form shortest-path distances, explicit intermediate
   distance and eccentricity identities, unique centrality of the hub with $\mathrm{rad}(X) = r$
   and $\mathrm{diam}(X) = r + n + 1$ for $n + 1 \le r$, and sharpness $\mathrm{rad}(X) = n + 1$
   when $1 \le r < n + 1$.
2. **Main realization theorem (`prescribedCenterGraph`, `thm_one_prescribed_rad_diam_center`)**:
   realization of every nonempty finite simple graph $H$ as the induced center of a connected
   finite simple graph $G$ with $\mathrm{rad}(G) = r$ and $\mathrm{diam}(G) = d$ for all integers
   $2 \le r < d \le 2r$ via central-vertex replacement on `fig5Graph r (d - r - 1)`.
3. **Cross-reference disproof and unified classification**:
   counterexamples establishing that disconnected centers such as $\overline{K_2}$ at
   $(r, d) = (2, 3)$ cannot be realized by disjoint path attachment (`attachDisjointPaths`), a
   unified necessary-and-sufficient characterization across all $1 \le r \le d \le 2r$, and a
   concrete disconnected non-complete benchmark $K_1 \sqcup K_2$ at $(r, d) = (3, 5)$.

## Main declarations

* Hub-and-ladder family and metrics: `fig5Hub`, `fig5V`, `fig5U`, `fig5X`, `fig5W`, `fig5Y`,
  `fig5RightEnd`, `fig5Graph`, `hubDist`, `railDist`, `connected_fig5Graph`,
  `dist_fig5Graph_inl_inr`, `dist_fig5Graph_inr_inr`, `eccent_fig5Graph_hub`,
  `dist_fig5Graph_v11_rightEnd`, `dist_fig5Graph_v11_w_end`, `dist_fig5Graph_v11_vr_plus_one_two`,
  `eccent_fig5Graph_v11`, `eccent_fig5Graph_inr_ge`, `dist_fig5Graph_vr1_rightEnd`,
  `dist_fig5Graph_vr1_y_end`, `eccent_fig5Graph_mid`, `fig5Graph_spec_of_le`,
  `toNat_radius_fig5Graph_of_lt`, `lemma_one_fig5Graph`.
* Main realization and classification: `prescribedCenterGraph`, `prescribedCenterGraph_spec`,
  `thm_one_prescribed_rad_diam_center`, `thm_one_via_prop_one`,
  `not_connected_attachDisjointPaths_bot_fin_two`, `thm_one_not_attachDisjointPaths_of_two_le`,
  `thm_one_not_prop_two_self_centered`, `exists_connected_prescribed_rad_diam_center_iff`,
  `disconnectedK1K2`, `prescribedCenterGraph_three_five_disconnectedK1K2`.

## Source correspondence

Corresponds to `GraphsPrescribed.tex` (`arXiv:2111.00415v1`):
* Section 1, lines 112–113 (overarching classification question across $1 \le r \le d \le 2r$):
  `exists_connected_prescribed_rad_diam_center_iff`.
* Section 3, Lemma 1, Figure 5 (`fig5.png`), and proof equations (lines 185–200):
  `fig5Graph`, `eccent_fig5Graph_hub`, `dist_fig5Graph_v11_w_end`,
  `dist_fig5Graph_v11_vr_plus_one_two`, `eccent_fig5Graph_v11`, `eccent_fig5Graph_inr_ge`,
  `dist_fig5Graph_vr1_y_end`, `eccent_fig5Graph_mid`, `fig5Graph_spec_of_le`,
  `toNat_radius_fig5Graph_of_lt`, `lemma_one_fig5Graph`.
* Section 3, Theorem 1 (lines 202–204):
  `prescribedCenterGraph`, `prescribedCenterGraph_spec`, `thm_one_prescribed_rad_diam_center`,
  `thm_one_via_prop_one`, `not_connected_attachDisjointPaths_bot_fin_two`,
  `thm_one_not_attachDisjointPaths_of_two_le`, `thm_one_not_prop_two_self_centered`.

## Formalization Notes

In `arXiv:2111.00415v1`, Section 3, Theorem 1 (line 203), the concluding sentence states that for
all $2 \le r < d \le 2r$ and every graph $H$, the realizing graph $G$ is `"obtainable from some
graph by the method of Proposition 2"`. Because Proposition 2 (`attachDisjointPaths`) attaches
disjoint paths to a connected self-centered graph (and Section 2.4, line 171 explicitly notes that
this strategy is applicable only when $H$ is connected), this is a cross-reference slip for
Proposition 1 (`replaceVertexWith`, applied to the single-center base graph $X$ of Lemma 1 with
$n = d - r - 1$). Specifically, for $r = 2$, $d = 3$, and $H = \overline{K_2}$
(`⊥ : SimpleGraph (Fin 2)`), attaching paths directly to $H$ yields a disconnected graph
(`not_connected_attachDisjointPaths_bot_fin_two`), and no finite graph $B$ and path order
$t \ge 2$ (nor any self-centered finite graph $B$ and arbitrary $t \in \mathbb{N}$) produces a
connected graph `attachDisjointPaths B t` of radius $2$, diameter $3$, and center isomorphic to
$\overline{K_2}$ (`thm_one_not_attachDisjointPaths_of_two_le`,
`thm_one_not_prop_two_self_centered`), whereas `replaceVertexWith` succeeds unconditionally via
`thm_one_via_prop_one`.
-/

public section

namespace Papers.arxiv_2111_00415

universe u

/-! ### Hub-and-ladder graph family and vertex constructors -/

/-- Central hub vertex `h` of the `(4 * r + 4 * n + 1)`-vertex hub-and-ladder graph. -/
def fig5Hub (r n : ℕ) : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 := .inl ()

/-- Definitional unfolding of `fig5Hub`. -/
theorem fig5Hub_def (r n : ℕ) : fig5Hub r n = .inl () := by rfl

/-- Ladder vertex `(i, j)` of the `2r × 2` central grid inside the hub-and-ladder graph. -/
def fig5V (r n : ℕ) (i : Fin (2 * r)) (j : Fin 2) : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 :=
  .inr (⟨n + i.val, by omega⟩, j)

/-- Definitional unfolding of `fig5V`. -/
theorem fig5V_def (r n : ℕ) (i : Fin (2 * r)) (j : Fin 2) :
    fig5V r n i j = .inr (⟨n + i.val, by omega⟩, j) := by rfl

/-- Upper-left pendant path vertex `u_{k+1}` attached at corner `v_{1,1}` (`j = 0`). -/
def fig5U (r n : ℕ) (k : Fin n) : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 :=
  .inr (⟨n - 1 - k.val, by omega⟩, 0)

/-- Definitional unfolding of `fig5U`. -/
theorem fig5U_def (r n : ℕ) (k : Fin n) :
    fig5U r n k = .inr (⟨n - 1 - k.val, by omega⟩, 0) := by rfl

/-- Lower-left pendant path vertex `x_{k+1}` attached at corner `v_{1,2}` (`j = 1`). -/
def fig5X (r n : ℕ) (k : Fin n) : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 :=
  .inr (⟨n - 1 - k.val, by omega⟩, 1)

/-- Definitional unfolding of `fig5X`. -/
theorem fig5X_def (r n : ℕ) (k : Fin n) :
    fig5X r n k = .inr (⟨n - 1 - k.val, by omega⟩, 1) := by rfl

/-- Upper-right pendant path vertex `w_{k+1}` attached at corner `v_{2r,1}` (`j = 0`). -/
def fig5W (r n : ℕ) (k : Fin n) : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 :=
  .inr (⟨n + 2 * r + k.val, by omega⟩, 0)

/-- Definitional unfolding of `fig5W`. -/
theorem fig5W_def (r n : ℕ) (k : Fin n) :
    fig5W r n k = .inr (⟨n + 2 * r + k.val, by omega⟩, 0) := by rfl

/-- Lower-right pendant path vertex `y_{k+1}` attached at corner `v_{2r,2}` (`j = 1`). -/
def fig5Y (r n : ℕ) (k : Fin n) : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 :=
  .inr (⟨n + 2 * r + k.val, by omega⟩, 1)

/-- Definitional unfolding of `fig5Y`. -/
theorem fig5Y_def (r n : ℕ) (k : Fin n) :
    fig5Y r n k = .inr (⟨n + 2 * r + k.val, by omega⟩, 1) := by rfl

/-- Rightmost endpoint on rail `j` of the hub-and-ladder graph when `1 ≤ r` (coinciding with `w_n`
or `y_n` when `1 ≤ n`, and with `v_{2r,1}` or `v_{2r,2}` when `n = 0`). -/
def fig5RightEnd (r n : ℕ) (hr : 1 ≤ r) (j : Fin 2) : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 :=
  .inr (⟨2 * r + 2 * n - 1, by omega⟩, j)

/-- Definitional unfolding of `fig5RightEnd`. -/
theorem fig5RightEnd_def (r n : ℕ) (hr : 1 ≤ r) (j : Fin 2) :
    fig5RightEnd r n hr j = .inr (⟨2 * r + 2 * n - 1, by omega⟩, j) := by rfl

/-- When `1 ≤ n`, the upper-rail right endpoint `fig5RightEnd r n hr 0` equals `w_n`. -/
theorem fig5RightEnd_zero_eq_fig5W {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    fig5RightEnd r n hr 0 = fig5W r n ⟨n - 1, by omega⟩ := by
  rw [fig5RightEnd_def, fig5W_def]; congr 2; ext; dsimp; omega

/-- When `1 ≤ n`, the lower-rail right endpoint `fig5RightEnd r n hr 1` equals `y_n`. -/
theorem fig5RightEnd_one_eq_fig5Y {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    fig5RightEnd r n hr 1 = fig5Y r n ⟨n - 1, by omega⟩ := by
  rw [fig5RightEnd_def, fig5Y_def]; congr 2; ext; dsimp; omega

/-- Hub-and-ladder base graph on `Unit ⊕ Fin (2 * r + 2 * n) × Fin 2`: two rails of order
`2 * r + 2 * n`, rungs across the middle `2 * r` positions `[n, n + 2 * r)`, and a central hub
adjacent to the four ladder corners at positions `n` and `n + 2 * r - 1`. -/
def fig5Graph (r n : ℕ) : SimpleGraph (Unit ⊕ Fin (2 * r + 2 * n) × Fin 2) where
  Adj
    | .inl (), .inl () => False
    | .inl (), .inr (p, _) =>
      n ≤ p.val ∧ p.val < n + 2 * r ∧ (p.val = n ∨ p.val + 1 = n + 2 * r)
    | .inr (p, _), .inl () =>
      n ≤ p.val ∧ p.val < n + 2 * r ∧ (p.val = n ∨ p.val + 1 = n + 2 * r)
    | .inr (p₁, j₁), .inr (p₂, j₂) =>
      (j₁ = j₂ ∧ (SimpleGraph.pathGraph (2 * r + 2 * n)).Adj p₁ p₂) ∨
        (p₁ = p₂ ∧ j₁ ≠ j₂ ∧ n ≤ p₁.val ∧ p₁.val < n + 2 * r)
  symm := by
    refine ⟨?_⟩
    rintro (⟨⟩ | ⟨p₁, j₁⟩) (⟨⟩ | ⟨p₂, j₂⟩) hab
    · exact False.elim hab
    · exact hab
    · exact hab
    · rcases hab with ⟨hj, hp⟩ | ⟨hp, hj, hle, hlt⟩
      · exact .inl ⟨hj.symm, hp.symm⟩
      · subst hp; exact .inr ⟨rfl, hj.symm, hle, hlt⟩
  loopless := by
    refine ⟨fun a ha ↦ ?_⟩
    cases a with
    | inl u => exact ha
    | inr p =>
      rcases ha with ⟨_, hp⟩ | ⟨_, hj, _, _⟩
      · exact (SimpleGraph.pathGraph (2 * r + 2 * n)).loopless.irrefl p.1 hp
      · exact hj rfl

/-- Definitional unfolding of the adjacency relation of `fig5Graph`. -/
theorem fig5Graph_def (r n : ℕ) :
    (fig5Graph r n).Adj = fun a b ↦ match a, b with
      | .inl (), .inl () => False
      | .inl (), .inr (p, _) =>
        n ≤ p.val ∧ p.val < n + 2 * r ∧ (p.val = n ∨ p.val + 1 = n + 2 * r)
      | .inr (p, _), .inl () =>
        n ≤ p.val ∧ p.val < n + 2 * r ∧ (p.val = n ∨ p.val + 1 = n + 2 * r)
      | .inr (p₁, j₁), .inr (p₂, j₂) =>
        (j₁ = j₂ ∧ (SimpleGraph.pathGraph (2 * r + 2 * n)).Adj p₁ p₂) ∨
          (p₁ = p₂ ∧ j₁ ≠ j₂ ∧ n ≤ p₁.val ∧ p₁.val < n + 2 * r) := by rfl

/-- The hub is not self-adjacent in `fig5Graph r n`. -/
theorem fig5Graph_adj_inl_inl {r n : ℕ} :
    ¬ (fig5Graph r n).Adj (.inl ()) (.inl ()) := by intro h; exact h

/-- Adjacency between the hub `.inl ()` and a rail vertex `.inr (p, j)` in `fig5Graph r n`. -/
@[simp, grind =]
theorem fig5Graph_adj_inl_inr {r n : ℕ} {p : Fin (2 * r + 2 * n)} {j : Fin 2} :
    (fig5Graph r n).Adj (.inl ()) (.inr (p, j)) ↔
      n ≤ p.val ∧ p.val < n + 2 * r ∧ (p.val = n ∨ p.val + 1 = n + 2 * r) := by rfl

/-- Adjacency between a rail vertex `.inr (p, j)` and the hub `.inl ()` in `fig5Graph r n`. -/
@[simp, grind =]
theorem fig5Graph_adj_inr_inl {r n : ℕ} {p : Fin (2 * r + 2 * n)} {j : Fin 2} :
    (fig5Graph r n).Adj (.inr (p, j)) (.inl ()) ↔
      n ≤ p.val ∧ p.val < n + 2 * r ∧ (p.val = n ∨ p.val + 1 = n + 2 * r) := by rfl

/-- Adjacency between two rail vertices `.inr (p₁, j₁)` and `.inr (p₂, j₂)` in `fig5Graph r n`. -/
@[simp, grind =]
theorem fig5Graph_adj_inr_inr {r n : ℕ} {p₁ p₂ : Fin (2 * r + 2 * n)} {j₁ j₂ : Fin 2} :
    (fig5Graph r n).Adj (.inr (p₁, j₁)) (.inr (p₂, j₂)) ↔
      (j₁ = j₂ ∧ (SimpleGraph.pathGraph (2 * r + 2 * n)).Adj p₁ p₂) ∨
        (p₁ = p₂ ∧ j₁ ≠ j₂ ∧ n ≤ p₁.val ∧ p₁.val < n + 2 * r) := by rfl

/-- Decidable adjacency on `fig5Graph r n`. -/
instance instDecidableRelFig5GraphAdj (r n : ℕ) : DecidableRel (fig5Graph r n).Adj
  | .inl (), .inl () => isFalse fig5Graph_adj_inl_inl
  | .inl (), .inr (_, _) => decidable_of_iff' _ fig5Graph_adj_inl_inr
  | .inr (_, _), .inl () => decidable_of_iff' _ fig5Graph_adj_inr_inl
  | .inr (_, _), .inr (_, _) => decidable_of_iff' _ fig5Graph_adj_inr_inr

/-- For `1 ≤ r`, the hub is adjacent to both left ladder corners `v_{1,1}` and `v_{1,2}`. -/
theorem adj_fig5Graph_hub_leftCorner {r n : ℕ} (hr : 1 ≤ r) (j : Fin 2) :
    (fig5Graph r n).Adj (fig5Hub r n) (fig5V r n ⟨0, by omega⟩ j) := by
  rw [fig5Hub_def, fig5V_def, fig5Graph_adj_inl_inr]; dsimp; omega

/-- For `1 ≤ r`, the hub is adjacent to both right ladder corners `v_{2r,1}` and `v_{2r,2}`. -/
theorem adj_fig5Graph_hub_rightCorner {r n : ℕ} (hr : 1 ≤ r) (j : Fin 2) :
    (fig5Graph r n).Adj (fig5Hub r n) (fig5V r n ⟨2 * r - 1, by omega⟩ j) := by
  rw [fig5Hub_def, fig5V_def, fig5Graph_adj_inl_inr]; dsimp; omega

/-- Every ladder column `i : Fin (2 * r)` forms a vertical rung `v_{i+1,1} - v_{i+1,2}`. -/
theorem adj_fig5Graph_rung {r n : ℕ} (i : Fin (2 * r)) :
    (fig5Graph r n).Adj (fig5V r n i 0) (fig5V r n i 1) := by
  rw [fig5V_def, fig5V_def, fig5Graph_adj_inr_inr]
  refine .inr ⟨rfl, by decide, ?_, ?_⟩ <;> dsimp <;> omega

/-! ### Closed-form distances and connectivity of `fig5Graph` -/

/-- Shortest-path distance from the hub to a rail coordinate `p` when `1 ≤ r`. -/
def hubDist (r n p : ℕ) : ℕ :=
  1 + min (Nat.dist p n) (Nat.dist p (n + 2 * r - 1))

/-- Unapplied definitional unfolding of `hubDist`. -/
theorem hubDist_def :
    hubDist = fun r n p ↦ 1 + min (Nat.dist p n) (Nat.dist p (n + 2 * r - 1)) := by rfl

/-- Evaluation of `hubDist r n p`. -/
@[simp, grind =]
theorem hubDist_apply (r n p : ℕ) :
    hubDist r n p = 1 + min (Nat.dist p n) (Nat.dist p (n + 2 * r - 1)) := by rfl

/-- Shortest-path distance between rail coordinates `(p₁, j₁)` and `(p₂, j₂)` avoiding the hub
when `1 ≤ r`. -/
def railDist (r n p₁ p₂ : ℕ) (j₁ j₂ : Fin 2) : ℕ :=
  if j₁ = j₂ then Nat.dist p₁ p₂
  else if max p₁ p₂ < n then (n - p₁) + 1 + (n - p₂)
  else if n + 2 * r - 1 < min p₁ p₂ then (p₁ - (n + 2 * r - 1)) + 1 + (p₂ - (n + 2 * r - 1))
  else Nat.dist p₁ p₂ + 1

/-- Unapplied definitional unfolding of `railDist`. -/
theorem railDist_def :
    railDist = fun r n p₁ p₂ j₁ j₂ ↦
      if j₁ = j₂ then Nat.dist p₁ p₂
      else if max p₁ p₂ < n then (n - p₁) + 1 + (n - p₂)
      else if n + 2 * r - 1 < min p₁ p₂ then
        (p₁ - (n + 2 * r - 1)) + 1 + (p₂ - (n + 2 * r - 1))
      else Nat.dist p₁ p₂ + 1 := by rfl

/-- Evaluation of `railDist r n p₁ p₂ j₁ j₂`. -/
@[simp, grind =]
theorem railDist_apply (r n p₁ p₂ : ℕ) (j₁ j₂ : Fin 2) :
    railDist r n p₁ p₂ j₁ j₂ =
      if j₁ = j₂ then Nat.dist p₁ p₂
      else if max p₁ p₂ < n then (n - p₁) + 1 + (n - p₂)
      else if n + 2 * r - 1 < min p₁ p₂ then
        (p₁ - (n + 2 * r - 1)) + 1 + (p₂ - (n + 2 * r - 1))
      else Nat.dist p₁ p₂ + 1 := by rfl

private def fig5RailHom (r n : ℕ) (j : Fin 2) :
    SimpleGraph.pathGraph (2 * r + 2 * n) →g fig5Graph r n where
  toFun p := .inr (p, j)
  map_rel' hp := .inl ⟨rfl, hp⟩

private lemma edist_fig5Graph_same_rail_le (r n : ℕ) (p₁ p₂ : Fin (2 * r + 2 * n)) (j : Fin 2) :
    (fig5Graph r n).edist (.inr (p₁, j)) (.inr (p₂, j)) ≤ (Nat.dist p₁.val p₂.val : ℕ) := by
  have h := (fig5RailHom r n j).edist_le p₁ p₂
  rwa [SimpleGraph.edist_pathGraph, ← SimpleGraph.dist_pathGraph,
    SimpleGraph.dist_pathGraph_eq_natDist] at h

private lemma edist_fig5Graph_inl_inr_le {r n : ℕ} (hr : 1 ≤ r) (p : Fin (2 * r + 2 * n))
    (j : Fin 2) :
    (fig5Graph r n).edist (.inl ()) (.inr (p, j)) ≤ (hubDist r n p.val : ℕ) := by
  let pL : Fin (2 * r + 2 * n) := ⟨n, by omega⟩
  let pR : Fin (2 * r + 2 * n) := ⟨n + 2 * r - 1, by omega⟩
  have hadjL : (fig5Graph r n).Adj (.inl ()) (.inr (pL, j)) := by
    rw [fig5Graph_adj_inl_inr]; dsimp [pL]; omega
  have hadjR : (fig5Graph r n).Adj (.inl ()) (.inr (pR, j)) := by
    rw [fig5Graph_adj_inl_inr]; dsimp [pR]; omega
  have hL : (fig5Graph r n).edist (.inl ()) (.inr (p, j)) ≤ (1 + Nat.dist p.val n : ℕ) := by
    calc (fig5Graph r n).edist (.inl ()) (.inr (p, j))
        ≤ (fig5Graph r n).edist (.inl ()) (.inr (pL, j)) +
            (fig5Graph r n).edist (.inr (pL, j)) (.inr (p, j)) := SimpleGraph.edist_triangle
      _ ≤ 1 + (Nat.dist pL.val p.val : ℕ) :=
          add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadjL).le
            (edist_fig5Graph_same_rail_le r n pL p j)
      _ = (1 + Nat.dist p.val n : ℕ) := by dsimp [pL]; rw [Nat.dist_comm]; push_cast; rfl
  have hR : (fig5Graph r n).edist (.inl ()) (.inr (p, j)) ≤
      (1 + Nat.dist p.val (n + 2 * r - 1) : ℕ) := by
    calc (fig5Graph r n).edist (.inl ()) (.inr (p, j))
        ≤ (fig5Graph r n).edist (.inl ()) (.inr (pR, j)) +
            (fig5Graph r n).edist (.inr (pR, j)) (.inr (p, j)) := SimpleGraph.edist_triangle
      _ ≤ 1 + (Nat.dist pR.val p.val : ℕ) :=
          add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadjR).le
            (edist_fig5Graph_same_rail_le r n pR p j)
      _ = (1 + Nat.dist p.val (n + 2 * r - 1) : ℕ) := by
          dsimp [pR]; rw [Nat.dist_comm]; push_cast; rfl
  rw [hubDist_apply]
  by_cases hle : Nat.dist p.val n ≤ Nat.dist p.val (n + 2 * r - 1)
  · rwa [min_eq_left hle]
  · rwa [min_eq_right (le_of_not_ge hle)]

/-- For `1 ≤ r`, the hub-and-ladder graph `fig5Graph r n` is connected. -/
theorem connected_fig5Graph {r n : ℕ} (hr : 1 ≤ r) : (fig5Graph r n).Connected := by
  have : Nonempty (Unit ⊕ Fin (2 * r + 2 * n) × Fin 2) := ⟨.inl ()⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl (), ?_⟩
  rintro (⟨⟩ | ⟨p, j⟩)
  · exact .rfl
  · rw [← SimpleGraph.edist_ne_top_iff_reachable]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edist_fig5Graph_inl_inr_le hr p j)

private lemma edist_fig5Graph_railDist_le {r n : ℕ} (hr : 1 ≤ r)
    (p₁ p₂ : Fin (2 * r + 2 * n)) (j₁ j₂ : Fin 2) :
    (fig5Graph r n).edist (.inr (p₁, j₁)) (.inr (p₂, j₂)) ≤
      (railDist r n p₁.val p₂.val j₁ j₂ : ℕ) := by
  by_cases hj : j₁ = j₂
  · subst hj
    simpa [railDist_apply] using edist_fig5Graph_same_rail_le r n p₁ p₂ j₁
  · let q : Fin (2 * r + 2 * n) :=
      ⟨min (max (min p₁.val p₂.val) n) (n + 2 * r - 1), by omega⟩
    have hrung : (fig5Graph r n).Adj (.inr (q, j₁)) (.inr (q, j₂)) := by
      rw [fig5Graph_adj_inr_inr]
      exact .inr ⟨rfl, hj, by dsimp [q]; omega, by dsimp [q]; omega⟩
    have hstep : (fig5Graph r n).edist (.inr (p₁, j₁)) (.inr (p₂, j₂)) ≤
        (Nat.dist p₁.val q.val + 1 + Nat.dist q.val p₂.val : ℕ) := by
      calc (fig5Graph r n).edist (.inr (p₁, j₁)) (.inr (p₂, j₂))
          ≤ (fig5Graph r n).edist (.inr (p₁, j₁)) (.inr (q, j₁)) +
              ((fig5Graph r n).edist (.inr (q, j₁)) (.inr (q, j₂)) +
                (fig5Graph r n).edist (.inr (q, j₂)) (.inr (p₂, j₂))) :=
            (SimpleGraph.edist_triangle (v := Sum.inr (q, j₁))).trans
              (add_le_add le_rfl (SimpleGraph.edist_triangle (v := Sum.inr (q, j₂))))
        _ ≤ (Nat.dist p₁.val q.val : ℕ) + (1 + (Nat.dist q.val p₂.val : ℕ)) :=
            add_le_add (edist_fig5Graph_same_rail_le r n p₁ q j₁)
              (add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hrung).le
                (edist_fig5Graph_same_rail_le r n q p₂ j₂))
        _ = (Nat.dist p₁.val q.val + 1 + Nat.dist q.val p₂.val : ℕ) := by
            push_cast; exact (add_assoc _ _ _).symm
    refine hstep.trans_eq ?_
    congr 1
    rw [railDist_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
    dsimp only [q, Nat.dist]
    split_ifs <;> omega

private lemma edist_fig5Graph_inr_inr_le {r n : ℕ} (hr : 1 ≤ r)
    (p₁ p₂ : Fin (2 * r + 2 * n)) (j₁ j₂ : Fin 2) :
    (fig5Graph r n).edist (.inr (p₁, j₁)) (.inr (p₂, j₂)) ≤
      (min (railDist r n p₁.val p₂.val j₁ j₂)
        (hubDist r n p₁.val + hubDist r n p₂.val) : ℕ) := by
  have hhub : (fig5Graph r n).edist (.inr (p₁, j₁)) (.inr (p₂, j₂)) ≤
      (hubDist r n p₁.val + hubDist r n p₂.val : ℕ) := by
    calc (fig5Graph r n).edist (.inr (p₁, j₁)) (.inr (p₂, j₂))
        ≤ (fig5Graph r n).edist (.inr (p₁, j₁)) (.inl ()) +
            (fig5Graph r n).edist (.inl ()) (.inr (p₂, j₂)) := SimpleGraph.edist_triangle
      _ = (fig5Graph r n).edist (.inl ()) (.inr (p₁, j₁)) +
            (fig5Graph r n).edist (.inl ()) (.inr (p₂, j₂)) := by
          rw [SimpleGraph.edist_comm]
      _ ≤ (hubDist r n p₁.val : ℕ) + (hubDist r n p₂.val : ℕ) :=
          add_le_add (edist_fig5Graph_inl_inr_le hr p₁ j₁) (edist_fig5Graph_inl_inr_le hr p₂ j₂)
      _ = (hubDist r n p₁.val + hubDist r n p₂.val : ℕ) := by push_cast; rfl
  have hrail := edist_fig5Graph_railDist_le hr p₁ p₂ j₁ j₂
  by_cases hle : railDist r n p₁.val p₂.val j₁ j₂ ≤ hubDist r n p₁.val + hubDist r n p₂.val
  · rwa [min_eq_left hle]
  · rwa [min_eq_right (le_of_not_ge hle)]

private def fig5Metric (r n : ℕ) :
    Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 → Unit ⊕ Fin (2 * r + 2 * n) × Fin 2 → ℕ
  | .inl (), .inl () => 0
  | .inl (), .inr (p, _) => hubDist r n p.val
  | .inr (p, _), .inl () => hubDist r n p.val
  | .inr (p₁, j₁), .inr (p₂, j₂) =>
    min (railDist r n p₁.val p₂.val j₁ j₂) (hubDist r n p₁.val + hubDist r n p₂.val)

private lemma fig5Metric_self (r n : ℕ) (b : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2) :
    fig5Metric r n b b = 0 := by
  cases b with
  | inl u => cases u; rfl
  | inr q => simp [fig5Metric]

private lemma hubDist_step_of_adj {r n : ℕ} {p₁ p₂ : Fin (2 * r + 2 * n)} {j₁ j₂ : Fin 2}
    (hadj : (fig5Graph r n).Adj (.inr (p₁, j₁)) (.inr (p₂, j₂))) :
    hubDist r n p₁.val ≤ hubDist r n p₂.val + 1 := by
  rcases hadj with ⟨_, hp⟩ | ⟨hp, _, _, _⟩
  · have hstep := SimpleGraph.pathGraph_adj.mp hp
    simp only [hubDist_apply, Nat.dist]
    omega
  · subst hp
    omega

private lemma railDist_step_of_adj {r n : ℕ} (hr : 1 ≤ r)
    {p₁ p₂ : Fin (2 * r + 2 * n)} {j₁ j₂ : Fin 2}
    (hadj : (fig5Graph r n).Adj (.inr (p₁, j₁)) (.inr (p₂, j₂))) (p₀ : ℕ) (j₀ : Fin 2) :
    railDist r n p₁.val p₀ j₁ j₀ ≤ railDist r n p₂.val p₀ j₂ j₀ + 1 := by
  rcases hadj with ⟨hj, hp⟩ | ⟨hp, hj, hle, hlt⟩
  · subst hj
    have hstep := SimpleGraph.pathGraph_adj.mp hp
    simp only [railDist_apply, Nat.dist]
    split_ifs <;> omega
  · subst hp
    have hj_iff : (j₁ = j₀) ↔ (j₂ ≠ j₀) := by fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₀ <;>
      simp_all
    simp only [railDist_apply, Nat.dist]
    split_ifs <;> omega

private lemma fig5Metric_step {r n : ℕ} (hr : 1 ≤ r)
    {u v : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2} (hadj : (fig5Graph r n).Adj u v)
    (b : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2) :
    fig5Metric r n u b ≤ fig5Metric r n v b + 1 := by
  cases b with
  | inl u₀ =>
    cases u₀
    cases u with
    | inl u₁ =>
      cases u₁; simp [fig5Metric]
    | inr p₁ =>
      cases v with
      | inl v₁ =>
        cases v₁
        rw [fig5Graph_adj_inr_inl] at hadj
        simp only [fig5Metric, hubDist_apply, Nat.dist]
        omega
      | inr p₂ =>
        exact hubDist_step_of_adj hadj
  | inr q₀ =>
    obtain ⟨p₀, j₀⟩ := q₀
    cases u with
    | inl u₁ =>
      cases u₁
      cases v with
      | inl v₁ => exact False.elim hadj
      | inr p₂ =>
        obtain ⟨p₂, j₂⟩ := p₂
        rw [fig5Graph_adj_inl_inr] at hadj
        simp only [fig5Metric, hubDist_apply, railDist_apply, Nat.dist]
        split_ifs <;> omega
    | inr p₁ =>
      obtain ⟨p₁, j₁⟩ := p₁
      cases v with
      | inl v₁ =>
        cases v₁
        rw [fig5Graph_adj_inr_inl] at hadj
        have hp₁ : hubDist r n p₁.val = 1 := by
          simp only [hubDist_apply, Nat.dist]; omega
        simp only [fig5Metric, hp₁]
        omega
      | inr p₂ =>
        obtain ⟨p₂, j₂⟩ := p₂
        have h1 := railDist_step_of_adj hr hadj p₀.val j₀
        have h2 := hubDist_step_of_adj hadj
        simp only [fig5Metric]
        omega

private lemma fig5Metric_le_walk_length {r n : ℕ} (hr : 1 ≤ r)
    {a b : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2} (w : (fig5Graph r n).Walk a b) :
    fig5Metric r n a b ≤ w.length := by
  induction w with
  | nil => simp [fig5Metric_self]
  | @cons u v _ hadj q ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (fig5Metric_step hr hadj _).trans (Nat.add_le_add_right ih 1)

private lemma edist_fig5Graph_eq_fig5Metric {r n : ℕ} (hr : 1 ≤ r)
    (a b : Unit ⊕ Fin (2 * r + 2 * n) × Fin 2) :
    (fig5Graph r n).edist a b = (fig5Metric r n a b : ℕ) := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (fig5Metric_le_walk_length hr w))
  cases a with
  | inl u =>
    cases u
    cases b with
    | inl v => cases v; simp [fig5Metric]
    | inr q => exact edist_fig5Graph_inl_inr_le hr q.1 q.2
  | inr p =>
    cases b with
    | inl v =>
      cases v
      rw [SimpleGraph.edist_comm]
      exact edist_fig5Graph_inl_inr_le hr p.1 p.2
    | inr q => exact edist_fig5Graph_inr_inr_le hr p.1 q.1 p.2 q.2

/-- Extended distance from the hub `.inl ()` to `.inr (p, j)` in `fig5Graph r n` for `1 ≤ r`. -/
theorem edist_fig5Graph_inl_inr {r n : ℕ} (hr : 1 ≤ r) (p : Fin (2 * r + 2 * n)) (j : Fin 2) :
    (fig5Graph r n).edist (.inl ()) (.inr (p, j)) = (hubDist r n p.val : ℕ) :=
  edist_fig5Graph_eq_fig5Metric hr (.inl ()) (.inr (p, j))

/-- Extended distance from `.inr (p, j)` to the hub `.inl ()` in `fig5Graph r n` for `1 ≤ r`. -/
theorem edist_fig5Graph_inr_inl {r n : ℕ} (hr : 1 ≤ r) (p : Fin (2 * r + 2 * n)) (j : Fin 2) :
    (fig5Graph r n).edist (.inr (p, j)) (.inl ()) = (hubDist r n p.val : ℕ) :=
  edist_fig5Graph_eq_fig5Metric hr (.inr (p, j)) (.inl ())

/-- Extended distance between two rail vertices in `fig5Graph r n` for `1 ≤ r`. -/
theorem edist_fig5Graph_inr_inr {r n : ℕ} (hr : 1 ≤ r)
    (p₁ p₂ : Fin (2 * r + 2 * n)) (j₁ j₂ : Fin 2) :
    (fig5Graph r n).edist (.inr (p₁, j₁)) (.inr (p₂, j₂)) =
      (min (railDist r n p₁.val p₂.val j₁ j₂)
        (hubDist r n p₁.val + hubDist r n p₂.val) : ℕ) :=
  edist_fig5Graph_eq_fig5Metric hr (.inr (p₁, j₁)) (.inr (p₂, j₂))

/-- Self-distance of the hub `.inl ()` in `fig5Graph r n` is `0`. -/
@[grind =]
theorem dist_fig5Graph_inl_inl {r n : ℕ} :
    (fig5Graph r n).dist (.inl ()) (.inl ()) = 0 :=
  SimpleGraph.dist_self

/-- Shortest-path distance from the hub `.inl ()` to `.inr (p, j)` in `fig5Graph r n` for
`1 ≤ r`. -/
@[simp]
theorem dist_fig5Graph_inl_inr {r n : ℕ} (hr : 1 ≤ r) (p : Fin (2 * r + 2 * n)) (j : Fin 2) :
    (fig5Graph r n).dist (.inl ()) (.inr (p, j)) = hubDist r n p.val := by
  rw [SimpleGraph.dist, edist_fig5Graph_inl_inr hr, ENat.toNat_natCast]

/-- Shortest-path distance from `.inr (p, j)` to the hub `.inl ()` in `fig5Graph r n` for
`1 ≤ r`. -/
@[simp]
theorem dist_fig5Graph_inr_inl {r n : ℕ} (hr : 1 ≤ r) (p : Fin (2 * r + 2 * n)) (j : Fin 2) :
    (fig5Graph r n).dist (.inr (p, j)) (.inl ()) = hubDist r n p.val := by
  rw [SimpleGraph.dist, edist_fig5Graph_inr_inl hr, ENat.toNat_natCast]

/-- Shortest-path distance between two rail vertices `.inr (p₁, j₁)` and `.inr (p₂, j₂)` in
`fig5Graph r n` for `1 ≤ r`. -/
@[simp]
theorem dist_fig5Graph_inr_inr {r n : ℕ} (hr : 1 ≤ r)
    (p₁ p₂ : Fin (2 * r + 2 * n)) (j₁ j₂ : Fin 2) :
    (fig5Graph r n).dist (.inr (p₁, j₁)) (.inr (p₂, j₂)) =
      min (railDist r n p₁.val p₂.val j₁ j₂) (hubDist r n p₁.val + hubDist r n p₂.val) := by
  rw [SimpleGraph.dist, edist_fig5Graph_inr_inr hr, ENat.toNat_natCast]

/-! ### Explicit distance, eccentricity, center, radius, and diameter identities -/

/-- For `1 ≤ r`, the hub `fig5Hub r n` has eccentricity `max r (n + 1)` in `fig5Graph r n`. -/
theorem eccent_fig5Graph_hub {r n : ℕ} (hr : 1 ≤ r) :
    (fig5Graph r n).eccent (fig5Hub r n) = ((max r (n + 1) : ℕ) : ℕ∞) := by
  rw [fig5Hub_def]
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.eccent_le_iff]
    rintro (⟨⟩ | ⟨p, j⟩)
    · simp
    · rw [edist_fig5Graph_inl_inr hr, Nat.cast_le]
      have hp := p.isLt
      simp only [hubDist_apply, Nat.dist]
      omega
  · by_cases hle : n + 1 ≤ r
    · rw [max_eq_left hle]
      let pMid : Fin (2 * r + 2 * n) := ⟨n + r - 1, by omega⟩
      have hmid : hubDist r n pMid.val = r := by
        simp only [hubDist_apply, pMid, Nat.dist]; omega
      calc (r : ℕ∞) = (fig5Graph r n).edist (.inl ()) (.inr (pMid, 0)) := by
              rw [edist_fig5Graph_inl_inr hr, hmid]
        _ ≤ (fig5Graph r n).eccent (.inl ()) := (fig5Graph r n).edist_le_eccent
    · rw [max_eq_right (le_of_not_ge hle)]
      let pTip : Fin (2 * r + 2 * n) := ⟨0, by omega⟩
      have htip : hubDist r n pTip.val = n + 1 := by
        simp only [hubDist_apply, pTip, Nat.dist]; omega
      calc ((n + 1 : ℕ) : ℕ∞) = (fig5Graph r n).edist (.inl ()) (.inr (pTip, 0)) := by
              rw [edist_fig5Graph_inl_inr hr, htip]
        _ ≤ (fig5Graph r n).eccent (.inl ()) := (fig5Graph r n).edist_le_eccent

/-- When `n + 1 ≤ r`, the hub `fig5Hub r n` has eccentricity `r` in `fig5Graph r n`. -/
theorem eccent_fig5Graph_hub_of_le {r n : ℕ} (hr : n + 1 ≤ r) :
    (fig5Graph r n).eccent (fig5Hub r n) = (r : ℕ∞) := by
  rw [eccent_fig5Graph_hub (by omega), max_eq_left hr]

/-- For `2 ≤ r`, the distance in `fig5Graph r n` from `v_{1,1}` to the upper-right endpoint
`fig5RightEnd r n _ 0` equals `n + 2`. -/
theorem dist_fig5Graph_v11_rightEnd {r n : ℕ} (hr : 2 ≤ r) :
    (fig5Graph r n).dist (fig5V r n ⟨0, by omega⟩ 0) (fig5RightEnd r n (by omega) 0) =
      n + 2 := by
  rw [fig5V_def, fig5RightEnd_def, dist_fig5Graph_inr_inr (by omega)]
  simp only [railDist_apply, hubDist_apply, ↓reduceIte, Nat.dist]
  omega

/-- For `2 ≤ r` and `1 ≤ n`, the distance in `fig5Graph r n` from `v_{1,1}` to `w_n` equals
`n + 2`. -/
theorem dist_fig5Graph_v11_w_end {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (fig5Graph r n).dist (fig5V r n ⟨0, by omega⟩ 0) (fig5W r n ⟨n - 1, by omega⟩) =
      n + 2 := by
  rw [← fig5RightEnd_zero_eq_fig5W (by omega) hn]
  exact dist_fig5Graph_v11_rightEnd hr

/-- For `1 ≤ r`, the distance in `fig5Graph r n` from `v_{1,1}` to `v_{r+1,2}` equals `r + 1`. -/
theorem dist_fig5Graph_v11_vr_plus_one_two {r n : ℕ} (hr : 1 ≤ r) :
    (fig5Graph r n).dist (fig5V r n ⟨0, by omega⟩ 0) (fig5V r n ⟨r, by omega⟩ 1) = r + 1 := by
  rw [fig5V_def, fig5V_def, dist_fig5Graph_inr_inr hr]
  have hj : (0 : Fin 2) ≠ 1 := by decide
  simp only [railDist_apply, hubDist_apply, hj, ↓reduceIte, Nat.dist]
  split_ifs <;> omega

/-- For `2 ≤ r`, the corner vertex `v_{1,1}` has eccentricity `max (n + 2) (r + 1)` in
`fig5Graph r n`. -/
theorem eccent_fig5Graph_v11 {r n : ℕ} (hr : 2 ≤ r) :
    (fig5Graph r n).eccent (fig5V r n ⟨0, by omega⟩ 0) =
      ((max (n + 2) (r + 1) : ℕ) : ℕ∞) := by
  have hconn := connected_fig5Graph (n := n) (by omega : 1 ≤ r)
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.eccent_le_iff]
    rintro (⟨⟩ | ⟨p, j⟩)
    · rw [fig5V_def, edist_fig5Graph_inr_inl (by omega), Nat.cast_le]
      simp only [hubDist_apply, Nat.dist]; omega
    · rw [fig5V_def, edist_fig5Graph_inr_inr (by omega), Nat.cast_le]
      have hp := p.isLt
      refine (min_le_right _ _).trans ?_
      simp only [hubDist_apply, Nat.dist]; omega
  · by_cases hle : n + 2 ≤ r + 1
    · rw [max_eq_right hle]
      calc ((r + 1 : ℕ) : ℕ∞)
          = ((fig5Graph r n).dist (fig5V r n ⟨0, by omega⟩ 0)
              (fig5V r n ⟨r, by omega⟩ 1) : ℕ∞) := by
            rw [dist_fig5Graph_v11_vr_plus_one_two (by omega)]
        _ = (fig5Graph r n).edist (fig5V r n ⟨0, by omega⟩ 0)
              (fig5V r n ⟨r, by omega⟩ 1) := (hconn _ _).coe_dist_eq_edist
        _ ≤ (fig5Graph r n).eccent (fig5V r n ⟨0, by omega⟩ 0) :=
            (fig5Graph r n).edist_le_eccent
    · rw [max_eq_left (le_of_not_ge hle)]
      calc ((n + 2 : ℕ) : ℕ∞)
          = ((fig5Graph r n).dist (fig5V r n ⟨0, by omega⟩ 0)
              (fig5RightEnd r n (by omega) 0) : ℕ∞) := by
            rw [dist_fig5Graph_v11_rightEnd hr]
        _ = (fig5Graph r n).edist (fig5V r n ⟨0, by omega⟩ 0)
              (fig5RightEnd r n (by omega) 0) := (hconn _ _).coe_dist_eq_edist
        _ ≤ (fig5Graph r n).eccent (fig5V r n ⟨0, by omega⟩ 0) :=
            (fig5Graph r n).edist_le_eccent

/-- When `2 ≤ r` and `n + 1 ≤ r`, the corner vertex `v_{1,1}` has eccentricity `r + 1`. -/
theorem eccent_fig5Graph_v11_of_le {r n : ℕ} (hr2 : 2 ≤ r) (hrn : n + 1 ≤ r) :
    (fig5Graph r n).eccent (fig5V r n ⟨0, by omega⟩ 0) = ((r + 1 : ℕ) : ℕ∞) := by
  rw [eccent_fig5Graph_v11 hr2, max_eq_right (by omega)]

/-- Every non-hub vertex `.inr (p, j)` of `fig5Graph r n` has eccentricity at least `r + 1`
whenever `n + 1 ≤ r`. -/
theorem eccent_fig5Graph_inr_ge {r n : ℕ} (hr : n + 1 ≤ r)
    (p : Fin (2 * r + 2 * n)) (j : Fin 2) :
    ((r + 1 : ℕ) : ℕ∞) ≤ (fig5Graph r n).eccent (.inr (p, j)) := by
  have hr1 : 1 ≤ r := by omega
  have hp := p.isLt
  let qVal : ℕ :=
    if p.val < n then n + r
    else if p.val < n + r then p.val + r
    else if p.val < n + 2 * r then p.val - r
    else n + r - 1
  let q : Fin (2 * r + 2 * n) := ⟨qVal, by dsimp [qVal]; split_ifs <;> omega⟩
  have hj : j ≠ 1 - j := by fin_cases j <;> decide
  have hge : r + 1 ≤ min (railDist r n p.val q.val j (1 - j))
      (hubDist r n p.val + hubDist r n q.val) := by
    rw [railDist_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
    dsimp only [hubDist, q, qVal, Nat.dist]
    split_ifs <;> omega
  calc ((r + 1 : ℕ) : ℕ∞)
      ≤ ((min (railDist r n p.val q.val j (1 - j))
          (hubDist r n p.val + hubDist r n q.val) : ℕ) : ℕ∞) := Nat.cast_le.mpr hge
    _ = (fig5Graph r n).edist (.inr (p, j)) (.inr (q, 1 - j)) :=
        (edist_fig5Graph_inr_inr hr1 p q j (1 - j)).symm
    _ ≤ (fig5Graph r n).eccent (.inr (p, j)) := (fig5Graph r n).edist_le_eccent

/-- When `n + 1 ≤ r`, the distance in `fig5Graph r n` from `v_{r,1}` to the lower-right endpoint
`fig5RightEnd r n _ 1` equals `r + n + 1`. -/
theorem dist_fig5Graph_vr1_rightEnd {r n : ℕ} (hr : n + 1 ≤ r) :
    (fig5Graph r n).dist (fig5V r n ⟨r - 1, by omega⟩ 0) (fig5RightEnd r n (by omega) 1) =
      r + n + 1 := by
  rw [fig5V_def, fig5RightEnd_def, dist_fig5Graph_inr_inr (by omega)]
  have hj : (0 : Fin 2) ≠ 1 := by decide
  rw [railDist_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
  dsimp only [hubDist, Nat.dist]
  split_ifs <;> omega

/-- When `n + 1 ≤ r` and `1 ≤ n`, the distance in `fig5Graph r n` from `v_{r,1}` to `y_n` equals
`r + n + 1`. -/
theorem dist_fig5Graph_vr1_y_end {r n : ℕ} (hr : n + 1 ≤ r) (hn : 1 ≤ n) :
    (fig5Graph r n).dist (fig5V r n ⟨r - 1, by omega⟩ 0) (fig5Y r n ⟨n - 1, by omega⟩) =
      r + n + 1 := by
  rw [← fig5RightEnd_one_eq_fig5Y (by omega) hn]
  exact dist_fig5Graph_vr1_rightEnd hr

private lemma hubDist_le_of_le {r n p : ℕ} (hr : n + 1 ≤ r) (hp : p < 2 * r + 2 * n) :
    hubDist r n p ≤ r := by
  dsimp only [hubDist, Nat.dist]
  omega

private lemma min_railDist_hubDist_le {r n p₁ p₂ : ℕ} (hr : n + 1 ≤ r)
    (hp₁ : p₁ < 2 * r + 2 * n) (hp₂ : p₂ < 2 * r + 2 * n) (j₁ j₂ : Fin 2) :
    min (railDist r n p₁ p₂ j₁ j₂) (hubDist r n p₁ + hubDist r n p₂) ≤ r + n + 1 := by
  have h1 := hubDist_le_of_le hr hp₁
  have h2 := hubDist_le_of_le hr hp₂
  by_cases htail1 : p₁ < n ∨ n + 2 * r - 1 < p₁
  · have ht1 : hubDist r n p₁ ≤ n + 1 := by dsimp only [hubDist, Nat.dist]; omega
    exact (min_le_right _ _).trans (by omega)
  · by_cases htail2 : p₂ < n ∨ n + 2 * r - 1 < p₂
    · have ht2 : hubDist r n p₂ ≤ n + 1 := by dsimp only [hubDist, Nat.dist]; omega
      exact (min_le_right _ _).trans (by omega)
    · have hrail : railDist r n p₁ p₂ j₁ j₂ ≤ Nat.dist p₁ p₂ + 1 := by
        by_cases hj : j₁ = j₂
        · rw [railDist_apply, ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]; omega
        · rw [railDist_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim),
            ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hmid : min (Nat.dist p₁ p₂ + 1) (hubDist r n p₁ + hubDist r n p₂) ≤ r + 1 := by
        dsimp only [hubDist, Nat.dist]
        by_cases hq1 : p₁ < n + r <;> by_cases hq2 : p₂ < n + r <;> omega
      exact le_trans (min_le_min hrail le_rfl) (hmid.trans (by omega))

private lemma ediam_fig5Graph_le_of_le {r n : ℕ} (hr : n + 1 ≤ r) :
    (fig5Graph r n).ediam ≤ ((r + n + 1 : ℕ) : ℕ∞) := by
  have hr1 : 1 ≤ r := by omega
  rw [SimpleGraph.ediam_le_iff]
  rintro (⟨⟩ | ⟨p₁, j₁⟩) (⟨⟩ | ⟨p₂, j₂⟩)
  · simp
  · rw [edist_fig5Graph_inl_inr hr1, Nat.cast_le]
    have hp₂ := p₂.isLt; simp only [hubDist_apply, Nat.dist]; omega
  · rw [edist_fig5Graph_inr_inl hr1, Nat.cast_le]
    have hp₁ := p₁.isLt; simp only [hubDist_apply, Nat.dist]; omega
  · rw [edist_fig5Graph_inr_inr hr1, Nat.cast_le]
    exact min_railDist_hubDist_le hr p₁.isLt p₂.isLt j₁ j₂

/-- When `n + 1 ≤ r`, all four central-rung ladder vertices `v_{r,1}`, `v_{r,2}`, `v_{r+1,1}`, and
`v_{r+1,2}` achieve maximum eccentricity `r + n + 1` in `fig5Graph r n`. -/
theorem eccent_fig5Graph_mid {r n : ℕ} (hr : n + 1 ≤ r) {i : Fin (2 * r)}
    (hi : i ∈ ({⟨r - 1, by omega⟩, ⟨r, by omega⟩} : Set (Fin (2 * r)))) (j : Fin 2) :
    (fig5Graph r n).eccent (fig5V r n i j) = ((r + n + 1 : ℕ) : ℕ∞) := by
  have hr1 : 1 ≤ r := by omega
  refine le_antisymm
    ((fig5Graph r n).eccent_le_ediam.trans (ediam_fig5Graph_le_of_le hr)) ?_
  have hj : j ≠ 1 - j := by fin_cases j <;> decide
  rcases Set.mem_insert_iff.mp hi with rfl | hi'
  · let qR : Fin (2 * r + 2 * n) := ⟨2 * r + 2 * n - 1, by omega⟩
    have hd : (fig5Graph r n).edist (fig5V r n ⟨r - 1, by omega⟩ j) (.inr (qR, 1 - j)) =
        ((r + n + 1 : ℕ) : ℕ∞) := by
      rw [fig5V_def, edist_fig5Graph_inr_inr hr1]
      congr 1
      rw [railDist_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
      dsimp only [hubDist, qR, Nat.dist]
      split_ifs <;> omega
    exact hd ▸ (fig5Graph r n).edist_le_eccent
  · obtain rfl : i = ⟨r, by omega⟩ := Set.mem_singleton_iff.mp hi'
    let qL : Fin (2 * r + 2 * n) := ⟨0, by omega⟩
    have hd : (fig5Graph r n).edist (fig5V r n ⟨r, by omega⟩ j) (.inr (qL, 1 - j)) =
        ((r + n + 1 : ℕ) : ℕ∞) := by
      rw [fig5V_def, edist_fig5Graph_inr_inr hr1]
      congr 1
      rw [railDist_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
      dsimp only [hubDist, qL, Nat.dist]
      split_ifs <;> omega
    exact hd ▸ (fig5Graph r n).edist_le_eccent

/-- Whenever `n + 1 ≤ r`, `fig5Graph r n` is connected with unique central vertex `fig5Hub r n`,
radius `r`, and diameter `r + n + 1`. -/
theorem fig5Graph_spec_of_le {r n : ℕ} (hr : n + 1 ≤ r) :
    (fig5Graph r n).Connected ∧
      (fig5Graph r n).center = {fig5Hub r n} ∧
      (fig5Graph r n).radius.toNat = r ∧
      (fig5Graph r n).diam = r + n + 1 := by
  have hr1 : 1 ≤ r := by omega
  have hconn := connected_fig5Graph (n := n) hr1
  have hrad : (fig5Graph r n).radius = (r : ℕ∞) := by
    refine le_antisymm ?_ (le_iInf ?_)
    · exact ((fig5Graph r n).radius_le_eccent (u := fig5Hub r n)).trans_eq
        (eccent_fig5Graph_hub_of_le hr)
    · rintro (⟨⟩ | ⟨p, j⟩)
      · exact (eccent_fig5Graph_hub_of_le hr).ge
      · exact (Nat.cast_le.mpr (Nat.le_succ r)).trans (eccent_fig5Graph_inr_ge hr p j)
  have hcent : (fig5Graph r n).center = {fig5Hub r n} := by
    ext v
    rw [SimpleGraph.mem_center_iff, hrad, Set.mem_singleton_iff, fig5Hub_def]
    cases v with
    | inl u =>
      cases u
      simpa [fig5Hub_def] using eccent_fig5Graph_hub_of_le hr
    | inr q =>
      simp only [reduceCtorEq, iff_false]
      intro heq
      have hge := eccent_fig5Graph_inr_ge hr q.1 q.2
      rw [heq, Nat.cast_le] at hge; omega
  have hediam : (fig5Graph r n).ediam = ((r + n + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm (ediam_fig5Graph_le_of_le hr) ?_
    calc ((r + n + 1 : ℕ) : ℕ∞)
        = (fig5Graph r n).eccent (fig5V r n ⟨r - 1, by omega⟩ 0) :=
          (eccent_fig5Graph_mid hr (Set.mem_insert _ _) 0).symm
      _ ≤ (fig5Graph r n).ediam := (fig5Graph r n).eccent_le_ediam
  exact ⟨hconn, hcent, by rw [hrad, ENat.toNat_natCast],
    by rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]⟩

/-- Sharpness of the condition `n + 1 ≤ r`: whenever `1 ≤ r` and `r < n + 1`, the radius of
`fig5Graph r n` equals `n + 1` rather than `r`. -/
theorem toNat_radius_fig5Graph_of_lt {r n : ℕ} (hr1 : 1 ≤ r) (hlt : r < n + 1) :
    (fig5Graph r n).radius.toNat = n + 1 := by
  have hrad : (fig5Graph r n).radius = ((n + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ (le_iInf ?_)
    · refine ((fig5Graph r n).radius_le_eccent (u := fig5Hub r n)).trans_eq ?_
      rw [eccent_fig5Graph_hub hr1, max_eq_right (by omega)]
    · rintro (⟨⟩ | ⟨p, j⟩)
      · rw [← fig5Hub_def, eccent_fig5Graph_hub hr1, max_eq_right (by omega)]
      · have hp := p.isLt
        let qVal : ℕ := if p.val ≤ n then 2 * r + 2 * n - 1 else 0
        let q : Fin (2 * r + 2 * n) := ⟨qVal, by dsimp [qVal]; split_ifs <;> omega⟩
        have hge : n + 1 ≤ min (railDist r n p.val q.val j 0)
            (hubDist r n p.val + hubDist r n q.val) := by
          by_cases hj : j = 0
          · subst hj
            dsimp only [railDist, hubDist, q, qVal, ↓reduceIte, Nat.dist]
            split_ifs <;> omega
          · rw [railDist_apply, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
            dsimp only [hubDist, q, qVal, Nat.dist]
            split_ifs <;> omega
        calc ((n + 1 : ℕ) : ℕ∞)
            ≤ ((min (railDist r n p.val q.val j 0)
                (hubDist r n p.val + hubDist r n q.val) : ℕ) : ℕ∞) := Nat.cast_le.mpr hge
          _ = (fig5Graph r n).edist (.inr (p, j)) (.inr (q, 0)) :=
              (edist_fig5Graph_inr_inr hr1 p q j 0).symm
          _ ≤ (fig5Graph r n).eccent (.inr (p, j)) := (fig5Graph r n).edist_le_eccent
  rw [hrad, ENat.toNat_natCast]

/-- Single-center base graph specification for `max 2 (n + 1) ≤ r`: `fig5Graph r n` is connected
on more than one vertex with unique central vertex `fig5Hub r n`, radius `r`, and diameter
`r + n + 1`. -/
theorem lemma_one_fig5Graph {r n : ℕ} (hr : max 2 (n + 1) ≤ r) :
    (fig5Graph r n).Connected ∧
      1 < Nat.card (Unit ⊕ Fin (2 * r + 2 * n) × Fin 2) ∧
      (fig5Graph r n).center = {fig5Hub r n} ∧
      (fig5Graph r n).radius.toNat = r ∧
      (fig5Graph r n).diam = r + n + 1 := by
  have hrn : n + 1 ≤ r := (le_max_right 2 (n + 1)).trans hr
  obtain ⟨hconn, hcent, hrad, hdiam⟩ := fig5Graph_spec_of_le hrn
  have hnt : Nontrivial (Unit ⊕ Fin (2 * r + 2 * n) × Fin 2) :=
    ⟨.inl (), .inr (⟨0, by omega⟩, 0), Sum.inl_ne_inr⟩
  have hcard : 1 < Nat.card (Unit ⊕ Fin (2 * r + 2 * n) × Fin 2) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact ⟨hconn, hcard, hcent, hrad, hdiam⟩

/-! ### Main realization theorem via central-vertex replacement -/

/-- Explicit connected graph realizing radius `r`, diameter `d`, and induced center `H` for
`2 ≤ r < d ≤ 2 * r`, formed by replacing `fig5Hub r (d - r - 1)` in `fig5Graph r (d - r - 1)`
with `H`. -/
def prescribedCenterGraph {W : Type*} (r d : ℕ) (H : SimpleGraph W) :
    SimpleGraph ({x : Unit ⊕ Fin (2 * r + 2 * (d - r - 1)) × Fin 2 //
      x ≠ fig5Hub r (d - r - 1)} ⊕ W) :=
  replaceVertexWith (fig5Graph r (d - r - 1)) (fig5Hub r (d - r - 1)) H

/-- Definitional unfolding of `prescribedCenterGraph`. -/
theorem prescribedCenterGraph_def {W : Type*} (r d : ℕ) (H : SimpleGraph W) :
    prescribedCenterGraph r d H =
      replaceVertexWith (fig5Graph r (d - r - 1)) (fig5Hub r (d - r - 1)) H := by rfl

/-- For every nonempty simple graph `H` and integers `2 ≤ r`, `r < d`, and `d ≤ 2 * r`,
`prescribedCenterGraph r d H` is connected with radius `r`, diameter `d`, and induced center
isomorphic to `H`. -/
theorem prescribedCenterGraph_spec {W : Type*} [Nonempty W] {r d : ℕ}
    (hr : 2 ≤ r) (hrd : r < d) (hd : d ≤ 2 * r) (H : SimpleGraph W) :
    (prescribedCenterGraph r d H).Connected ∧
      (prescribedCenterGraph r d H).radius.toNat = r ∧
      (prescribedCenterGraph r d H).diam = d ∧
      Nonempty
        ((prescribedCenterGraph r d H).induce (prescribedCenterGraph r d H).center ≃g H) := by
  have hmax : max 2 ((d - r - 1) + 1) ≤ r := by omega
  obtain ⟨hconn, hcard, hcent, hrad, hdiam⟩ := lemma_one_fig5Graph hmax
  have hrad1 : 1 < (fig5Graph r (d - r - 1)).radius.toNat := by omega
  obtain ⟨hcG, hrG, hdG, hiso⟩ := prop_one_replaceVertexWith hconn hcard hrad1 hcent H
  rw [prescribedCenterGraph_def]
  exact ⟨hcG, hrG.trans hrad, hdG.trans (by omega), hiso⟩

/-- For all integers `r ≥ 2` and `d` satisfying `r < d ≤ 2 * r` and every nonempty finite simple
graph `H`, there exists a finite connected simple graph `G` with `G.radius.toNat = r`,
`G.diam = d`, and induced center isomorphic to `H`. -/
theorem thm_one_prescribed_rad_diam_center {W : Type u} [Finite W] [Nonempty W] {r d : ℕ}
    (hr : 2 ≤ r) (hrd : r < d) (hd : d ≤ 2 * r) (H : SimpleGraph W) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ G.radius.toNat = r ∧ G.diam = d ∧
        Nonempty (G.induce G.center ≃g H) :=
  ⟨{x : Unit ⊕ Fin (2 * r + 2 * (d - r - 1)) × Fin 2 // x ≠ fig5Hub r (d - r - 1)} ⊕ W,
    inferInstance, prescribedCenterGraph r d H, prescribedCenterGraph_spec hr hrd hd H⟩

/-- Realization via central-vertex replacement: for all `2 ≤ r < d ≤ 2 * r` and every nonempty
simple graph `H`, there exists a finite connected single-center base graph `(X, h)` of radius `r`
and diameter `d` such that `replaceVertexWith X h H` is connected with radius `r`, diameter `d`,
and induced center isomorphic to `H`. -/
theorem thm_one_via_prop_one {W : Type u} [Nonempty W] {r d : ℕ}
    (hr : 2 ≤ r) (hrd : r < d) (hd : d ≤ 2 * r) (H : SimpleGraph W) :
    ∃ (U : Type) (_ : Fintype U) (X : SimpleGraph U) (h : U),
      X.Connected ∧ 1 < Nat.card U ∧ 1 < X.radius.toNat ∧ X.center = {h} ∧
      X.radius.toNat = r ∧ X.diam = d ∧
      (replaceVertexWith X h H).Connected ∧
      (replaceVertexWith X h H).radius.toNat = r ∧
      (replaceVertexWith X h H).diam = d ∧
      Nonempty ((replaceVertexWith X h H).induce (replaceVertexWith X h H).center ≃g H) := by
  let n := d - r - 1
  have hmax : max 2 (n + 1) ≤ r := by omega
  obtain ⟨hconn, hcard, hcent, hrad, hdiam⟩ := lemma_one_fig5Graph hmax
  obtain ⟨hcG, hrG, hdG, hiso⟩ := prescribedCenterGraph_spec hr hrd hd H
  rw [prescribedCenterGraph_def] at hcG hrG hdG hiso
  exact ⟨Unit ⊕ Fin (2 * r + 2 * n) × Fin 2, inferInstance, fig5Graph r n, fig5Hub r n,
    hconn, hcard, by omega, hcent, hrad, by omega, hcG, hrG, hdG, hiso⟩

/-! ### Disproof of disjoint path attachment for disconnected centers -/

private lemma reachable_fst_of_attachDisjointPaths {U : Type*} {B : SimpleGraph U} {t : ℕ}
    {p q : U × Fin t} (hr : (attachDisjointPaths B t).Reachable p q) :
    B.Reachable p.1 q.1 := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact .rfl
  | @cons a b _ hadj _ ih =>
    rcases hadj with ⟨_, _, hadjB⟩ | ⟨heq, _⟩
    · exact hadjB.reachable.trans ih
    · exact heq ▸ ih

private lemma dist_pos_of_reachable_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) (hne : u ≠ v) : 0 < G.dist u v := by
  by_contra h0
  have hed : G.edist u v = 0 := by
    rw [← hr.coe_dist_eq_edist]; simp [Nat.eq_zero_of_not_pos h0]
  exact hne (SimpleGraph.edist_eq_zero_iff.mp hed)

/-- Attaching disjoint paths of order `t ≥ 1` directly to the two-vertex edgeless graph
`⊥ : SimpleGraph (Fin 2)` always produces a disconnected graph. -/
theorem not_connected_attachDisjointPaths_bot_fin_two {t : ℕ} (ht : 1 ≤ t) :
    ¬ (attachDisjointPaths (⊥ : SimpleGraph (Fin 2)) t).Connected := by
  intro hconn
  obtain ⟨w⟩ := reachable_fst_of_attachDisjointPaths (hconn (0, ⟨0, ht⟩) (1, ⟨0, ht⟩))
  cases w with
  | cons hadj _ => exact hadj

private lemma eccent_attachDisjointPaths_of_nontrivial {U : Type*} [Finite U] [Nontrivial U]
    {B : SimpleGraph U} {t : ℕ} (hB : B.Connected) (u : U) (k : Fin t) :
    (attachDisjointPaths B t).eccent (u, k) =
      ((k.val + (B.eccent u).toNat + (t - 1) : ℕ) : ℕ∞) := by
  have ht : 1 ≤ t := Nat.one_le_of_lt k.isLt
  obtain ⟨u', hu'⟩ := exists_ne u
  have hecc_pos : 1 ≤ (B.eccent u).toNat := by
    have hpos := dist_pos_of_reachable_ne (hB u u') hu'.symm
    have hle := hB.dist_le_toNat_eccent u u'
    omega
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
  · rintro ⟨v, m⟩
    rcases eq_or_ne u v with rfl | hne
    · rw [edist_attachDisjointPaths_same, Nat.cast_le]
      have hm := m.isLt; simp only [Nat.dist]; omega
    · rw [edist_attachDisjointPaths_of_ne hB hne, Nat.cast_le]
      have hd := hB.dist_le_toNat_eccent u v; have hm := m.isLt; omega
  · obtain ⟨v₀, hv₀⟩ := hB.exists_dist_eq_toNat_eccent u
    have hne : u ≠ v₀ := fun h ↦ by subst h; rw [SimpleGraph.dist_self] at hv₀; omega
    have hed := edist_attachDisjointPaths_of_ne hB hne k ⟨t - 1, by omega⟩
    rw [hv₀] at hed
    exact hed ▸ (attachDisjointPaths B t).edist_le_eccent

/-- At `(r, d) = (2, 3)` (`2 ≤ r < d ≤ 2 * r`) and `H = (⊥ : SimpleGraph (Fin 2))`, there does not
exist any finite graph `B` and path order `t ≥ 2` such that `attachDisjointPaths B t` is connected
with radius `2`, diameter `3`, and induced center isomorphic to `⊥ : SimpleGraph (Fin 2)`. -/
theorem thm_one_not_attachDisjointPaths_of_two_le :
    ¬ ∃ (U : Type u) (_ : Finite U) (B : SimpleGraph U) (t : ℕ),
      2 ≤ t ∧
      (attachDisjointPaths B t).Connected ∧
      (attachDisjointPaths B t).radius.toNat = 2 ∧
      (attachDisjointPaths B t).diam = 3 ∧
      Nonempty ((attachDisjointPaths B t).induce (attachDisjointPaths B t).center ≃g
        (⊥ : SimpleGraph (Fin 2))) := by
  rintro ⟨U, hfinU, B, t, ht, hG, hrad, hdiam, ⟨e⟩⟩
  let G := attachDisjointPaths B t
  obtain ⟨u₀, _⟩ := hG.nonempty
  have : Nonempty U := ⟨u₀⟩
  have hB : B.Connected := ⟨fun u v ↦
    reachable_fst_of_attachDisjointPaths (hG (u, ⟨0, by omega⟩) (v, ⟨0, by omega⟩))⟩
  by_cases hsub : Subsingleton U
  · let isoPath : G ≃g SimpleGraph.pathGraph t :=
      { toFun := Prod.snd
        invFun := fun k ↦ (u₀, k)
        left_inv := fun ⟨u, k⟩ ↦ Prod.ext (hsub.elim u₀ u) rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro ⟨u, k⟩ ⟨v, m⟩
          obtain rfl : u = v := hsub.elim u v
          exact (attachDisjointPaths_adj_same_fst (H := B)).symm }
    have hdiamPath : (SimpleGraph.pathGraph t).diam = t - 1 := by
      have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
      have hed : (SimpleGraph.pathGraph t).ediam = ((t - 1 : ℕ) : ℕ∞) := by
        refine le_antisymm ?_ ?_
        · rw [SimpleGraph.ediam_le_iff]
          intro i j
          rw [SimpleGraph.edist_pathGraph, ← SimpleGraph.dist_pathGraph,
            SimpleGraph.dist_pathGraph_eq_natDist, Nat.cast_le]
          have hi := i.isLt; have hj := j.isLt; simp only [Nat.dist]; omega
        · calc ((t - 1 : ℕ) : ℕ∞)
              = (SimpleGraph.pathGraph t).edist ⟨0, by omega⟩ ⟨t - 1, by omega⟩ := by
                rw [SimpleGraph.edist_pathGraph, ← SimpleGraph.dist_pathGraph,
                  SimpleGraph.dist_pathGraph_eq_natDist]
                congr 1; simp only [Nat.dist]; omega
            _ ≤ (SimpleGraph.pathGraph t).ediam := SimpleGraph.edist_le_ediam
      rw [SimpleGraph.diam, hed, ENat.toNat_natCast]
    have ht4 : t = 4 := by
      have hEq : (SimpleGraph.pathGraph t).diam = G.diam := isoPath.diam_eq
      change G.diam = 3 at hdiam
      omega
    subst ht4
    have hmem : ∀ k : Fin 4, k = 1 ∨ k = 2 → (u₀, k) ∈ G.center := by
      intro k hk
      rw [SimpleGraph.mem_center_iff]
      have hecc : G.eccent (u₀, k) = (SimpleGraph.pathGraph 4).eccent k :=
        (isoPath.eccent_eq (u₀, k)).symm
      have hradEq : G.radius = (SimpleGraph.pathGraph 4).radius := isoPath.radius_eq.symm
      rw [hecc, hradEq, SimpleGraph.eccent_pathGraph, SimpleGraph.radius_pathGraph (by omega)]
      rcases hk with rfl | rfl <;> decide
    let c₁ : G.center := ⟨(u₀, 1), hmem 1 (.inl rfl)⟩
    let c₂ : G.center := ⟨(u₀, 2), hmem 2 (.inr rfl)⟩
    have hp12 : (SimpleGraph.pathGraph 4).Adj 1 2 := by decide
    have hadjG : (G.induce G.center).Adj c₁ c₂ := .inr ⟨rfl, hp12⟩
    exact (e.map_adj_iff.mpr hadjG).elim
  · have : Nontrivial U := not_subsingleton_iff_nontrivial.mp hsub
    have hecc_pos : ∀ u : U, 1 ≤ (B.eccent u).toNat := fun u ↦ by
      obtain ⟨v, hv⟩ := exists_ne u
      have hpos := dist_pos_of_reachable_ne (hB u v) hv.symm
      have hle := hB.dist_le_toNat_eccent u v
      omega
    obtain ⟨c₀, hc₀⟩ := B.center_nonempty
    have hc₀_eq : (B.eccent c₀).toNat = B.radius.toNat :=
      (mem_center_iff_toNat_eccent_eq hB c₀).mp hc₀
    have hradB_pos : 1 ≤ B.radius.toNat := hc₀_eq ▸ hecc_pos c₀
    have hradG : G.radius = ((B.radius.toNat + (t - 1) : ℕ) : ℕ∞) := by
      refine le_antisymm ?_ (le_iInf fun ⟨u, k⟩ ↦ ?_)
      · refine (G.radius_le_eccent (u := (c₀, ⟨0, by omega⟩))).trans_eq ?_
        rw [eccent_attachDisjointPaths_of_nontrivial hB, hc₀_eq]
        congr 1; dsimp; omega
      · rw [eccent_attachDisjointPaths_of_nontrivial hB, Nat.cast_le]
        have hle : B.radius.toNat ≤ (B.eccent u).toNat :=
          ENat.toNat_le_toNat B.radius_le_eccent (hB.eccent_ne_top u)
        omega
    have hrad_nat : B.radius.toNat + (t - 1) = 2 := by
      have h := congrArg ENat.toNat hradG
      rw [ENat.toNat_natCast, hrad] at h
      exact h.symm
    have ht2 : t = 2 := by omega
    subst ht2
    have hecc_le_one : ∀ u : U, (B.eccent u).toNat ≤ 1 := fun u ↦ by
      have hle : G.eccent (u, ⟨1, by decide⟩) ≤ G.ediam := G.eccent_le_ediam
      rw [eccent_attachDisjointPaths_of_nontrivial hB,
        ← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hG.ediam_ne_top, hdiam, Nat.cast_le] at hle
      dsimp at hle; omega
    have hadj_of_ne : ∀ u v : U, u ≠ v → B.Adj u v := fun u v hne ↦ by
      have hpos := dist_pos_of_reachable_ne (hB u v) hne
      have hle := (hB.dist_le_toNat_eccent u v).trans (hecc_le_one u)
      have hd1 : B.dist u v = 1 := by omega
      exact B.edist_eq_one_iff_adj.mp ((hB u v).coe_dist_eq_edist.symm.trans (by simp [hd1]))
    have hne01 : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
    rcases h0eq : e.symm 0 with ⟨⟨u₁, k₁⟩, h₁⟩
    rcases h1eq : e.symm 1 with ⟨⟨u₂, k₂⟩, h₂⟩
    rw [h0eq, h1eq] at hne01
    have hk₁ : k₁.val = 0 := by
      have hm := (mem_center_iff_toNat_eccent_eq hG (u₁, k₁)).mp h₁
      rw [eccent_attachDisjointPaths_of_nontrivial hB, ENat.toNat_natCast, hrad] at hm
      have hp := hecc_pos u₁; omega
    have hk₂ : k₂.val = 0 := by
      have hm := (mem_center_iff_toNat_eccent_eq hG (u₂, k₂)).mp h₂
      rw [eccent_attachDisjointPaths_of_nontrivial hB, ENat.toNat_natCast, hrad] at hm
      have hp := hecc_pos u₂; omega
    have hu_ne : u₁ ≠ u₂ := fun hu ↦
      hne01 (Subtype.ext (Prod.ext hu (Fin.ext (hk₁.trans hk₂.symm))))
    have hadjG : (G.induce G.center).Adj (e.symm 0) (e.symm 1) := by
      rw [h0eq, h1eq]
      exact .inl ⟨hk₁, hk₂, hadj_of_ne u₁ u₂ hu_ne⟩
    exact e.symm.map_adj_iff.mp hadjG

/-- No finite self-centered graph `B` (`B.Connected ∧ B.radius.toNat = B.diam`) and path order
`t : ℕ` (including `t = 0` and `t = 1`) yields a connected graph `attachDisjointPaths B t` of
radius `2`, diameter `3`, and induced center isomorphic to `⊥ : SimpleGraph (Fin 2)`. -/
theorem thm_one_not_prop_two_self_centered :
    ¬ ∃ (U : Type u) (_ : Finite U) (B : SimpleGraph U) (t : ℕ),
      B.Connected ∧ B.radius.toNat = B.diam ∧
      (attachDisjointPaths B t).Connected ∧
      (attachDisjointPaths B t).radius.toNat = 2 ∧
      (attachDisjointPaths B t).diam = 3 ∧
      Nonempty ((attachDisjointPaths B t).induce (attachDisjointPaths B t).center ≃g
        (⊥ : SimpleGraph (Fin 2))) := by
  rintro ⟨U, hfinU, B, t, _, hself, hG, hrad, hdiam, hiso⟩
  rcases lt_trichotomy t 1 with ht0 | rfl | ht2
  · obtain rfl : t = 0 := by omega
    obtain ⟨_, k⟩ := hG.nonempty
    exact Fin.elim0 k
  · have hradEq := (attachDisjointPathsOneIso B).toNat_radius_eq
    have hdiamEq := (attachDisjointPathsOneIso B).diam_eq
    omega
  · exact thm_one_not_attachDisjointPaths_of_two_le ⟨U, hfinU, B, t, ht2, hG, hrad, hdiam, hiso⟩

/-! ### Complete necessary-and-sufficient classification across `1 ≤ r ≤ d ≤ 2 * r` -/

/-- Complete necessary-and-sufficient answer to the prescribed radius, diameter, and center
problem across all integers `1 ≤ r ≤ d ≤ 2 * r` and nonempty finite simple graphs `H`: a finite
connected simple graph `G` with `G.radius.toNat = r`, `G.diam = d`, and `G.induce G.center ≃g H`
exists if and only if either `r = d` and `H` is connected with `H.radius.toNat = H.diam = r`, or
`(r, d) = (1, 2)` and `H = ⊤`, or `2 ≤ r < d`. -/
theorem exists_connected_prescribed_rad_diam_center_iff
    {W : Type u} [Finite W] [Nonempty W] {r d : ℕ}
    (hr : 1 ≤ r) (hrd : r ≤ d) (hd : d ≤ 2 * r) (H : SimpleGraph W) :
    (∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ G.radius.toNat = r ∧ G.diam = d ∧
        Nonempty (G.induce G.center ≃g H)) ↔
      ((r = d ∧ H.Connected ∧ H.radius.toNat = r ∧ H.diam = r) ∨
        (r = 1 ∧ d = 2 ∧ H = ⊤) ∨
        (2 ≤ r ∧ r < d)) := by
  rcases eq_or_lt_of_le hrd with rfl | hlt
  · rw [exists_connected_rad_eq_diam_center_iso_iff]
    constructor
    · exact fun h ↦ .inl ⟨rfl, h⟩
    · rintro (⟨_, h⟩ | ⟨_, hd2, _⟩ | ⟨_, hlt⟩)
      · exact h
      · omega
      · omega
  · by_cases hr1 : r = 1
    · have hd2 : d = 2 := by omega
      subst hr1; subst hd2
      rw [exists_rad_one_diam_two_center_iso_iff]
      constructor
      · exact fun h ↦ .inr (.inl ⟨rfl, rfl, h⟩)
      · rintro (⟨heq, _⟩ | ⟨_, _, h⟩ | ⟨hr2, _⟩)
        · omega
        · exact h
        · omega
    · have hr2 : 2 ≤ r := by omega
      exact iff_of_true (thm_one_prescribed_rad_diam_center hr2 hlt hd H)
        (.inr (.inr ⟨hr2, hlt⟩))

/-! ### Non-vacuity benchmark on a disconnected non-complete center -/

/-- Disconnected, non-complete, non-edgeless three-vertex graph $K_1 \sqcup K_2$ formed as the
disjoint sum of `⊥ : SimpleGraph Unit` and `⊤ : SimpleGraph (Fin 2)`. -/
def disconnectedK1K2 : SimpleGraph (Unit ⊕ Fin 2) :=
  (⊥ : SimpleGraph Unit).sum (⊤ : SimpleGraph (Fin 2))

/-- Definitional unfolding of `disconnectedK1K2`. -/
theorem disconnectedK1K2_def :
    disconnectedK1K2 = (⊥ : SimpleGraph Unit).sum (⊤ : SimpleGraph (Fin 2)) := by rfl

/-- Concrete realization of the disconnected, non-complete, non-edgeless graph `disconnectedK1K2`
($K_1 \sqcup K_2$) as the induced center of the connected graph
`prescribedCenterGraph 3 5 disconnectedK1K2` of radius `3` and diameter `5`. -/
theorem prescribedCenterGraph_three_five_disconnectedK1K2 :
    ¬ disconnectedK1K2.Connected ∧
      disconnectedK1K2 ≠ ⊤ ∧
      disconnectedK1K2 ≠ ⊥ ∧
      (prescribedCenterGraph 3 5 disconnectedK1K2).Connected ∧
      (prescribedCenterGraph 3 5 disconnectedK1K2).radius.toNat = 3 ∧
      (prescribedCenterGraph 3 5 disconnectedK1K2).diam = 5 ∧
      Nonempty ((prescribedCenterGraph 3 5 disconnectedK1K2).induce
        (prescribedCenterGraph 3 5 disconnectedK1K2).center ≃g disconnectedK1K2) := by
  have hnconn : ¬ disconnectedK1K2.Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn (.inl ()) (.inr 0)
    cases w with
    | @cons _ b _ hadj _ =>
      rw [disconnectedK1K2_def] at hadj
      cases b <;> simp at hadj
  have hnetop : disconnectedK1K2 ≠ ⊤ := by
    intro htop
    have hadj : disconnectedK1K2.Adj (.inl ()) (.inr 0) := by
      rw [htop, SimpleGraph.top_adj]; exact Sum.inl_ne_inr
    rw [disconnectedK1K2_def] at hadj
    simp at hadj
  have hnebot : disconnectedK1K2 ≠ ⊥ := by
    intro hbot
    have hadj : disconnectedK1K2.Adj (.inr 0) (.inr 1) := by
      rw [disconnectedK1K2_def]; simp
    rw [hbot] at hadj
    exact hadj
  have : Nonempty (Unit ⊕ Fin 2) := ⟨.inl ()⟩
  obtain ⟨hcG, hrG, hdG, hiso⟩ :=
    prescribedCenterGraph_spec (by decide : 2 ≤ 3) (by decide : 3 < 5)
      (by decide : 5 ≤ 2 * 3) disconnectedK1K2
  exact ⟨hnconn, hnetop, hnebot, hcG, hrG, hdG, hiso⟩

end Papers.arxiv_2111_00415
