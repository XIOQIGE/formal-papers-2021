module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, "A continuous
   generalization of domination-like invariants", arXiv:2101.04349 (v1),
   https://arxiv.org/abs/2101.04349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import Papers.arxiv_2101_04349.Defs
public import Papers.arxiv_2101_04349.GoodEdges

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on the $c$-Self-Domination Number

Formalization of the sharp linear upper bounds for the $c$-self-domination number $\gamma^c(G)$
of connected finite simple graphs for all parameters $c \ge \frac{1}{2}$ from Michitaka Furuya,
*"A continuous generalization of domination-like invariants"* (`arXiv:2101.04349v1`), proved in
standard Lean axioms:

1. **Tree Edge-Splitting & Spanning-Tree Reduction**: subadditivity of $\gamma^c$ across any edge
   of a finite tree, generic induction reducing linear bounds on all trees of order at least $3$
   to trees $T_{p,q}$ without good edges, and spanning-tree transfer to connected graphs.
2. **Regime $\frac{1}{2} \le c < 1$**: sharp upper bounds on $T_{p,q}$ and arbitrary trees of order
   at least $3$ in the intervals $[\frac{m}{m+1}, \frac{2m+1}{2m+3})$ and
   $[\frac{2m+1}{2m+3}, \frac{m+1}{m+2})$ for integers $m \ge 1$.
3. **Regime $1 < c \le 2$**: sharp upper bounds on $T_{p,q}$ and arbitrary trees of order at least
   $3$ in the intervals $(\frac{m+2}{m+1}, \frac{(2m+1)(m+2)}{(2m+3)m}]$ and
   $(\frac{(2m+1)(m+2)}{(2m+3)m}, \frac{m+1}{m}]$ for integers $m \ge 1$.
4. **Regime $c \ge 2$**: equality $\gamma^c(G) = \gamma_t(G)$ on isolate-free finite graphs (and
   connected graphs of order at least $2$), yielding $\gamma^c(G) \le \frac{2}{3}|V(G)|$ for
   connected graphs of order at least $3$.
5. **Main Theorem and Classical Corollaries**: the piecewise linear upper bound for all
   $c \ge \frac{1}{2}$ on connected graphs of order at least $3$, together with Ore's bound
   $\gamma(G) \le \frac{1}{2}|V(G)|$, Cockayne–Dawes–Hedetniemi's bound
   $\gamma_t(G) \le \frac{2}{3}|V(G)|$, Chambers–Kinnersley–Prince–West's bound
   $\gamma_R(G) \le \frac{4}{5}|V(G)|$, and a concrete witness on $P_5$.

## Main declarations

- **Tree Splitting & Reduction**: `IsTree.selfDominationNumber_le_add_treeEdgeComp`,
  `IsTree.selfDominationNumber_le_linear_of_treePQ`,
  `Connected.selfDominationNumber_le_of_forall_isTree`.
- **Regime $\frac{1}{2} \le c < 1$**: `selfDominationNumber_treePQ_le_sub_one_left`,
  `selfDominationNumber_treePQ_le_sub_one_right`, `IsTree.selfDominationNumber_le_sub_one_left`,
  `IsTree.selfDominationNumber_le_sub_one_right`, `IsTree.selfDominationNumber_le_of_sub_one`.
- **Regime $1 < c \le 2$**: `selfDominationNumber_treePQ_le_one_to_two_left`,
  `selfDominationNumber_treePQ_le_one_to_two_right`,
  `IsTree.selfDominationNumber_le_one_to_two_left`,
  `IsTree.selfDominationNumber_le_one_to_two_right`, `IsTree.selfDominationNumber_le_of_one_to_two`.
- **Regime $c \ge 2$**: `HasNoIsolatedVertices.selfDominationNumber_eq_totalDominationNumber`,
  `Connected.selfDominationNumber_eq_totalDominationNumber`,
  `Connected.selfDominationNumber_eq_extTotalDominationNumber`,
  `Connected.selfDominationNumber_le_two_thirds_card`.
- **Main Theorem & Classical Bounds**: `Connected.two_mul_dominationNumber_le_card`,
  `Connected.dominationNumber_le_half_card`, `Connected.dominationNumber_le_half_card_real`,
  `Connected.selfDominationNumber_one_le_half_card`, `Connected.selfDominationNumber_le_case1` ..
  `Connected.selfDominationNumber_le_case6`, `Connected.selfDominationNumber_le_main`,
  `furuyaUpperCoeff`, `furuyaUpperCoeff_eq_case1` .. `furuyaUpperCoeff_eq_case6`,
  `Connected.selfDominationNumber_le_furuyaUpperCoeff`,
  `Connected.selfDominationNumber_ofReal_le_main`,
  `Connected.three_mul_totalDominationNumber_le_two_mul_card`,
  `Connected.totalDominationNumber_le_two_thirds_card`,
  `Connected.totalDominationNumber_le_two_thirds_card_real`,
  `Connected.five_mul_romanDominationNumber_le_four_mul_card`,
  `Connected.romanDominationNumber_le_four_fifths_card`,
  `Connected.romanDominationNumber_le_four_fifths_card_real`, and
  `pathGraph_five_upperBound_witness`.

## Source correspondence

- Section 1.2 (`\label{sec1.2}`), Theorem A (`\label{ThmA}`):
  `Connected.two_mul_dominationNumber_le_card`, `Connected.dominationNumber_le_half_card`,
  `Connected.dominationNumber_le_half_card_real`, `Connected.selfDominationNumber_one_le_half_card`.
- Section 1.2 (`\label{sec1.2}`), Theorem B (`\label{ThmB}`):
  `Connected.three_mul_totalDominationNumber_le_two_mul_card`,
  `Connected.totalDominationNumber_le_two_thirds_card`,
  `Connected.totalDominationNumber_le_two_thirds_card_real`.
- Section 1.2 (`\label{sec1.2}`), Theorem C (`\label{ThmC}`):
  `Connected.five_mul_romanDominationNumber_le_four_mul_card`,
  `Connected.romanDominationNumber_le_four_fifths_card`,
  `Connected.romanDominationNumber_le_four_fifths_card_real`.
- Section 1.2 (`\label{sec1.2}`), Theorem 1.2 (`\label{mainthm}`):
  `Connected.selfDominationNumber_le_case1` .. `Connected.selfDominationNumber_le_case6`,
  `Connected.selfDominationNumber_le_main`, `furuyaUpperCoeff`, `furuyaUpperCoeff_eq_case1` ..
  `furuyaUpperCoeff_eq_case6`, `Connected.selfDominationNumber_le_furuyaUpperCoeff`,
  `Connected.selfDominationNumber_ofReal_le_main`.
- Section 3 (`\label{sec3}`), Lemma 3.2 (`\label{lem3.1}`):
  `selfDominationNumber_treePQ_le_sub_one_left`, `selfDominationNumber_treePQ_le_sub_one_right`.
- Section 3 (`\label{sec3}`), Theorem 3.1 (`\label{thm3.1}`):
  `IsTree.selfDominationNumber_le_sub_one_left`, `IsTree.selfDominationNumber_le_sub_one_right`,
  `IsTree.selfDominationNumber_le_of_sub_one`.
- Section 4 (`\label{sec4}`), Lemma 4.2 (`\label{lem4.1}`):
  `selfDominationNumber_treePQ_le_one_to_two_left`,
  `selfDominationNumber_treePQ_le_one_to_two_right`.
- Section 4 (`\label{sec4}`), Theorem 4.1 (`\label{thm4.1}`):
  `IsTree.selfDominationNumber_le_one_to_two_left`,
  `IsTree.selfDominationNumber_le_one_to_two_right`, `IsTree.selfDominationNumber_le_of_one_to_two`.
- Section 5 (`\label{sec5}`), Lemma 5.1 (`\label{lem5.1}`):
  `HasNoIsolatedVertices.selfDominationNumber_eq_totalDominationNumber`,
  `Connected.selfDominationNumber_eq_totalDominationNumber`,
  `Connected.selfDominationNumber_eq_extTotalDominationNumber`.
- Section 5 (`\label{sec5}`), Proposition 5.2 (`\label{prop5.1}`):
  `Connected.selfDominationNumber_le_two_thirds_card`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2101_04349

open SimpleGraph

/-! ### 1. Tree Edge-Splitting Subadditivity and Generic Reduction -/

section TreeReduction

variable {V : Type*}

/-- Subadditivity of $\gamma^c$ across an edge `x₁ ~ x₂` of a finite tree `T`: the
$c$-self-domination number of `T` is at most the sum of the $c$-self-domination numbers of the two
branch components `treeEdgeComp T x₁ x₂` and `treeEdgeComp T x₂ x₁`. -/
theorem IsTree.selfDominationNumber_le_add_treeEdgeComp [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x₁ x₂ : V} (h : T.Adj x₁ x₂) (c : ℝ≥0∞)
    [Fintype (T.bridgeReachSet x₁ x₂)] [Fintype (T.bridgeReachSet x₂ x₁)] :
    selfDominationNumber T c ≤
      selfDominationNumber (treeEdgeComp T x₁ x₂) c +
        selfDominationNumber (treeEdgeComp T x₂ x₁) c := by
  classical
  let S₁ : Finset V := T.edgeSide x₁ x₂
  let S₂ : Finset V := T.edgeSide x₂ x₁
  have hS₁ : (S₁ : Set V) = T.bridgeReachSet x₁ x₂ := T.coe_edgeSide_eq_bridgeReachSet x₁ x₂
  have hS₂ : (S₂ : Set V) = T.bridgeReachSet x₂ x₁ := T.coe_edgeSide_eq_bridgeReachSet x₂ x₁
  have hdisj : Disjoint S₁ S₂ := by
    rw [← Finset.disjoint_coe, hS₁, hS₂]
    exact (hT.isBridge_of_adj h).disjoint_bridgeReachSet
  have hcov : ∀ u : V, u ∈ S₁ ∨ u ∈ S₂ := fun u ↦ by
    simpa only [← Finset.mem_coe, hS₁, hS₂] using
      hT.connected.preconnected.mem_bridgeReachSet_or_swap x₁ x₂ u
  let e₁ : T.induce (S₁ : Set V) ≃g treeEdgeComp T x₁ x₂ :=
    { toFun := fun u ↦ ⟨u.1, hS₁ ▸ u.2⟩, invFun := fun u ↦ ⟨u.1, hS₁.symm ▸ u.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let e₂ : T.induce (S₂ : Set V) ≃g treeEdgeComp T x₂ x₁ :=
    { toFun := fun u ↦ ⟨u.1, hS₂ ▸ u.2⟩, invFun := fun u ↦ ⟨u.1, hS₂.symm ▸ u.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  refine (selfDominationNumber_le_induce_add_induce_of_disjoint_cover T c hdisj hcov).trans_eq ?_
  rw [Iso.selfDominationNumber_eq e₁ c, Iso.selfDominationNumber_eq e₂ c]

private theorem selfDominationNumber_le_linear_of_treePQ_aux {c α : ℝ≥0∞}
    (hbase : ∀ p q : ℕ, 2 ≤ 2 * p + q →
      selfDominationNumber (treePQ p q) c ≤ α * (Fintype.card (TreePQVert p q) : ℝ≥0∞))
    (n : ℕ) (hn : 3 ≤ n) {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (hcard : Fintype.card W = n) :
    selfDominationNumber T c ≤ α * (Fintype.card W : ℝ≥0∞) := by
  classical
  by_cases hgood : HasGoodEdge T
  · obtain ⟨x₁, x₂, hadj, hcard₁, hcard₂⟩ := hgood
    let _ : Fintype (T.bridgeReachSet x₁ x₂) := Fintype.ofFinite _
    let _ : Fintype (T.bridgeReachSet x₂ x₁) := Fintype.ofFinite _
    have hsum : Fintype.card (T.bridgeReachSet x₁ x₂) +
        Fintype.card (T.bridgeReachSet x₂ x₁) = n :=
      (Papers.arxiv_2101_04349.IsTree.card_treeEdgeComp_add_swap hT hadj).trans hcard
    have hc₁ : 3 ≤ Fintype.card (T.bridgeReachSet x₁ x₂) := by
      simpa [Set.ncard_def, Nat.card_eq_fintype_card] using hcard₁
    have hc₂ : 3 ≤ Fintype.card (T.bridgeReachSet x₂ x₁) := by
      simpa [Set.ncard_def, Nat.card_eq_fintype_card] using hcard₂
    have hb₁ : selfDominationNumber (treeEdgeComp T x₁ x₂) c ≤
        α * (Fintype.card (T.bridgeReachSet x₁ x₂) : ℝ≥0∞) :=
      selfDominationNumber_le_linear_of_treePQ_aux hbase
        (Fintype.card (T.bridgeReachSet x₁ x₂)) hc₁
        (Papers.arxiv_2101_04349.IsTree.isTree_treeEdgeComp hT x₁ x₂) rfl
    have hb₂ : selfDominationNumber (treeEdgeComp T x₂ x₁) c ≤
        α * (Fintype.card (T.bridgeReachSet x₂ x₁) : ℝ≥0∞) :=
      selfDominationNumber_le_linear_of_treePQ_aux hbase
        (Fintype.card (T.bridgeReachSet x₂ x₁)) hc₂
        (Papers.arxiv_2101_04349.IsTree.isTree_treeEdgeComp hT x₂ x₁) rfl
    calc selfDominationNumber T c
        ≤ selfDominationNumber (treeEdgeComp T x₁ x₂) c +
            selfDominationNumber (treeEdgeComp T x₂ x₁) c :=
          Papers.arxiv_2101_04349.IsTree.selfDominationNumber_le_add_treeEdgeComp hT hadj c
      _ ≤ α * (Fintype.card (T.bridgeReachSet x₁ x₂) : ℝ≥0∞) +
            α * (Fintype.card (T.bridgeReachSet x₂ x₁) : ℝ≥0∞) := add_le_add hb₁ hb₂
      _ = α * ((Fintype.card (T.bridgeReachSet x₁ x₂) +
            Fintype.card (T.bridgeReachSet x₂ x₁) : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add, mul_add]
      _ = α * (Fintype.card W : ℝ≥0∞) := by rw [hsum, hcard]
  · obtain ⟨p, q, hpq, ⟨iso⟩⟩ :=
      (Papers.arxiv_2101_04349.IsTree.not_hasGoodEdge_iff_iso_treePQ hT (hcard ▸ hn)).mp hgood
    rw [Iso.selfDominationNumber_eq iso c, Fintype.card_congr iso.toEquiv]
    exact hbase p q hpq
termination_by n
decreasing_by
  · exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) hsum.le
  · exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by omega)) hsum.le

/-- Generic tree-induction reduction: if a linear bound $\gamma^c(T_{p,q}) \le \alpha |V(T_{p,q})|$
holds for every base tree $T_{p,q}$ of order at least $3$ (`2 ≤ 2 * p + q`), then
$\gamma^c(T) \le \alpha |V(T)|$ holds for every finite tree `T` of order at least $3$. -/
theorem IsTree.selfDominationNumber_le_linear_of_treePQ {c α : ℝ≥0∞}
    (hbase : ∀ p q : ℕ, 2 ≤ 2 * p + q →
      selfDominationNumber (treePQ p q) c ≤ α * (Fintype.card (TreePQVert p q) : ℝ≥0∞))
    {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (hn : 3 ≤ Fintype.card W) :
    selfDominationNumber T c ≤ α * (Fintype.card W : ℝ≥0∞) :=
  selfDominationNumber_le_linear_of_treePQ_aux hbase (Fintype.card W) hn hT rfl

/-- Spanning-tree transfer: any linear upper bound $\gamma^c(T) \le \alpha |V(T)|$ valid on all
spanning trees `T ≤ G` yields $\gamma^c(G) \le \alpha |V(G)|$ for any connected graph `G`. -/
theorem Connected.selfDominationNumber_le_of_forall_isTree [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {c α : ℝ≥0∞}
    (htree : ∀ T : SimpleGraph V, T ≤ G → T.IsTree →
      selfDominationNumber T c ≤ α * (Fintype.card V : ℝ≥0∞)) :
    selfDominationNumber G c ≤ α * (Fintype.card V : ℝ≥0∞) := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  exact (selfDominationNumber_anti_graph hle c).trans (htree T hle hT)

end TreeReduction

/-! ### 2. Base-Case Test Functions on $T_{p,q}$ and Real Arithmetic Helpers -/

section TreePQHelpers

private lemma div_natCast_eq_ofReal {a b : ℕ} (hb : 0 < b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ) / b) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

private lemma ofReal_div_natCast {x : ℝ} {b : ℕ} (hb : 0 < b) :
    ENNReal.ofReal x / (b : ℝ≥0∞) = ENNReal.ofReal (x / b) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb), ENNReal.ofReal_natCast]

private lemma half_le_natDiv_succ {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ≥0∞) ≤ (m : ℝ≥0∞) / (m + 1) := by
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
    show (m : ℝ≥0∞) / (m + 1) = ENNReal.ofReal ((m : ℝ) / (m + 1)) by
      simpa [Nat.cast_add] using div_natCast_eq_ofReal (a := m) (b := m + 1) (by omega),
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]; linarith

private lemma one_lt_add_two_div_succ (m : ℕ) : (1 : ℝ≥0∞) < (m + 2 : ℝ≥0∞) / (m + 1) := by
  rw [show (m + 2 : ℝ≥0∞) / (m + 1) = ENNReal.ofReal ((m + 2 : ℝ) / (m + 1)) by
      simpa [Nat.cast_add] using div_natCast_eq_ofReal (a := m + 2) (b := m + 1) (by omega),
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one,
    one_lt_div (by positivity)]
  linarith

private lemma natSucc_div_le_two {m : ℕ} (hm : 1 ≤ m) : (m + 1 : ℝ≥0∞) / m ≤ 2 := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (m + 1 : ℝ≥0∞) / m = ENNReal.ofReal ((m + 1 : ℝ) / m) by
      simpa [Nat.cast_add] using div_natCast_eq_ofReal (a := m + 1) (b := m) hm,
    ENNReal.ofReal_le_ofReal_iff zero_le_two, div_le_iff₀ (Nat.cast_pos.mpr hm)]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma two_mul_ofReal_add_one {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ENNReal.ofReal r * (m : ℝ≥0∞) + 2 * ENNReal.ofReal r + 1 =
      ENNReal.ofReal (r * m + 2 * r + 1) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hr, h2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one]

private lemma treePQ_bound_ofReal {p q : ℕ} {c : ℝ≥0∞} {α w : ℝ} (hα : 0 ≤ α)
    (hw : selfDominationNumber (treePQ p q) c ≤ ENNReal.ofReal w)
    (hle : w ≤ α * (2 * (p : ℝ) + q + 1)) :
    selfDominationNumber (treePQ p q) c ≤
      ENNReal.ofReal α * (Fintype.card (TreePQVert p q) : ℝ≥0∞) := by
  refine hw.trans ?_
  have hcast : (Fintype.card (TreePQVert p q) : ℝ≥0∞) =
      ENNReal.ofReal (2 * (p : ℝ) + q + 1) := by
    rw [card_treePQVert, ← ENNReal.ofReal_natCast]
    push_cast; rfl
  rw [hcast, ← ENNReal.ofReal_mul hα]
  exact ENNReal.ofReal_le_ofReal hle

private lemma ofReal_le_ofReal_div_of_pos {r a b : ℝ} (hr : 0 ≤ r) (hb : 0 < b)
    {c : ℝ≥0∞} (hc : c = ENNReal.ofReal r)
    (h : ENNReal.ofReal a / ENNReal.ofReal b ≤ c) : a / b ≤ r := by
  rw [hc, ← ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_le_ofReal_iff hr] at h; exact h

private lemma ofReal_lt_div_of_pos {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    {c : ℝ≥0∞} (hc : c = ENNReal.ofReal r)
    (h : c < ENNReal.ofReal a / ENNReal.ofReal b) : r < a / b := by
  have hpos : 0 < a / b := by
    by_contra hle; push Not at hle
    have ha0 : a = 0 := le_antisymm ((div_nonpos_iff.mp hle).elim
      (fun h1 ↦ False.elim (hb.not_ge h1.2)) (fun h2 ↦ h2.1)) ha
    subst ha0; simp at h
  rw [hc, ← ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_lt_ofReal_iff hpos] at h; exact h

private lemma div_lt_ofReal_of_pos {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    {c : ℝ≥0∞} (hc : c = ENNReal.ofReal r)
    (h : ENNReal.ofReal a / ENNReal.ofReal b < c) : a / b < r := by
  rw [hc, ← ENNReal.ofReal_div_of_pos hb,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg ha hb.le)] at h; exact h

private lemma ofReal_le_div_of_pos {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    {c : ℝ≥0∞} (hc : c = ENNReal.ofReal r)
    (h : c ≤ ENNReal.ofReal a / ENNReal.ofReal b) : r ≤ a / b := by
  rw [hc, ← ENNReal.ofReal_div_of_pos hb,
    ENNReal.ofReal_le_ofReal_iff (div_nonneg ha hb.le)] at h; exact h

/-- On `treePQ p q` with `c ≤ 1`, assigning `1` to `root`, `c` to every arm tip `arm i 1`, and
`0` elsewhere gives a $c$-SDF of weight $c p + 1$. -/
private lemma selfDominationNumber_treePQ_le_mul_add_one (p q : ℕ) {c : ℝ≥0∞} (hc : c ≤ 1) :
    selfDominationNumber (treePQ p q) c ≤ c * (p : ℝ≥0∞) + 1 := by
  let f₁ : TreePQVert p q → ℝ≥0∞
    | .root => 1 | .arm _ 1 => c | _ => 0
  have hsdf : IsSelfDominating (treePQ p q) c f₁ := fun u ↦ by
    cases u with
    | root => exact Or.inl hc
    | arm i j => fin_cases j <;> [exact Or.inr ⟨.root, by simp, by simp [f₁]⟩; exact Or.inl le_rfl]
    | leaf k => exact Or.inr ⟨.root, by simp, by simp [f₁]⟩
  refine (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq ?_
  rw [weight_def, sum_treePQVert]; simp [f₁, mul_comm, add_comm]

/-- On `treePQ p q` with `1 ≤ p` and `c ≤ 1`, assigning `1` to each `arm i 0`, `c` to each
`leaf k`, and `0` elsewhere gives a $c$-SDF of weight $p + c q$. -/
private lemma selfDominationNumber_treePQ_le_add_mul {p : ℕ} (hp : 1 ≤ p) (q : ℕ) {c : ℝ≥0∞}
    (hc : c ≤ 1) :
    selfDominationNumber (treePQ p q) c ≤ (p : ℝ≥0∞) + c * (q : ℝ≥0∞) := by
  let f₂ : TreePQVert p q → ℝ≥0∞
    | .arm _ 0 => 1 | .leaf _ => c | _ => 0
  have hsdf : IsSelfDominating (treePQ p q) c f₂ := fun u ↦ by
    cases u with
    | root => exact Or.inr ⟨.arm ⟨0, hp⟩ 0, by simp, by simp [f₂]⟩
    | arm i j => fin_cases j <;> [exact Or.inl hc; exact Or.inr ⟨.arm i 0, by simp, by simp [f₂]⟩]
    | leaf k => exact Or.inl le_rfl
  refine (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq ?_
  rw [weight_def, sum_treePQVert]; simp [f₂, mul_comm]

/-- On `treePQ 0 q` with `1 ≤ c`, assigning `c` to `root` and `0` elsewhere gives a $c$-SDF of
weight `c`. -/
private lemma selfDominationNumber_treePQ_zero_le_of_one_le (q : ℕ) {c : ℝ≥0∞} (hc : 1 ≤ c) :
    selfDominationNumber (treePQ 0 q) c ≤ c := by
  let f₁ : TreePQVert 0 q → ℝ≥0∞
    | .root => c | _ => 0
  have hsdf : IsSelfDominating (treePQ 0 q) c f₁ := fun u ↦ by
    cases u with
    | root => exact Or.inl le_rfl
    | arm i _ => exact i.elim0
    | leaf k => exact Or.inr ⟨.root, by simp, by simp [f₁, hc]⟩
  refine (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq ?_
  rw [weight_def, sum_treePQVert]; simp [f₁]

/-- On `treePQ p q` with `1 ≤ p`, assigning `1` to `root` and every `arm i 0` gives a $c$-SDF of
weight `p + 1` for every `c`. -/
private lemma selfDominationNumber_treePQ_le_add_one {p : ℕ} (hp : 1 ≤ p) (q : ℕ) (c : ℝ≥0∞) :
    selfDominationNumber (treePQ p q) c ≤ (p : ℝ≥0∞) + 1 := by
  let f₂ : TreePQVert p q → ℝ≥0∞
    | .root => 1 | .arm _ 0 => 1 | _ => 0
  have hsdf : IsSelfDominating (treePQ p q) c f₂ := fun u ↦ by
    cases u with
    | root => exact Or.inr ⟨.arm ⟨0, hp⟩ 0, by simp, by simp [f₂]⟩
    | arm i j =>
      fin_cases j
      · exact Or.inr ⟨.root, by simp, by simp [f₂]⟩
      · exact Or.inr ⟨.arm i 0, by simp, by simp [f₂]⟩
    | leaf k => exact Or.inr ⟨.root, by simp, by simp [f₂]⟩
  refine (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq ?_
  rw [weight_def, sum_treePQVert]; simp [f₂, add_comm]

/-- On `treePQ p 0` with `1 ≤ p` and `1 ≤ c`, assigning `c` to each `arm i 0` and `0` elsewhere
gives a $c$-SDF of weight `c * p`. -/
private lemma selfDominationNumber_treePQ_zero_leaf_le {p : ℕ} (hp : 1 ≤ p) {c : ℝ≥0∞}
    (hc : 1 ≤ c) :
    selfDominationNumber (treePQ p 0) c ≤ c * (p : ℝ≥0∞) := by
  let f₃ : TreePQVert p 0 → ℝ≥0∞
    | .arm _ 0 => c | _ => 0
  have hsdf : IsSelfDominating (treePQ p 0) c f₃ := fun u ↦ by
    cases u with
    | root => exact Or.inr ⟨.arm ⟨0, hp⟩ 0, by simp, by simp [f₃, hc]⟩
    | arm i j =>
      fin_cases j <;> [exact Or.inl le_rfl; exact Or.inr ⟨.arm i 0, by simp, by simp [f₃, hc]⟩]
    | leaf k => exact k.elim0
  refine (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq ?_
  rw [weight_def, sum_treePQVert]; simp [f₃, mul_comm]

end TreePQHelpers

/-! ### 3. Upper Bound for $\frac{1}{2} \le c < 1$ -/

section SubOneRegime

private lemma sub_one_left_lt_right_real {m : ℕ} {r : ℝ}
    (hr : (2 * (m : ℝ) + 1) / (2 * m + 3) ≤ r) :
    ((m : ℝ) + 1) / (2 * m + 3) ≤ (r * m + 2 * r + 1) / (2 * m + 5) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (2 * (m : ℝ) + 1) ≤ r * (2 * m + 3) := (div_le_iff₀ (by positivity)).mp hr
  have hprod : ((m : ℝ) + 2) * (2 * m + 1) ≤ ((m : ℝ) + 2) * (r * (2 * m + 3)) := by nlinarith
  nlinarith

private lemma treePQ_sub_one_three_cases_real {p q m : ℕ} (hpq : 2 ≤ 2 * p + q) (hm : 1 ≤ m)
    {r : ℝ} (hr₂ : r < (m + 1 : ℝ) / (m + 2))
    (hcase : p = 0 ∨ (p = 1 ∧ q = 0) ∨ (2 ≤ p ∧ 1 ≤ q) ∨ (2 ≤ p ∧ q = 0 ∧ p ≤ m + 1)) :
    r * p + 1 ≤ ((m : ℝ) + 1) / (2 * m + 3) * (2 * p + q + 1) ∨ (p = 1 ∧ q = 0) ∨
      (2 ≤ p ∧ q = 0 ∧ p ≤ m + 1) := by
  rcases hcase with rfl | ⟨rfl, rfl⟩ | ⟨hp2, hq1⟩ | ⟨hp2, rfl, hpm⟩
  · left
    have hq : (3 : ℝ) ≤ q + 1 := by exact_mod_cast (by omega : 3 ≤ q + 1)
    have hle1 : (1 : ℝ) / 3 ≤ ((m : ℝ) + 1) / (2 * m + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    simp only [Nat.cast_zero, mul_zero, zero_add]
    nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · left
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have h1 : r * p + 1 ≤ ((m + 1 : ℝ) / (m + 2)) * p + 1 := by nlinarith
    have h2 : ((m + 1 : ℝ) / (m + 2)) * p + 1 ≤
        ((m : ℝ) + 1) / (2 * m + 3) * (2 * p + 1 + 1) := by
      rw [div_mul_eq_mul_div, div_add_one (by positivity),
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : ((m : ℝ) + 1) * (2 * p + 1 + 1) * (m + 2) -
          ((m + 1) * p + (m + 2)) * (2 * m + 3) = m * (p - 1) + (p - 2) := by ring
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith
    have h3 : ((m : ℝ) + 1) / (2 * m + 3) * (2 * p + 1 + 1) ≤
        ((m : ℝ) + 1) / (2 * m + 3) * (2 * p + q + 1) := by gcongr
    linarith
  · exact Or.inr (Or.inr ⟨hp2, rfl, hpm⟩)

private lemma toReal_bounds_of_lt_one (p q : ℕ) {c : ℝ≥0∞} (hc : c < 1) :
    c = ENNReal.ofReal c.toReal ∧ 0 ≤ c.toReal ∧ c.toReal < 1 ∧
      selfDominationNumber (treePQ p q) (ENNReal.ofReal c.toReal) ≤
        ENNReal.ofReal (c.toReal * p + 1) ∧
      (1 ≤ p → selfDominationNumber (treePQ p q) (ENNReal.ofReal c.toReal) ≤
        ENNReal.ofReal (p + c.toReal * q)) := by
  have hc_ne_top : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
  have hc_eq : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_ne_top).symm
  have hr0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have hr1 : c.toReal < 1 := by
    rw [hc_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0] at hc; exact hc
  have hc1 : ENNReal.ofReal c.toReal ≤ 1 := hc_eq ▸ hc.le
  refine ⟨hc_eq, hr0, hr1, ?_, fun hp ↦ ?_⟩
  · have h1 := selfDominationNumber_treePQ_le_mul_add_one p q hc1
    rwa [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_mul hr0,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one] at h1
  · have h2 := selfDominationNumber_treePQ_le_add_mul hp q hc1
    rwa [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul hr0,
      ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity)] at h2

private lemma treePQ_sub_one_small_p_bound {p q m : ℕ} {r : ℝ} (hp1 : 1 ≤ p) (hpm : p ≤ m + 1)
    (hsdf₂ : 1 ≤ p → selfDominationNumber (treePQ p q) (ENNReal.ofReal r) ≤
      ENNReal.ofReal (p + r * q))
    (hq : q = 0) :
    selfDominationNumber (treePQ p q) (ENNReal.ofReal r) ≤
      ENNReal.ofReal (((m : ℝ) + 1) / (2 * m + 3) * (2 * p + q + 1)) := by
  subst hq
  have hpR : (p : ℝ) ≤ m + 1 := by exact_mod_cast hpm
  have hle : (p : ℝ) + r * (0 : ℕ) ≤
      ((m : ℝ) + 1) / (2 * m + 3) * (2 * p + (0 : ℕ) + 1) := by
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [← div_le_iff₀ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact (hsdf₂ hp1).trans (ENNReal.ofReal_le_ofReal hle)

/-- Base-tree bound for $c < \frac{2m+1}{2m+3}$ ($m \ge 1$), covering the left subinterval
$\frac{m}{m+1} \le c < \frac{2m+1}{2m+3}$. -/
theorem selfDominationNumber_treePQ_le_sub_one_left {p q m : ℕ} (hpq : 2 ≤ 2 * p + q)
    (hm : 1 ≤ m) {c : ℝ≥0∞} (hc₂ : c < (2 * m + 1 : ℝ≥0∞) / (2 * m + 3)) :
    selfDominationNumber (treePQ p q) c ≤
      ((m + 1 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card (TreePQVert p q) : ℝ≥0∞) := by
  have hc_lt1 : c < 1 := hc₂.trans (by
    rw [show (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) = ENNReal.ofReal ((2 * m + 1 : ℝ) / (2 * m + 3)) by
        simpa [Nat.cast_add, Nat.cast_mul] using
          div_natCast_eq_ofReal (a := 2 * m + 1) (b := 2 * m + 3) (Nat.succ_pos _),
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
      div_lt_one (by positivity)]; linarith)
  obtain ⟨hc_eq, _, _, hsdf₁, hsdf₂⟩ := toReal_bounds_of_lt_one p q hc_lt1
  set r := c.toReal
  have hr₂ : r < (2 * m + 1 : ℝ) / (2 * m + 3) :=
    ofReal_lt_div_of_pos (by positivity) (by positivity) hc_eq
      (by simpa [ENNReal.ofReal_add, ENNReal.ofReal_mul] using hc₂)
  have hrm : r < (m + 1 : ℝ) / (m + 2) := hr₂.trans (sub_one_interval_midpoint_lt_right_real m)
  rw [hc_eq]
  have hα : ((m + 1 : ℝ≥0∞) / (2 * m + 3)) = ENNReal.ofReal (((m : ℝ) + 1) / (2 * m + 3)) := by
    simpa [Nat.cast_add, Nat.cast_mul] using
      div_natCast_eq_ofReal (a := m + 1) (b := 2 * m + 3) (Nat.succ_pos _)
  rw [hα]
  refine treePQ_bound_ofReal (by positivity) ?_ le_rfl
  by_cases h1q : p = 1 ∧ 1 ≤ q
  · rcases h1q with ⟨rfl, hq1⟩
    have hq4 : (4 : ℝ) ≤ 2 * (1 : ℕ) + q + 1 := by exact_mod_cast (by omega : 4 ≤ 2 * 1 + q + 1)
    have h4 : (2 * (m : ℝ) + 1) / (2 * m + 3) + 1 = 4 * (((m : ℝ) + 1) / (2 * m + 3)) := by
      field_simp; ring
    have hle1 : r * (1 : ℕ) + 1 ≤ 4 * (((m : ℝ) + 1) / (2 * m + 3)) := by
      simp only [Nat.cast_one, mul_one]; linarith
    have hle2 : 4 * (((m : ℝ) + 1) / (2 * m + 3)) ≤
        ((m : ℝ) + 1) / (2 * m + 3) * (2 * (1 : ℕ) + q + 1) := by
      rw [mul_comm (4 : ℝ)]; gcongr
    exact hsdf₁.trans (ENNReal.ofReal_le_ofReal (hle1.trans hle2))
  · by_cases hpm : 2 ≤ p ∧ q = 0 ∧ m + 2 ≤ p
    · rcases hpm with ⟨hp2, rfl, hpm'⟩
      have hpmR : (m : ℝ) + 2 ≤ p := by exact_mod_cast hpm'
      have h1 : r * p + 1 ≤ ((2 * (m : ℝ) + 1) / (2 * m + 3)) * p + 1 := by nlinarith
      have h2 : ((2 * (m : ℝ) + 1) / (2 * m + 3)) * p + 1 ≤
          ((m : ℝ) + 1) / (2 * m + 3) * (2 * p + (0 : ℕ) + 1) := by
        simp only [Nat.cast_zero, add_zero]
        rw [div_mul_eq_mul_div, div_add_one (by positivity),
          div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : ((m : ℝ) + 1) * (2 * p + 1) * (2 * m + 3) -
            ((2 * m + 1) * p + (2 * m + 3)) * (2 * m + 3) =
            (p - (m + 2)) * (2 * m + 3) := by ring
        nlinarith
      exact hsdf₁.trans (ENNReal.ofReal_le_ofReal (le_trans h1 h2))
    · have hcase : p = 0 ∨ (p = 1 ∧ q = 0) ∨ (2 ≤ p ∧ 1 ≤ q) ∨ (2 ≤ p ∧ q = 0 ∧ p ≤ m + 1) := by
        omega
      rcases treePQ_sub_one_three_cases_real hpq hm hrm hcase with
        h | ⟨rfl, rfl⟩ | ⟨hp2, rfl, hpm'⟩
      · exact hsdf₁.trans (ENNReal.ofReal_le_ofReal h)
      · exact treePQ_sub_one_small_p_bound (le_refl 1) (by omega) hsdf₂ rfl
      · exact treePQ_sub_one_small_p_bound (by omega) hpm' hsdf₂ rfl

/-- Base-tree bound for the right subinterval $\frac{2m+1}{2m+3} \le c < \frac{m+1}{m+2}$. -/
theorem selfDominationNumber_treePQ_le_sub_one_right {p q m : ℕ} (hpq : 2 ≤ 2 * p + q)
    (hm : 1 ≤ m) {c : ℝ≥0∞} (hc₁ : (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ c)
    (hc₂ : c < (m + 1 : ℝ≥0∞) / (m + 2)) :
    selfDominationNumber (treePQ p q) c ≤
      ((c * m + 2 * c + 1) / (2 * m + 5)) * (Fintype.card (TreePQVert p q) : ℝ≥0∞) := by
  have hc_lt1 : c < 1 := hc₂.trans (by
    rw [show (m + 1 : ℝ≥0∞) / (m + 2) = ENNReal.ofReal ((m + 1 : ℝ) / (m + 2)) by
        simpa [Nat.cast_add] using div_natCast_eq_ofReal (a := m + 1) (b := m + 2) (Nat.succ_pos _),
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
      div_lt_one (by positivity)]; linarith)
  obtain ⟨hc_eq, hr0, _, hsdf₁, hsdf₂⟩ := toReal_bounds_of_lt_one p q hc_lt1
  set r := c.toReal
  have hr₁ : (2 * m + 1 : ℝ) / (2 * m + 3) ≤ r :=
    ofReal_le_ofReal_div_of_pos hr0 (by positivity) hc_eq
      (by simpa [ENNReal.ofReal_add, ENNReal.ofReal_mul] using hc₁)
  have hr₂ : r < (m + 1 : ℝ) / (m + 2) :=
    ofReal_lt_div_of_pos (by positivity) (by positivity) hc_eq
      (by simpa [ENNReal.ofReal_add] using hc₂)
  have hmid : ((m : ℝ) + 1) / (2 * m + 3) ≤ (r * m + 2 * r + 1) / (2 * m + 5) :=
    sub_one_left_lt_right_real hr₁
  have hα : (c * m + 2 * c + 1) / (2 * m + 5) =
      ENNReal.ofReal ((r * m + 2 * r + 1) / (2 * m + 5)) := by
    rw [hc_eq, two_mul_ofReal_add_one hr0 m,
      show (2 * (m : ℝ≥0∞) + 5) = ((2 * m + 5 : ℕ) : ℝ≥0∞) by push_cast; rfl,
      ofReal_div_natCast (Nat.succ_pos _)]
    congr 1; push_cast; ring_nf
  rw [hα, hc_eq]
  refine treePQ_bound_ofReal (by positivity) ?_ le_rfl
  have hmon : ∀ {w : ℝ}, w ≤ ((m : ℝ) + 1) / (2 * m + 3) * (2 * p + q + 1) →
      w ≤ (r * m + 2 * r + 1) / (2 * m + 5) * (2 * p + q + 1) := fun hw ↦
    hw.trans (mul_le_mul_of_nonneg_right hmid (by positivity))
  by_cases h1q : p = 1 ∧ 1 ≤ q
  · rcases h1q with ⟨rfl, hq1⟩
    have hq4 : (4 : ℝ) ≤ 2 * (1 : ℕ) + q + 1 := by exact_mod_cast (by omega : 4 ≤ 2 * 1 + q + 1)
    have h23 : (2 * (m : ℝ) + 1) ≤ r * (2 * m + 3) := (div_le_iff₀ (by positivity)).mp hr₁
    have hcore : (r + 1) * (2 * m + 5) ≤ 4 * (r * m + 2 * r + 1) := by linarith
    have hle4 : r + 1 ≤ 4 * ((r * m + 2 * r + 1) / (2 * m + 5)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; exact hcore
    have hqle : (4 : ℝ) * ((r * m + 2 * r + 1) / (2 * m + 5)) ≤
        (r * m + 2 * r + 1) / (2 * m + 5) * (2 * (1 : ℕ) + q + 1) := by
      rw [mul_comm (4 : ℝ)]; gcongr
    exact hsdf₁.trans (ENNReal.ofReal_le_ofReal (by simpa using hle4.trans hqle))
  · by_cases hpm : 2 ≤ p ∧ q = 0 ∧ m + 2 ≤ p
    · rcases hpm with ⟨hp2, rfl, hpm'⟩
      have hpmR : (m : ℝ) + 2 ≤ p := by exact_mod_cast hpm'
      have hrlt2 : r < 2 := hr₂.trans (by rw [div_lt_iff₀ (by positivity)]; linarith)
      have hle : r * p + 1 ≤ (r * m + 2 * r + 1) / (2 * m + 5) * (2 * p + (0 : ℕ) + 1) := by
        simp only [Nat.cast_zero, add_zero]
        rw [← div_le_iff₀ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : (r * m + 2 * r + 1) * (2 * p + 1) - (r * p + 1) * (2 * m + 5) =
            (p - (m + 2)) * (2 - r) := by ring
        nlinarith
      exact hsdf₁.trans (ENNReal.ofReal_le_ofReal hle)
    · have hcase : p = 0 ∨ (p = 1 ∧ q = 0) ∨ (2 ≤ p ∧ 1 ≤ q) ∨ (2 ≤ p ∧ q = 0 ∧ p ≤ m + 1) := by
        omega
      rcases treePQ_sub_one_three_cases_real hpq hm hr₂ hcase with
        h | ⟨rfl, rfl⟩ | ⟨hp2, rfl, hpm'⟩
      · exact hsdf₁.trans (ENNReal.ofReal_le_ofReal (hmon h))
      · have hle : ((1 : ℕ) : ℝ) + r * (0 : ℕ) ≤
            ((m : ℝ) + 1) / (2 * m + 3) * (2 * ((1 : ℕ) : ℝ) + (0 : ℕ) + 1) := by
          simp only [Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
          rw [← div_le_iff₀ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact (hsdf₂ (le_refl 1)).trans (ENNReal.ofReal_le_ofReal (hmon hle))
      · have hpmR : (p : ℝ) ≤ m + 1 := by exact_mod_cast hpm'
        have hle : (p : ℝ) + r * (0 : ℕ) ≤
            ((m : ℝ) + 1) / (2 * m + 3) * (2 * p + (0 : ℕ) + 1) := by
          simp only [Nat.cast_zero, mul_zero, add_zero]
          rw [← div_le_iff₀ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact (hsdf₂ (by omega)).trans (ENNReal.ofReal_le_ofReal (hmon hle))

/-- Upper bound on $\gamma^c(T)$ for any finite tree $T$ of order at least $3$ when
$c < \frac{2m+1}{2m+3}$ ($m \ge 1$), covering $\frac{m}{m+1} \le c < \frac{2m+1}{2m+3}$. -/
theorem IsTree.selfDominationNumber_le_sub_one_left {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₂ : c < (2 * m + 1 : ℝ≥0∞) / (2 * m + 3)) :
    selfDominationNumber T c ≤ ((m + 1 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card V : ℝ≥0∞) :=
  IsTree.selfDominationNumber_le_linear_of_treePQ
    (fun _ _ hpq ↦ selfDominationNumber_treePQ_le_sub_one_left hpq hm hc₂) hT hn

/-- Upper bound on $\gamma^c(T)$ for any finite tree $T$ of order at least $3$ when
$\frac{2m+1}{2m+3} \le c < \frac{m+1}{m+2}$ ($m \ge 1$). -/
theorem IsTree.selfDominationNumber_le_sub_one_right {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ c) (hc₂ : c < (m + 1 : ℝ≥0∞) / (m + 2)) :
    selfDominationNumber T c ≤ ((c * m + 2 * c + 1) / (2 * m + 5)) * (Fintype.card V : ℝ≥0∞) :=
  IsTree.selfDominationNumber_le_linear_of_treePQ
    (fun _ _ hpq ↦ selfDominationNumber_treePQ_le_sub_one_right hpq hm hc₁ hc₂) hT hn

/-- Combined upper bound on $\gamma^c(T)$ for any finite tree $T$ of order at least $3$ when
$c < \frac{m+1}{m+2}$ ($m \ge 1$), covering the interval $[\frac{m}{m+1}, \frac{m+1}{m+2})$. -/
theorem IsTree.selfDominationNumber_le_of_sub_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₂ : c < (m + 1 : ℝ≥0∞) / (m + 2)) :
    (c < (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) →
      selfDominationNumber T c ≤ ((m + 1 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card V : ℝ≥0∞)) ∧
    ((2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ c →
      selfDominationNumber T c ≤ ((c * m + 2 * c + 1) / (2 * m + 5)) * (Fintype.card V : ℝ≥0∞)) :=
  ⟨fun hlt ↦ IsTree.selfDominationNumber_le_sub_one_left hT hn hm hlt,
   fun hge ↦ IsTree.selfDominationNumber_le_sub_one_right hT hn hm hge hc₂⟩

end SubOneRegime

/-! ### 4. Upper Bound for $1 < c \le 2$ -/

section OneToTwoRegime

private lemma one_to_two_left_le_right_real {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : r ≤ ((2 * (m : ℝ) + 1) * (m + 2)) / ((2 * m + 3) * m)) :
    r * m / (2 * m + 1) ≤ (m + 2 : ℝ) / (2 * m + 3) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : r * ((2 * (m : ℝ) + 3) * m) ≤ (2 * m + 1) * (m + 2) :=
    (le_div_iff₀ (by positivity)).mp hr
  nlinarith

private lemma one_to_two_right_gt_left_real {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : ((2 * (m : ℝ) + 1) * (m + 2)) / ((2 * m + 3) * m) < r) :
    (m + 2 : ℝ) / (2 * m + 3) < r * m / (2 * m + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (2 * (m : ℝ) + 1) * (m + 2) < r * ((2 * m + 3) * m) :=
    (div_lt_iff₀ (by positivity)).mp hr
  nlinarith

private lemma one_to_two_three_cases_real {p q m : ℕ} (hpq : 2 ≤ 2 * p + q) (hm : 1 ≤ m)
    {r : ℝ} (hr₁ : (m + 2 : ℝ) / (m + 1) < r)
    (hcase : p = 0 ∨ (p = 1 ∧ q = 0) ∨ (1 ≤ p ∧ 1 ≤ q) ∨ (2 ≤ p ∧ q = 0 ∧ p ≤ m)) :
    (p = 0 ∧ r ≤ r * m / (2 * m + 1) * (2 * p + q + 1)) ∨
    (p = 1 ∧ q = 0 ∧ r * (1 : ℕ) ≤ r * m / (2 * m + 1) * (2 * (1 : ℕ) + (0 : ℕ) + 1)) ∨
    (1 ≤ p ∧ 1 ≤ q ∧ (p : ℝ) + 1 ≤ r * m / (2 * m + 1) * (2 * p + q + 1)) ∨
    (2 ≤ p ∧ q = 0 ∧ p ≤ m ∧ r * p ≤ r * m / (2 * m + 1) * (2 * p + (0 : ℕ) + 1)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr0 : 0 < r := lt_trans (by positivity) hr₁
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases hcase with rfl | ⟨rfl, rfl⟩ | ⟨hp1, hq1⟩ | ⟨hp2, rfl, hpm⟩
  · refine Or.inl ⟨rfl, ?_⟩
    have hq : (3 : ℝ) ≤ 2 * (0 : ℕ) + q + 1 := by exact_mod_cast (by omega : 3 ≤ 2 * 0 + q + 1)
    have h3 : r ≤ r * m / (2 * m + 1) * 3 := by
      have hm3 : (1 : ℝ) ≤ 3 * m / (2 * m + 1) := by rw [one_le_div (by positivity)]; linarith
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * (3 * m / (2 * m + 1)) := mul_le_mul_of_nonneg_left hm3 hr0.le
        _ = r * m / (2 * m + 1) * 3 := by ring
    exact h3.trans (mul_le_mul_of_nonneg_left (by simpa using hq) (by positivity))
  · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    simp only [Nat.cast_one, Nat.cast_zero, mul_one, add_zero]
    have hm3 : (1 : ℝ) ≤ 3 * m / (2 * m + 1) := by rw [one_le_div (by positivity)]; linarith
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * (3 * m / (2 * m + 1)) := mul_le_mul_of_nonneg_left hm3 hr0.le
      _ = r * m / (2 * m + 1) * (2 + 1) := by ring
  · refine Or.inr (Or.inr (Or.inl ⟨hp1, hq1, ?_⟩))
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have h1 : (p : ℝ) + 1 ≤ (1 / 2 : ℝ) * (2 * p + q + 1) := by nlinarith
    have h2 : (1 / 2 : ℝ) ≤ ((m + 2 : ℝ) * m) / ((m + 1) * (2 * m + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : ((m + 2 : ℝ) * m) / ((m + 1) * (2 * m + 1)) ≤ r * m / (2 * m + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlt : (m + 2 : ℝ) < r * (m + 1) := (div_lt_iff₀ (by positivity)).mp hr₁
      have hprod : (m + 2 : ℝ) * m * (2 * m + 1) ≤ r * (m + 1) * m * (2 * m + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le hm0.le) (by positivity)
      linarith
    have h4 : (1 / 2 : ℝ) * (2 * p + q + 1) ≤ r * m / (2 * m + 1) * (2 * p + q + 1) := by
      have h23 : (1 / 2 : ℝ) ≤ r * m / (2 * m + 1) := h2.trans h3
      nlinarith [show (0 : ℝ) ≤ 2 * (p : ℝ) + q + 1 by positivity]
    linarith
  · refine Or.inr (Or.inr (Or.inr ⟨hp2, rfl, hpm, ?_⟩))
    have hpmR : (p : ℝ) ≤ m := by exact_mod_cast hpm
    have hp0 : (0 : ℝ) ≤ p := by positivity
    simp only [Nat.cast_zero, add_zero]
    have hrat : (p : ℝ) ≤ m / (2 * m + 1) * (2 * p + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    calc r * p ≤ r * (m / (2 * m + 1) * (2 * p + 1)) := mul_le_mul_of_nonneg_left hrat hr0.le
      _ = r * m / (2 * m + 1) * (2 * p + 1) := by ring

private lemma toReal_bounds_of_le_two (p q : ℕ) {c : ℝ≥0∞} (hc₁ : 1 < c) (hc₂ : c ≤ 2) :
    c = ENNReal.ofReal c.toReal ∧ 1 < c.toReal ∧ c.toReal ≤ 2 ∧
      (p = 0 → selfDominationNumber (treePQ 0 q) (ENNReal.ofReal c.toReal) ≤
        ENNReal.ofReal c.toReal) ∧
      (1 ≤ p → selfDominationNumber (treePQ p q) (ENNReal.ofReal c.toReal) ≤
        ENNReal.ofReal ((p : ℝ) + 1)) ∧
      (1 ≤ p → q = 0 → selfDominationNumber (treePQ p 0) (ENNReal.ofReal c.toReal) ≤
        ENNReal.ofReal (c.toReal * p)) := by
  have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top (by simp) hc₂
  have hc_eq : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_ne_top).symm
  have hr0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have hr1 : 1 < c.toReal := by
    rw [hc_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at hc₁
    exact hc₁
  have hr2 : c.toReal ≤ 2 := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [hc_eq, h2, ENNReal.ofReal_le_ofReal_iff zero_le_two] at hc₂; exact hc₂
  have hc1' : 1 ≤ ENNReal.ofReal c.toReal := hc_eq ▸ hc₁.le
  refine ⟨hc_eq, hr1, hr2, fun hp0 ↦ ?_, fun hp ↦ ?_, fun hp hq0 ↦ ?_⟩
  · subst hp0; exact selfDominationNumber_treePQ_zero_le_of_one_le q hc1'
  · have h2 := selfDominationNumber_treePQ_le_add_one hp q (ENNReal.ofReal c.toReal)
    rwa [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one] at h2
  · subst hq0
    have h3 := selfDominationNumber_treePQ_zero_leaf_le hp hc1'
    rwa [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_mul hr0] at h3

private lemma one_to_two_midpoint_le_two {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) ≤ 2 := by
  have hL : ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) =
      ENNReal.ofReal (((2 * m + 1) * (m + 2) : ℝ) / ((2 * m + 3) * m)) := by
    simpa [Nat.cast_add, Nat.cast_mul] using div_natCast_eq_ofReal
      (a := (2 * m + 1) * (m + 2)) (b := (2 * m + 3) * m) (Nat.mul_pos (Nat.succ_pos _) hm)
  rw [hL, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_le_ofReal_iff zero_le_two, div_le_iff₀ (by positivity)]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

private lemma ofReal_one_to_two_mid_eq (m : ℕ) :
    ENNReal.ofReal ((2 * (m : ℝ) + 1) * (m + 2)) / ENNReal.ofReal ((2 * m + 3) * m) =
      ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp

/-- Base-tree bound for the left subinterval
$\frac{m+2}{m+1} < c \le \frac{(2m+1)(m+2)}{(2m+3)m}$ ($m \ge 1$). -/
theorem selfDominationNumber_treePQ_le_one_to_two_left {p q m : ℕ} (hpq : 2 ≤ 2 * p + q)
    (hm : 1 ≤ m) {c : ℝ≥0∞} (hc₁ : (m + 2 : ℝ≥0∞) / (m + 1) < c)
    (hc₂ : c ≤ ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m)) :
    selfDominationNumber (treePQ p q) c ≤
      ((m + 2 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card (TreePQVert p q) : ℝ≥0∞) := by
  have hc_gt1 : 1 < c := (one_lt_add_two_div_succ m).trans hc₁
  have hc_le2 : c ≤ 2 := hc₂.trans (one_to_two_midpoint_le_two hm)
  obtain ⟨hc_eq, _, _, hsdf₁, hsdf₂, hsdf₃⟩ := toReal_bounds_of_le_two p q hc_gt1 hc_le2
  set r := c.toReal
  have hr₁ : (m + 2 : ℝ) / (m + 1) < r :=
    div_lt_ofReal_of_pos (by positivity) (by positivity) hc_eq
      (by simpa [ENNReal.ofReal_add] using hc₁)
  have hr₂ : r ≤ ((2 * m + 1) * (m + 2) : ℝ) / ((2 * m + 3) * m) :=
    ofReal_le_div_of_pos (by positivity) (by positivity) hc_eq
      (hc₂.trans_eq (ofReal_one_to_two_mid_eq m).symm)
  have hmid : r * m / (2 * m + 1) ≤ (m + 2 : ℝ) / (2 * m + 3) :=
    one_to_two_left_le_right_real hm hr₂
  have hα : (m + 2 : ℝ≥0∞) / (2 * m + 3) = ENNReal.ofReal (((m : ℝ) + 2) / (2 * m + 3)) := by
    simpa [Nat.cast_add, Nat.cast_mul] using
      div_natCast_eq_ofReal (a := m + 2) (b := 2 * m + 3) (Nat.succ_pos _)
  rw [hc_eq, hα]
  refine treePQ_bound_ofReal (by positivity) ?_ le_rfl
  have hmon : ∀ {w : ℝ}, w ≤ r * m / (2 * m + 1) * (2 * p + q + 1) →
      w ≤ ((m : ℝ) + 2) / (2 * m + 3) * (2 * p + q + 1) := fun hw ↦
    hw.trans (mul_le_mul_of_nonneg_right hmid (by positivity))
  by_cases hpm : 2 ≤ p ∧ q = 0 ∧ m + 1 ≤ p
  · rcases hpm with ⟨hp2, rfl, hpm'⟩
    have hpmR : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm'
    have hle : (p : ℝ) + 1 ≤ ((m : ℝ) + 2) / (2 * m + 3) * (2 * p + (0 : ℕ) + 1) := by
      simp only [Nat.cast_zero, add_zero]
      rw [← div_le_iff₀ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (hsdf₂ (by omega)).trans (ENNReal.ofReal_le_ofReal hle)
  · have hcase : p = 0 ∨ (p = 1 ∧ q = 0) ∨ (1 ≤ p ∧ 1 ≤ q) ∨ (2 ≤ p ∧ q = 0 ∧ p ≤ m) := by
      omega
    rcases one_to_two_three_cases_real hpq hm hr₁ hcase with
      ⟨rfl, hw⟩ | ⟨rfl, rfl, hw⟩ | ⟨hp1, _, hw⟩ | ⟨hp2, rfl, _, hw⟩
    · exact (hsdf₁ rfl).trans (ENNReal.ofReal_le_ofReal (hmon hw))
    · exact (hsdf₃ (le_refl 1) rfl).trans (ENNReal.ofReal_le_ofReal (hmon (by simpa using hw)))
    · exact (hsdf₂ hp1).trans (ENNReal.ofReal_le_ofReal (hmon hw))
    · exact (hsdf₃ (by omega) rfl).trans (ENNReal.ofReal_le_ofReal (hmon hw))

/-- Base-tree bound for the right subinterval
$\frac{(2m+1)(m+2)}{(2m+3)m} < c \le \frac{m+1}{m}$ ($m \ge 1$). -/
theorem selfDominationNumber_treePQ_le_one_to_two_right {p q m : ℕ} (hpq : 2 ≤ 2 * p + q)
    (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < c)
    (hc₂ : c ≤ (m + 1 : ℝ≥0∞) / m) :
    selfDominationNumber (treePQ p q) c ≤
      (c * m / (2 * m + 1)) * (Fintype.card (TreePQVert p q) : ℝ≥0∞) := by
  have hc_gt1 : 1 < c := (one_lt_add_two_div_succ m).trans
    ((one_to_two_interval_left_lt_midpoint hm).trans hc₁)
  have hc_le2 : c ≤ 2 := hc₂.trans (natSucc_div_le_two hm)
  obtain ⟨hc_eq, _, _, hsdf₁, hsdf₂, hsdf₃⟩ := toReal_bounds_of_le_two p q hc_gt1 hc_le2
  set r := c.toReal
  have hr₁ : ((2 * m + 1) * (m + 2) : ℝ) / ((2 * m + 3) * m) < r :=
    div_lt_ofReal_of_pos (by positivity) (by positivity) hc_eq
      ((ofReal_one_to_two_mid_eq m).symm ▸ hc₁)
  have hrm : (m + 2 : ℝ) / (m + 1) < r := (one_to_two_interval_left_lt_midpoint_real hm).trans hr₁
  have hmid : (m + 2 : ℝ) / (2 * m + 3) < r * m / (2 * m + 1) :=
    one_to_two_right_gt_left_real hm hr₁
  have hα : c * m / (2 * m + 1) = ENNReal.ofReal (r * m / (2 * m + 1)) := by
    rw [hc_eq]
    have hnum : ENNReal.ofReal r * (m : ℝ≥0∞) = ENNReal.ofReal (r * m) := by
      rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have hden : (2 * (m : ℝ≥0∞) + 1) = ((2 * m + 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl
    rw [hnum, hden, ofReal_div_natCast (Nat.succ_pos _)]
    congr 1; push_cast; rfl
  rw [hα, hc_eq]
  refine treePQ_bound_ofReal (by positivity) ?_ le_rfl
  by_cases hpm : 2 ≤ p ∧ q = 0 ∧ m + 1 ≤ p
  · rcases hpm with ⟨hp2, rfl, hpm'⟩
    have hpmR : (m : ℝ) + 1 ≤ p := by exact_mod_cast hpm'
    have hle1 : (p : ℝ) + 1 ≤ ((m : ℝ) + 2) / (2 * m + 3) * (2 * p + (0 : ℕ) + 1) := by
      simp only [Nat.cast_zero, add_zero]
      rw [← div_le_iff₀ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hle2 : ((m : ℝ) + 2) / (2 * m + 3) * (2 * p + (0 : ℕ) + 1) ≤
        r * m / (2 * m + 1) * (2 * p + (0 : ℕ) + 1) :=
      mul_le_mul_of_nonneg_right hmid.le (by positivity)
    exact (hsdf₂ (by omega)).trans (ENNReal.ofReal_le_ofReal (hle1.trans hle2))
  · have hcase : p = 0 ∨ (p = 1 ∧ q = 0) ∨ (1 ≤ p ∧ 1 ≤ q) ∨ (2 ≤ p ∧ q = 0 ∧ p ≤ m) := by
      omega
    rcases one_to_two_three_cases_real hpq hm hrm hcase with
      ⟨rfl, hw⟩ | ⟨rfl, rfl, hw⟩ | ⟨hp1, _, hw⟩ | ⟨hp2, rfl, _, hw⟩
    · exact (hsdf₁ rfl).trans (ENNReal.ofReal_le_ofReal hw)
    · exact (hsdf₃ (le_refl 1) rfl).trans (ENNReal.ofReal_le_ofReal (by simpa using hw))
    · exact (hsdf₂ hp1).trans (ENNReal.ofReal_le_ofReal hw)
    · exact (hsdf₃ (by omega) rfl).trans (ENNReal.ofReal_le_ofReal hw)

/-- Upper bound on $\gamma^c(T)$ for any finite tree $T$ of order at least $3$ when
$\frac{m+2}{m+1} < c \le \frac{(2m+1)(m+2)}{(2m+3)m}$ ($m \ge 1$). -/
theorem IsTree.selfDominationNumber_le_one_to_two_left {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m)
    {c : ℝ≥0∞} (hc₁ : (m + 2 : ℝ≥0∞) / (m + 1) < c)
    (hc₂ : c ≤ ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m)) :
    selfDominationNumber T c ≤ ((m + 2 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card V : ℝ≥0∞) :=
  IsTree.selfDominationNumber_le_linear_of_treePQ
    (fun _ _ hpq ↦ selfDominationNumber_treePQ_le_one_to_two_left hpq hm hc₁ hc₂) hT hn

/-- Upper bound on $\gamma^c(T)$ for any finite tree $T$ of order at least $3$ when
$\frac{(2m+1)(m+2)}{(2m+3)m} < c \le \frac{m+1}{m}$ ($m \ge 1$). -/
theorem IsTree.selfDominationNumber_le_one_to_two_right {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m)
    {c : ℝ≥0∞} (hc₁ : ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < c)
    (hc₂ : c ≤ (m + 1 : ℝ≥0∞) / m) :
    selfDominationNumber T c ≤ (c * m / (2 * m + 1)) * (Fintype.card V : ℝ≥0∞) :=
  IsTree.selfDominationNumber_le_linear_of_treePQ
    (fun _ _ hpq ↦ selfDominationNumber_treePQ_le_one_to_two_right hpq hm hc₁ hc₂) hT hn

/-- Combined upper bound on $\gamma^c(T)$ for any finite tree $T$ of order at least $3$ on the
interval $(\frac{m+2}{m+1}, \frac{m+1}{m}]$ ($m \ge 1$). -/
theorem IsTree.selfDominationNumber_le_of_one_to_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m)
    {c : ℝ≥0∞} (hc₁ : (m + 2 : ℝ≥0∞) / (m + 1) < c) (hc₂ : c ≤ (m + 1 : ℝ≥0∞) / m) :
    (c ≤ ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) →
      selfDominationNumber T c ≤ ((m + 2 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card V : ℝ≥0∞)) ∧
    (((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < c →
      selfDominationNumber T c ≤ (c * m / (2 * m + 1)) * (Fintype.card V : ℝ≥0∞)) :=
  ⟨fun hle ↦ IsTree.selfDominationNumber_le_one_to_two_left hT hn hm hc₁ hle,
   fun hgt ↦ IsTree.selfDominationNumber_le_one_to_two_right hT hn hm hgt hc₂⟩

end OneToTwoRegime

/-! ### 5. Equality $\gamma^c(G) = \gamma_t(G)$ and Upper Bound for $c \ge 2$ -/

section GeTwoRegime

variable {V : Type*}

/-- For every finite graph `G` without isolated vertices and every $c \ge 2$ (including $c = \top$),
the $c$-self-domination number equals the total domination number: $\gamma^c(G) = \gamma_t(G)$. -/
theorem HasNoIsolatedVertices.selfDominationNumber_eq_totalDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) {c : ℝ≥0∞} (hc : 2 ≤ c) :
    selfDominationNumber G c = (totalDominationNumber G : ℝ≥0∞) := by
  classical
  by_cases htop : c = ⊤
  · subst htop; exact selfDominationNumber_top_of_hasNoIsolatedVertices hG
  have hle_top : selfDominationNumber G c ≤ (totalDominationNumber G : ℝ≥0∞) :=
    (selfDominationNumber_mono_param G le_top).trans_eq
      (selfDominationNumber_top_of_hasNoIsolatedVertices hG)
  refine le_antisymm hle_top ?_
  let A : Finset ℝ≥0∞ := {0, 1, c}
  let toFun : (V → A) → V → ℝ≥0∞ := fun g u ↦ (g u).1
  let ℱ : Finset (V → A) := Finset.univ.filter fun g ↦ IsMinSelfDominating G c (toFun g)
  obtain ⟨f₀, hf₀, hrange₀⟩ := exists_isMinSelfDominating_range_subset G c
  have hmemA : ∀ u, f₀ u ∈ A := fun u ↦ by rcases hrange₀ u with h | h | h <;> simp [A, h]
  have hne : ℱ.Nonempty := ⟨fun u ↦ ⟨f₀ u, hmemA u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  obtain ⟨g, hgmem, hgmax⟩ := Finset.exists_max_image ℱ
    (fun g ↦ (Finset.univ.filter fun u ↦ (g u).1 = 1).card) hne
  have hgmin : IsMinSelfDominating G c (toFun g) := (Finset.mem_filter.mp hgmem).2
  have hgrange : ∀ u : V, toFun g u = 0 ∨ toFun g u = 1 ∨ toFun g u = c := fun u ↦ by
    have hmem : (g u).1 ∈ A := (g u).2
    simpa only [A, Finset.mem_insert, Finset.mem_singleton] using hmem
  have hno_c : ∀ x : V, toFun g x ≠ c := by
    intro x hxc
    obtain ⟨y, hxy⟩ := hG x
    have hxy' : x ≠ y := hxy.ne
    let f' : V → ℝ≥0∞ := fun u ↦ if u = x ∨ u = y then 1 else toFun g u
    have hf'sdf : IsSelfDominating G c f' := fun u ↦ by
      by_cases hux : u = x
      · subst hux; exact Or.inr ⟨y, hxy, by simp [f']⟩
      · by_cases huy : u = y
        · subst huy; exact Or.inr ⟨x, hxy.symm, by simp [f']⟩
        · rcases hgmin.1 u with hcu | ⟨v, huv, hfv⟩
          · exact Or.inl (by simpa [f', hux, huy] using hcu)
          · by_cases hvxy : v = x ∨ v = y
            · exact Or.inr ⟨v, huv, by simp [f', hvxy]⟩
            · exact Or.inr ⟨v, huv, by simpa [f', hvxy] using hfv⟩
    have hwf' : weight f' ≤ weight (toFun g) := by
      let S : Finset V := Finset.univ \ {x, y}
      have hdecomp : ∀ h : V → ℝ≥0∞, weight h = h x + h y + ∑ u ∈ S, h u := fun h ↦ by
        rw [weight_def]
        have hxmem : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
        have hymem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy'.symm, Finset.mem_univ y⟩
        rw [← Finset.add_sum_erase _ h hxmem, ← Finset.add_sum_erase _ h hymem, ← add_assoc]
        congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u; simp [S, and_comm]
      rw [hdecomp f', hdecomp (toFun g)]
      have hsum_eq : ∑ u ∈ S, f' u = ∑ u ∈ S, toFun g u :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hu
          simp [f', hu.1, hu.2]
      have hf'xy : f' x + f' y = 2 := by simp [f', one_add_one_eq_two]
      have hgxy : (2 : ℝ≥0∞) ≤ toFun g x + toFun g y := by rw [hxc]; exact hc.trans le_self_add
      rw [hsum_eq, hf'xy]
      exact add_le_add_left hgxy _
    have hf'min : IsMinSelfDominating G c f' :=
      ⟨hf'sdf,
       le_antisymm (hwf'.trans_eq hgmin.2) (selfDominationNumber_le_of_isSelfDominating hf'sdf)⟩
    have hf'A : ∀ u : V, f' u ∈ A := fun u ↦ by
      by_cases huxy : u = x ∨ u = y
      · simp [A, f', huxy]
      · dsimp only [f']; split_ifs; exact (g u).2
    let g' : V → A := fun u ↦ ⟨f' u, hf'A u⟩
    have hg'mem : g' ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'min⟩
    have hc_ne1 : c ≠ 1 := fun h1 ↦ by rw [h1] at hc; norm_num at hc
    have hcard_lt : (Finset.univ.filter fun u ↦ (g u).1 = 1).card <
        (Finset.univ.filter fun u ↦ (g' u).1 = 1).card := by
      refine Finset.card_lt_card ⟨fun u hu ↦ ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        by_cases huxy : u = x ∨ u = y
        · simp [g', f', huxy]
        · simpa [g', f', huxy] using hu
      · intro hsub
        have hxmem : x ∈ Finset.univ.filter fun u ↦ (g' u).1 = 1 := by simp [g', f']
        have hxg := hsub hxmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxg
        change toFun g x = 1 at hxg
        exact hc_ne1 (hxc.symm.trans hxg)
    exact (hgmax g' hg'mem).not_gt hcard_lt
  have h01 : ∀ u : V, toFun g u = 0 ∨ toFun g u = 1 := fun u ↦
    (hgrange u).imp id fun h ↦ h.resolve_right (hno_c u)
  let S : Finset V := Finset.univ.filter fun u ↦ toFun g u = 1
  have htdom : IsTotalDominatingSet G (S : Set V) := fun u ↦ by
    rcases hgmin.1 u with hcu | ⟨v, hadj, hfv⟩
    · have h1lt : (1 : ℝ≥0∞) < c := lt_of_lt_of_le (by norm_num) hc
      rcases h01 u with hu0 | hu1
      · rw [hu0] at hcu; exact absurd hcu (not_le_of_gt (by positivity))
      · rw [hu1] at hcu; exact absurd hcu (not_le_of_gt h1lt)
    · rcases h01 v with hv0 | hv1
      · rw [hv0] at hfv; norm_num at hfv
      · exact ⟨v, Finset.mem_coe.mpr (by simp [S, hv1]), hadj⟩
  have hfeq : ∀ u : V, toFun g u = if u ∈ S then 1 else 0 := fun u ↦ by
    rcases h01 u with h | h <;> simp [S, h]
  have hcard_eq : (S.card : ℝ≥0∞) = weight (toFun g) := by
    rw [weight_def, Finset.sum_congr rfl fun u _ ↦ hfeq u]; simp
  rw [← hgmin.2, ← hcard_eq]
  exact Nat.cast_le.mpr (totalDominationNumber_le_of_isTotalDominatingSet htdom)

private lemma connected_hasNoIsolatedVertices {W : Type*} [Nontrivial W] {G : SimpleGraph W}
    (hG : G.Connected) : G.HasNoIsolatedVertices :=
  SimpleGraph.hasNoIsolatedVertices_iff.mpr fun v ↦ by
    obtain ⟨w, hwv⟩ := exists_ne v
    obtain ⟨p⟩ := hG v w
    cases p with
    | nil => exact absurd rfl hwv
    | cons hadj _ => exact ⟨_, hadj⟩

/-- For every connected finite graph $G$ of order at least $2$ and every $c \ge 2$
(including $c = \top$), $\gamma^c(G) = \gamma_t(G)$. -/
theorem Connected.selfDominationNumber_eq_totalDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {c : ℝ≥0∞} (hc : 2 ≤ c) :
    selfDominationNumber G c = (totalDominationNumber G : ℝ≥0∞) :=
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  HasNoIsolatedVertices.selfDominationNumber_eq_totalDominationNumber
    (connected_hasNoIsolatedVertices hG) hc

/-- Extended-total-domination form: for every connected finite graph $G$ of order at least $2$ and
every $c \ge 2$ (including $c = \top$), $\gamma^c(G) = \gamma_t(G)$ in `[0, ∞]`. -/
theorem Connected.selfDominationNumber_eq_extTotalDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {c : ℝ≥0∞} (hc : 2 ≤ c) :
    selfDominationNumber G c = extTotalDominationNumber G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hno := connected_hasNoIsolatedVertices hG
  rw [HasNoIsolatedVertices.selfDominationNumber_eq_totalDominationNumber hno hc,
    extTotalDominationNumber_eq_coe hno]

/-- Upper bound for $c \ge 2$: for every connected finite graph $G$ of order $n \ge 3$ and every
$c \ge 2$ (including $c = \top$), $\gamma^c(G) \le \frac{2}{3} n$. -/
theorem Connected.selfDominationNumber_le_two_thirds_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {c : ℝ≥0∞} (hc : 2 ≤ c) :
    selfDominationNumber G c ≤ (2 / 3 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hno := connected_hasNoIsolatedVertices hG
  rw [HasNoIsolatedVertices.selfDominationNumber_eq_totalDominationNumber hno hc,
    ← HasNoIsolatedVertices.selfDominationNumber_eq_totalDominationNumber hno (c := 2) le_rfl]
  refine Connected.selfDominationNumber_le_of_forall_isTree hG fun T _ hT ↦ ?_
  have hgt : ((2 * (1 : ℕ) + 1) * ((1 : ℕ) + 2) : ℝ≥0∞) / ((2 * (1 : ℕ) + 3) * (1 : ℕ)) < 2 := by
    have hL : ((2 * (1 : ℕ) + 1) * ((1 : ℕ) + 2) : ℝ≥0∞) / ((2 * (1 : ℕ) + 3) * (1 : ℕ)) =
        ENNReal.ofReal ((9 : ℝ) / 5) := by
      rw [← ofReal_one_to_two_mid_eq 1, ← ENNReal.ofReal_div_of_pos (by norm_num)]
      congr 1; norm_num
    rw [hL, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_two]
    norm_num
  have hle : (2 : ℝ≥0∞) ≤ ((1 : ℕ) + 1 : ℝ≥0∞) / (1 : ℕ) := by norm_num
  have hright := IsTree.selfDominationNumber_le_one_to_two_right hT hn (m := 1) le_rfl hgt hle
  simpa using hright.trans_eq (by norm_num)

end GeTwoRegime

/-! ### 6. Main Theorem and Classical Corollaries -/

section MainTheoremAndCorollaries

variable {V : Type*}

/-- **Ore's theorem (1962)** in `ℕ`: for every connected finite graph $G$ of order $n \ge 2$,
$2 \gamma(G) \le n$. -/
theorem Connected.two_mul_dominationNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 * G.dominationNumber ≤ Fintype.card V := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact IsIsolateFree.two_mul_dominationNumber_le_card (fun v ↦
    (SimpleGraph.hasNoIsolatedVertices_iff.mp (connected_hasNoIsolatedVertices hG)) v)

/-- **Ore's theorem (1962)** in `ℝ≥0∞`: for every connected finite graph $G$ of order $n \ge 2$,
$\gamma(G) \le \frac{1}{2} n$. -/
theorem Connected.dominationNumber_le_half_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.dominationNumber : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
  have hcast : ((2 * G.dominationNumber : ℕ) : ℝ≥0∞) ≤ (Fintype.card V : ℝ≥0∞) :=
    Nat.cast_le.mpr (Connected.two_mul_dominationNumber_le_card hG hn)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
  calc (G.dominationNumber : ℝ≥0∞)
      = (1 / 2 : ℝ≥0∞) * (2 * (G.dominationNumber : ℝ≥0∞)) := by
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := mul_le_mul_right hcast (1 / 2)

/-- **Ore's theorem (1962)** in `ℝ`: for every connected finite graph $G$ of order $n \ge 2$,
$\gamma(G) \le \frac{1}{2} n$. -/
theorem Connected.dominationNumber_le_half_card_real [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.dominationNumber : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  have h : (2 : ℝ) * G.dominationNumber ≤ Fintype.card V := by
    exact_mod_cast Connected.two_mul_dominationNumber_le_card hG hn
  linarith

/-- Self-domination form of Ore's bound: for every connected finite graph $G$ of order $n \ge 2$,
$\gamma^1(G) \le \frac{1}{2} n$. -/
theorem Connected.selfDominationNumber_one_le_half_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    selfDominationNumber G 1 ≤ (1 / 2 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
  rw [selfDominationNumber_one]; exact Connected.dominationNumber_le_half_card hG hn

/-- Main upper bound, Case 1: for $c < \frac{2m+1}{2m+3}$ ($m \ge 1$, covering
$\frac{m}{m+1} \le c < \frac{2m+1}{2m+3}$) and connected $G$ of order $n \ge 3$,
$\gamma^c(G) \le \frac{m+1}{2m+3} n$. -/
theorem Connected.selfDominationNumber_le_case1 [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₂ : c < (2 * m + 1 : ℝ≥0∞) / (2 * m + 3)) :
    selfDominationNumber G c ≤ ((m + 1 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card V : ℝ≥0∞) :=
  Connected.selfDominationNumber_le_of_forall_isTree hG fun _ _ hT ↦
    IsTree.selfDominationNumber_le_sub_one_left hT hn hm hc₂

/-- Main upper bound, Case 2: for $\frac{2m+1}{2m+3} \le c < \frac{m+1}{m+2}$ ($m \ge 1$) and
connected $G$ of order $n \ge 3$, $\gamma^c(G) \le \frac{cm + 2c + 1}{2m+5} n$. -/
theorem Connected.selfDominationNumber_le_case2 [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ c) (hc₂ : c < (m + 1 : ℝ≥0∞) / (m + 2)) :
    selfDominationNumber G c ≤ ((c * m + 2 * c + 1) / (2 * m + 5)) * (Fintype.card V : ℝ≥0∞) :=
  Connected.selfDominationNumber_le_of_forall_isTree hG fun _ _ hT ↦
    IsTree.selfDominationNumber_le_sub_one_right hT hn hm hc₁ hc₂

/-- Main upper bound, Case 3: for $c = 1$ and connected $G$ of order $n \ge 3$,
$\gamma^1(G) \le \frac{1}{2} n$. -/
theorem Connected.selfDominationNumber_le_case3 [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    selfDominationNumber G 1 ≤ (1 / 2 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) :=
  Connected.selfDominationNumber_one_le_half_card hG (by omega)

/-- Main upper bound, Case 4: for $\frac{m+2}{m+1} < c \le \frac{(2m+1)(m+2)}{(2m+3)m}$ ($m \ge 1$)
and connected $G$ of order $n \ge 3$, $\gamma^c(G) \le \frac{m+2}{2m+3} n$. -/
theorem Connected.selfDominationNumber_le_case4 [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : (m + 2 : ℝ≥0∞) / (m + 1) < c)
    (hc₂ : c ≤ ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m)) :
    selfDominationNumber G c ≤ ((m + 2 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card V : ℝ≥0∞) :=
  Connected.selfDominationNumber_le_of_forall_isTree hG fun _ _ hT ↦
    IsTree.selfDominationNumber_le_one_to_two_left hT hn hm hc₁ hc₂

/-- Main upper bound, Case 5: for $\frac{(2m+1)(m+2)}{(2m+3)m} < c \le \frac{m+1}{m}$ ($m \ge 1$)
and connected $G$ of order $n \ge 3$, $\gamma^c(G) \le \frac{cm}{2m+1} n$. -/
theorem Connected.selfDominationNumber_le_case5 [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < c)
    (hc₂ : c ≤ (m + 1 : ℝ≥0∞) / m) :
    selfDominationNumber G c ≤ (c * m / (2 * m + 1)) * (Fintype.card V : ℝ≥0∞) :=
  Connected.selfDominationNumber_le_of_forall_isTree hG fun _ _ hT ↦
    IsTree.selfDominationNumber_le_one_to_two_right hT hn hm hc₁ hc₂

/-- Main upper bound, Case 6: for $c > 2$ (including $c = \top$) and connected $G$ of order
$n \ge 3$, $\gamma^c(G) \le \frac{2}{3} n$. -/
theorem Connected.selfDominationNumber_le_case6 [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {c : ℝ≥0∞} (hc : 2 < c) :
    selfDominationNumber G c ≤ (2 / 3 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) :=
  Connected.selfDominationNumber_le_two_thirds_card hG hn hc.le

/-- **Main upper bound** for every connected finite simple graph $G$ of order $n \ge 3$ and every
parameter $c \ge \frac{1}{2}$ (including $c = \top$): all six piecewise linear bounds hold on their
respective intervals. -/
theorem Connected.selfDominationNumber_le_main [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) (c : ℝ≥0∞) :
    (∀ m : ℕ, 1 ≤ m → (m : ℝ≥0∞) / (m + 1) ≤ c → c < (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) →
      selfDominationNumber G c ≤ ((m + 1 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card V : ℝ≥0∞)) ∧
    (∀ m : ℕ, 1 ≤ m → (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ c → c < (m + 1 : ℝ≥0∞) / (m + 2) →
      selfDominationNumber G c ≤ ((c * m + 2 * c + 1) / (2 * m + 5)) * (Fintype.card V : ℝ≥0∞)) ∧
    (c = 1 → selfDominationNumber G c ≤ (1 / 2 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)) ∧
    (∀ m : ℕ, 1 ≤ m → (m + 2 : ℝ≥0∞) / (m + 1) < c →
      c ≤ ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) →
      selfDominationNumber G c ≤ ((m + 2 : ℝ≥0∞) / (2 * m + 3)) * (Fintype.card V : ℝ≥0∞)) ∧
    (∀ m : ℕ, 1 ≤ m → ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < c →
      c ≤ (m + 1 : ℝ≥0∞) / m →
      selfDominationNumber G c ≤ (c * m / (2 * m + 1)) * (Fintype.card V : ℝ≥0∞)) ∧
    (2 < c → selfDominationNumber G c ≤ (2 / 3 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)) :=
  ⟨fun _ hm _ hc₂ ↦ Connected.selfDominationNumber_le_case1 hG hn hm hc₂,
   fun _ hm hc₁ hc₂ ↦ Connected.selfDominationNumber_le_case2 hG hn hm hc₁ hc₂,
   fun hc ↦ hc ▸ Connected.selfDominationNumber_le_case3 hG hn,
   fun _ hm hc₁ hc₂ ↦ Connected.selfDominationNumber_le_case4 hG hn hm hc₁ hc₂,
   fun _ hm hc₁ hc₂ ↦ Connected.selfDominationNumber_le_case5 hG hn hm hc₁ hc₂,
   fun hc ↦ Connected.selfDominationNumber_le_case6 hG hn hc⟩

/-- Piecewise linear upper-bound coefficient function for $c \ge \frac{1}{2}$ (and `1` on
$c < \frac{1}{2}$). -/
noncomputable def furuyaUpperCoeff (c : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact if h1 : 1 / 2 ≤ c ∧ c < 1 then
    let m := (existsUnique_sub_one_interval h1.1 h1.2).exists.choose
    if c < (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) then (m + 1 : ℝ≥0∞) / (2 * m + 3)
    else (c * m + 2 * c + 1) / (2 * m + 5)
  else if c = 1 then 1 / 2
  else if h2 : 1 < c ∧ c ≤ 2 then
    let m := (existsUnique_one_to_two_interval h2.1 h2.2).exists.choose
    if c ≤ ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) then (m + 2 : ℝ≥0∞) / (2 * m + 3)
    else c * m / (2 * m + 1)
  else if 2 < c then 2 / 3
  else 1

/-- Evaluation of `furuyaUpperCoeff` in Case 1: $\frac{m}{m+1} \le c < \frac{2m+1}{2m+3}$. -/
theorem furuyaUpperCoeff_eq_case1 {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : (m : ℝ≥0∞) / (m + 1) ≤ c) (hc₂ : c < (2 * m + 1 : ℝ≥0∞) / (2 * m + 3)) :
    furuyaUpperCoeff c = (m + 1 : ℝ≥0∞) / (2 * m + 3) := by
  classical
  have hlt1 : c < 1 := hc₂.trans (by
    rw [show (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) = ENNReal.ofReal ((2 * m + 1 : ℝ) / (2 * m + 3)) by
        simpa [Nat.cast_add, Nat.cast_mul] using
          div_natCast_eq_ofReal (a := 2 * m + 1) (b := 2 * m + 3) (Nat.succ_pos _),
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
      div_lt_one (by positivity)]; linarith)
  have hsub : 1 / 2 ≤ c ∧ c < 1 := ⟨(half_le_natDiv_succ hm).trans hc₁, hlt1⟩
  have huniq := existsUnique_sub_one_interval hsub.1 hsub.2
  have hm_eq : huniq.exists.choose = m := huniq.unique huniq.exists.choose_spec
    ⟨hm, hc₁, hc₂.trans (sub_one_interval_midpoint_lt_right m)⟩
  dsimp only [furuyaUpperCoeff]
  rw [dite_eq_left hsub]
  simp only [hm_eq]
  exact ite_eq_left hc₂

/-- Evaluation of `furuyaUpperCoeff` in Case 2: $\frac{2m+1}{2m+3} \le c < \frac{m+1}{m+2}$. -/
theorem furuyaUpperCoeff_eq_case2 {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ c) (hc₂ : c < (m + 1 : ℝ≥0∞) / (m + 2)) :
    furuyaUpperCoeff c = (c * m + 2 * c + 1) / (2 * m + 5) := by
  classical
  have hlt1 : c < 1 := hc₂.trans (by
    rw [show (m + 1 : ℝ≥0∞) / (m + 2) = ENNReal.ofReal ((m + 1 : ℝ) / (m + 2)) by
        simpa [Nat.cast_add] using div_natCast_eq_ofReal (a := m + 1) (b := m + 2) (Nat.succ_pos _),
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
      div_lt_one (by positivity)]; linarith)
  have hsub : 1 / 2 ≤ c ∧ c < 1 :=
    ⟨(half_le_natDiv_succ hm).trans ((sub_one_interval_left_lt_midpoint m).le.trans hc₁), hlt1⟩
  have huniq := existsUnique_sub_one_interval hsub.1 hsub.2
  have hm_eq : huniq.exists.choose = m := huniq.unique huniq.exists.choose_spec
    ⟨hm, (sub_one_interval_left_lt_midpoint m).le.trans hc₁, hc₂⟩
  dsimp only [furuyaUpperCoeff]
  rw [dite_eq_left hsub]
  simp only [hm_eq]
  exact ite_eq_right (not_lt_of_ge hc₁)

/-- Evaluation of `furuyaUpperCoeff` in Case 3: $c = 1$. -/
@[simp] theorem furuyaUpperCoeff_eq_case3 : furuyaUpperCoeff 1 = 1 / 2 := by
  classical simp [furuyaUpperCoeff]

/-- Evaluation of `furuyaUpperCoeff` in Case 4:
$\frac{m+2}{m+1} < c \le \frac{(2m+1)(m+2)}{(2m+3)m}$. -/
theorem furuyaUpperCoeff_eq_case4 {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : (m + 2 : ℝ≥0∞) / (m + 1) < c)
    (hc₂ : c ≤ ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m)) :
    furuyaUpperCoeff c = (m + 2 : ℝ≥0∞) / (2 * m + 3) := by
  classical
  have hgt1 : 1 < c := (one_lt_add_two_div_succ m).trans hc₁
  have hle2 : c ≤ 2 := hc₂.trans ((one_to_two_interval_midpoint_lt_right hm).le.trans
    (natSucc_div_le_two hm))
  have h12 : 1 < c ∧ c ≤ 2 := ⟨hgt1, hle2⟩
  have huniq := existsUnique_one_to_two_interval h12.1 h12.2
  have hm_eq : huniq.exists.choose = m := huniq.unique huniq.exists.choose_spec
    ⟨hm, hc₁, hc₂.trans (one_to_two_interval_midpoint_lt_right hm).le⟩
  dsimp only [furuyaUpperCoeff]
  rw [dite_eq_right fun h ↦ absurd hgt1.le (not_le_of_gt h.2), ite_eq_right hgt1.ne',
    dite_eq_left h12]
  simp only [hm_eq]
  exact ite_eq_left hc₂

/-- Evaluation of `furuyaUpperCoeff` in Case 5:
$\frac{(2m+1)(m+2)}{(2m+3)m} < c \le \frac{m+1}{m}$. -/
theorem furuyaUpperCoeff_eq_case5 {m : ℕ} (hm : 1 ≤ m) {c : ℝ≥0∞}
    (hc₁ : ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < c)
    (hc₂ : c ≤ (m + 1 : ℝ≥0∞) / m) :
    furuyaUpperCoeff c = c * m / (2 * m + 1) := by
  classical
  have hgt1 : 1 < c := (one_lt_add_two_div_succ m).trans
    ((one_to_two_interval_left_lt_midpoint hm).trans hc₁)
  have hle2 : c ≤ 2 := hc₂.trans (natSucc_div_le_two hm)
  have h12 : 1 < c ∧ c ≤ 2 := ⟨hgt1, hle2⟩
  have huniq := existsUnique_one_to_two_interval h12.1 h12.2
  have hm_eq : huniq.exists.choose = m := huniq.unique huniq.exists.choose_spec
    ⟨hm, (one_to_two_interval_left_lt_midpoint hm).trans hc₁, hc₂⟩
  dsimp only [furuyaUpperCoeff]
  rw [dite_eq_right fun h ↦ absurd hgt1.le (not_le_of_gt h.2), ite_eq_right hgt1.ne',
    dite_eq_left h12]
  simp only [hm_eq]
  exact ite_eq_right (not_le_of_gt hc₁)

/-- Evaluation of `furuyaUpperCoeff` in Case 6: $2 < c$ (including $c = \top$). -/
theorem furuyaUpperCoeff_eq_case6 {c : ℝ≥0∞} (hc : 2 < c) :
    furuyaUpperCoeff c = 2 / 3 := by
  classical
  dsimp only [furuyaUpperCoeff]
  rw [dite_eq_right fun h ↦ absurd ((show (1 : ℝ≥0∞) ≤ 2 by norm_num).trans hc.le)
      (not_le_of_gt h.2),
    ite_eq_right fun h ↦ by rw [h] at hc; norm_num at hc,
    dite_eq_right fun h ↦ absurd hc (not_lt_of_ge h.2)]
  exact ite_eq_left hc

/-- Unified piecewise upper bound $\gamma^c(G) \le \mathrm{furuyaUpperCoeff}(c) \cdot |V(G)|$ for
every connected finite graph $G$ of order $n \ge 3$ and every $c \ge \frac{1}{2}$ (including
$c = \top$). -/
theorem Connected.selfDominationNumber_le_furuyaUpperCoeff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {c : ℝ≥0∞} (hc : 1 / 2 ≤ c) :
    selfDominationNumber G c ≤ furuyaUpperCoeff c * (Fintype.card V : ℝ≥0∞) := by
  rcases lt_trichotomy c 1 with hlt1 | rfl | hgt1
  · obtain ⟨m, ⟨hm, hm₁, hm₂⟩, _⟩ := existsUnique_sub_one_interval hc hlt1
    rcases lt_or_ge c ((2 * m + 1 : ℝ≥0∞) / (2 * m + 3)) with hlt | hge
    · rw [furuyaUpperCoeff_eq_case1 hm hm₁ hlt]
      exact Connected.selfDominationNumber_le_case1 hG hn hm hlt
    · rw [furuyaUpperCoeff_eq_case2 hm hge hm₂]
      exact Connected.selfDominationNumber_le_case2 hG hn hm hge hm₂
  · rw [furuyaUpperCoeff_eq_case3]; exact Connected.selfDominationNumber_le_case3 hG hn
  · rcases le_or_gt c 2 with hle2 | hgt2
    · obtain ⟨m, ⟨hm, hm₁, hm₂⟩, _⟩ := existsUnique_one_to_two_interval hgt1 hle2
      rcases le_or_gt c (((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m)) with hle | hgt
      · rw [furuyaUpperCoeff_eq_case4 hm hm₁ hle]
        exact Connected.selfDominationNumber_le_case4 hG hn hm hm₁ hle
      · rw [furuyaUpperCoeff_eq_case5 hm hgt hm₂]
        exact Connected.selfDominationNumber_le_case5 hG hn hm hgt hm₂
    · rw [furuyaUpperCoeff_eq_case6 hgt2]; exact Connected.selfDominationNumber_le_case6 hG hn hgt2

/-- Real-parameter specialization of the main upper bound for connected graphs of order $n \ge 3$
and $c \in \mathbb{R}$ with $c \ge \frac{1}{2}$. -/
theorem Connected.selfDominationNumber_ofReal_le_main [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {c : ℝ} (hc : 1 / 2 ≤ c) :
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) / (m + 1) ≤ c → c < (2 * m + 1 : ℝ) / (2 * m + 3) →
      selfDominationNumber G (ENNReal.ofReal c) ≤
        ENNReal.ofReal (((m : ℝ) + 1) / (2 * m + 3) * Fintype.card V)) ∧
    (∀ m : ℕ, 1 ≤ m → (2 * m + 1 : ℝ) / (2 * m + 3) ≤ c → c < (m + 1 : ℝ) / (m + 2) →
      selfDominationNumber G (ENNReal.ofReal c) ≤
        ENNReal.ofReal ((c * m + 2 * c + 1) / (2 * m + 5) * Fintype.card V)) ∧
    (c = 1 → selfDominationNumber G (ENNReal.ofReal c) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Fintype.card V)) ∧
    (∀ m : ℕ, 1 ≤ m → (m + 2 : ℝ) / (m + 1) < c →
      c ≤ ((2 * m + 1) * (m + 2) : ℝ) / ((2 * m + 3) * m) →
      selfDominationNumber G (ENNReal.ofReal c) ≤
        ENNReal.ofReal (((m : ℝ) + 2) / (2 * m + 3) * Fintype.card V)) ∧
    (∀ m : ℕ, 1 ≤ m → ((2 * m + 1) * (m + 2) : ℝ) / ((2 * m + 3) * m) < c →
      c ≤ (m + 1 : ℝ) / m →
      selfDominationNumber G (ENNReal.ofReal c) ≤
        ENNReal.ofReal (c * m / (2 * m + 1) * Fintype.card V)) ∧
    (2 < c → selfDominationNumber G (ENNReal.ofReal c) ≤
      ENNReal.ofReal ((2 / 3 : ℝ) * Fintype.card V)) := by
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  refine ⟨fun m hm _ hc₂ ↦ ?_, fun m hm hc₁ hc₂ ↦ ?_, fun hc1 ↦ ?_,
    fun m hm hc₁ hc₂ ↦ ?_, fun m hm hc₁ hc₂ ↦ ?_, fun hc2 ↦ ?_⟩
  · have hR : ENNReal.ofReal c < (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) := by
      rw [show (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) = ENNReal.ofReal ((2 * m + 1 : ℝ) / (2 * m + 3)) by
        simpa [Nat.cast_add, Nat.cast_mul] using
          div_natCast_eq_ofReal (a := 2 * m + 1) (b := 2 * m + 3) (Nat.succ_pos _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hc₂
    have hb := Connected.selfDominationNumber_le_case1 hG hn hm hR
    rwa [show ((m + 1 : ℝ≥0∞) / (2 * m + 3)) = ENNReal.ofReal (((m : ℝ) + 1) / (2 * m + 3)) by
        simpa [Nat.cast_add, Nat.cast_mul] using
          div_natCast_eq_ofReal (a := m + 1) (b := 2 * m + 3) (Nat.succ_pos _),
      ← ENNReal.ofReal_natCast (Fintype.card V), ← ENNReal.ofReal_mul (by positivity)] at hb
  · have hL : (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) ≤ ENNReal.ofReal c := by
      rw [show (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) = ENNReal.ofReal ((2 * m + 1 : ℝ) / (2 * m + 3)) by
        simpa [Nat.cast_add, Nat.cast_mul] using
          div_natCast_eq_ofReal (a := 2 * m + 1) (b := 2 * m + 3) (Nat.succ_pos _)]
      exact ENNReal.ofReal_le_ofReal hc₁
    have hR : ENNReal.ofReal c < (m + 1 : ℝ≥0∞) / (m + 2) := by
      rw [show (m + 1 : ℝ≥0∞) / (m + 2) = ENNReal.ofReal ((m + 1 : ℝ) / (m + 2)) by
        simpa [Nat.cast_add] using div_natCast_eq_ofReal (a := m + 1) (b := m + 2) (Nat.succ_pos _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hc₂
    have hb := Connected.selfDominationNumber_le_case2 hG hn hm hL hR
    have hcoeff : (ENNReal.ofReal c * m + 2 * ENNReal.ofReal c + 1) / (2 * m + 5) =
        ENNReal.ofReal ((c * m + 2 * c + 1) / (2 * m + 5)) := by
      rw [two_mul_ofReal_add_one hc0 m,
        show (2 * (m : ℝ≥0∞) + 5) = ((2 * m + 5 : ℕ) : ℝ≥0∞) by push_cast; rfl,
        ofReal_div_natCast (Nat.succ_pos _)]
      congr 1; push_cast; ring_nf
    rwa [hcoeff, ← ENNReal.ofReal_natCast (Fintype.card V),
      ← ENNReal.ofReal_mul (by positivity)] at hb
  · subst hc1
    rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    simpa [Nat.cast_ofNat] using Connected.selfDominationNumber_le_case3 hG hn
  · have hL : (m + 2 : ℝ≥0∞) / (m + 1) < ENNReal.ofReal c := by
      rw [show (m + 2 : ℝ≥0∞) / (m + 1) = ENNReal.ofReal ((m + 2 : ℝ) / (m + 1)) by
        simpa [Nat.cast_add] using div_natCast_eq_ofReal (a := m + 2) (b := m + 1) (Nat.succ_pos _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hc₁
    have hR : ENNReal.ofReal c ≤ ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) := by
      rw [show ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) =
          ENNReal.ofReal (((2 * m + 1) * (m + 2) : ℝ) / ((2 * m + 3) * m)) by
        simpa [Nat.cast_add, Nat.cast_mul] using div_natCast_eq_ofReal
          (a := (2 * m + 1) * (m + 2)) (b := (2 * m + 3) * m) (Nat.mul_pos (Nat.succ_pos _) hm)]
      exact ENNReal.ofReal_le_ofReal hc₂
    have hb := Connected.selfDominationNumber_le_case4 hG hn hm hL hR
    rwa [show ((m + 2 : ℝ≥0∞) / (2 * m + 3)) = ENNReal.ofReal (((m : ℝ) + 2) / (2 * m + 3)) by
        simpa [Nat.cast_add, Nat.cast_mul] using
          div_natCast_eq_ofReal (a := m + 2) (b := 2 * m + 3) (Nat.succ_pos _),
      ← ENNReal.ofReal_natCast (Fintype.card V), ← ENNReal.ofReal_mul (by positivity)] at hb
  · have hL : ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < ENNReal.ofReal c := by
      rw [show ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) =
          ENNReal.ofReal (((2 * m + 1) * (m + 2) : ℝ) / ((2 * m + 3) * m)) by
        simpa [Nat.cast_add, Nat.cast_mul] using div_natCast_eq_ofReal
          (a := (2 * m + 1) * (m + 2)) (b := (2 * m + 3) * m) (Nat.mul_pos (Nat.succ_pos _) hm)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hc₁
    have hR : ENNReal.ofReal c ≤ (m + 1 : ℝ≥0∞) / m := by
      rw [show (m + 1 : ℝ≥0∞) / m = ENNReal.ofReal ((m + 1 : ℝ) / m) by
        simpa [Nat.cast_add] using div_natCast_eq_ofReal (a := m + 1) (b := m) hm]
      exact ENNReal.ofReal_le_ofReal hc₂
    have hb := Connected.selfDominationNumber_le_case5 hG hn hm hL hR
    have hcoeff : ENNReal.ofReal c * m / (2 * m + 1) = ENNReal.ofReal (c * m / (2 * m + 1)) := by
      rw [show (2 * (m : ℝ≥0∞) + 1) = ((2 * m + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl,
        ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hc0, ofReal_div_natCast (Nat.succ_pos _)]
      congr 1; push_cast; rfl
    rwa [hcoeff, ← ENNReal.ofReal_natCast (Fintype.card V),
      ← ENNReal.ofReal_mul (by positivity)] at hb
  · have hgt2 : (2 : ℝ≥0∞) < ENNReal.ofReal c := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hc2
    have hb := Connected.selfDominationNumber_le_case6 hG hn hgt2
    have h23 : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3) := by
      simpa using div_natCast_eq_ofReal (a := 2) (b := 3) (Nat.succ_pos 2)
    rwa [h23, ← ENNReal.ofReal_natCast (Fintype.card V), ← ENNReal.ofReal_mul (by positivity)] at hb

/-- **Cockayne–Dawes–Hedetniemi theorem (1980)** in `ℕ`: for every connected finite graph $G$ of
order $n \ge 3$, $3 \gamma_t(G) \le 2 n$. -/
theorem Connected.three_mul_totalDominationNumber_le_two_mul_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    3 * totalDominationNumber G ≤ 2 * Fintype.card V := by
  have h1 := Connected.selfDominationNumber_le_two_thirds_card hG hn (c := 2) le_rfl
  rw [Connected.selfDominationNumber_eq_totalDominationNumber hG (by omega) le_rfl] at h1
  have h3 : (3 : ℝ≥0∞) * (totalDominationNumber G : ℝ≥0∞) ≤ 2 * (Fintype.card V : ℝ≥0∞) := by
    calc (3 : ℝ≥0∞) * (totalDominationNumber G : ℝ≥0∞)
        ≤ (3 : ℝ≥0∞) * ((2 / 3 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)) := mul_le_mul_right h1 3
      _ = 2 * (Fintype.card V : ℝ≥0∞) := by
        rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by simp)]
  exact_mod_cast h3

/-- **Cockayne–Dawes–Hedetniemi theorem (1980)** in `ℝ≥0∞`: for every connected finite graph $G$ of
order $n \ge 3$, $\gamma_t(G) \le \frac{2}{3} n$. -/
theorem Connected.totalDominationNumber_le_two_thirds_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (totalDominationNumber G : ℝ≥0∞) ≤ (2 / 3 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
  rw [← Connected.selfDominationNumber_eq_totalDominationNumber hG (by omega) (c := 2) le_rfl]
  exact Connected.selfDominationNumber_le_two_thirds_card hG hn le_rfl

/-- **Cockayne–Dawes–Hedetniemi theorem (1980)** in `ℝ`: for every connected finite graph $G$ of
order $n \ge 3$, $\gamma_t(G) \le \frac{2}{3} n$. -/
theorem Connected.totalDominationNumber_le_two_thirds_card_real [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (totalDominationNumber G : ℝ) ≤ (2 / 3 : ℝ) * (Fintype.card V : ℝ) := by
  have h : (3 : ℝ) * totalDominationNumber G ≤ 2 * Fintype.card V := by
    exact_mod_cast Connected.three_mul_totalDominationNumber_le_two_mul_card hG hn
  linarith

/-- **Chambers–Kinnersley–Prince–West theorem (2009)** in `ℕ`: for every connected finite graph $G$
of order $n \ge 3$, $5 \gamma_R(G) \le 4 n$. -/
theorem Connected.five_mul_romanDominationNumber_le_four_mul_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    5 * romanDominationNumber G ≤ 4 * Fintype.card V := by
  have h1 : selfDominationNumber G (1 / 2) ≤ (2 / 5 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
    have hhi : (1 / 2 : ℝ≥0∞) < (2 * (1 : ℕ) + 1 : ℝ≥0∞) / (2 * (1 : ℕ) + 3) := by
      have hL : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [show (1 / 2 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) / (2 : ℕ) by norm_num,
          div_natCast_eq_ofReal (by norm_num)]; norm_num
      have hR : (2 * (1 : ℕ) + 1 : ℝ≥0∞) / (2 * (1 : ℕ) + 3) = ENNReal.ofReal (3 / 5) := by
        rw [show (2 * (1 : ℕ) + 1 : ℝ≥0∞) = ((3 : ℕ) : ℝ≥0∞) by norm_num,
          show (2 * (1 : ℕ) + 3 : ℝ≥0∞) = ((5 : ℕ) : ℝ≥0∞) by norm_num,
          div_natCast_eq_ofReal (by norm_num)]; norm_num
      rw [hL, hR, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
    exact (Connected.selfDominationNumber_le_case1 hG hn le_rfl hhi).trans_eq (by norm_num)
  have h2 : (romanDominationNumber G : ℝ≥0∞) ≤ (4 / 5 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
    rw [← two_mul_selfDominationNumber_half G]
    calc 2 * selfDominationNumber G (1 / 2)
        ≤ 2 * ((2 / 5 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)) := mul_le_mul_right h1 2
      _ = (4 / 5 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
        rw [← mul_assoc]; congr 1
        rw [show (2 : ℝ≥0∞) * (2 / 5 : ℝ≥0∞) = (4 : ℝ≥0∞) / 5 by rw [← mul_div_assoc]; norm_num]
  have h5 : (5 : ℝ≥0∞) * (romanDominationNumber G : ℝ≥0∞) ≤ 4 * (Fintype.card V : ℝ≥0∞) := by
    calc (5 : ℝ≥0∞) * (romanDominationNumber G : ℝ≥0∞)
        ≤ (5 : ℝ≥0∞) * ((4 / 5 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)) := mul_le_mul_right h2 5
      _ = 4 * (Fintype.card V : ℝ≥0∞) := by
        rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by simp)]
  exact_mod_cast h5

/-- **Chambers–Kinnersley–Prince–West theorem (2009)** in `ℝ≥0∞`: for every connected finite graph
$G$ of order $n \ge 3$, $\gamma_R(G) \le \frac{4}{5} n$. -/
theorem Connected.romanDominationNumber_le_four_fifths_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (romanDominationNumber G : ℝ≥0∞) ≤ (4 / 5 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
  have h5 : (5 : ℝ≥0∞) * (romanDominationNumber G : ℝ≥0∞) ≤ 4 * (Fintype.card V : ℝ≥0∞) := by
    exact_mod_cast Connected.five_mul_romanDominationNumber_le_four_mul_card hG hn
  calc (romanDominationNumber G : ℝ≥0∞)
      = (1 / 5 : ℝ≥0∞) * (5 * (romanDominationNumber G : ℝ≥0∞)) := by
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
    _ ≤ (1 / 5 : ℝ≥0∞) * (4 * (Fintype.card V : ℝ≥0∞)) := mul_le_mul_right h5 (1 / 5)
    _ = (4 / 5 : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) := by
        rw [← mul_assoc, one_div, mul_comm (5 : ℝ≥0∞)⁻¹, div_eq_mul_inv]

/-- **Chambers–Kinnersley–Prince–West theorem (2009)** in `ℝ`: for every connected finite graph $G$
of order $n \ge 3$, $\gamma_R(G) \le \frac{4}{5} n$. -/
theorem Connected.romanDominationNumber_le_four_fifths_card_real [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (romanDominationNumber G : ℝ) ≤ (4 / 5 : ℝ) * (Fintype.card V : ℝ) := by
  have h : (5 : ℝ) * romanDominationNumber G ≤ 4 * Fintype.card V := by
    exact_mod_cast Connected.five_mul_romanDominationNumber_le_four_mul_card hG hn
  linarith

/-- Non-degenerate concrete witness on $P_5 = \mathrm{pathGraph}\ 5$: verifies the hypotheses of
`Connected.selfDominationNumber_le_main`, instantiates the main bound and classical domination,
total domination, and Roman domination bounds on $P_5$. -/
theorem pathGraph_five_upperBound_witness :
    (pathGraph 5).Connected ∧ 3 ≤ Fintype.card (Fin 5) ∧
      (∀ c : ℝ≥0∞, 1 / 2 ≤ c →
        selfDominationNumber (pathGraph 5) c ≤
          furuyaUpperCoeff c * (Fintype.card (Fin 5) : ℝ≥0∞)) ∧
      2 * (pathGraph 5).dominationNumber ≤ Fintype.card (Fin 5) ∧
      3 * totalDominationNumber (pathGraph 5) ≤ 2 * Fintype.card (Fin 5) ∧
      5 * romanDominationNumber (pathGraph 5) ≤ 4 * Fintype.card (Fin 5) := by
  have hconn : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  have hcard : 3 ≤ Fintype.card (Fin 5) := by simp
  exact ⟨hconn, hcard,
    fun _ hc ↦ Connected.selfDominationNumber_le_furuyaUpperCoeff hconn hcard hc,
    Connected.two_mul_dominationNumber_le_card hconn (by omega),
    Connected.three_mul_totalDominationNumber_le_two_mul_card hconn hcard,
    Connected.five_mul_romanDominationNumber_le_four_mul_card hconn hcard⟩

end MainTheoremAndCorollaries

end Papers.arxiv_2101_04349
