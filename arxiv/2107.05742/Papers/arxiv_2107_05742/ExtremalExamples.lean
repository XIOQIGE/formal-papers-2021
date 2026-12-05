module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Yaping Mao, Kinkar Chandra Das,
   Yilun Shang, "Nordhaus-Guddum type results for the Steiner Gutman index of graphs",
   arXiv:2107.05742, https://arxiv.org/abs/2107.05742. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2107_05742.DegreeBounds
public import Papers.arxiv_2107_05742.ExactFamilies
public import Papers.arxiv_2107_05742.PendantBounds
public import Papers.arxiv_2107_05742.PolyaSzegoProductLower
public import Papers.arxiv_2107_05742.PolyaSzegoProductUpper
public import Papers.arxiv_2107_05742.PolyaSzegoSum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Families and Witnesses for the Steiner $k$-Gutman Index

Formalization of Examples 2.1, 3.1, and 3.2 of `arXiv:2107.05742`
(`main.tex`), under standard Lean axioms inside
`Papers.arxiv_2107_05742`, using `SimpleGraph.completeEquipartiteGraph s 2`
($K_{2s} \setminus sK_2$) and `SimpleGraph.cycleGraph`:

1. **Example 2.1**: complete graph $K_n$ ($k = n$), cocktail-party graphs $K_{2s} \setminus sK_2$
   via `SimpleGraph.completeEquipartiteGraph s 2` ($k = 3$), path graphs $P_n$ ($k = n > 3$) and
   $P_3$ ($k = 2$), plus the $P_4$ ($k = 2$) counterexample
   (`steinerGutmanIndex_pathGraph_four_two_ne_six`).
2. **Examples 3.1 and 3.2**: connected cycle complements `(SimpleGraph.cycleGraph n)ᶜ` ($5 \le n$),
   $((n - 1)/2)$-regular odd-order identities, and the concrete `cycleGraph_five_witness`
   simultaneously attaining lower and upper Nordhaus–Gaddum bounds.

## Main declarations

- `isRegularOfDegree_completeEquipartiteGraph_two`, `isRegular_completeEquipartiteGraph_two`,
  `connected_completeEquipartiteGraph_two`, `minDegree_completeEquipartiteGraph_two`,
  `maxDegree_completeEquipartiteGraph_two`, `two_mul_card_edgeFinset_completeEquipartiteGraph_two`,
  `isVertexConnected_completeEquipartiteGraph_two`, `completeEquipartiteGraph_two_ne_top`,
  `steinerGutmanIndex_completeEquipartiteGraph_two_three`,
  `steinerGutmanIndex_completeEquipartiteGraph_two_three_eq_minDegree_bound`
- `steinerGutmanIndex_top_card_eq`, `steinerGutmanIndex_pathGraph_card_eq_pendant_bound`,
  `steinerGutmanIndex_pathGraph_three_two_eq_pendant_bound`,
  `steinerGutmanIndex_pathGraph_four_two_ne_six`
- `isRegularOfDegree_cycleGraph`, `connected_cycleGraph_compl`,
  `isRegularOfDegree_cycleGraph_compl`, `steinerGutmanIndex_cycleGraph_mul_compl`,
  `steinerGutmanIndex_cycleGraph_add_compl`,
  `steinerGutmanIndex_mul_compl_eq_of_isRegularOfDegree_half`,
  `steinerGutmanIndex_add_compl_eq_of_isRegularOfDegree_half`, `cycleGraph_five_witness`

## Source correspondence

Corresponds to `main.tex`:
- **Section 2 Example 2.1** (`lines 451–467`)
- **Section 3 Example 3.1** (`lines 811–821`)
- **Section 3 Example 3.2** (`lines 892–899`)

## Formalization Notes

3b. Printed `Example 2.1` states $\mathrm{SGut}_2(P_n) = 6$, which holds only for $n = 3$; for
    $n = 4$, $\mathrm{SGut}_2(P_4) = 19 \neq 6$ (`steinerGutmanIndex_pathGraph_four_two_ne_six`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

/-! ### 1. Cocktail-Party ($K_{2s} \setminus sK_2$), Complete, and Path Examples (Example 2.1) -/

section ExampleTwo

/-- For `1 ≤ s`, `SimpleGraph.completeEquipartiteGraph s 2` ($K_{2s} \setminus sK_2$) is
`(2 * s - 2)`-regular. -/
theorem isRegularOfDegree_completeEquipartiteGraph_two {s : ℕ} (hs : 1 ≤ s) :
    (completeEquipartiteGraph s 2).IsRegularOfDegree (2 * s - 2) := fun v ↦ by
  rw [degree_completeEquipartiteGraph]
  omega

/-- For `1 ≤ s`, `SimpleGraph.completeEquipartiteGraph s 2` is regular. -/
theorem isRegular_completeEquipartiteGraph_two {s : ℕ} (hs : 1 ≤ s) :
    (completeEquipartiteGraph s 2).IsRegular :=
  ⟨2 * s - 2, isRegularOfDegree_completeEquipartiteGraph_two hs⟩

/-- For `2 ≤ s`, `SimpleGraph.completeEquipartiteGraph s 2` is connected. -/
theorem connected_completeEquipartiteGraph_two {s : ℕ} (hs : 2 ≤ s) :
    (completeEquipartiteGraph s 2).Connected := by
  have : Nonempty (Fin s × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u.1 ≠ v.1
  · exact Adj.reachable (completeEquipartiteGraph_adj.mpr huv)
  · push Not at huv
    let w : Fin s × Fin 2 := (if u.1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, 0)
    have hwu : w.1 ≠ u.1 := by
      dsimp [w]
      split_ifs with h0 <;> simp [Fin.ext_iff] <;> omega
    exact (Adj.reachable (v := w) (completeEquipartiteGraph_adj.mpr hwu.symm)).trans
      (Adj.reachable (u := w) (completeEquipartiteGraph_adj.mpr (huv ▸ hwu)))

/-- Minimum degree of `SimpleGraph.completeEquipartiteGraph s 2` (`1 ≤ s`). -/
theorem minDegree_completeEquipartiteGraph_two {s : ℕ} (hs : 1 ≤ s) :
    (completeEquipartiteGraph s 2).minDegree = 2 * s - 2 := by
  have : Nonempty (Fin s × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  exact (isRegularOfDegree_completeEquipartiteGraph_two hs).minDegree_eq

/-- Maximum degree of `SimpleGraph.completeEquipartiteGraph s 2` (`1 ≤ s`). -/
theorem maxDegree_completeEquipartiteGraph_two {s : ℕ} (hs : 1 ≤ s) :
    (completeEquipartiteGraph s 2).maxDegree = 2 * s - 2 := by
  have : Nonempty (Fin s × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  exact (isRegularOfDegree_completeEquipartiteGraph_two hs).maxDegree_eq

/-- Edge count of `SimpleGraph.completeEquipartiteGraph s 2` (`1 ≤ s`):
`2 * #(completeEquipartiteGraph s 2).edgeFinset = 2 * s * (2 * s - 2)`. -/
theorem two_mul_card_edgeFinset_completeEquipartiteGraph_two {s : ℕ} (hs : 1 ≤ s) :
    2 * #(completeEquipartiteGraph s 2).edgeFinset = 2 * s * (2 * s - 2) := by
  rw [← (completeEquipartiteGraph s 2).sum_degrees_eq_twice_card_edges]
  exact (Finset.sum_congr rfl fun v _ ↦ isRegularOfDegree_completeEquipartiteGraph_two hs v).trans
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul]; ring)

/-- For `2 ≤ s`, `SimpleGraph.completeEquipartiteGraph s 2` is `(2 * s - 2)`-vertex-connected. -/
theorem isVertexConnected_completeEquipartiteGraph_two {s : ℕ} (hs : 2 ≤ s) :
    (completeEquipartiteGraph s 2).IsVertexConnected ((2 * s - 2 : ℕ) : ℕ∞) := by
  classical
  rw [isVertexConnected_iff, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  refine ⟨by norm_cast; omega, fun D hD ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  by_cases huv : u.1 ≠ v.1
  · exact Adj.reachable (completeEquipartiteGraph_adj.mpr huv)
  · push Not at huv
    let Df : Finset (Fin s × Fin 2) := D.toFinset
    let pair : Finset (Fin s × Fin 2) := {(u.1, 0), (u.1, 1)}
    have hDf_card : Df.card < 2 * s - 2 := by
      rw [← Set.coe_toFinset D, Set.encard_coe_eq_coe_finsetCard] at hD
      exact_mod_cast hD
    let rem : Finset (Fin s × Fin 2) := Finset.univ \ pair
    have hrem_card : rem.card = 2 * s - 2 := by
      have hpair_card : pair.card = 2 := Finset.card_pair (by simp)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, hpair_card]
      omega
    obtain ⟨w, hwrem, hwDf⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : Df.card < rem.card)
    have hwD : w ∉ D := fun h ↦ hwDf (Set.mem_toFinset.mpr h)
    have hwpair : w ∉ pair := (Finset.mem_sdiff.mp hwrem).2
    have hwu : w.1 ≠ u.1 := fun heq ↦ by
      have hb : w.2 = 0 ∨ w.2 = 1 := by omega
      rcases hb with hb | hb
      · exact hwpair (Finset.mem_insert.mpr (Or.inl (Prod.ext heq hb)))
      · exact hwpair (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext heq hb))))
    exact (Adj.reachable (G := (completeEquipartiteGraph s 2).induce Dᶜ) (u := ⟨u, hu⟩)
        (v := ⟨w, hwD⟩) (completeEquipartiteGraph_adj.mpr hwu.symm)).trans
      (Adj.reachable (completeEquipartiteGraph_adj.mpr (huv ▸ hwu)))

/-- For `1 ≤ s`, `SimpleGraph.completeEquipartiteGraph s 2` is not the complete graph. -/
theorem completeEquipartiteGraph_two_ne_top {s : ℕ} (hs : 1 ≤ s) :
    completeEquipartiteGraph s 2 ≠ ⊤ := by
  intro heq
  have htop :
      (⊤ : SimpleGraph (Fin s × Fin 2)).Adj (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 1) := by
    simp
  rw [← heq, completeEquipartiteGraph_adj] at htop
  exact htop rfl

/-- Evaluation of `steinerGutmanIndex (completeEquipartiteGraph s 2) 3` for `2 ≤ s`:
$\mathrm{SGut}_3(K_{2s} \setminus sK_2) = 2 (2s - 2)^3 \binom{2s}{3}$. -/
theorem steinerGutmanIndex_completeEquipartiteGraph_two_three {s : ℕ} (hs : 2 ≤ s) :
    steinerGutmanIndex (completeEquipartiteGraph s 2) 3 =
      2 * (2 * s - 2) ^ 3 * (2 * s).choose 3 := by
  have hcard : Fintype.card (Fin s × Fin 2) = 2 * s := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hvc : (completeEquipartiteGraph s 2).IsVertexConnected
      ((Fintype.card (Fin s × Fin 2) - 3 + 1 : ℕ) : ℕ∞) := by
    rw [hcard, show 2 * s - 3 + 1 = 2 * s - 2 by omega]
    exact isVertexConnected_completeEquipartiteGraph_two hs
  have hdist := (forall_steinerDist_eq_iff_isVertexConnected
    (connected_completeEquipartiteGraph_two hs) (by decide) (by omega)).mpr hvc
  rw [steinerGutmanIndex_def]
  have hdeg := isRegularOfDegree_completeEquipartiteGraph_two (s := s) (by omega)
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin s × Fin 2)).powersetCard 3,
      (∏ v ∈ S, (completeEquipartiteGraph s 2).degree v) *
        steinerDist (completeEquipartiteGraph s 2) S =
        2 * (2 * s - 2) ^ 3 := fun S hS ↦ by
    have hprod : ∏ v ∈ S, (completeEquipartiteGraph s 2).degree v = (2 * s - 2) ^ 3 :=
      (Finset.prod_congr rfl fun v _ ↦ hdeg v).trans
        (by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2])
    rw [hprod, hdist S hS]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    hcard, smul_eq_mul]
  ring

/-- For `2 ≤ s`, `SimpleGraph.completeEquipartiteGraph s 2` at `k = 3` attains equality in the
`δ ≥ 2` lower bound while remaining a non-complete regular graph. -/
theorem steinerGutmanIndex_completeEquipartiteGraph_two_three_eq_minDegree_bound
    {s : ℕ} (hs : 2 ≤ s) :
    (steinerGutmanIndex (completeEquipartiteGraph s 2) 3 : ℝ) =
      2 * (#(completeEquipartiteGraph s 2).edgeFinset : ℝ) * (3 - 1 : ℝ) *
        ((Fintype.card (Fin s × Fin 2) - 1).choose (3 - 1) : ℝ) *
        ((completeEquipartiteGraph s 2).minDegree : ℝ) ^ (3 - 1) / 3 := by
  have hcard : Fintype.card (Fin s × Fin 2) = 2 * s := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hδ : 2 ≤ (completeEquipartiteGraph s 2).minDegree := by
    rw [minDegree_completeEquipartiteGraph_two (by omega)]
    omega
  refine (steinerGutmanIndex_eq_minDegree_bound_iff_of_two_le_minDegree
    (connected_completeEquipartiteGraph_two hs) (by decide) (by omega) hδ).mpr ?_
  refine ⟨isRegular_completeEquipartiteGraph_two (by omega), ?_⟩
  rw [hcard, show 2 * s - 3 + 1 = 2 * s - 2 by omega]
  exact isVertexConnected_completeEquipartiteGraph_two hs

/-- Complete graph $K_n$ with $k = n$ ($3 \le n$) attains $(n - 1)^{n + 1}$ and the maximum-degree
upper bound. -/
theorem steinerGutmanIndex_top_card_eq {n : ℕ} (hn : 3 ≤ n) :
    steinerGutmanIndex (⊤ : SimpleGraph (Fin n)) n = (n - 1) ^ (n + 1) ∧
      (steinerGutmanIndex (⊤ : SimpleGraph (Fin n)) n : ℝ) =
        2 * (#(⊤ : SimpleGraph (Fin n)).edgeFinset : ℝ) * (n - 1 : ℝ) *
          ((n - 1).choose (n - 1) : ℝ) *
          ((⊤ : SimpleGraph (Fin n)).maxDegree : ℝ) ^ (n - 1) / n := by
  have hval : steinerGutmanIndex (⊤ : SimpleGraph (Fin n)) n = (n - 1) ^ (n + 1) := by
    rw [steinerGutmanIndex_top (V := Fin n) (k := n) (by omega) (by simp), Fintype.card_fin,
      Nat.choose_self, one_mul, pow_succ]
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have heq := (steinerGutmanIndex_eq_maxDegree_bound_iff (V := Fin n)
    (G := (⊤ : SimpleGraph (Fin n))) SimpleGraph.connected_top (by simp; omega) (k := n)
    (by omega) (by simp)).mpr ⟨⟨n - 1, fun v ↦ by simp⟩, by simp⟩
  exact ⟨hval, by simpa [Fintype.card_fin] using heq⟩

/-- Path graph $P_n$ with $k = n > 3$ attains $2^{n - 2}(n - 1)$ and the pendant lower bound. -/
theorem steinerGutmanIndex_pathGraph_card_eq_pendant_bound {n : ℕ} (hn : 3 < n) :
    steinerGutmanIndex (SimpleGraph.pathGraph n) n = 2 ^ (n - 2) * (n - 1) ∧
      steinerGutmanIndex (SimpleGraph.pathGraph n) n =
        n * (pendantCount (SimpleGraph.pathGraph n)).choose n +
          2 ^ max (n - pendantCount (SimpleGraph.pathGraph n)) 1 * (n - 1) *
            (n.choose n - (pendantCount (SimpleGraph.pathGraph n)).choose n) := by
  have hval : steinerGutmanIndex (SimpleGraph.pathGraph n) n = 2 ^ (n - 2) * (n - 1) := by
    rw [steinerGutmanIndex_pathGraph (by omega) le_rfl, Nat.choose_self, mul_one,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]
  have hmin : (SimpleGraph.pathGraph n).minDegree = 1 :=
    le_antisymm (((SimpleGraph.pathGraph n).minDegree_le_degree ⟨0, by omega⟩).trans_eq
      (degree_pathGraph_zero (by omega)))
      (minDegree_pos_of_connected (connected_pathGraph.mpr (by omega)) (by simp; omega))
  have hiff := steinerGutmanIndex_eq_pendant_bound_iff_of_minDegree_eq_one
    (connected_pathGraph.mpr (by omega)) (by simp; omega) (k := n) (by omega) (by simp) hmin
  rw [Fintype.card_fin] at hiff
  refine ⟨hval, ?_⟩
  exact hiff.mpr ⟨⟨Iso.refl⟩, Or.inl rfl⟩

/-- Path graph $P_3$ with $k = 2$ attains $6$ and the pendant lower bound. -/
theorem steinerGutmanIndex_pathGraph_three_two_eq_pendant_bound :
    steinerGutmanIndex (SimpleGraph.pathGraph 3) 2 = 6 ∧
      steinerGutmanIndex (SimpleGraph.pathGraph 3) 2 =
        2 * (pendantCount (SimpleGraph.pathGraph 3)).choose 2 +
          2 ^ max (2 - pendantCount (SimpleGraph.pathGraph 3)) 1 * (2 - 1) *
            ((3 : ℕ).choose 2 - (pendantCount (SimpleGraph.pathGraph 3)).choose 2) := by
  have hiff := steinerGutmanIndex_eq_pendant_bound_iff_of_minDegree_eq_one
    (G := SimpleGraph.pathGraph 3) (connected_pathGraph.mpr (by decide)) (by simp) (k := 2)
    (by decide) (by simp) steinerGutmanIndex_pathGraph_three_three_eq_pendant_bound.1
  rw [Fintype.card_fin] at hiff
  refine ⟨steinerGutmanIndex_pathGraph_three_two_ne_paper.1, ?_⟩
  exact hiff.mpr ⟨⟨Iso.refl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Counterexample on $P_4$ with $k = 2$ showing $\mathrm{SGut}_2(P_4) = 19 \neq 6$ while the
pendant lower bound evaluates to $12$. -/
theorem steinerGutmanIndex_pathGraph_four_two_ne_six :
    steinerGutmanIndex (SimpleGraph.pathGraph 4) 2 = 19 ∧
      pendantCount (SimpleGraph.pathGraph 4) = 2 ∧
      2 * (pendantCount (SimpleGraph.pathGraph 4)).choose 2 +
          2 ^ max (2 - pendantCount (SimpleGraph.pathGraph 4)) 1 * (2 - 1) *
            ((4 : ℕ).choose 2 - (pendantCount (SimpleGraph.pathGraph 4)).choose 2) = 12 ∧
      steinerGutmanIndex (SimpleGraph.pathGraph 4) 2 ≠ 6 := by
  have hval := steinerGutmanIndex_pathGraph (n := 4) (k := 2) (by decide) (by decide)
  norm_num at hval
  have hp := pendantCount_pathGraph (n := 4) (by decide)
  refine ⟨hval, hp, ?_, by omega⟩
  rw [hp]
  decide

end ExampleTwo

/-! ### 2. Cycle-Graph and Regular Extremal Examples (Examples 3.1 and 3.2) -/

section ExampleThree

variable {V : Type*}

private lemma cycleGraph_compl_adj_of_ne {n : ℕ} {a b : Fin n} (hne : a ≠ b)
    (h1 : (a - b).val ≠ 1) (h2 : (b - a).val ≠ 1) : (cycleGraph n)ᶜ.Adj a b := by
  refine ⟨hne, ?_⟩
  rw [cycleGraph_adj']
  rintro (h | h) <;> contradiction

/-- For `5 ≤ n`, the complement `(SimpleGraph.cycleGraph n)ᶜ` is connected. -/
theorem connected_cycleGraph_compl {n : ℕ} (hn : 5 ≤ n) : (cycleGraph n)ᶜ.Connected := by
  have : NeZero n := ⟨by omega⟩
  have hadj02 : (cycleGraph n)ᶜ.Adj (0 : Fin n) ⟨2, by omega⟩ :=
    cycleGraph_compl_adj_of_ne (by simp [Fin.ext_iff])
      (by rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])]; simp; omega)
      (by rw [Fin.sub_val_of_le (by simp)]; simp)
  have hadj03 : (cycleGraph n)ᶜ.Adj (0 : Fin n) ⟨3, by omega⟩ :=
    cycleGraph_compl_adj_of_ne (by simp [Fin.ext_iff])
      (by rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])]; simp; omega)
      (by rw [Fin.sub_val_of_le (by simp)]; simp)
  have hadj2last : (cycleGraph n)ᶜ.Adj ⟨2, by omega⟩ ⟨n - 1, by omega⟩ :=
    cycleGraph_compl_adj_of_ne (by simp [Fin.ext_iff]; omega)
      (by rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def]; omega)]; simp; omega)
      (by rw [Fin.sub_val_of_le (by simp [Fin.le_def]; omega)]; simp; omega)
  have hadj31 : (cycleGraph n)ᶜ.Adj ⟨3, by omega⟩ ⟨1, by omega⟩ :=
    cycleGraph_compl_adj_of_ne (by simp [Fin.ext_iff])
      (by rw [Fin.sub_val_of_le (by simp [Fin.le_def])]; simp)
      (by rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])]; simp; omega)
  have hreach : ∀ v : Fin n, (cycleGraph n)ᶜ.Reachable 0 v := fun ⟨m, hm⟩ ↦ by
    by_cases hm0 : m = 0
    · subst hm0
      exact Reachable.refl 0
    · by_cases hm1 : m = 1
      · rw [show (⟨m, hm⟩ : Fin n) = ⟨1, by omega⟩ from Fin.ext hm1]
        exact hadj03.reachable.trans hadj31.reachable
      · by_cases hm_last : m = n - 1
        · rw [show (⟨m, hm⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext hm_last]
          exact hadj02.reachable.trans hadj2last.reachable
        · exact (cycleGraph_compl_adj_of_ne (by simp [Fin.ext_iff]; omega)
            (by rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def]; omega)]; simp; omega)
            (by rw [Fin.sub_val_of_le (by simp)]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod,
              tsub_zero, ne_eq]; exact hm1)).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- For `3 ≤ n`, `(SimpleGraph.cycleGraph n)ᶜ` is `(n - 3)`-regular. -/
theorem isRegularOfDegree_cycleGraph_compl {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n)ᶜ.IsRegularOfDegree (n - 3) := fun v ↦ by
  rw [(cycleGraph n).degree_compl v, isRegularOfDegree_cycleGraph hn v, Fintype.card_fin]
  omega

/-- Product of `steinerGutmanIndex` on `SimpleGraph.cycleGraph n` and its complement at `k = n`
for `5 ≤ n`, attaining the `minDegree` product lower bound. -/
theorem steinerGutmanIndex_cycleGraph_mul_compl {n : ℕ} (hn : 5 ≤ n) :
    steinerGutmanIndex (cycleGraph n) n * steinerGutmanIndex (cycleGraph n)ᶜ n =
        (n - 1) ^ 2 * (n - 3) ^ n * 2 ^ n ∧
      steinerGutmanIndex (cycleGraph n) n * steinerGutmanIndex (cycleGraph n)ᶜ n =
        (n - 1) ^ 2 * (cycleGraph n).minDegree ^ n *
          (Fintype.card (Fin n) - (cycleGraph n).minDegree - 1) ^ n *
          (Fintype.card (Fin n)).choose n ^ 2 := by
  have hCn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  have hreg := isRegularOfDegree_cycleGraph (by omega : 3 ≤ n)
  have h1 := steinerGutmanIndex_card_of_isRegularOfDegree hCn hreg
  have h2 := steinerGutmanIndex_card_of_isRegularOfDegree (connected_cycleGraph_compl hn)
    (isRegularOfDegree_cycleGraph_compl (by omega : 3 ≤ n))
  rw [Fintype.card_fin] at h1 h2
  have hmin : (cycleGraph n).minDegree = 2 :=
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    hreg.minDegree_eq
  refine ⟨by rw [h1, h2]; ring, ?_⟩
  rw [h1, h2, hmin, Fintype.card_fin, Nat.choose_self, show n - 2 - 1 = n - 3 by omega]
  ring

/-- Sum of `steinerGutmanIndex` on `SimpleGraph.cycleGraph n` and its complement at `k = n`
for `5 ≤ n`, attaining the sum upper bound. -/
theorem steinerGutmanIndex_cycleGraph_add_compl {n : ℕ} (hn : 5 ≤ n) :
    steinerGutmanIndex (cycleGraph n) n + steinerGutmanIndex (cycleGraph n)ᶜ n =
        (n - 1) * (2 ^ n + (n - 3) ^ n) ∧
      steinerGutmanIndex (cycleGraph n) n + steinerGutmanIndex (cycleGraph n)ᶜ n =
        (Fintype.card (Fin n) - 1) *
          ((cycleGraph n).maxDegree ^ n +
            (Fintype.card (Fin n) - (cycleGraph n).minDegree - 1) ^ n) *
          (Fintype.card (Fin n)).choose n := by
  have hCn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  have hreg := isRegularOfDegree_cycleGraph (by omega : 3 ≤ n)
  have h1 := steinerGutmanIndex_card_of_isRegularOfDegree hCn hreg
  have h2 := steinerGutmanIndex_card_of_isRegularOfDegree (connected_cycleGraph_compl hn)
    (isRegularOfDegree_cycleGraph_compl (by omega : 3 ≤ n))
  rw [Fintype.card_fin] at h1 h2
  have hmin : (cycleGraph n).minDegree = 2 :=
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    hreg.minDegree_eq
  have hmax : (cycleGraph n).maxDegree = 2 :=
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    hreg.maxDegree_eq
  refine ⟨by rw [h1, h2]; ring, ?_⟩
  rw [h1, h2, hmin, hmax, Fintype.card_fin, Nat.choose_self, show n - 2 - 1 = n - 3 by omega]
  ring

/-- Closed form for `(steinerGutmanIndex G n : ℝ) * (steinerGutmanIndex Gᶜ n : ℝ)` when `n = |V|` is
odd and `G` is `((n - 1) / 2)`-regular with both `G` and `Gᶜ` connected. -/
theorem steinerGutmanIndex_mul_compl_eq_of_isRegularOfDegree_half [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (hGc : Gᶜ.Connected)
    (hn : Odd (Fintype.card V)) (hreg : G.IsRegularOfDegree ((Fintype.card V - 1) / 2)) :
    (steinerGutmanIndex G (Fintype.card V) : ℝ) * (steinerGutmanIndex Gᶜ (Fintype.card V) : ℝ) =
      (Fintype.card V - 1 : ℝ) ^ (2 * Fintype.card V + 2) / (2 : ℝ) ^ (2 * Fintype.card V) := by
  classical
  obtain ⟨m, hm⟩ := hn
  have hc_reg : Gᶜ.IsRegularOfDegree ((Fintype.card V - 1) / 2) := fun v ↦ by
    rw [G.degree_compl v, hreg v]
    omega
  rw [steinerGutmanIndex_card_of_isRegularOfDegree hG hreg,
    steinerGutmanIndex_card_of_isRegularOfDegree hGc hc_reg]
  have hsub1 := cast_sub_one_nat (Fintype.card V) (by omega)
  have hhalf : (((Fintype.card V - 1) / 2 : ℕ) : ℝ) = (Fintype.card V - 1 : ℝ) / 2 := by
    rw [show (Fintype.card V - 1) / 2 = m by omega]
    have : (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    linarith
  push_cast
  rw [hsub1, hhalf, div_pow (Fintype.card V - 1 : ℝ) 2 (Fintype.card V),
    show 2 * Fintype.card V + 2 = (Fintype.card V + Fintype.card V) + 2 by ring,
    show 2 * Fintype.card V = Fintype.card V + Fintype.card V by ring,
    pow_add, pow_add, pow_add]
  field_simp

/-- Closed form for `(steinerGutmanIndex G n : ℝ) + (steinerGutmanIndex Gᶜ n : ℝ)` when `n = |V|` is
odd and `G` is `((n - 1) / 2)`-regular with both `G` and `Gᶜ` connected. -/
theorem steinerGutmanIndex_add_compl_eq_of_isRegularOfDegree_half [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (hGc : Gᶜ.Connected)
    (hn : Odd (Fintype.card V)) (hreg : G.IsRegularOfDegree ((Fintype.card V - 1) / 2)) :
    (steinerGutmanIndex G (Fintype.card V) : ℝ) + (steinerGutmanIndex Gᶜ (Fintype.card V) : ℝ) =
      (Fintype.card V - 1 : ℝ) ^ (Fintype.card V + 1) / (2 : ℝ) ^ (Fintype.card V - 1) := by
  classical
  obtain ⟨m, hm⟩ := hn
  have hc_reg : Gᶜ.IsRegularOfDegree ((Fintype.card V - 1) / 2) := fun v ↦ by
    rw [G.degree_compl v, hreg v]
    omega
  rw [steinerGutmanIndex_card_of_isRegularOfDegree hG hreg,
    steinerGutmanIndex_card_of_isRegularOfDegree hGc hc_reg]
  have hsub1 := cast_sub_one_nat (Fintype.card V) (by omega)
  have hhalf : (((Fintype.card V - 1) / 2 : ℕ) : ℝ) = (Fintype.card V - 1 : ℝ) / 2 := by
    rw [show (Fintype.card V - 1) / 2 = m by omega]
    have : (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    linarith
  push_cast
  rw [hsub1, hhalf, div_pow, pow_succ (Fintype.card V - 1 : ℝ) (Fintype.card V)]
  have h2pow : (2 : ℝ) ^ Fintype.card V = (2 : ℝ) ^ (Fintype.card V - 1) * 2 := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, pow_succ]
  rw [h2pow]
  field_simp
  ring

/-- Concrete intended-domain witness on `SimpleGraph.cycleGraph 5` (`Fin 5`), simultaneously
attaining both lower and upper Nordhaus–Gaddum bounds for `steinerGutmanIndex` at `k = 5`. -/
theorem cycleGraph_five_witness :
    (cycleGraph 5).Connected ∧ (cycleGraph 5)ᶜ.Connected ∧
      Odd (Fintype.card (Fin 5)) ∧
      (cycleGraph 5).IsRegularOfDegree ((Fintype.card (Fin 5) - 1) / 2) ∧
      (cycleGraph 5).maxDegree + (cycleGraph 5).minDegree = Fintype.card (Fin 5) - 1 ∧
      steinerGutmanIndex (cycleGraph 5) 5 * steinerGutmanIndex (cycleGraph 5)ᶜ 5 =
        (5 - 1) ^ 2 * (cycleGraph 5).minDegree ^ 5 *
          (Fintype.card (Fin 5) - (cycleGraph 5).minDegree - 1) ^ 5 *
          (Fintype.card (Fin 5)).choose 5 ^ 2 ∧
      (steinerGutmanIndex (cycleGraph 5) 5 : ℝ) *
          (steinerGutmanIndex (cycleGraph 5)ᶜ 5 : ℝ) =
        (Fintype.card (Fin 5) - 1 : ℝ) ^ (2 * 5 + 2) / (2 : ℝ) ^ (2 * 5 + 2) *
          ((Fintype.card (Fin 5)).choose 5 : ℝ) ^ 2 *
          ((((cycleGraph 5).maxDegree : ℝ) *
                (Fintype.card (Fin 5) - (cycleGraph 5).minDegree - 1 : ℝ) /
              (((cycleGraph 5).minDegree : ℝ) *
                (Fintype.card (Fin 5) - (cycleGraph 5).maxDegree - 1 : ℝ))) ^ 5 +
            (((cycleGraph 5).minDegree : ℝ) *
                (Fintype.card (Fin 5) - (cycleGraph 5).maxDegree - 1 : ℝ) /
              (((cycleGraph 5).maxDegree : ℝ) *
                (Fintype.card (Fin 5) - (cycleGraph 5).minDegree - 1 : ℝ))) ^ 5 + 2) ∧
      (steinerGutmanIndex (cycleGraph 5) 5 : ℝ) +
          (steinerGutmanIndex (cycleGraph 5)ᶜ 5 : ℝ) =
        2 * (5 - 1 : ℝ) * ((cycleGraph 5).minDegree : ℝ) ^ ((5 : ℝ) / 2) *
          (Fintype.card (Fin 5) - (cycleGraph 5).minDegree - 1 : ℝ) ^ ((5 : ℝ) / 2) *
          ((Fintype.card (Fin 5)).choose 5 : ℝ) ∧
      steinerGutmanIndex (cycleGraph 5) 5 + steinerGutmanIndex (cycleGraph 5)ᶜ 5 =
        (Fintype.card (Fin 5) - 1) *
          ((cycleGraph 5).maxDegree ^ 5 +
            (Fintype.card (Fin 5) - (cycleGraph 5).minDegree - 1) ^ 5) *
          (Fintype.card (Fin 5)).choose 5 := by
  have hC5 : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  have hC5c : (cycleGraph 5)ᶜ.Connected := connected_cycleGraph_compl (by omega)
  have hodd : Odd (Fintype.card (Fin 5)) := by rw [Fintype.card_fin]; decide
  have hreg : (cycleGraph 5).IsRegularOfDegree ((Fintype.card (Fin 5) - 1) / 2) := by
    rw [Fintype.card_fin]; exact isRegularOfDegree_cycleGraph (by omega)
  have hreg2 := isRegularOfDegree_cycleGraph (n := 5) (by omega)
  have hmin : (cycleGraph 5).minDegree = 2 := hreg2.minDegree_eq
  have hmax : (cycleGraph 5).maxDegree = 2 := hreg2.maxDegree_eq
  have hps := (steinerGutmanIndex_mul_compl_eq_polya_szego_iff hC5 hC5c (k := 5)
    (by omega) (by rw [Fintype.card_fin])).mpr ⟨hreg, by rw [Fintype.card_fin], hodd⟩
  have hsum_eq := (steinerGutmanIndex_add_compl_eq_minDegree_bound_iff hC5 hC5c (k := 5)
    (by omega) (by rw [Fintype.card_fin]) (by rw [hmin, hmax, Fintype.card_fin])).mpr
    ⟨fun S hS ↦ by
      have h1 : (Finset.univ : Finset (Fin 5)).powersetCard 5 = {Finset.univ} := by
        simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin 5))
      obtain rfl : S = Finset.univ := Finset.mem_singleton.mp (h1 ▸ hS)
      exact ⟨by rw [steinerDist_univ hC5, Fintype.card_fin],
        by rw [steinerDist_univ hC5c, Fintype.card_fin]⟩,
    Or.inl ⟨hodd, hreg⟩⟩
  refine ⟨hC5, hC5c, hodd, hreg, by rw [hmin, hmax, Fintype.card_fin],
    (steinerGutmanIndex_cycleGraph_mul_compl (n := 5) (by omega)).2,
    by simpa [Fintype.card_fin] using hps,
    by simpa [Fintype.card_fin] using hsum_eq,
    (steinerGutmanIndex_cycleGraph_add_compl (n := 5) (by omega)).2⟩

end ExampleThree

end Papers.arxiv_2107_05742

end
