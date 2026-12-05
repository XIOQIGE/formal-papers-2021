module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Diego Ponce, Justo Puerto,
   Antonio M. Rodríguez-Chía, "A Branch-and-price procedure for clustering data that are graph
   connected", arXiv:2104.05454 (v1), https://arxiv.org/abs/2104.05454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2104_05454.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Arborescence (MTZ) Formulations for the `MGCSC` Pricing Problem

This module formalizes the Miller-Tucker-Zemlin arborescence MILP formulations `(F_{MTZ})` and
`(F^0_{MTZ})` for the `MGCSC` pricing problem, their Appendix B.2 and B.3 valid inequalities,
soundness and BFS completeness equivalences, `MGCSC` optimality equivalences, and the Appendix B.3
`\eqref{f3:5}` symmetry-breaking erratum inside `namespace Papers.arxiv_2104_05454`.

## Main declarations

- `mtzIndicator`, `inArcSum`, `mtzObj`: `{0, 1}` cluster indicator, incoming arc flow sum, and
  shared MTZ objective function.
- `IsMTZSol`, `SatisfiesMTZValidIneqs`, `connected_of_isMTZSol`,
  `exists_isMTZSol_and_validIneqs_of_connected`,
  `connected_induce_iff_exists_isMTZSol_and_validIneqs`, `IsMTZOptimal`,
  `isMGCSCOptimal_iff_exists_isMTZOptimal`: `(F_{MTZ})` (Section 3.2) and Appendix B.2 valid
  inequalities `\eqref{f4:4}`--`\eqref{f4:7}`.
- `IsAuxMTZSol`, `nonempty_of_isAuxMTZSol`, `connected_of_isAuxMTZSol`, `IsAuxMTZOptimal`,
  `nonempty_and_connected_induce_iff_exists_isAuxMTZSol`,
  `isMGCSCOptimal_iff_exists_isAuxMTZOptimal`: auxiliary-root `(F^0_{MTZ})` (Appendix A.2).
- `SatisfiesAuxMTZLabelBounds`, `SatisfiesLiteralAuxMTZSymBreak`,
  `SatisfiesRepairedAuxMTZSymBreak`, `exists_isAuxMTZSol_and_validIneqs_of_connected`,
  `repairedAuxMTZSymBreak_root_eq_max`, `literalAuxMTZSymBreak_fin2_forces_min`,
  `exists_isAuxMTZSol_fin2_root_max_violates_literal`,
  `exists_isAuxMTZSol_fin2_root_min_satisfies_literal`: Appendix B.3 label bounds, repaired
  `\eqref{f3:5}`, and `Fin 2` erratum separation.

## Source correspondence

- `main.tex` (`arXiv:2104.05454v1`):
  - Section 3.2 (``): `(F_{MTZ})`.
  - Appendix A.2 (``): `(F^0_{MTZ})`.
  - Appendix B.2 (``): valid inequalities `\eqref{f4:4}`--`\eqref{f4:7}`.
  - Appendix B.3 (``): valid inequalities `\eqref{f3:5}`, `\eqref{f3:8}`,
    `\eqref{f3:9}`.

## Formalization Notes

In Appendix B.3, `\eqref{f3:5}` states `t_{0j} + z_{ij} \le x_j` for `(i, j) \in A, i < j`,
which rejects `r = max S` and forces `r = min S` on `⊤ : SimpleGraph (Fin 2)` with `S = {0, 1}`,
contradicting the accompanying text. Repaired as `t_{0i} + z_{ij} \le x_i` for all `i < j`,
which selects `r = max S` uniquely and preserves `(F^0_{MTZ})` completeness.
-/

public section
namespace Papers.arxiv_2104_05454
open SimpleGraph

section IndicatorsAndSums
variable {V : Type*}

/-- Characteristic `{0, 1}`-valued indicator `x_S` of a vertex subset `S : Finset V`. -/
noncomputable def mtzIndicator (S : Finset V) (i : V) : ℝ :=
  by classical exact if i ∈ S then 1 else 0
/-- Definitional unfolding of `mtzIndicator`. -/
theorem mtzIndicator_def (S : Finset V) (i : V) [Decidable (i ∈ S)] :
    mtzIndicator S i = if i ∈ S then 1 else 0 := by
  classical rw [mtzIndicator]; split_ifs <;> rfl
/-- Evaluation of `mtzIndicator S i` when `i ∈ S`. -/
@[simp, grind =] theorem mtzIndicator_of_mem {S : Finset V} {i : V} (hi : i ∈ S) :
    mtzIndicator S i = 1 := by classical simp [mtzIndicator_def, hi]
/-- Evaluation of `mtzIndicator S i` when `i ∉ S`. -/
@[simp, grind =] theorem mtzIndicator_of_notMem {S : Finset V} {i : V} (hi : i ∉ S) :
    mtzIndicator S i = 0 := by classical simp [mtzIndicator_def, hi]
/-- Every entry of `mtzIndicator S` is `0` or `1`. -/
theorem mtzIndicator_zero_or_one (S : Finset V) (i : V) :
    mtzIndicator S i = 0 ∨ mtzIndicator S i = 1 := by by_cases hi : i ∈ S <;> simp [hi]
/-- `mtzIndicator S i = 1` holds iff `i ∈ S`. -/
theorem mtzIndicator_eq_one_iff {S : Finset V} {i : V} :
    mtzIndicator S i = 1 ↔ i ∈ S := by by_cases hi : i ∈ S <;> simp [hi]

private lemma eq_mtzIndicator_filter [Fintype V] {x : V → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    x = mtzIndicator (Finset.univ.filter fun i ↦ x i = 1) := by
  ext i; by_cases hi : x i = 1 <;> simp [hi, (hx i).resolve_right]

/-- Sum `∑ i ∈ V with (i, k) ∈ A, t i k` of incoming arc variables into vertex `k`. -/
noncomputable def inArcSum [Finite V] (G : SimpleGraph V) (t : V → V → ℝ) (k : V) : ℝ :=
  let _ := Fintype.ofFinite V; let _ := Classical.decRel G.toDigraph.Adj
  ∑ i : V with G.toDigraph.Adj i k, t i k
/-- Definitional unfolding of `inArcSum`. -/
theorem inArcSum_def [Fintype V] (G : SimpleGraph V) (t : V → V → ℝ) (k : V)
    [DecidablePred fun i ↦ G.toDigraph.Adj i k] :
    inArcSum G t k = ∑ i : V with G.toDigraph.Adj i k, t i k := by
  rw [inArcSum]; congr 1; ext i; simp
/-- `inArcSum` vanishes identically on the zero arc flow. -/
@[simp, grind =] theorem inArcSum_zero [Finite V] (G : SimpleGraph V) (k : V) :
    inArcSum G 0 k = 0 := by
  let _ := Fintype.ofFinite V; let _ := Classical.decPred fun i ↦ G.toDigraph.Adj i k
  rw [inArcSum_def]; simp

end IndicatorsAndSums

section CliqueAndBFSHelpers
variable {V : Type*}

private lemma z_eq_mul_of_clique [LT V] {x : V → ℝ} {z : V → V → ℝ}
    (hf11 : ∀ i j, i < j → z i j ≤ x i) (hf12 : ∀ i j, i < j → z i j ≤ x j)
    (hf13 : ∀ i j, i < j → x i + x j - 1 ≤ z i j) (hz : ∀ i j, i < j → 0 ≤ z i j)
    (hx : ∀ i, x i = 0 ∨ x i = 1) {i j : V} (hij : i < j) : z i j = x i * x j := by
  have := hf11 i j hij; have := hf12 i j hij; have := hf13 i j hij; have := hz i j hij
  rcases hx i with hi | hi <;> rcases hx j with hj | hj <;> simp [hi, hj] <;> linarith

private lemma prod_clique_bounds {S : Finset V} (i j : V) :
    mtzIndicator S i * mtzIndicator S j ≤ mtzIndicator S i ∧
    mtzIndicator S i * mtzIndicator S j ≤ mtzIndicator S j ∧
    mtzIndicator S i + mtzIndicator S j - 1 ≤ mtzIndicator S i * mtzIndicator S j ∧
    0 ≤ mtzIndicator S i * mtzIndicator S j := by
  rcases mtzIndicator_zero_or_one S i with hi | hi <;>
    rcases mtzIndicator_zero_or_one S j with hj | hj <;> simp [hi, hj]

private lemma exists_bfsParent [LinearOrder V] {G : SimpleGraph V} (S : Finset V) (hS : S.Nonempty)
    (hconn : (G.induce (S : Set V)).Connected) (v : V) (hv : v ∈ S) (hvr : v ≠ S.max' hS) :
    ∃ u : V, ∃ hu : u ∈ S, G.Adj u v ∧
      (G.induce (S : Set V)).dist ⟨S.max' hS, Finset.max'_mem S hS⟩ ⟨u, hu⟩ + 1 =
        (G.induce (S : Set V)).dist ⟨S.max' hS, Finset.max'_mem S hS⟩ ⟨v, hv⟩ := by
  obtain ⟨w, hwl⟩ := hconn.exists_walk_length_eq_dist ⟨v, hv⟩ ⟨S.max' hS, Finset.max'_mem S hS⟩
  obtain ⟨⟨u, hu⟩, hadj, q, hq⟩ := Walk.exists_eq_cons_of_ne
    (fun h ↦ hvr (congrArg Subtype.val h) :
      (⟨v, hv⟩ : (S : Set V)) ≠ ⟨S.max' hS, Finset.max'_mem S hS⟩) w
  have hlen : q.length + 1 = (G.induce (S : Set V)).dist
      ⟨S.max' hS, Finset.max'_mem S hS⟩ ⟨v, hv⟩ := by simpa [hq, dist_comm] using hwl
  have hle1 : (G.induce (S : Set V)).dist ⟨S.max' hS, Finset.max'_mem S hS⟩ ⟨u, hu⟩ ≤
      q.length := by rw [dist_comm]; exact dist_le q
  have := hconn.dist_triangle (u := ⟨S.max' hS, Finset.max'_mem S hS⟩) (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)
  have := (dist_eq_one_iff_adj (G := G.induce (S : Set V))).mpr hadj.symm
  exact ⟨u, hu, hadj.symm, by omega⟩

private noncomputable def bfsParent [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected) (v : V) (hv : v ∈ S)
    (hvr : v ≠ S.max' hS) : V := Classical.choose (exists_bfsParent S hS hconn v hv hvr)

private noncomputable def bfsArc [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected) (u v : V) : ℝ :=
  if hv : v ∈ S then if hvr : v ≠ S.max' hS then
    if u = bfsParent G S hS hconn v hv hvr then 1 else 0 else 0 else 0

private noncomputable def bfsLabel [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) (v : V) : ℝ :=
  if hv : v ∈ S then
    ((G.induce (S : Set V)).dist ⟨S.max' hS, Finset.max'_mem S hS⟩ ⟨v, hv⟩ : ℝ) else 0

private lemma bfs_arborescence_spec [Fintype V] [LinearOrder V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected) :
    (∀ v, 0 ≤ bfsLabel G S hS v) ∧ bfsLabel G S hS (S.max' hS) = 0 ∧
    (∀ v ∉ S, bfsLabel G S hS v = 0) ∧ (∀ v ∈ S, v ≠ S.max' hS → 1 ≤ bfsLabel G S hS v) ∧
    (∀ v, bfsLabel G S hS v + 1 ≤ Fintype.card V) ∧
    (∀ u v, bfsArc G S hS hconn u v = 0 ∨ bfsArc G S hS hconn u v = 1) ∧
    (∀ i j, bfsLabel G S hS i + 1 ≤
      bfsLabel G S hS j + (Fintype.card V : ℝ) * (1 - bfsArc G S hS hconn i j)) ∧
    (∀ i j, bfsArc G S hS hconn i j + bfsArc G S hS hconn j i ≤
      mtzIndicator S i * mtzIndicator S j) ∧
    (∀ k, inArcSum G (bfsArc G S hS hconn) k = if k ∈ S ∧ k ≠ S.max' hS then 1 else 0) := by
  classical
  have hspec : ∀ v hv hvr, ∃ hu : bfsParent G S hS hconn v hv hvr ∈ S,
      G.Adj (bfsParent G S hS hconn v hv hvr) v ∧
      (G.induce (S : Set V)).dist ⟨S.max' hS, Finset.max'_mem S hS⟩
          ⟨bfsParent G S hS hconn v hv hvr, hu⟩ + 1 =
        (G.induce (S : Set V)).dist ⟨S.max' hS, Finset.max'_mem S hS⟩ ⟨v, hv⟩ :=
    fun v hv hvr ↦ Classical.choose_spec (exists_bfsParent S hS hconn v hv hvr)
  have hℓ0 : ∀ v, 0 ≤ bfsLabel G S hS v := fun v ↦ by
    unfold bfsLabel; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  have hℓcard : ∀ v, bfsLabel G S hS v + 1 ≤ Fintype.card V := fun v ↦ by
    unfold bfsLabel; split_ifs with hv
    · obtain ⟨p, hp, hl⟩ := hconn.exists_path_of_dist ⟨S.max' hS, Finset.max'_mem S hS⟩ ⟨v, hv⟩
      have hsup : p.support.length ≤ Fintype.card (S : Set V) := hp.support_nodup.length_le_card
      have hle := Fintype.card_le_of_injective (α := (S : Set V)) Subtype.val Subtype.val_injective
      exact_mod_cast (show _ + 1 ≤ Fintype.card V by rw [← hl, ← Walk.length_support]; omega)
    · have : (1 : ℝ) ≤ Fintype.card V := by
        exact_mod_cast Nat.succ_le_of_lt ((Finset.card_pos.2 hS).trans_le (Finset.card_le_univ S))
      linarith
  have ht01 : ∀ u v, bfsArc G S hS hconn u v = 0 ∨ bfsArc G S hS hconn u v = 1 :=
    fun u v ↦ by unfold bfsArc; split_ifs <;> simp
  have ht1 : ∀ u v, bfsArc G S hS hconn u v = 1 →
      u ∈ S ∧ v ∈ S ∧ v ≠ S.max' hS ∧ G.Adj u v ∧ bfsLabel G S hS u + 1 = bfsLabel G S hS v := by
    intro u v huv; unfold bfsArc at huv; split_ifs at huv with hv hvr heq
    · subst heq; obtain ⟨hu, hadj, hd⟩ := hspec v hv hvr
      refine ⟨hu, hv, hvr, hadj, ?_⟩; unfold bfsLabel; simp only [hu, hv, ↓reduceDIte]
      exact_mod_cast hd
    all_goals norm_num at huv
  refine ⟨hℓ0, by unfold bfsLabel; simp [Finset.max'_mem S hS, dist_self],
    fun v hv ↦ by unfold bfsLabel; simp [hv], fun v hv hvr ↦ ?_, hℓcard, ht01, fun i j ↦ ?_,
    fun i j ↦ ?_, fun k ↦ ?_⟩
  · have hp := hconn.pos_dist_of_ne (u := ⟨S.max' hS, Finset.max'_mem S hS⟩) (v := ⟨v, hv⟩)
      fun h ↦ hvr (congrArg Subtype.val h).symm
    unfold bfsLabel; simp only [hv, ↓reduceDIte]; exact_mod_cast hp
  · rcases ht01 i j with h0 | h1
    · rw [h0]; linarith [hℓcard i, hℓ0 j]
    · obtain ⟨_, _, _, _, hs⟩ := ht1 i j h1; rw [h1]; linarith
  · rcases ht01 i j with hi0 | hi1 <;> rcases ht01 j i with hj0 | hj1
    · rw [hi0, hj0]; linarith [(prod_clique_bounds i j (S := S)).2.2.2]
    · obtain ⟨hjS, hiS, _⟩ := ht1 j i hj1
      rw [hi0, hj1, mtzIndicator_of_mem hiS, mtzIndicator_of_mem hjS]; norm_num
    · obtain ⟨hiS, hjS, _⟩ := ht1 i j hi1
      rw [hi1, hj0, mtzIndicator_of_mem hiS, mtzIndicator_of_mem hjS]; norm_num
    · obtain ⟨_, _, _, _, ha⟩ := ht1 i j hi1; obtain ⟨_, _, _, _, hb⟩ := ht1 j i hj1; linarith
  · rw [inArcSum_def]; split_ifs with hk
    · let p := bfsParent G S hS hconn k hk.1 hk.2; obtain ⟨_, hadj, _⟩ := hspec k hk.1 hk.2
      rw [Finset.sum_filter, Finset.sum_eq_single p]
      · simp only [(G.toDigraph_adj p k).2 hadj, ↓reduceIte]; unfold bfsArc; simp [hk.1, hk.2, p]
      · intro i _ hne; split_ifs <;> [unfold bfsArc; rfl]; simp [hk.1, hk.2, p, hne]
      · exact fun hn ↦ absurd (Finset.mem_univ p) hn
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      unfold bfsArc; rw [not_and_or, not_ne_iff] at hk
      rcases hk with hn | rfl <;> [simp [hn]; simp]

private lemma connected_of_mtz_descent [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {S : Finset V} {z t : V → V → ℝ} {ℓ : V → ℝ}
    (hf11 : ∀ i j, i < j → z i j ≤ mtzIndicator S i)
    (hf12 : ∀ i j, i < j → z i j ≤ mtzIndicator S j)
    (hf31 : ∀ i j, G.toDigraph.Adj i j → ℓ i + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t i j))
    (hf32 : ∀ i j, G.toDigraph.Adj i j → i < j → t i j + t j i ≤ z i j)
    (ht : ∀ i j, G.toDigraph.Adj i j → t i j = 0 ∨ t i j = 1)
    {r : V} (hr : r ∈ S) (hstep : ∀ v ∈ S, v ≠ r → 0 < inArcSum G t v) :
    (G.induce (S : Set V)).Connected := by
  classical
  let G_S := G.induce (S : Set V); let rSub : (S : Set V) := ⟨r, hr⟩
  have hreach : ∀ v : V, ∀ hv : v ∈ S, G_S.Reachable rSub ⟨v, hv⟩ := by
    by_contra hnot; push Not at hnot
    obtain ⟨v₀, hv₀b, hv₀min⟩ := Finset.exists_min_image
      (S.filter fun v ↦ ∃ hv : v ∈ S, ¬ G_S.Reachable rSub ⟨v, hv⟩) ℓ
      (by obtain ⟨v, hv, hnr⟩ := hnot; exact ⟨v, Finset.mem_filter.2 ⟨hv, hv, hnr⟩⟩)
    have hv₀S := (Finset.mem_filter.1 hv₀b).1
    obtain ⟨_, hnr₀⟩ := (Finset.mem_filter.1 hv₀b).2
    have hne_r : v₀ ≠ r := by rintro rfl; exact hnr₀ (Reachable.refl _)
    obtain ⟨u, hadj, htu_pos⟩ : ∃ u, G.toDigraph.Adj u v₀ ∧ 0 < t u v₀ := by
      have hpos := hstep v₀ hv₀S hne_r; rw [inArcSum_def] at hpos; by_contra hno; push Not at hno
      linarith [Finset.sum_nonpos (s := Finset.univ.filter fun i ↦ G.toDigraph.Adj i v₀)
        fun i hi ↦ hno i (Finset.mem_filter.1 hi).2]
    have htu1 : t u v₀ = 1 := (ht u v₀ hadj).resolve_left (ne_of_gt htu_pos)
    have huS : u ∈ S := mtzIndicator_eq_one_iff.1 <| by
      have hG := (G.toDigraph_adj u v₀).1 hadj; have h' := (G.toDigraph_adj v₀ u).2 hG.symm
      have h0 : 0 ≤ t v₀ u := by rcases ht v₀ u h' with h | h <;> linarith
      rcases lt_or_gt_of_ne hG.ne with hlt | hgt
      · have := hf32 u v₀ hadj hlt; have := hf11 u v₀ hlt
        rcases mtzIndicator_zero_or_one S u with h | h <;> linarith
      · have := hf32 v₀ u h' hgt; have := hf12 v₀ u hgt
        rcases mtzIndicator_zero_or_one S u with h | h <;> linarith
    have hℓ_lt : ℓ u < ℓ v₀ := by have := hf31 u v₀ hadj; rw [htu1] at this; linarith
    exact not_le_of_gt hℓ_lt (hv₀min u (Finset.mem_filter.2 ⟨huS, huS, fun hru ↦
      hnr₀ (hru.trans (SimpleGraph.Adj.reachable ((G.toDigraph_adj u v₀).1 hadj)))⟩))
  have : Nonempty (S : Set V) := ⟨rSub⟩
  exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ (hreach a ha).symm.trans (hreach b hb)⟩

end CliqueAndBFSHelpers

section MTZFormulation
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Objective of `(F_{MTZ})` and `(F^0_{MTZ})`:
`∑ i, ∑ j with i < j, c i j * z i j - ∑ i, γ i * x i`. -/
def mtzObj (c : V → V → ℝ) (γ : V → ℝ) (x : V → ℝ) (z : V → V → ℝ) : ℝ :=
  (∑ i : V, ∑ j : V with i < j, c i j * z i j) - ∑ i : V, γ i * x i
/-- Definitional unfolding of `mtzObj`. -/
theorem mtzObj_def (c : V → V → ℝ) (γ : V → ℝ) (x : V → ℝ) (z : V → V → ℝ) :
    mtzObj c γ x z = (∑ i : V, ∑ j : V with i < j, c i j * z i j) - ∑ i : V, γ i * x i := by
  rw [mtzObj]
/-- `mtzObj` vanishes on the zero `(x, z)` assignment. -/
@[simp, grind =] theorem mtzObj_zero (c : V → V → ℝ) (γ : V → ℝ) : mtzObj c γ 0 0 = 0 := by
  simp [mtzObj_def]

private lemma mtzObj_eq_mgcscObj_of_clique (c : V → V → ℝ) (γ : V → ℝ)
    {x : V → ℝ} {z : V → V → ℝ}
    (hf11 : ∀ i j, i < j → z i j ≤ x i) (hf12 : ∀ i j, i < j → z i j ≤ x j)
    (hf13 : ∀ i j, i < j → x i + x j - 1 ≤ z i j) (hz : ∀ i j, i < j → 0 ≤ z i j)
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    mtzObj c γ x z = mgcscObj c γ (Finset.univ.filter fun i ↦ x i = 1) := by
  let S := Finset.univ.filter fun i ↦ x i = 1
  have sum_ite : ∀ (T : Finset V) (f : V → ℝ),
      (∑ i ∈ T, f i) = ∑ i : V, if i ∈ T then f i else 0 :=
    fun T f ↦ by simp [Finset.sum_ite_mem]
  have hxS : ∀ i, x i = if i ∈ S then 1 else 0 := fun i ↦ by
    by_cases hi : x i = 1 <;> [simp [S, hi]; simp [S, (hx i).resolve_right hi]]
  have h1 : (∑ i : V, ∑ j : V with i < j, c i j * z i j) = clusterCost c S := by
    rw [clusterCost_def, sum_ite S]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]; split_ifs with hi
    · rw [sum_ite (S.filter (i < ·))]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · rw [z_eq_mul_of_clique hf11 hf12 hf13 hz hx hij, hxS i, hxS j]
        by_cases hj : j ∈ S <;> simp [hij, hi, hj]
      · simp [hij]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hij : i < j
      · rw [z_eq_mul_of_clique hf11 hf12 hf13 hz hx hij, hxS i]; simp [hi, hij]
      · simp [hij]
  have h2 : (∑ i : V, γ i * x i) = ∑ i ∈ S, γ i := by
    rw [sum_ite S]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hxS i]; by_cases hi : i ∈ S <;> simp [hi]
  rw [mtzObj_def, mgcscObj_def, h1, h2]

/-- Feasibility predicate for `(F_{MTZ})` (Section 3.2): `\eqref{f1:1}`--`\eqref{f1:3}`,
`\eqref{f3:1}`, `\eqref{f3:2}`, `\eqref{f4:1}`, `\eqref{z_dom}`, `\eqref{x_dom}`, `\eqref{f3:7}`,
and `\eqref{f3:10}`. -/
def IsMTZSol (G : SimpleGraph V) (x : V → ℝ) (z t : V → V → ℝ) (ℓ : V → ℝ) : Prop :=
  (∀ i j, i < j → z i j ≤ x i) ∧ (∀ i j, i < j → z i j ≤ x j) ∧
  (∀ i j, i < j → x i + x j - 1 ≤ z i j) ∧
  (∀ i j, G.toDigraph.Adj i j → ℓ i + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t i j)) ∧
  (∀ i j, G.toDigraph.Adj i j → i < j → t i j + t j i ≤ z i j) ∧
  (∀ k j, k < j → x j + x k - 1 ≤ inArcSum G t k) ∧ (∀ i j, i < j → 0 ≤ z i j) ∧
  (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i j, G.toDigraph.Adj i j → t i j = 0 ∨ t i j = 1)
/-- Definitional unfolding of `IsMTZSol`. -/
theorem isMTZSol_def (G : SimpleGraph V) (x : V → ℝ) (z t : V → V → ℝ) (ℓ : V → ℝ) :
    IsMTZSol G x z t ℓ =
      ((∀ i j, i < j → z i j ≤ x i) ∧ (∀ i j, i < j → z i j ≤ x j) ∧
      (∀ i j, i < j → x i + x j - 1 ≤ z i j) ∧
      (∀ i j, G.toDigraph.Adj i j → ℓ i + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t i j)) ∧
      (∀ i j, G.toDigraph.Adj i j → i < j → t i j + t j i ≤ z i j) ∧
      (∀ k j, k < j → x j + x k - 1 ≤ inArcSum G t k) ∧ (∀ i j, i < j → 0 ≤ z i j) ∧
      (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i j, G.toDigraph.Adj i j → t i j = 0 ∨ t i j = 1)) := by
  rw [IsMTZSol]
/-- Logical characterization of `IsMTZSol`. -/
@[simp, grind =] theorem isMTZSol_iff (G : SimpleGraph V) (x : V → ℝ)
    (z t : V → V → ℝ) (ℓ : V → ℝ) :
    IsMTZSol G x z t ℓ ↔
      (∀ i j, i < j → z i j ≤ x i) ∧ (∀ i j, i < j → z i j ≤ x j) ∧
      (∀ i j, i < j → x i + x j - 1 ≤ z i j) ∧
      (∀ i j, G.toDigraph.Adj i j → ℓ i + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t i j)) ∧
      (∀ i j, G.toDigraph.Adj i j → i < j → t i j + t j i ≤ z i j) ∧
      (∀ k j, k < j → x j + x k - 1 ≤ inArcSum G t k) ∧ (∀ i j, i < j → 0 ≤ z i j) ∧
      (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i j, G.toDigraph.Adj i j → t i j = 0 ∨ t i j = 1) := by
  rw [isMTZSol_def]

/-- For any `(F_{MTZ})` solution, `mtzObj` equals `mgcscObj` on `{i | x i = 1}`. -/
theorem IsMTZSol.mtzObj_eq_mgcscObj {G : SimpleGraph V} {x : V → ℝ} {z t : V → V → ℝ}
    {ℓ : V → ℝ} (h : IsMTZSol G x z t ℓ) (c : V → V → ℝ) (γ : V → ℝ) :
    mtzObj c γ x z = mgcscObj c γ (Finset.univ.filter fun i ↦ x i = 1) := by
  obtain ⟨h1, h2, h3, _, _, _, hz, hx, _⟩ := (isMTZSol_iff G x z t ℓ).1 h
  exact mtzObj_eq_mgcscObj_of_clique c γ h1 h2 h3 hz hx
/-- For any `(F_{MTZ})` solution on `mtzIndicator S`, `mtzObj = mgcscObj`. -/
theorem mtzObj_eq_mgcscObj_of_isMTZSol {G : SimpleGraph V} {S : Finset V} {z t : V → V → ℝ}
    {ℓ : V → ℝ} (h : IsMTZSol G (mtzIndicator S) z t ℓ) (c : V → V → ℝ) (γ : V → ℝ) :
    mtzObj c γ (mtzIndicator S) z = mgcscObj c γ S := by
  rw [h.mtzObj_eq_mgcscObj c γ,
    show (Finset.univ.filter fun i ↦ mtzIndicator S i = 1) = S by
      ext; simp [mtzIndicator_eq_one_iff]]

/-- Appendix B.2 valid inequalities `\eqref{f4:4}`--`\eqref{f4:7}` for `(F_{MTZ})`. -/
def SatisfiesMTZValidIneqs (G : SimpleGraph V) (x : V → ℝ) (z t : V → V → ℝ)
    (ℓ : V → ℝ) : Prop :=
  (∀ j, inArcSum G t j ≤ x j) ∧ (∀ j, inArcSum G t j ≤ ∑ k with j < k, z j k) ∧
  (∀ j, ℓ j ≤ ((Fintype.card V : ℝ) - 1) * inArcSum G t j) ∧ (∀ i, inArcSum G t i ≤ ℓ i)
/-- Definitional unfolding of `SatisfiesMTZValidIneqs`. -/
theorem satisfiesMTZValidIneqs_def (G : SimpleGraph V) (x : V → ℝ) (z t : V → V → ℝ)
    (ℓ : V → ℝ) :
    SatisfiesMTZValidIneqs G x z t ℓ =
      ((∀ j, inArcSum G t j ≤ x j) ∧ (∀ j, inArcSum G t j ≤ ∑ k with j < k, z j k) ∧
      (∀ j, ℓ j ≤ ((Fintype.card V : ℝ) - 1) * inArcSum G t j) ∧
      (∀ i, inArcSum G t i ≤ ℓ i)) := by
  rw [SatisfiesMTZValidIneqs]
/-- Logical characterization of `SatisfiesMTZValidIneqs`. -/
@[simp, grind =] theorem satisfiesMTZValidIneqs_iff (G : SimpleGraph V) (x : V → ℝ)
    (z t : V → V → ℝ) (ℓ : V → ℝ) :
    SatisfiesMTZValidIneqs G x z t ℓ ↔
      (∀ j, inArcSum G t j ≤ x j) ∧ (∀ j, inArcSum G t j ≤ ∑ k with j < k, z j k) ∧
      (∀ j, ℓ j ≤ ((Fintype.card V : ℝ) - 1) * inArcSum G t j) ∧
      (∀ i, inArcSum G t i ≤ ℓ i) := by rw [satisfiesMTZValidIneqs_def]

/-- Zero is feasible for `(F_{MTZ})` and Appendix B.2 valid inequalities (`S = ∅`). -/
theorem isMTZSol_and_validIneqs_zero (G : SimpleGraph V) :
    IsMTZSol G 0 0 0 0 ∧ SatisfiesMTZValidIneqs G 0 0 0 0 := by
  exact ⟨(isMTZSol_iff G 0 0 0 0).2 ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
      fun _ _ _ ↦ by norm_num,
      fun i _ _ ↦ by have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩; simp [h1],
      fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ le_rfl,
      fun _ ↦ .inl rfl, fun _ _ _ ↦ .inl rfl⟩,
    (satisfiesMTZValidIneqs_iff G 0 0 0 0).2 ⟨fun _ ↦ by simp, fun _ ↦ by simp,
      fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- Soundness of `(F_{MTZ})`: for nonempty `S`, any feasible solution forces connectedness. -/
theorem connected_of_isMTZSol {G : SimpleGraph V} {S : Finset V} {z t : V → V → ℝ} {ℓ : V → ℝ}
    (hS : S.Nonempty) (h : IsMTZSol G (mtzIndicator S) z t ℓ) :
    (G.induce (S : Set V)).Connected := by
  obtain ⟨hf11, hf12, _, hf31, hf32, hf41, _, _, ht⟩ :=
    (isMTZSol_iff G (mtzIndicator S) z t ℓ).1 h
  refine connected_of_mtz_descent hf11 hf12 hf31 hf32 ht (Finset.max'_mem S hS) fun v hv hvr ↦ ?_
  have h41 := hf41 v (S.max' hS) (lt_of_le_of_ne (Finset.le_max' S v hv) hvr)
  rw [mtzIndicator_of_mem (Finset.max'_mem S hS), mtzIndicator_of_mem hv] at h41; linarith

/-- Completeness of `(F_{MTZ})` and Appendix B.2 valid inequalities via BFS from `r = max S`. -/
theorem exists_isMTZSol_and_validIneqs_of_connected {G : SimpleGraph V} {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) :
    ∃ z t ℓ, IsMTZSol G (mtzIndicator S) z t ℓ ∧
      SatisfiesMTZValidIneqs G (mtzIndicator S) z t ℓ := by
  obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty; have hS : S.Nonempty := ⟨v₀, hv₀⟩
  let z : V → V → ℝ := fun i j ↦ mtzIndicator S i * mtzIndicator S j
  let t := bfsArc G S hS hconn; let ℓ := bfsLabel G S hS
  obtain ⟨hℓ0, hℓmax, hℓnot, hℓ1, hℓcard, ht01, hstep, hanti, hsum⟩ :=
    bfs_arborescence_spec hS hconn
  refine ⟨z, t, ℓ, (isMTZSol_iff G _ z t ℓ).2
      ⟨fun i j _ ↦ (prod_clique_bounds i j).1, fun i j _ ↦ (prod_clique_bounds i j).2.1,
       fun i j _ ↦ (prod_clique_bounds i j).2.2.1, fun i j _ ↦ hstep i j,
       fun i j _ _ ↦ hanti i j, ?_, fun i j _ ↦ (prod_clique_bounds i j).2.2.2,
       mtzIndicator_zero_or_one S, fun i j _ ↦ ht01 i j⟩,
    (satisfiesMTZValidIneqs_iff G _ z t ℓ).2 ⟨?_, ?_, ?_, ?_⟩⟩
  · intro k j hkj; rw [hsum k]; by_cases hk : k ∈ S <;> by_cases hj : j ∈ S
    · simp [hk, hj, ne_of_lt (lt_of_lt_of_le hkj (Finset.le_max' S j hj))]
    all_goals split_ifs <;> simp [hk, hj]
  · intro j; rw [hsum j]; split_ifs with hj
    · rw [mtzIndicator_of_mem hj.1]
    · by_cases hjS : j ∈ S <;> simp [hjS]
  · intro j; rw [hsum j]; split_ifs with hj
    · have hle := Finset.single_le_sum (f := fun k ↦ z j k)
        (fun k _ ↦ (prod_clique_bounds j k).2.2.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          lt_of_le_of_ne (Finset.le_max' S j hj.1) hj.2⟩ :
            S.max' hS ∈ Finset.univ.filter fun k : V ↦ j < k)
      have hz1 : z j (S.max' hS) = 1 := by simp [z, hj.1, Finset.max'_mem S hS]
      linarith
    · exact Finset.sum_nonneg fun k _ ↦ (prod_clique_bounds j k).2.2.2
  · intro j; rw [hsum j]; split_ifs with hj
    · linarith [hℓcard j]
    · rw [not_and_or, not_ne_iff] at hj; rcases hj with hn | rfl <;>
        [linarith [hℓnot j hn]; linarith [hℓmax]]
  · intro i; rw [hsum i]; split_ifs with hi <;> [exact hℓ1 i hi.1 hi.2; exact hℓ0 i]

/-- Exact feasibility equivalence for `(F_{MTZ})` with Appendix B.2 valid inequalities. -/
theorem connected_induce_iff_exists_isMTZSol_and_validIneqs (G : SimpleGraph V) {S : Finset V}
    (hS : S.Nonempty) :
    (G.induce (S : Set V)).Connected ↔
      ∃ z t ℓ, IsMTZSol G (mtzIndicator S) z t ℓ ∧
        SatisfiesMTZValidIneqs G (mtzIndicator S) z t ℓ :=
  ⟨exists_isMTZSol_and_validIneqs_of_connected, fun ⟨_, _, _, h, _⟩ ↦ connected_of_isMTZSol hS h⟩

/-- Exact feasibility equivalence for `(F_{MTZ})` alone on nonempty subsets `S : Finset V`. -/
theorem connected_induce_iff_exists_isMTZSol (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) :
    (G.induce (S : Set V)).Connected ↔ ∃ z t ℓ, IsMTZSol G (mtzIndicator S) z t ℓ :=
  ⟨fun h ↦ let ⟨z, t, ℓ, hm, _⟩ := exists_isMTZSol_and_validIneqs_of_connected h; ⟨z, t, ℓ, hm⟩,
    fun ⟨_, _, _, hm⟩ ↦ connected_of_isMTZSol hS hm⟩

/-- Optimality predicate for `(F_{MTZ})` over nonempty cluster indicators (`∃ i, x i = 1`). -/
def IsMTZOptimal (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ) (x : V → ℝ)
    (z t : V → V → ℝ) (ℓ : V → ℝ) : Prop :=
  IsMTZSol G x z t ℓ ∧ (∃ i : V, x i = 1) ∧
    ∀ x' z' t' ℓ', IsMTZSol G x' z' t' ℓ' → (∃ i : V, x' i = 1) →
      mtzObj c γ x z ≤ mtzObj c γ x' z'
/-- Definitional unfolding of `IsMTZOptimal`. -/
theorem isMTZOptimal_def (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ) (x : V → ℝ)
    (z t : V → V → ℝ) (ℓ : V → ℝ) :
    IsMTZOptimal G c γ x z t ℓ =
      (IsMTZSol G x z t ℓ ∧ (∃ i : V, x i = 1) ∧
        ∀ x' z' t' ℓ', IsMTZSol G x' z' t' ℓ' → (∃ i : V, x' i = 1) →
          mtzObj c γ x z ≤ mtzObj c γ x' z') := by rw [IsMTZOptimal]
/-- Logical characterization of `IsMTZOptimal`. -/
@[simp, grind =] theorem isMTZOptimal_iff (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ)
    (x : V → ℝ) (z t : V → V → ℝ) (ℓ : V → ℝ) :
    IsMTZOptimal G c γ x z t ℓ ↔
      IsMTZSol G x z t ℓ ∧ (∃ i : V, x i = 1) ∧
        ∀ x' z' t' ℓ', IsMTZSol G x' z' t' ℓ' → (∃ i : V, x' i = 1) →
          mtzObj c γ x z ≤ mtzObj c γ x' z' := by rw [isMTZOptimal_def]

/-- Exact `MGCSC` optimality equivalence for `(F_{MTZ})`. -/
theorem isMGCSCOptimal_iff_exists_isMTZOptimal (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ)
    (S : Finset V) :
    IsMGCSCOptimal G c γ S ↔ ∃ z t ℓ, IsMTZOptimal G c γ (mtzIndicator S) z t ℓ := by
  rw [isMGCSCOptimal_iff]; constructor
  · rintro ⟨hconn, hmin⟩; obtain ⟨⟨r, hr⟩⟩ := hconn.nonempty
    obtain ⟨z, t, ℓ, hmtz, _⟩ := exists_isMTZSol_and_validIneqs_of_connected hconn
    refine ⟨z, t, ℓ, (isMTZOptimal_iff G c γ _ z t ℓ).2
      ⟨hmtz, ⟨r, mtzIndicator_of_mem hr⟩, fun x' z' t' ℓ' hmtz' ⟨i₀, hi₀⟩ ↦ ?_⟩⟩
    have hx'T := eq_mtzIndicator_filter ((isMTZSol_iff G x' z' t' ℓ').1 hmtz').2.2.2.2.2.2.2.1
    rw [hx'T] at hmtz'; rw [mtzObj_eq_mgcscObj_of_isMTZSol hmtz c γ, hx'T,
      mtzObj_eq_mgcscObj_of_isMTZSol hmtz' c γ]
    exact hmin _ (connected_of_isMTZSol ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩ hmtz')
  · rintro ⟨z, t, ℓ, hopt⟩
    obtain ⟨hmtz, ⟨i₀, hi₀⟩, hmin⟩ := (isMTZOptimal_iff G c γ _ z t ℓ).1 hopt
    refine ⟨connected_of_isMTZSol ⟨i₀, mtzIndicator_eq_one_iff.1 hi₀⟩ hmtz, fun T hT ↦ ?_⟩
    obtain ⟨⟨r, hr⟩⟩ := hT.nonempty
    obtain ⟨z', t', ℓ', hmtz', _⟩ := exists_isMTZSol_and_validIneqs_of_connected hT
    have hle := hmin (mtzIndicator T) z' t' ℓ' hmtz' ⟨r, mtzIndicator_of_mem hr⟩
    rwa [mtzObj_eq_mgcscObj_of_isMTZSol hmtz c γ,
      mtzObj_eq_mgcscObj_of_isMTZSol hmtz' c γ] at hle

/-- Unconstrained pricing query equivalence for `(F_{MTZ})` (Section 3): a feasible `(F_{MTZ})`
solution with `mtzObj c γ x z < 0` exists iff some connected cluster in `connectedClusters G`
has strictly negative `mgcscObj` (since `x = 0` yields `mtzObj = 0`). -/
theorem exists_isMTZSol_mtzObj_neg_iff (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ) :
    (∃ x z t ℓ, IsMTZSol G x z t ℓ ∧ mtzObj c γ x z < 0) ↔
      ∃ S ∈ connectedClusters G, mgcscObj c γ S < 0 := by
  classical
  constructor
  · rintro ⟨x, z, t, ℓ, hmtz, hneg⟩
    rw [hmtz.mtzObj_eq_mgcscObj c γ] at hneg
    set S := Finset.univ.filter fun i : V ↦ x i = 1
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro heq; rw [heq, mgcscObj_empty] at hneg; exact lt_irrefl 0 hneg
    have hxS := eq_mtzIndicator_filter ((isMTZSol_iff G x z t ℓ).1 hmtz).2.2.2.2.2.2.2.1
    rw [hxS] at hmtz
    exact ⟨S, (mem_connectedClusters_iff G S).2 (connected_of_isMTZSol hSne hmtz), hneg⟩
  · rintro ⟨S, hS, hneg⟩
    obtain ⟨z, t, ℓ, hmtz, _⟩ := exists_isMTZSol_and_validIneqs_of_connected
      ((mem_connectedClusters_iff G S).1 hS)
    refine ⟨mtzIndicator S, z, t, ℓ, hmtz, ?_⟩
    rwa [mtzObj_eq_mgcscObj_of_isMTZSol hmtz c γ]

end MTZFormulation

section AuxMTZFormulation
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Feasibility predicate for `(F^0_{MTZ})` (Appendix A.2): `\eqref{f1:1}`--`\eqref{f1:3}`,
`\eqref{f3:1}` (including `(0, j)`), `\eqref{f3:2}`, `\eqref{f3:3}`, `\eqref{f3:4}`,
`\eqref{z_dom}`, `\eqref{x_dom}`, `\eqref{f3:7}`, `\eqref{f3:10}`. -/
def IsAuxMTZSol (G : SimpleGraph V) (x : V → ℝ) (z : V → V → ℝ) (t0 : V → ℝ) (t : V → V → ℝ)
    (ℓ0 : ℝ) (ℓ : V → ℝ) : Prop :=
  (∀ i j, i < j → z i j ≤ x i) ∧ (∀ i j, i < j → z i j ≤ x j) ∧
  (∀ i j, i < j → x i + x j - 1 ≤ z i j) ∧
  (∀ j, ℓ0 + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t0 j)) ∧
  (∀ i j, G.toDigraph.Adj i j → ℓ i + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t i j)) ∧
  (∀ i j, G.toDigraph.Adj i j → i < j → t i j + t j i ≤ z i j) ∧
  (∀ j, t0 j + inArcSum G t j = x j) ∧ (∑ j : V, t0 j = 1) ∧ (∀ i j, i < j → 0 ≤ z i j) ∧
  (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ j, t0 j = 0 ∨ t0 j = 1) ∧
  (∀ i j, G.toDigraph.Adj i j → t i j = 0 ∨ t i j = 1)
/-- Definitional unfolding of `IsAuxMTZSol`. -/
theorem isAuxMTZSol_def (G : SimpleGraph V) (x : V → ℝ) (z : V → V → ℝ) (t0 : V → ℝ)
    (t : V → V → ℝ) (ℓ0 : ℝ) (ℓ : V → ℝ) :
    IsAuxMTZSol G x z t0 t ℓ0 ℓ =
      ((∀ i j, i < j → z i j ≤ x i) ∧ (∀ i j, i < j → z i j ≤ x j) ∧
      (∀ i j, i < j → x i + x j - 1 ≤ z i j) ∧
      (∀ j, ℓ0 + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t0 j)) ∧
      (∀ i j, G.toDigraph.Adj i j → ℓ i + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t i j)) ∧
      (∀ i j, G.toDigraph.Adj i j → i < j → t i j + t j i ≤ z i j) ∧
      (∀ j, t0 j + inArcSum G t j = x j) ∧ (∑ j : V, t0 j = 1) ∧ (∀ i j, i < j → 0 ≤ z i j) ∧
      (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ j, t0 j = 0 ∨ t0 j = 1) ∧
      (∀ i j, G.toDigraph.Adj i j → t i j = 0 ∨ t i j = 1)) := by
  rw [IsAuxMTZSol]
/-- Logical characterization of `IsAuxMTZSol`. -/
@[simp, grind =] theorem isAuxMTZSol_iff (G : SimpleGraph V) (x : V → ℝ)
    (z : V → V → ℝ) (t0 : V → ℝ) (t : V → V → ℝ) (ℓ0 : ℝ) (ℓ : V → ℝ) :
    IsAuxMTZSol G x z t0 t ℓ0 ℓ ↔
      (∀ i j, i < j → z i j ≤ x i) ∧ (∀ i j, i < j → z i j ≤ x j) ∧
      (∀ i j, i < j → x i + x j - 1 ≤ z i j) ∧
      (∀ j, ℓ0 + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t0 j)) ∧
      (∀ i j, G.toDigraph.Adj i j → ℓ i + 1 ≤ ℓ j + (Fintype.card V : ℝ) * (1 - t i j)) ∧
      (∀ i j, G.toDigraph.Adj i j → i < j → t i j + t j i ≤ z i j) ∧
      (∀ j, t0 j + inArcSum G t j = x j) ∧ (∑ j : V, t0 j = 1) ∧ (∀ i j, i < j → 0 ≤ z i j) ∧
      (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ j, t0 j = 0 ∨ t0 j = 1) ∧
      (∀ i j, G.toDigraph.Adj i j → t i j = 0 ∨ t i j = 1) := by rw [isAuxMTZSol_def]

/-- For any `(F^0_{MTZ})` solution, `mtzObj` equals `mgcscObj` on `{i | x i = 1}`. -/
theorem IsAuxMTZSol.mtzObj_eq_mgcscObj {G : SimpleGraph V} {x : V → ℝ}
    {z : V → V → ℝ} {t0 : V → ℝ} {t : V → V → ℝ} {ℓ0 : ℝ} {ℓ : V → ℝ}
    (h : IsAuxMTZSol G x z t0 t ℓ0 ℓ) (c : V → V → ℝ) (γ : V → ℝ) :
    mtzObj c γ x z = mgcscObj c γ (Finset.univ.filter fun i ↦ x i = 1) := by
  obtain ⟨h1, h2, h3, _, _, _, _, _, hz, hx, _, _⟩ := (isAuxMTZSol_iff G x z t0 t ℓ0 ℓ).1 h
  exact mtzObj_eq_mgcscObj_of_clique c γ h1 h2 h3 hz hx
/-- For any `(F^0_{MTZ})` solution on `mtzIndicator S`, `mtzObj = mgcscObj`. -/
theorem mtzObj_eq_mgcscObj_of_isAuxMTZSol {G : SimpleGraph V} {S : Finset V} {z : V → V → ℝ}
    {t0 : V → ℝ} {t : V → V → ℝ} {ℓ0 : ℝ} {ℓ : V → ℝ}
    (h : IsAuxMTZSol G (mtzIndicator S) z t0 t ℓ0 ℓ) (c : V → V → ℝ) (γ : V → ℝ) :
    mtzObj c γ (mtzIndicator S) z = mgcscObj c γ S := by
  rw [h.mtzObj_eq_mgcscObj c γ,
    show (Finset.univ.filter fun i ↦ mtzIndicator S i = 1) = S by
      ext; simp [mtzIndicator_eq_one_iff]]

private lemma exists_unique_root_of_aux_constraints {G : SimpleGraph V}
    {x : V → ℝ} {t0 : V → ℝ} {t : V → V → ℝ} (hf33 : ∀ j, t0 j + inArcSum G t j = x j)
    (hf34 : ∑ j : V, t0 j = 1) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (ht0 : ∀ j, t0 j = 0 ∨ t0 j = 1) (ht : ∀ i j, G.toDigraph.Adj i j → t i j = 0 ∨ t i j = 1) :
    ∃ r : V, t0 r = 1 ∧ x r = 1 ∧ ∀ j : V, j ≠ r → t0 j = 0 := by
  classical
  have hne0 : (∑ j : V, t0 j) ≠ 0 := by rw [hf34]; norm_num
  obtain ⟨r, -, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hr1 : t0 r = 1 := (ht0 r).resolve_left hrne
  have harc : 0 ≤ inArcSum G t r := by
    rw [inArcSum_def]; exact Finset.sum_nonneg fun i hi ↦ by
      rcases ht i r (Finset.mem_filter.1 hi).2 with h0 | h1 <;> linarith
  have hxr : x r = 1 := by have := hf33 r; rcases hx r with h0 | h1 <;> linarith
  refine ⟨r, hr1, hxr, fun j hjr ↦ by_contra fun hj0 ↦ ?_⟩
  have hle : ∑ u ∈ ({r, j} : Finset V), t0 u ≤ ∑ u : V, t0 u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ by
      rcases ht0 u with h0 | h1 <;> linarith
  rw [Finset.sum_pair hjr.symm, hr1, (ht0 j).resolve_left hj0, hf34] at hle; linarith

/-- Any `(F^0_{MTZ})` solution forces `S` to be nonempty (from `\eqref{f3:4}` and `\eqref{f3:3}`).
-/
theorem nonempty_of_isAuxMTZSol {G : SimpleGraph V} {S : Finset V} {z : V → V → ℝ} {t0 : V → ℝ}
    {t : V → V → ℝ} {ℓ0 : ℝ} {ℓ : V → ℝ}
    (h : IsAuxMTZSol G (mtzIndicator S) z t0 t ℓ0 ℓ) : S.Nonempty := by
  obtain ⟨_, _, _, _, _, _, hf33, hf34, _, hx, ht0, ht⟩ :=
    (isAuxMTZSol_iff G (mtzIndicator S) z t0 t ℓ0 ℓ).1 h
  obtain ⟨r, _, hxr, _⟩ := exists_unique_root_of_aux_constraints hf33 hf34 hx ht0 ht
  exact ⟨r, mtzIndicator_eq_one_iff.1 hxr⟩

/-- Soundness of `(F^0_{MTZ})`: forces `S.Nonempty` and connectedness of `G.induce S`. -/
theorem connected_of_isAuxMTZSol {G : SimpleGraph V} {S : Finset V} {z : V → V → ℝ} {t0 : V → ℝ}
    {t : V → V → ℝ} {ℓ0 : ℝ} {ℓ : V → ℝ}
    (h : IsAuxMTZSol G (mtzIndicator S) z t0 t ℓ0 ℓ) :
    S.Nonempty ∧ (G.induce (S : Set V)).Connected := by
  obtain ⟨hf11, hf12, _, _, hf31, hf32, hf33, hf34, _, hx, ht0, ht⟩ :=
    (isAuxMTZSol_iff G (mtzIndicator S) z t0 t ℓ0 ℓ).1 h
  obtain ⟨r, _, hxr, hother⟩ := exists_unique_root_of_aux_constraints hf33 hf34 hx ht0 ht
  have hr : r ∈ S := mtzIndicator_eq_one_iff.1 hxr
  refine ⟨⟨r, hr⟩, connected_of_mtz_descent hf11 hf12 hf31 hf32 ht hr fun v hv hvr ↦ ?_⟩
  have hsum := hf33 v; rw [hother v hvr, mtzIndicator_of_mem hv] at hsum; linarith

end AuxMTZFormulation

section AuxValidInequalityDefs
variable {V : Type*}

/-- Appendix B.3 label bounds `\eqref{f3:8}` (`x_i - t_{0i} \le \ell_i`) and `\eqref{f3:9}`
(`\ell_j \le (1 - t_{0j})(n - 1)`). -/
def SatisfiesAuxMTZLabelBounds [Fintype V] (x t0 ℓ : V → ℝ) : Prop :=
  (∀ i, x i - t0 i ≤ ℓ i) ∧ ∀ j, ℓ j ≤ (1 - t0 j) * ((Fintype.card V : ℝ) - 1)
/-- Definitional unfolding of `SatisfiesAuxMTZLabelBounds`. -/
theorem satisfiesAuxMTZLabelBounds_def [Fintype V] (x t0 ℓ : V → ℝ) :
    SatisfiesAuxMTZLabelBounds x t0 ℓ =
      ((∀ i, x i - t0 i ≤ ℓ i) ∧ ∀ j, ℓ j ≤ (1 - t0 j) * ((Fintype.card V : ℝ) - 1)) := by
  rw [SatisfiesAuxMTZLabelBounds]
/-- Logical characterization of `SatisfiesAuxMTZLabelBounds`. -/
@[simp, grind =] theorem satisfiesAuxMTZLabelBounds_iff [Fintype V] (x t0 ℓ : V → ℝ) :
    SatisfiesAuxMTZLabelBounds x t0 ℓ ↔
      (∀ i, x i - t0 i ≤ ℓ i) ∧ ∀ j, ℓ j ≤ (1 - t0 j) * ((Fintype.card V : ℝ) - 1) := by
  rw [satisfiesAuxMTZLabelBounds_def]

/-- Literal Appendix B.3 symmetry-breaking inequality `\eqref{f3:5}`:
`t_{0j} + z_{ij} \le x_j` for `(i, j) \in A` with `i < j`. -/
def SatisfiesLiteralAuxMTZSymBreak [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z : V → V → ℝ) (t0 : V → ℝ) : Prop :=
  ∀ i j, i < j → G.toDigraph.Adj i j → t0 j + z i j ≤ x j
/-- Definitional unfolding of `SatisfiesLiteralAuxMTZSymBreak`. -/
theorem satisfiesLiteralAuxMTZSymBreak_def [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z : V → V → ℝ) (t0 : V → ℝ) :
    SatisfiesLiteralAuxMTZSymBreak G x z t0 =
      ∀ i j, i < j → G.toDigraph.Adj i j → t0 j + z i j ≤ x j := by
  rw [SatisfiesLiteralAuxMTZSymBreak]
/-- Logical characterization of `SatisfiesLiteralAuxMTZSymBreak`. -/
@[simp, grind =] theorem satisfiesLiteralAuxMTZSymBreak_iff [LinearOrder V] (G : SimpleGraph V)
    (x : V → ℝ) (z : V → V → ℝ) (t0 : V → ℝ) :
    SatisfiesLiteralAuxMTZSymBreak G x z t0 ↔
      ∀ i j, i < j → G.toDigraph.Adj i j → t0 j + z i j ≤ x j := by
  rw [satisfiesLiteralAuxMTZSymBreak_def]

/-- Repaired Appendix B.3 symmetry-breaking inequality `\eqref{f3:5}`:
`t_{0i} + z_{ij} \le x_i` for all `i < j`, enforcing `r = max S` uniquely. -/
def SatisfiesRepairedAuxMTZSymBreak [LinearOrder V] (x : V → ℝ) (z : V → V → ℝ)
    (t0 : V → ℝ) : Prop := ∀ i j, i < j → t0 i + z i j ≤ x i
/-- Definitional unfolding of `SatisfiesRepairedAuxMTZSymBreak`. -/
theorem satisfiesRepairedAuxMTZSymBreak_def [LinearOrder V] (x : V → ℝ) (z : V → V → ℝ)
    (t0 : V → ℝ) :
    SatisfiesRepairedAuxMTZSymBreak x z t0 = ∀ i j, i < j → t0 i + z i j ≤ x i := by
  rw [SatisfiesRepairedAuxMTZSymBreak]
/-- Logical characterization of `SatisfiesRepairedAuxMTZSymBreak`. -/
@[simp, grind =] theorem satisfiesRepairedAuxMTZSymBreak_iff [LinearOrder V] (x : V → ℝ)
    (z : V → V → ℝ) (t0 : V → ℝ) :
    SatisfiesRepairedAuxMTZSymBreak x z t0 ↔ ∀ i j, i < j → t0 i + z i j ≤ x i := by
  rw [satisfiesRepairedAuxMTZSymBreak_def]

end AuxValidInequalityDefs

section AuxCompletenessAndOptimality
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Completeness of `(F^0_{MTZ})` with Appendix B.3 `\eqref{f3:8}`, `\eqref{f3:9}`, and
repaired `\eqref{f3:5}` on the BFS arborescence (`ℓ0 = -1`, `ℓ r = 0`, `ℓ v = dist r v`). -/
theorem exists_isAuxMTZSol_and_validIneqs_of_connected {G : SimpleGraph V} {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) :
    ∃ z t0 t ℓ0 ℓ,
      IsAuxMTZSol G (mtzIndicator S) z t0 t ℓ0 ℓ ∧
      SatisfiesAuxMTZLabelBounds (mtzIndicator S) t0 ℓ ∧
      SatisfiesRepairedAuxMTZSymBreak (mtzIndicator S) z t0 := by
  obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty; have hS : S.Nonempty := ⟨v₀, hv₀⟩
  let r := S.max' hS; have hr : r ∈ S := Finset.max'_mem S hS
  let z : V → V → ℝ := fun i j ↦ mtzIndicator S i * mtzIndicator S j
  let t0 : V → ℝ := fun j ↦ if j = r then 1 else 0
  let t := bfsArc G S hS hconn; let ℓ0 : ℝ := -1; let ℓ := bfsLabel G S hS
  obtain ⟨hℓ0, hℓr, _, hℓ1, hℓcard, ht01, hstep, hanti, hsum⟩ := bfs_arborescence_spec hS hconn
  refine ⟨z, t0, t, ℓ0, ℓ, (isAuxMTZSol_iff G _ z t0 t ℓ0 ℓ).2
      ⟨fun i j _ ↦ (prod_clique_bounds i j).1, fun i j _ ↦ (prod_clique_bounds i j).2.1,
       fun i j _ ↦ (prod_clique_bounds i j).2.2.1, ?_, fun i j _ ↦ hstep i j,
       fun i j _ _ ↦ hanti i j, ?_, by simp [t0],
       fun i j _ ↦ (prod_clique_bounds i j).2.2.2, mtzIndicator_zero_or_one S,
       fun j ↦ by by_cases hj : j = r <;> simp [t0, hj], fun i j _ ↦ ht01 i j⟩,
    (satisfiesAuxMTZLabelBounds_iff _ t0 ℓ).2 ⟨?_, ?_⟩,
    (satisfiesRepairedAuxMTZSymBreak_iff _ z t0).2 ?_⟩
  · intro j; by_cases hj : j = r
    · subst hj; simp [t0, ℓ0, ℓ, r, hℓr]
    · have := hℓ0 j; have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      simp [t0, hj, ℓ0]; linarith
  · intro j; rw [hsum j]
    by_cases hj : j ∈ S <;> by_cases hjr : j = r <;> simp [t0, r, hj, hjr, hr]
  · intro i; by_cases hi : i ∈ S
    · by_cases hir : i = r
      · subst hir; simp [t0, hr, ℓ, r, hℓr]
      · simp [t0, hir, mtzIndicator_of_mem hi]; linarith [hℓ1 i hi hir]
    · have hir : i ≠ r := fun h ↦ hi (h ▸ hr)
      linarith [hℓ0 i, show t0 i = 0 from ite_eq_right_iff.2 fun h ↦ absurd h hir,
        mtzIndicator_of_notMem hi]
  · intro j; by_cases hj : j = r
    · subst hj; simp [t0, ℓ, r, hℓr]
    · simp only [t0, hj, ↓reduceIte]; linarith [hℓcard j]
  · intro i j hij; by_cases hir : i = r
    · subst hir; have hj : j ∉ S := fun h ↦ not_lt_of_ge (Finset.le_max' S j h) hij
      simp [t0, z, hr, hj]
    · simp only [t0, hir, ↓reduceIte, zero_add]; exact (prod_clique_bounds i j).1

/-- Exact feasibility equivalence for `(F^0_{MTZ})`. -/
theorem nonempty_and_connected_induce_iff_exists_isAuxMTZSol (G : SimpleGraph V) (S : Finset V) :
    S.Nonempty ∧ (G.induce (S : Set V)).Connected ↔
      ∃ z t0 t ℓ0 ℓ, IsAuxMTZSol G (mtzIndicator S) z t0 t ℓ0 ℓ :=
  ⟨fun ⟨_, hc⟩ ↦ let ⟨z, t0, t, ℓ0, ℓ, h, _, _⟩ :=
      exists_isAuxMTZSol_and_validIneqs_of_connected hc; ⟨z, t0, t, ℓ0, ℓ, h⟩,
    fun ⟨_, _, _, _, _, h⟩ ↦ connected_of_isAuxMTZSol h⟩

/-- Exact feasibility equivalence for `(F^0_{MTZ})` strengthened with `\eqref{f3:8}`,
`\eqref{f3:9}`, and repaired `\eqref{f3:5}`. -/
theorem nonempty_and_connected_induce_iff_exists_isAuxMTZSol_repaired (G : SimpleGraph V)
    (S : Finset V) :
    S.Nonempty ∧ (G.induce (S : Set V)).Connected ↔
      ∃ z t0 t ℓ0 ℓ, IsAuxMTZSol G (mtzIndicator S) z t0 t ℓ0 ℓ ∧
        SatisfiesAuxMTZLabelBounds (mtzIndicator S) t0 ℓ ∧
        SatisfiesRepairedAuxMTZSymBreak (mtzIndicator S) z t0 :=
  ⟨fun ⟨_, hconn⟩ ↦ exists_isAuxMTZSol_and_validIneqs_of_connected hconn,
    fun ⟨_, _, _, _, _, h, _, _⟩ ↦ connected_of_isAuxMTZSol h⟩

/-- Optimality predicate for `(F^0_{MTZ})`. -/
def IsAuxMTZOptimal (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ) (x : V → ℝ)
    (z : V → V → ℝ) (t0 : V → ℝ) (t : V → V → ℝ) (ℓ0 : ℝ) (ℓ : V → ℝ) : Prop :=
  IsAuxMTZSol G x z t0 t ℓ0 ℓ ∧
    ∀ x' z' t0' t' ℓ0' ℓ', IsAuxMTZSol G x' z' t0' t' ℓ0' ℓ' → mtzObj c γ x z ≤ mtzObj c γ x' z'
/-- Definitional unfolding of `IsAuxMTZOptimal`. -/
theorem isAuxMTZOptimal_def (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ) (x : V → ℝ)
    (z : V → V → ℝ) (t0 : V → ℝ) (t : V → V → ℝ) (ℓ0 : ℝ) (ℓ : V → ℝ) :
    IsAuxMTZOptimal G c γ x z t0 t ℓ0 ℓ =
      (IsAuxMTZSol G x z t0 t ℓ0 ℓ ∧
        ∀ x' z' t0' t' ℓ0' ℓ', IsAuxMTZSol G x' z' t0' t' ℓ0' ℓ' →
          mtzObj c γ x z ≤ mtzObj c γ x' z') := by rw [IsAuxMTZOptimal]
/-- Logical characterization of `IsAuxMTZOptimal`. -/
@[simp, grind =] theorem isAuxMTZOptimal_iff (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ)
    (x : V → ℝ) (z : V → V → ℝ) (t0 : V → ℝ) (t : V → V → ℝ) (ℓ0 : ℝ) (ℓ : V → ℝ) :
    IsAuxMTZOptimal G c γ x z t0 t ℓ0 ℓ ↔
      IsAuxMTZSol G x z t0 t ℓ0 ℓ ∧
        ∀ x' z' t0' t' ℓ0' ℓ', IsAuxMTZSol G x' z' t0' t' ℓ0' ℓ' →
          mtzObj c γ x z ≤ mtzObj c γ x' z' := by rw [isAuxMTZOptimal_def]

/-- Exact `MGCSC` optimality equivalence for `(F^0_{MTZ})`. -/
theorem isMGCSCOptimal_iff_exists_isAuxMTZOptimal (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ)
    (S : Finset V) :
    IsMGCSCOptimal G c γ S ↔
      ∃ z t0 t ℓ0 ℓ, IsAuxMTZOptimal G c γ (mtzIndicator S) z t0 t ℓ0 ℓ := by
  rw [isMGCSCOptimal_iff]; constructor
  · rintro ⟨hconn, hmin⟩
    obtain ⟨z, t0, t, ℓ0, ℓ, haux, _, _⟩ := exists_isAuxMTZSol_and_validIneqs_of_connected hconn
    refine ⟨z, t0, t, ℓ0, ℓ, (isAuxMTZOptimal_iff G c γ _ z t0 t ℓ0 ℓ).2
      ⟨haux, fun x' z' t0' t' ℓ0' ℓ' haux' ↦ ?_⟩⟩
    have hx'T := eq_mtzIndicator_filter
      ((isAuxMTZSol_iff G x' z' t0' t' ℓ0' ℓ').1 haux').2.2.2.2.2.2.2.2.2.1
    rw [hx'T] at haux'; rw [mtzObj_eq_mgcscObj_of_isAuxMTZSol haux c γ, hx'T,
      mtzObj_eq_mgcscObj_of_isAuxMTZSol haux' c γ]
    exact hmin _ (connected_of_isAuxMTZSol haux').2
  · rintro ⟨z, t0, t, ℓ0, ℓ, hopt⟩
    obtain ⟨haux, hmin⟩ := (isAuxMTZOptimal_iff G c γ _ z t0 t ℓ0 ℓ).1 hopt
    refine ⟨(connected_of_isAuxMTZSol haux).2, fun T hTconn ↦ ?_⟩
    obtain ⟨z', t0', t', ℓ0', ℓ', haux', _, _⟩ :=
      exists_isAuxMTZSol_and_validIneqs_of_connected hTconn
    have hle := hmin (mtzIndicator T) z' t0' t' ℓ0' ℓ' haux'
    rwa [mtzObj_eq_mgcscObj_of_isAuxMTZSol haux c γ,
      mtzObj_eq_mgcscObj_of_isAuxMTZSol haux' c γ] at hle

/-- Unconstrained pricing query equivalence for `(F^0_{MTZ})` (Appendix A.2): a feasible
`(F^0_{MTZ})` solution with `mtzObj c γ x z < 0` exists iff some connected cluster in
`connectedClusters G` has strictly negative `mgcscObj`. -/
theorem exists_isAuxMTZSol_mtzObj_neg_iff (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ) :
    (∃ x z t0 t ℓ0 ℓ, IsAuxMTZSol G x z t0 t ℓ0 ℓ ∧ mtzObj c γ x z < 0) ↔
      ∃ S ∈ connectedClusters G, mgcscObj c γ S < 0 := by
  classical
  constructor
  · rintro ⟨x, z, t0, t, ℓ0, ℓ, haux, hneg⟩
    let S := Finset.univ.filter fun i : V ↦ x i = 1
    rw [haux.mtzObj_eq_mgcscObj c γ] at hneg
    have hxS := eq_mtzIndicator_filter
      ((isAuxMTZSol_iff G x z t0 t ℓ0 ℓ).1 haux).2.2.2.2.2.2.2.2.2.1
    rw [hxS] at haux
    exact ⟨S, (mem_connectedClusters_iff G S).2 (connected_of_isAuxMTZSol haux).2, hneg⟩
  · rintro ⟨S, hS, hneg⟩
    obtain ⟨z, t0, t, ℓ0, ℓ, haux, _, _⟩ := exists_isAuxMTZSol_and_validIneqs_of_connected
      ((mem_connectedClusters_iff G S).1 hS)
    refine ⟨mtzIndicator S, z, t0, t, ℓ0, ℓ, haux, ?_⟩
    rwa [mtzObj_eq_mgcscObj_of_isAuxMTZSol haux c γ]

/-- Repaired `\eqref{f3:5}` uniquely selects `r = S.max' hS` as the auxiliary root. -/
theorem repairedAuxMTZSymBreak_root_eq_max {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty)
    {z : V → V → ℝ} {t0 : V → ℝ} {t : V → V → ℝ} {ℓ0 : ℝ} {ℓ : V → ℝ}
    (haux : IsAuxMTZSol G (mtzIndicator S) z t0 t ℓ0 ℓ)
    (hrep : SatisfiesRepairedAuxMTZSymBreak (mtzIndicator S) z t0) (i : V) :
    t0 i = 1 ↔ i = S.max' hS := by
  obtain ⟨hf11, hf12, hf13, _, _, _, hf33, hf34, hz, hx, ht0, ht⟩ :=
    (isAuxMTZSol_iff G (mtzIndicator S) z t0 t ℓ0 ℓ).1 haux
  obtain ⟨r, hr1, hxr, hother⟩ := exists_unique_root_of_aux_constraints hf33 hf34 hx ht0 ht
  have hrS : r ∈ S := mtzIndicator_eq_one_iff.1 hxr
  have hrmax : r = S.max' hS := by
    by_contra hne; have hlt : r < S.max' hS := lt_of_le_of_ne (Finset.le_max' S r hrS) hne
    have hrep_r := (satisfiesRepairedAuxMTZSymBreak_iff _ z t0).1 hrep r (S.max' hS) hlt
    have hz1 := z_eq_mul_of_clique hf11 hf12 hf13 hz hx hlt
    rw [mtzIndicator_of_mem hrS, mtzIndicator_of_mem (Finset.max'_mem S hS)] at hz1
    rw [hr1, hz1, mtzIndicator_of_mem hrS] at hrep_r; linarith
  exact ⟨fun hi1 ↦ by_contra fun hir ↦ by linarith [hother i (hrmax ▸ hir)],
    fun hir ↦ by rw [hir, ← hrmax]; exact hr1⟩

end AuxCompletenessAndOptimality

section AppendixB3Erratum

/-- On `⊤ : SimpleGraph (Fin 2)` with `S = {0, 1}`, literal `\eqref{f3:5}` rejects `t0 1 = 1`
(`r = max S`) and forces `t0 0 = 1` (`r = min S`), contradicting the Appendix B.3 text. -/
theorem literalAuxMTZSymBreak_fin2_forces_min {z : Fin 2 → Fin 2 → ℝ} {t0 : Fin 2 → ℝ}
    {t : Fin 2 → Fin 2 → ℝ} {ℓ0 : ℝ} {ℓ : Fin 2 → ℝ}
    (haux : IsAuxMTZSol (⊤ : SimpleGraph (Fin 2)) (mtzIndicator ({0, 1} : Finset (Fin 2)))
      z t0 t ℓ0 ℓ)
    (hlit : SatisfiesLiteralAuxMTZSymBreak (⊤ : SimpleGraph (Fin 2))
      (mtzIndicator ({0, 1} : Finset (Fin 2))) z t0) :
    t0 1 = 0 ∧ t0 0 = 1 ∧ ({0, 1} : Finset (Fin 2)).max' (by decide) = 1 ∧
      ({0, 1} : Finset (Fin 2)).min' (by decide) = 0 := by
  let S : Finset (Fin 2) := {0, 1}
  obtain ⟨hf11, hf12, hf13, _, _, _, _, hf34, hz, hx, ht0, _⟩ :=
    (isAuxMTZSol_iff (⊤ : SimpleGraph (Fin 2)) (mtzIndicator S) z t0 t ℓ0 ℓ).1 haux
  have hadj : (⊤ : SimpleGraph (Fin 2)).toDigraph.Adj 0 1 := by
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]; exact Fin.zero_ne_one
  have hlit01 := (satisfiesLiteralAuxMTZSymBreak_iff (⊤ : SimpleGraph (Fin 2))
    (mtzIndicator S) z t0).1 hlit 0 1 (by decide) hadj
  have hz01 := z_eq_mul_of_clique hf11 hf12 hf13 hz hx (by decide : (0 : Fin 2) < 1)
  rw [mtzIndicator_of_mem (by simp [S] : (0 : Fin 2) ∈ S),
    mtzIndicator_of_mem (by simp [S] : (1 : Fin 2) ∈ S)] at hz01
  rw [hz01, mtzIndicator_of_mem (by simp [S] : (1 : Fin 2) ∈ S)] at hlit01
  have ht0_1 : t0 1 = 0 := by rcases ht0 1 with h0 | h1 <;> [exact h0; linarith]
  have hsum : t0 0 + t0 1 = 1 := by simpa [Fin.sum_univ_two] using hf34
  exact ⟨ht0_1, by linarith, by decide, by decide⟩

/-- On `⊤ : SimpleGraph (Fin 2)` with `S = {0, 1}`, the BFS `(F^0_{MTZ})` solution rooted at
`r = 1 = max S` satisfies `IsAuxMTZSol`, `\eqref{f3:8}`, `\eqref{f3:9}`, and repaired
`\eqref{f3:5}`, while violating literal `\eqref{f3:5}`. -/
theorem exists_isAuxMTZSol_fin2_root_max_violates_literal :
    ∃ z t0 t ℓ0 ℓ,
      IsAuxMTZSol (⊤ : SimpleGraph (Fin 2)) (mtzIndicator ({0, 1} : Finset (Fin 2)))
        z t0 t ℓ0 ℓ ∧
      SatisfiesAuxMTZLabelBounds (mtzIndicator ({0, 1} : Finset (Fin 2))) t0 ℓ ∧
      SatisfiesRepairedAuxMTZSymBreak (mtzIndicator ({0, 1} : Finset (Fin 2))) z t0 ∧
      t0 1 = 1 ∧
      ¬ SatisfiesLiteralAuxMTZSymBreak (⊤ : SimpleGraph (Fin 2))
        (mtzIndicator ({0, 1} : Finset (Fin 2))) z t0 := by
  let S : Finset (Fin 2) := {0, 1}
  obtain ⟨z, t0, t, ℓ0, ℓ, haux, hbounds, hrep⟩ := exists_isAuxMTZSol_and_validIneqs_of_connected
    ((connected_induce_top_iff S).2 ⟨1, by simp [S]⟩)
  have ht01 : t0 1 = 1 :=
    (repairedAuxMTZSymBreak_root_eq_max ⟨1, by simp [S]⟩ haux hrep 1).2 (by decide)
  exact ⟨z, t0, t, ℓ0, ℓ, haux, hbounds, hrep, ht01,
    fun hlit ↦ by linarith [(literalAuxMTZSymBreak_fin2_forces_min haux hlit).1]⟩

/-- On `⊤ : SimpleGraph (Fin 2)` with `S = {0, 1}`, choosing root `r = 0 = min S` satisfies
`IsAuxMTZSol`, `\eqref{f3:8}`, `\eqref{f3:9}`, and literal `\eqref{f3:5}`, demonstrating
non-vacuity of `literalAuxMTZSymBreak_fin2_forces_min` and failure of repaired `\eqref{f3:5}`. -/
theorem exists_isAuxMTZSol_fin2_root_min_satisfies_literal :
    ∃ z t0 t ℓ0 ℓ,
      IsAuxMTZSol (⊤ : SimpleGraph (Fin 2)) (mtzIndicator ({0, 1} : Finset (Fin 2)))
        z t0 t ℓ0 ℓ ∧
      SatisfiesAuxMTZLabelBounds (mtzIndicator ({0, 1} : Finset (Fin 2))) t0 ℓ ∧
      SatisfiesLiteralAuxMTZSymBreak (⊤ : SimpleGraph (Fin 2))
        (mtzIndicator ({0, 1} : Finset (Fin 2))) z t0 ∧
      t0 0 = 1 ∧
      ¬ SatisfiesRepairedAuxMTZSymBreak (mtzIndicator ({0, 1} : Finset (Fin 2))) z t0 := by
  let S : Finset (Fin 2) := {0, 1}; let z : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let t0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let t : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let ℓ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  refine ⟨z, t0, t, -1, ℓ, (isAuxMTZSol_iff (⊤ : SimpleGraph (Fin 2)) _ z t0 t (-1) ℓ).2
      ⟨fun i j _ ↦ ?_, fun i j _ ↦ ?_, fun i j _ ↦ ?_, fun j ↦ ?_, fun i j _ ↦ ?_,
       fun i j _ _ ↦ ?_, fun j ↦ ?_, by simp [t0], fun _ _ _ ↦ zero_le_one,
       mtzIndicator_zero_or_one S, fun j ↦ ?_, fun i j _ ↦ ?_⟩,
    (satisfiesAuxMTZLabelBounds_iff _ t0 ℓ).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
    (satisfiesLiteralAuxMTZSymBreak_iff (⊤ : SimpleGraph (Fin 2)) _ z t0).2 fun i j hij _ ↦ ?_,
    by simp [t0], fun hrep ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [z]
  · fin_cases i <;> fin_cases j <;> simp [z]
  · fin_cases i <;> fin_cases j <;> simp [z]
  · fin_cases j <;> simp [t0, ℓ]; norm_num
  · fin_cases i <;> fin_cases j <;> simp [t, ℓ]; norm_num
  · fin_cases i <;> fin_cases j <;> simp [t, z]
  · classical
    rw [inArcSum_def, Finset.sum_filter]
    fin_cases j <;> simp [t0, t, Fin.sum_univ_two, SimpleGraph.toDigraph_adj]
  · fin_cases j <;> simp [t0]
  · fin_cases i <;> fin_cases j <;> simp [t]
  · fin_cases i <;> simp [t0, ℓ]
  · fin_cases j <;> simp [t0, ℓ]; norm_num
  · fin_cases i <;> fin_cases j <;> simp_all [t0, z]
  · have h01 := (satisfiesRepairedAuxMTZSymBreak_iff _ z t0).1 hrep 0 1 (by decide)
    simp [t0, z] at h01; norm_num at h01

end AppendixB3Erratum
end Papers.arxiv_2104_05454
