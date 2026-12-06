module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2112_10973.SparseDomSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular Dominating Set and Polynomial-Time Regularization

Establishes unconditionally under standard Lean axioms that Dominating Set remains NP-hard when
restricted to nonempty regular graphs (`RegularDominatingSet_npHard`), supplying the upstream
hardness input used in Theorem `thm:hardness-mac` (`main.tex:432-445`) of *Minimizing Congestion
for Balanced Dominators* (`arXiv:2112.10973`).

For any nonempty graph `G` on `n ≥ 1` distinct vertices, let `D = 2n + 3` (odd, `≥ 5`). Each
vertex `i < n` has degree deficit `t_i = D - deg_G(i) ≥ n + 4`, producing `M = ∑ t_i ≥ D` ports,
`M` hubs, and `M` forced gadgets `F_p` of size `D + 2` (a clique minus the path `0-1-2` and a
matching on `{3, ..., D + 1}`). Every vertex of `regGraph G` has exact degree `D`, and
`γ(regGraph G) = γ(G) + 2M`.
-/

public section

namespace Papers.arxiv_2112_10973

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- **Regular Dominating Set**: instances `(G, k)` of `Cslib.Complexity.DominatingSet` where `G` is
a nonempty regular graph. -/
def RegularDominatingSet : Set DominatingSetInstance :=
  { x | x.graph.vertices ≠ [] ∧ (∃ d : ℕ, x.graph.induced.IsRegularOfDegree d) ∧
    x ∈ DominatingSet }

/-- Membership characterization for `RegularDominatingSet`. -/
theorem mem_RegularDominatingSet_iff {x : DominatingSetInstance} :
    x ∈ RegularDominatingSet ↔
      x.graph.vertices ≠ [] ∧ (∃ d : ℕ, x.graph.induced.IsRegularOfDegree d) ∧
        x ∈ DominatingSet := by
  rfl

/-! ### Executable Degree and Regularity Bridges -/

/-- Executable degree of a declared vertex `v` in `G.induced`. -/
def vertexDegBool (G : Graph) (v : ℕ) : ℕ :=
  G.distinctVertices.countP fun w ↦ G.adjBool v w

/-- `vertexDegBool G v` equals the degree of `⟨v, hv⟩` in `G.induced`. -/
theorem vertexDegBool_eq_degree (G : Graph) {v : ℕ} (hv : v ∈ G.vertices) :
    vertexDegBool G v = G.induced.degree ⟨v, hv⟩ := by
  unfold vertexDegBool
  rw [List.countP_eq_length_filter]
  have hnodup : (G.distinctVertices.filter fun w ↦ G.adjBool v w).Nodup :=
    G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnodup, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun u hu ↦ ?_)
  · rw [List.mem_toFinset, List.mem_filter] at hw
    exact Graph.mem_distinctVertices.mp hw.1
  · rw [List.mem_toFinset, List.mem_filter] at hw
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    exact (Graph.adjBool_eq_true_iff G v w).mp hw.2
  · exact congrArg Subtype.val h
  · rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hu
    refine ⟨u.1, ?_, Subtype.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨Graph.mem_distinctVertices.mpr u.2, (Graph.adjBool_eq_true_iff G v u.1).mpr hu⟩

/-- Polynomial-time certificate for `vertexDegBool`. -/
theorem computableInPolyTime_vertexDegBool :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ vertexDegBool p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  unfold vertexDegBool
  have hdist : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices)
      (encPair encGraph encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)
  have htest : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.adjBool q.1.2 q.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    Graph.computableInPolyTime_adjBool
  exact countPWithInput hdist htest

/-! ### Regularization Gadget Construction -/

private def regOrigV (i : ℕ) : ℕ := 4 * i
private def regPortV (p : ℕ) : ℕ := 4 * p + 1
private def regHubV (p : ℕ) : ℕ := 4 * p + 2
private def regGadV (D p a : ℕ) : ℕ := 4 * (p * (D + 2) + a) + 3

private theorem regOrigV_inj {a b : ℕ} (h : regOrigV a = regOrigV b) : a = b := by
  unfold regOrigV at h; omega

private theorem regPortV_inj {a b : ℕ} (h : regPortV a = regPortV b) : a = b := by
  unfold regPortV at h; omega

private theorem regHubV_inj {a b : ℕ} (h : regHubV a = regHubV b) : a = b := by
  unfold regHubV at h; omega

private theorem regGadV_inj {D p1 a1 p2 a2 : ℕ} (ha1 : a1 < D + 2) (ha2 : a2 < D + 2)
    (h : regGadV D p1 a1 = regGadV D p2 a2) : p1 = p2 ∧ a1 = a2 := by
  unfold regGadV at h
  have h1 : a1 + (D + 2) * p1 = a2 + (D + 2) * p2 := by
    have : p1 * (D + 2) + a1 = p2 * (D + 2) + a2 := by omega
    linarith [Nat.mul_comm p1 (D + 2), Nat.mul_comm p2 (D + 2)]
  have hdiv : (a1 + (D + 2) * p1) / (D + 2) = (a2 + (D + 2) * p2) / (D + 2) :=
    congrArg (· / (D + 2)) h1
  have hmod : (a1 + (D + 2) * p1) % (D + 2) = (a2 + (D + 2) * p2) % (D + 2) :=
    congrArg (· % (D + 2)) h1
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt ha2] at hdiv
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod
  exact ⟨by omega, hmod⟩

private theorem regOrigV_ne_regPortV (i p : ℕ) : regOrigV i ≠ regPortV p := by
  unfold regOrigV regPortV; omega

private theorem regOrigV_ne_regHubV (i p : ℕ) : regOrigV i ≠ regHubV p := by
  unfold regOrigV regHubV; omega

private theorem regOrigV_ne_regGadV (i D p a : ℕ) : regOrigV i ≠ regGadV D p a := by
  unfold regOrigV regGadV; omega

private theorem regPortV_ne_regHubV (p q : ℕ) : regPortV p ≠ regHubV q := by
  unfold regPortV regHubV; omega

private theorem regPortV_ne_regGadV (p D q a : ℕ) : regPortV p ≠ regGadV D q a := by
  unfold regPortV regGadV; omega

private theorem regHubV_ne_regGadV (p D q a : ℕ) : regHubV p ≠ regGadV D q a := by
  unfold regHubV regGadV; omega

private def isGadgetNonEdge (a b : ℕ) : Bool :=
  decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (3 ≤ a ∧ a % 2 = 1 ∧ b = a + 1))

private def isGadgetNonEdgeSym (a b : ℕ) : Bool :=
  if a < b then isGadgetNonEdge a b else isGadgetNonEdge b a

private def regDeg (G : Graph) : ℕ := 2 * G.distinctVertices.length + 3

private def regOrigDeg (G : Graph) (i : ℕ) : ℕ :=
  vertexDegBool G (G.distinctVertices.getD i 0)

private def regPortOwners (G : Graph) : List ℕ :=
  let n := G.distinctVertices.length
  let D := 2 * n + 3
  (List.range n).flatMap fun i ↦ List.replicate (D - regOrigDeg G i) i

private def regVertices (G : Graph) : List ℕ :=
  let n := G.distinctVertices.length
  let D := 2 * n + 3
  let M := (regPortOwners G).length
  (List.range n).map regOrigV ++
    (List.range M).map regPortV ++
    (List.range M).map regHubV ++
    ((List.range M).flatMap fun p ↦ (List.range (D + 2)).map fun a ↦ regGadV D p a)

private def regEdges (G : Graph) : List (ℕ × ℕ) :=
  let V0 := G.distinctVertices
  let n := V0.length
  let D := 2 * n + 3
  let owners := regPortOwners G
  let M := owners.length
  let eOrig := (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ decide (i < j) && G.adjBool (V0.getD i 0) (V0.getD j 0)).map
      fun j ↦ (regOrigV i, regOrigV j)
  let eOwnerPort := (List.range M).map fun p ↦ (regOrigV (owners.getD p 0), regPortV p)
  let eHubPort := (List.range M).flatMap fun p ↦
    (List.range (D - 1)).map fun s ↦ (regHubV p, regPortV ((p + s) % M))
  let eHubGad := (List.range M).map fun p ↦ (regHubV p, regGadV D p 1)
  let eGad := (List.range M).flatMap fun p ↦
    (List.range (D + 2)).flatMap fun a ↦
      ((List.range (D + 2)).filter fun b ↦ decide (a < b) && !isGadgetNonEdge a b).map
        fun b ↦ (regGadV D p a, regGadV D p b)
  eOrig ++ eOwnerPort ++ eHubPort ++ eHubGad ++ eGad

private def regGraph (G : Graph) : Graph :=
  ⟨regVertices G, regEdges G⟩

private def regYesInstance : DominatingSetInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 1⟩

private def regNoInstance : DominatingSetInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩

/-- Polynomial-time reduction from `DominatingSet` to `RegularDominatingSet`. -/
def domToRegularDom (x : DominatingSetInstance) : DominatingSetInstance :=
  let n := x.graph.distinctVertices.length
  if n = 0 then
    if x.bound = 0 then regYesInstance else regNoInstance
  else if x.bound ≤ n then
    ⟨regGraph x.graph, x.bound + 2 * (regPortOwners x.graph).length⟩
  else
    regNoInstance

private theorem regYesInstance_mem : regYesInstance ∈ RegularDominatingSet := by
  refine ⟨by simp [regYesInstance], ⟨1, fun u ↦ ?_⟩, ?_⟩
  · have hu : u.1 = 0 ∨ u.1 = 1 := by simpa [regYesInstance] using u.2
    rw [← vertexDegBool_eq_degree regYesInstance.graph u.2]
    rcases hu with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  · rw [mem_DominatingSet_iff]
    refine ⟨{0}, by simp [regYesInstance], fun v hv ↦ ?_, by simp [regYesInstance]⟩
    have hv' : v = 0 ∨ v = 1 := by simpa [regYesInstance] using hv
    rcases hv' with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp,
        Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inr (by simp [regYesInstance])⟩⟩

private theorem regNoInstance_notMem : regNoInstance ∉ RegularDominatingSet := by
  rintro ⟨_, _, hdom⟩
  obtain ⟨S, _, hS, hcard⟩ := mem_DominatingSet_iff.mp hdom
  obtain rfl := Finset.card_eq_zero.mp hcard
  have h0 := hS 0 (by simp)
  simp at h0

/-! #### Modular Arithmetic and Combinatorial Helpers -/

private theorem countP_lt_length_of_exists {α : Type*} (p : α → Bool) :
    ∀ {l : List α}, (∃ a ∈ l, p a = false) → l.countP p < l.length
  | [], ⟨_, h, _⟩ => by cases h
  | x :: xs, ⟨a, ha, hfa⟩ => by
    simp only [List.countP_cons, List.length_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · rw [hfa]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.lt_succ_of_le (List.countP_le_length)
    · have ih := countP_lt_length_of_exists p ⟨a, hxs, hfa⟩
      split_ifs <;> omega

private theorem mod_add_sub_eq {M p' s : ℕ} (hp' : p' < M) (hs : s < M) :
    ((p' + s) % M + M - s) % M = p' := by
  by_cases h : p' + s < M
  · rw [Nat.mod_eq_of_lt h]
    have h1 : p' + s + M - s = p' + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hp']
  · have hlt : p' + s - M < M := by omega
    have hmod : (p' + s) % M = p' + s - M := by
      have h1 : p' + s = (p' + s - M) + M := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have h2 : p' + s - M + M - s = p' := by omega
    rw [h2, Nat.mod_eq_of_lt hp']

private theorem mod_sub_inj {M p s1 s2 : ℕ} (hp : p < M) (hs1 : s1 < M) (hs2 : s2 < M)
    (h : (p + M - s1) % M = (p + M - s2) % M) : s1 = s2 := by
  have heval : ∀ s < M, (p + M - s) % M = if s ≤ p then p - s else p + M - s := by
    intro s hs
    split_ifs with hle
    · have h1 : p + M - s = (p - s) + M := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [heval s1 hs1, heval s2 hs2] at h
  split_ifs at h <;> omega

private theorem mod_add_inj {M p s1 s2 : ℕ} (hp : p < M) (hs1 : s1 < M) (hs2 : s2 < M)
    (h : (p + s1) % M = (p + s2) % M) : s1 = s2 := by
  have heval : ∀ s < M, (p + s) % M = if p + s < M then p + s else p + s - M := by
    intro s hs
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have h1 : p + s = (p + s - M) + M := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [heval s1 hs1, heval s2 hs2] at h
  split_ifs at h <;> omega

private theorem regOrigDeg_lt (G : Graph) {i : ℕ} (hi : i < G.distinctVertices.length) :
    regOrigDeg G i < G.distinctVertices.length := by
  unfold regOrigDeg vertexDegBool
  set v := G.distinctVertices.getD i 0
  have hv_mem : v ∈ G.distinctVertices := by
    simp only [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hfalse : G.adjBool v v = false := by
    cases h : G.adjBool v v
    · rfl
    · exact absurd rfl ((Graph.adjBool_eq_true_iff G v v).mp h).ne
  exact countP_lt_length_of_exists (fun w ↦ G.adjBool v w) ⟨v, hv_mem, hfalse⟩

private theorem regDeg_le_length_portOwners (G : Graph) (hn : 1 ≤ G.distinctVertices.length) :
    regDeg G ≤ (regPortOwners G).length := by
  set n := G.distinctVertices.length
  set D := 2 * n + 3
  have hlen : (regPortOwners G).length =
      ((List.range n).map fun i ↦ D - regOrigDeg G i).sum := by
    simp [regPortOwners, List.length_flatMap, D, n]
  rw [hlen, regDeg]
  have h0 : 0 ∈ List.range n := List.mem_range.mpr (by omega)
  have hdeg0 : regOrigDeg G 0 < n := regOrigDeg_lt G (by omega)
  have hsingle : D - regOrigDeg G 0 ≤ ((List.range n).map fun i ↦ D - regOrigDeg G i).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨0, h0, rfl⟩)
  by_cases hn1 : n = 1
  · have hz : regOrigDeg G 0 = 0 := by omega
    omega
  · have hge : ∀ i ∈ List.range n, n + 4 ≤ D - regOrigDeg G i := by
      intro i hi
      have hdi := regOrigDeg_lt G (List.mem_range.mp hi)
      omega
    have hsum_gen : ∀ l : List ℕ, (∀ i ∈ l, n + 4 ≤ D - regOrigDeg G i) →
        (l.map fun _ ↦ n + 4).sum ≤ (l.map fun i ↦ D - regOrigDeg G i).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hl a List.mem_cons_self)
          (ih fun i hi ↦ hl i (List.mem_cons_of_mem a hi))
    have h1 := hsum_gen (List.range n) hge
    have h2 : ((List.range n).map fun _ ↦ n + 4).sum = n * (n + 4) := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    nlinarith

private theorem regPortOwners_getD_lt (G : Graph) {p : ℕ}
    (hp : p < (regPortOwners G).length) :
    (regPortOwners G).getD p 0 < G.distinctVertices.length := by
  have hmem : (regPortOwners G).getD p 0 ∈ regPortOwners G := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem hp
  obtain ⟨i, hi, hrep⟩ := List.mem_flatMap.mp (by simpa only [regPortOwners] using hmem)
  rw [List.mem_replicate] at hrep
  have hval : (regPortOwners G).getD p 0 = i := hrep.2
  rw [hval]
  exact List.mem_range.mp hi

private theorem regPortOwners_count (G : Graph) {i : ℕ} (hi : i < G.distinctVertices.length) :
    (regPortOwners G).count i = regDeg G - regOrigDeg G i := by
  set n := G.distinctVertices.length
  set D := 2 * n + 3
  have hcount : ∀ l : List ℕ, l.Nodup →
      ((l.flatMap fun j ↦ List.replicate (D - regOrigDeg G j) j).count i) =
        if i ∈ l then D - regOrigDeg G i else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, ih hnd.2]
      by_cases hia : i = a
      · subst hia
        simp [hnd.1]
      · have hzero : (List.replicate (D - regOrigDeg G a) a).count i = 0 := by
          rw [List.count_replicate, beq_eq_false_iff_ne.mpr (Ne.symm hia)]
          simp
        rw [hzero, zero_add]
        simp [hia]
  have hmem : i ∈ List.range n := List.mem_range.mpr hi
  rw [regPortOwners, hcount (List.range n) List.nodup_range]
  simp only [hmem, ↓reduceIte]
  rfl

private theorem mem_regGraph_vertices (G : Graph) (w : ℕ) :
    w ∈ (regGraph G).vertices ↔
      (∃ i < G.distinctVertices.length, w = regOrigV i) ∨
      (∃ p < (regPortOwners G).length, w = regPortV p) ∨
      (∃ p < (regPortOwners G).length, w = regHubV p) ∨
      (∃ p < (regPortOwners G).length, ∃ a < regDeg G + 2, w = regGadV (regDeg G) p a) := by
  simp only [regGraph, regVertices, regDeg, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range]
  constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, a, ha, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, hp, a, ha, rfl⟩))
  · rintro (⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, a, ha, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩))
    · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
    · exact Or.inr ⟨p, hp, a, ha, rfl⟩

private theorem mem_regGraph_edges_iff (G : Graph) (x y : ℕ) :
    (x, y) ∈ (regGraph G).edges ↔
      (∃ i < G.distinctVertices.length, ∃ j < G.distinctVertices.length, i < j ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) ∧
        x = regOrigV i ∧ y = regOrigV j) ∨
      (∃ p < (regPortOwners G).length,
        x = regOrigV ((regPortOwners G).getD p 0) ∧ y = regPortV p) ∨
      (∃ p < (regPortOwners G).length, ∃ s < regDeg G - 1,
        x = regHubV p ∧ y = regPortV ((p + s) % (regPortOwners G).length)) ∨
      (∃ p < (regPortOwners G).length, x = regHubV p ∧ y = regGadV (regDeg G) p 1) ∨
      (∃ p < (regPortOwners G).length, ∃ a < regDeg G + 2, ∃ b < regDeg G + 2,
        a < b ∧ isGadgetNonEdge a b = false ∧
        x = regGadV (regDeg G) p a ∧ y = regGadV (regDeg G) p b) := by
  simp only [regGraph, regEdges, regDeg, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Prod.mk.injEq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ((((⟨i, hi, j, ⟨hj, hlt, hadj⟩, hx, hy⟩ | ⟨p, hp, hx, hy⟩) |
        ⟨p, hp, s, hs, hx, hy⟩) | ⟨p, hp, hx, hy⟩) |
        ⟨p, hp, a, ha, b, ⟨hb, hlt, hne⟩, hx, hy⟩)
    · exact Or.inl ⟨i, hi, j, hj, hlt, hadj, hx.symm, hy.symm⟩
    · exact Or.inr (Or.inl ⟨p, hp, hx.symm, hy.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp, s, hs, hx.symm, hy.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hx.symm, hy.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, a, ha, b, hb, hlt, hne, hx.symm, hy.symm⟩)))
  · rintro (⟨i, hi, j, hj, hlt, hadj, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ |
        ⟨p, hp, s, hs, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ |
        ⟨p, hp, a, ha, b, hb, hlt, hne, rfl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, j, ⟨hj, hlt, hadj⟩, rfl, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨p, hp, s, hs, rfl, rfl⟩))
    · exact Or.inl (Or.inr ⟨p, hp, rfl, rfl⟩)
    · exact Or.inr ⟨p, hp, a, ha, b, ⟨hb, hlt, hne⟩, rfl, rfl⟩

private theorem regGraph_adj_iff (G : Graph) {u v : ℕ} :
    (regGraph G).toSimpleGraph.Adj u v ↔
      (∃ i < G.distinctVertices.length, ∃ j < G.distinctVertices.length,
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) ∧
        u = regOrigV i ∧ v = regOrigV j) ∨
      (∃ p < (regPortOwners G).length,
        (u = regOrigV ((regPortOwners G).getD p 0) ∧ v = regPortV p) ∨
        (u = regPortV p ∧ v = regOrigV ((regPortOwners G).getD p 0))) ∨
      (∃ p < (regPortOwners G).length, ∃ s < regDeg G - 1,
        (u = regHubV p ∧ v = regPortV ((p + s) % (regPortOwners G).length)) ∨
        (u = regPortV ((p + s) % (regPortOwners G).length) ∧ v = regHubV p)) ∨
      (∃ p < (regPortOwners G).length,
        (u = regHubV p ∧ v = regGadV (regDeg G) p 1) ∨
        (u = regGadV (regDeg G) p 1 ∧ v = regHubV p)) ∨
      (∃ p < (regPortOwners G).length, ∃ a < regDeg G + 2, ∃ b < regDeg G + 2,
        a ≠ b ∧ isGadgetNonEdgeSym a b = false ∧
        u = regGadV (regDeg G) p a ∧ v = regGadV (regDeg G) p b) := by
  rw [Graph.toSimpleGraph_adj, mem_regGraph_edges_iff G u v, mem_regGraph_edges_iff G v u]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨i, hi, j, hj, _, hadj, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ |
        ⟨p, hp, s, hs, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨p, hp, a, ha, b, hb, hlt, hneG, rfl, rfl⟩
      · exact Or.inl ⟨i, hi, j, hj, hadj, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p, hp, s, hs, Or.inl ⟨rfl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, a, ha, b, hb, Nat.ne_of_lt hlt,
          by simp [isGadgetNonEdgeSym, hlt, hneG], rfl, rfl⟩)))
    · rcases h with ⟨i, hi, j, hj, _, hadj, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ |
        ⟨p, hp, s, hs, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨p, hp, a, ha, b, hb, hlt, hneG, rfl, rfl⟩
      · exact Or.inl ⟨j, hj, i, hi, hadj.symm, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p, hp, s, hs, Or.inr ⟨rfl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, b, hb, a, ha, Nat.ne_of_gt hlt,
          by simp [isGadgetNonEdgeSym, Nat.not_lt_of_gt hlt, hneG], rfl, rfl⟩)))
  · rintro (⟨i, hi, j, hj, hadj, rfl, rfl⟩ | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨p, hp, s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨p, hp, a, ha, b, hb, hab, hneG, rfl, rfl⟩)
    · have hij : i ≠ j := fun h ↦ hadj.ne (by rw [h])
      refine ⟨fun h ↦ hij (regOrigV_inj h), ?_⟩
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl (Or.inl ⟨i, hi, j, hj, hlt, hadj, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨j, hj, i, hi, hgt, hadj.symm, rfl, rfl⟩)
    · exact ⟨regOrigV_ne_regPortV _ _, Or.inl (Or.inr (Or.inl ⟨p, hp, rfl, rfl⟩))⟩
    · exact ⟨(regOrigV_ne_regPortV _ _).symm, Or.inr (Or.inr (Or.inl ⟨p, hp, rfl, rfl⟩))⟩
    · exact ⟨(regPortV_ne_regHubV _ _).symm,
        Or.inl (Or.inr (Or.inr (Or.inl ⟨p, hp, s, hs, rfl, rfl⟩)))⟩
    · exact ⟨regPortV_ne_regHubV _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, s, hs, rfl, rfl⟩)))⟩
    · exact ⟨regHubV_ne_regGadV _ _ _ _,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl, rfl⟩))))⟩
    · exact ⟨(regHubV_ne_regGadV _ _ _ _).symm,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl, rfl⟩))))⟩
    · refine ⟨fun h ↦ hab (regGadV_inj ha hb h).2, ?_⟩
      rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
      · simp only [isGadgetNonEdgeSym, hlt, ↓reduceIte] at hneG
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, a, ha, b, hb, hlt, hneG, rfl, rfl⟩))))
      · simp only [isGadgetNonEdgeSym, Nat.not_lt_of_gt hgt, ↓reduceIte] at hneG
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, b, hb, a, ha, hgt, hneG, rfl, rfl⟩))))

private theorem card_gadget_nonNeighbors {D a : ℕ} (hDodd : D % 2 = 1) (hD3 : 3 ≤ D)
    (ha : a < D + 2) :
    ((Finset.range (D + 2)).filter fun b ↦ b ≠ a ∧ isGadgetNonEdgeSym a b = true).card =
      if a = 1 then 2 else 1 := by
  by_cases ha0 : a = 0
  · subst ha0
    have hset : ((Finset.range (D + 2)).filter fun b ↦
        b ≠ 0 ∧ isGadgetNonEdgeSym 0 b = true) = {1} := by
      rw [Finset.ext_iff]; intro b
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      simp only [isGadgetNonEdgeSym, isGadgetNonEdge]
      constructor
      · rintro ⟨_, hne, h⟩
        have hlt : 0 < b := Nat.pos_of_ne_zero hne
        simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h
        omega
      · rintro rfl
        exact ⟨by omega, by omega, by simp⟩
    rw [hset]; simp
  · by_cases ha1 : a = 1
    · subst ha1
      have hset : ((Finset.range (D + 2)).filter fun b ↦
          b ≠ 1 ∧ isGadgetNonEdgeSym 1 b = true) = {0, 2} := by
        rw [Finset.ext_iff]; intro b
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        simp only [isGadgetNonEdgeSym, isGadgetNonEdge]
        constructor
        · rintro ⟨_, hne, h⟩
          split_ifs at h with hlt <;> simp only [decide_eq_true_eq] at h <;> omega
        · rintro (rfl | rfl)
          · exact ⟨by omega, by omega, by simp⟩
          · exact ⟨by omega, by omega, by simp⟩
      rw [hset]; simp
    · by_cases ha2 : a = 2
      · subst ha2
        have hset : ((Finset.range (D + 2)).filter fun b ↦
            b ≠ 2 ∧ isGadgetNonEdgeSym 2 b = true) = {1} := by
          rw [Finset.ext_iff]; intro b
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          simp only [isGadgetNonEdgeSym, isGadgetNonEdge]
          constructor
          · rintro ⟨_, hne, h⟩
            split_ifs at h with hlt <;> simp only [decide_eq_true_eq] at h <;> omega
          · rintro rfl
            exact ⟨by omega, by omega, by simp⟩
        rw [hset]; simp
      · have ha3 : 3 ≤ a := by omega
        by_cases haodd : a % 2 = 1
        · have hset : ((Finset.range (D + 2)).filter fun b ↦
              b ≠ a ∧ isGadgetNonEdgeSym a b = true) = {a + 1} := by
            rw [Finset.ext_iff]; intro b
            rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            simp only [isGadgetNonEdgeSym, isGadgetNonEdge]
            constructor
            · rintro ⟨_, hne, h⟩
              split_ifs at h with hlt <;> simp only [decide_eq_true_eq] at h <;> omega
            · rintro rfl
              refine ⟨by omega, by omega, ?_⟩
              simp [ha3, haodd]
          rw [hset]; simp [ha1]
        · have hset : ((Finset.range (D + 2)).filter fun b ↦
              b ≠ a ∧ isGadgetNonEdgeSym a b = true) = {a - 1} := by
            rw [Finset.ext_iff]; intro b
            rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            simp only [isGadgetNonEdgeSym, isGadgetNonEdge]
            constructor
            · rintro ⟨_, hne, h⟩
              split_ifs at h with hlt <;> simp only [decide_eq_true_eq] at h <;> omega
            · rintro rfl
              refine ⟨by omega, by omega, ?_⟩
              have hnotlt : ¬ a < a - 1 := by omega
              simp only [hnotlt, ↓reduceIte, decide_eq_true_eq]
              right; right; omega
          rw [hset]; simp [ha1]

/-! #### Regularity of `regGraph G` -/

private theorem regGraph_deg_orig (G : Graph) {i : ℕ} (hi : i < G.distinctVertices.length)
    (hu : regOrigV i ∈ (regGraph G).vertices) :
    (regGraph G).induced.degree ⟨regOrigV i, hu⟩ = regDeg G := by
  classical
  set V0 := G.distinctVertices
  set n := V0.length
  set D := regDeg G
  set owners := regPortOwners G
  set M := owners.length
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let N1 : Finset {v // v ∈ (regGraph G).vertices} :=
    ((Finset.range n).filter fun j ↦
        G.toSimpleGraph.Adj (V0.getD i 0) (V0.getD j 0)).attach.image fun j ↦
      ⟨regOrigV j.1, (mem_regGraph_vertices G _).mpr
        (Or.inl ⟨j.1, Finset.mem_range.mp (Finset.mem_filter.mp j.2).1, rfl⟩)⟩
  let N2 : Finset {v // v ∈ (regGraph G).vertices} :=
    ((Finset.range M).filter fun p ↦ owners.getD p 0 = i).attach.image fun p ↦
      ⟨regPortV p.1, (mem_regGraph_vertices G _).mpr
        (Or.inr (Or.inl ⟨p.1, Finset.mem_range.mp (Finset.mem_filter.mp p.2).1, rfl⟩))⟩
  have hEq : (regGraph G).induced.neighborFinset ⟨regOrigV i, hu⟩ = N1 ∪ N2 := by
    ext ⟨v, hv⟩
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    dsimp only
    rw [regGraph_adj_iff, Finset.mem_union]
    constructor
    · rintro (⟨i', _, j, hj, hadj, hi_eq, rfl⟩ | ⟨p, hp, ⟨hi_eq, rfl⟩ | ⟨hbad, _⟩⟩ |
        ⟨_, _, _, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨_, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ |
        ⟨_, _, _, _, _, _, _, _, hbad, _⟩)
      · obtain rfl := regOrigV_inj hi_eq
        exact Or.inl (Finset.mem_image.mpr ⟨⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj, hadj⟩⟩, Finset.mem_attach _ _, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hp, (regOrigV_inj hi_eq).symm⟩⟩, Finset.mem_attach _ _, rfl⟩)
      · exact absurd hbad (regOrigV_ne_regPortV _ _)
      · exact absurd hbad (regOrigV_ne_regHubV _ _)
      · exact absurd hbad (regOrigV_ne_regPortV _ _)
      · exact absurd hbad (regOrigV_ne_regHubV _ _)
      · exact absurd hbad (regOrigV_ne_regGadV _ _ _ _)
      · exact absurd hbad (regOrigV_ne_regGadV _ _ _ _)
    · rintro (h1 | h2)
      · obtain ⟨⟨j, hj⟩, _, heq⟩ := Finset.mem_image.mp h1
        have hv_eq : v = regOrigV j := (congrArg Subtype.val heq).symm
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact Or.inl ⟨i, hi, j, hj.1, hj.2, rfl, hv_eq⟩
      · obtain ⟨⟨p, hp⟩, _, heq⟩ := Finset.mem_image.mp h2
        have hv_eq : v = regPortV p := (congrArg Subtype.val heq).symm
        rw [Finset.mem_filter, Finset.mem_range] at hp
        exact Or.inr (Or.inl ⟨p, hp.1, Or.inl ⟨by rw [hp.2], hv_eq⟩⟩)
  have hdisj : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp hx2
    exact regOrigV_ne_regPortV j.1 p.1 (congrArg Subtype.val hp_eq).symm
  have hN1 : N1.card = regOrigDeg G i := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Subtype.ext (regOrigV_inj (congrArg Subtype.val h))), Finset.card_attach]
    unfold regOrigDeg vertexDegBool
    rw [List.countP_eq_length_filter]
    have hnd : (V0.filter fun w ↦ G.adjBool (V0.getD i 0) w).Nodup :=
      G.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun j _ ↦ V0.getD j 0) (fun j hj ↦ ?_)
      (fun j1 hj1 j2 hj2 heq ↦ ?_) (fun w hw ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff]
      refine ⟨?_, hj.2⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1, Option.getD_some]
      exact List.getElem_mem hj.1
    · rw [Finset.mem_filter, Finset.mem_range] at hj1 hj2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1.1,
        List.getElem?_eq_getElem hj2.1, Option.getD_some] at heq
      exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq
    · rw [List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff] at hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw.1
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩, ?_⟩
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hw.2
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hN2 : N2.card = D - regOrigDeg G i := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Subtype.ext (regPortV_inj (congrArg Subtype.val h))), Finset.card_attach]
    rw [← regPortOwners_count G hi, List.count_eq_countP, List.countP_eq_length_filter]
    have hcard_eq : ((Finset.range M).filter fun p ↦ owners.getD p 0 = i).card =
        ((List.range M).filter fun p ↦ decide (owners.getD p 0 = i)).length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext p; simp
    rw [hcard_eq]
    have hof : owners = (List.range M).map fun p ↦ owners.getD p 0 := by
      refine List.ext_getElem (by simp [M]) fun p hp1 _ ↦ ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1]
    have hlist : (owners.filter fun x ↦ x == i).length =
        ((List.range M).filter fun p ↦ decide (owners.getD p 0 = i)).length := by
      conv_lhs => rw [hof]
      rw [List.filter_map, List.length_map]
      congr 1
    exact hlist.symm
  have hlt : regOrigDeg G i < n := regOrigDeg_lt G hi
  have hDdef : D = 2 * n + 3 := rfl
  rw [hEq, Finset.card_union_of_disjoint hdisj, hN1, hN2]
  omega

private theorem regGraph_deg_port (G : Graph) (hn : 1 ≤ G.distinctVertices.length)
    {p : ℕ} (hp : p < (regPortOwners G).length)
    (hu : regPortV p ∈ (regGraph G).vertices) :
    (regGraph G).induced.degree ⟨regPortV p, hu⟩ = regDeg G := by
  classical
  set D := regDeg G
  set owners := regPortOwners G
  set M := owners.length
  have hDM : D ≤ M := regDeg_le_length_portOwners G hn
  have hD3 : 3 ≤ D := by dsimp [D, regDeg]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let ownerV : {v // v ∈ (regGraph G).vertices} :=
    ⟨regOrigV (owners.getD p 0), (mem_regGraph_vertices G _).mpr
      (Or.inl ⟨owners.getD p 0, regPortOwners_getD_lt G hp, rfl⟩)⟩
  let hubs : Finset {v // v ∈ (regGraph G).vertices} :=
    (Finset.range (D - 1)).attach.image fun s ↦
      ⟨regHubV ((p + M - s.1) % M), (mem_regGraph_vertices G _).mpr
        (Or.inr (Or.inr (Or.inl ⟨(p + M - s.1) % M, Nat.mod_lt _ (by omega), rfl⟩)))⟩
  have hEq : (regGraph G).induced.neighborFinset ⟨regPortV p, hu⟩ = insert ownerV hubs := by
    ext ⟨v, hv⟩
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    dsimp only
    rw [regGraph_adj_iff, Finset.mem_insert]
    constructor
    · rintro (⟨_, _, _, _, _, hbad, _⟩ | ⟨p', hp', ⟨hbad, _⟩ | ⟨hp_eq, rfl⟩⟩ |
        ⟨p', hp', s, hs, ⟨hbad, _⟩ | ⟨hp_eq, rfl⟩⟩ | ⟨_, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ |
        ⟨_, _, _, _, _, _, _, _, hbad, _⟩)
      · exact absurd hbad (regOrigV_ne_regPortV _ _).symm
      · exact absurd hbad (regOrigV_ne_regPortV _ _).symm
      · obtain rfl := regPortV_inj hp_eq
        exact Or.inl rfl
      · exact absurd hbad (regPortV_ne_regHubV _ _)
      · have hpeq : p = (p' + s) % M := regPortV_inj hp_eq
        have hp'M : p' < M := hp'
        right
        refine Finset.mem_image.mpr ⟨⟨s, Finset.mem_range.mpr hs⟩, Finset.mem_attach _ _, ?_⟩
        apply Subtype.ext
        dsimp only
        rw [hpeq, mod_add_sub_eq hp'M (by omega)]
      · exact absurd hbad (regPortV_ne_regHubV _ _)
      · exact absurd hbad (regPortV_ne_regGadV _ _ _ _)
      · exact absurd hbad (regPortV_ne_regGadV _ _ _ _)
    · rintro (heq | hhub)
      · exact Or.inr (Or.inl ⟨p, hp, Or.inr ⟨rfl, congrArg Subtype.val heq⟩⟩)
      · obtain ⟨⟨s, hs⟩, _, heq⟩ := Finset.mem_image.mp hhub
        have hs_lt : s < D - 1 := Finset.mem_range.mp hs
        have hv_eq : v = regHubV ((p + M - s) % M) := (congrArg Subtype.val heq).symm
        refine Or.inr (Or.inr (Or.inl ⟨(p + M - s) % M, Nat.mod_lt _ (by omega), s, hs_lt,
          Or.inr ⟨?_, hv_eq⟩⟩))
        have hback : ((p + M - s) % M + s) % M = p := by
          rw [Nat.mod_add_mod]
          have h1 : p + M - s + s = p + M := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
        exact congrArg regPortV hback.symm
  have hnot : ownerV ∉ hubs := by
    intro hmem
    obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hmem
    exact regOrigV_ne_regHubV _ _ (congrArg Subtype.val heq).symm
  have hhubs_card : hubs.card = D - 1 := by
    rw [Finset.card_image_of_injective _ (fun s1 s2 h ↦ Subtype.ext (mod_sub_inj hp
      (by have := Finset.mem_range.mp s1.2; omega)
      (by have := Finset.mem_range.mp s2.2; omega)
      (regHubV_inj (congrArg Subtype.val h)))), Finset.card_attach, Finset.card_range]
  rw [hEq, Finset.card_insert_of_notMem hnot, hhubs_card]
  omega

private theorem regGraph_deg_hub (G : Graph) (hn : 1 ≤ G.distinctVertices.length)
    {p : ℕ} (hp : p < (regPortOwners G).length)
    (hu : regHubV p ∈ (regGraph G).vertices) :
    (regGraph G).induced.degree ⟨regHubV p, hu⟩ = regDeg G := by
  classical
  set D := regDeg G
  set M := (regPortOwners G).length
  have hDM : D ≤ M := regDeg_le_length_portOwners G hn
  have hD3 : 3 ≤ D := by dsimp [D, regDeg]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let zV : {v // v ∈ (regGraph G).vertices} :=
    ⟨regGadV D p 1, (mem_regGraph_vertices G _).mpr
      (Or.inr (Or.inr (Or.inr ⟨p, hp, 1, by omega, rfl⟩)))⟩
  let ports : Finset {v // v ∈ (regGraph G).vertices} :=
    (Finset.range (D - 1)).attach.image fun s ↦
      ⟨regPortV ((p + s.1) % M), (mem_regGraph_vertices G _).mpr
        (Or.inr (Or.inl ⟨(p + s.1) % M, Nat.mod_lt _ (by omega), rfl⟩))⟩
  have hEq : (regGraph G).induced.neighborFinset ⟨regHubV p, hu⟩ = insert zV ports := by
    ext ⟨v, hv⟩
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    dsimp only
    rw [regGraph_adj_iff, Finset.mem_insert]
    constructor
    · rintro (⟨_, _, _, _, _, hbad, _⟩ | ⟨_, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ |
        ⟨p', _, s, hs, ⟨hp_eq, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨p', _, ⟨hp_eq, rfl⟩ | ⟨hbad, _⟩⟩ |
        ⟨_, _, _, _, _, _, _, _, hbad, _⟩)
      · exact absurd hbad (regOrigV_ne_regHubV _ _).symm
      · exact absurd hbad (regOrigV_ne_regHubV _ _).symm
      · exact absurd hbad (regPortV_ne_regHubV _ _).symm
      · obtain rfl := regHubV_inj hp_eq
        exact Or.inr (Finset.mem_image.mpr
          ⟨⟨s, Finset.mem_range.mpr hs⟩, Finset.mem_attach _ _, rfl⟩)
      · exact absurd hbad (regPortV_ne_regHubV _ _).symm
      · obtain rfl := regHubV_inj hp_eq
        exact Or.inl rfl
      · exact absurd hbad (regHubV_ne_regGadV _ _ _ _)
      · exact absurd hbad (regHubV_ne_regGadV _ _ _ _)
    · rintro (heq | hport)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, Or.inl ⟨rfl, congrArg Subtype.val heq⟩⟩)))
      · obtain ⟨⟨s, hs⟩, _, heq⟩ := Finset.mem_image.mp hport
        exact Or.inr (Or.inr (Or.inl ⟨p, hp, s, Finset.mem_range.mp hs,
          Or.inl ⟨rfl, (congrArg Subtype.val heq).symm⟩⟩))
  have hnot : zV ∉ ports := by
    intro hmem
    obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hmem
    exact regPortV_ne_regGadV _ _ _ _ (congrArg Subtype.val heq)
  have hports_card : ports.card = D - 1 := by
    rw [Finset.card_image_of_injective _ (fun s1 s2 h ↦ Subtype.ext (mod_add_inj hp
      (by have := Finset.mem_range.mp s1.2; omega)
      (by have := Finset.mem_range.mp s2.2; omega)
      (regPortV_inj (congrArg Subtype.val h)))), Finset.card_attach, Finset.card_range]
  rw [hEq, Finset.card_insert_of_notMem hnot, hports_card]
  omega

private theorem regGraph_adj_gad_iff (G : Graph) {p a v : ℕ} (hp : p < (regPortOwners G).length)
    (ha : a < regDeg G + 2) :
    (regGraph G).toSimpleGraph.Adj (regGadV (regDeg G) p a) v ↔
      (a = 1 ∧ v = regHubV p) ∨
      ∃ b < regDeg G + 2, b ≠ a ∧ isGadgetNonEdgeSym a b = false ∧
        v = regGadV (regDeg G) p b := by
  rw [regGraph_adj_iff]
  constructor
  · rintro (⟨_, _, _, _, _, hbad, _⟩ | ⟨_, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ |
      ⟨_, _, _, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨p', _, ⟨hbad, _⟩ | ⟨hp_eq, rfl⟩⟩ |
      ⟨p', _, a', ha', b, hb, hab, hneG, heq, rfl⟩)
    · exact absurd hbad (regOrigV_ne_regGadV _ _ _ _).symm
    · exact absurd hbad (regOrigV_ne_regGadV _ _ _ _).symm
    · exact absurd hbad (regPortV_ne_regGadV _ _ _ _).symm
    · exact absurd hbad (regHubV_ne_regGadV _ _ _ _).symm
    · exact absurd hbad (regPortV_ne_regGadV _ _ _ _).symm
    · exact absurd hbad (regHubV_ne_regGadV _ _ _ _).symm
    · obtain ⟨rfl, ha1⟩ := regGadV_inj ha (by dsimp [regDeg]; omega) hp_eq
      exact Or.inl ⟨ha1, rfl⟩
    · obtain ⟨rfl, ha'a⟩ := regGadV_inj ha ha' heq
      subst ha'a
      exact Or.inr ⟨b, hb, hab.symm, hneG, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨b, hb, hba, hneG, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, a, ha, b, hb, hba.symm, hneG, rfl, rfl⟩)))

private theorem regGraph_deg_gad (G : Graph) {p a : ℕ} (hp : p < (regPortOwners G).length)
    (ha : a < regDeg G + 2) (hu : regGadV (regDeg G) p a ∈ (regGraph G).vertices) :
    (regGraph G).induced.degree ⟨regGadV (regDeg G) p a, hu⟩ = regDeg G := by
  classical
  set D := regDeg G
  have hDodd : D % 2 = 1 := by dsimp [D, regDeg]; omega
  have hD3 : 3 ≤ D := by dsimp [D, regDeg]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let gNbrs : Finset {v // v ∈ (regGraph G).vertices} :=
    ((Finset.range (D + 2)).filter fun b ↦ b ≠ a ∧ isGadgetNonEdgeSym a b = false).attach.image
      fun b ↦ ⟨regGadV D p b.1, (mem_regGraph_vertices G _).mpr
        (Or.inr (Or.inr (Or.inr ⟨p, hp, b.1,
          Finset.mem_range.mp (Finset.mem_filter.mp b.2).1, rfl⟩)))⟩
  have hgNbrs_mem : ∀ w : {v // v ∈ (regGraph G).vertices}, w ∈ gNbrs ↔
      ∃ b < D + 2, b ≠ a ∧ isGadgetNonEdgeSym a b = false ∧ w.1 = regGadV D p b := by
    intro w
    simp only [gNbrs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨b, ⟨hb, hba, hne⟩, heq⟩ ↦ ⟨b, hb, hba, hne, (congrArg Subtype.val heq).symm⟩,
      fun ⟨b, hb, hba, hne, heq⟩ ↦ ⟨b, ⟨hb, hba, hne⟩, Subtype.ext heq.symm⟩⟩
  have hgNbrs_card : gNbrs.card = if a = 1 then D - 1 else D := by
    rw [Finset.card_image_of_injective _ (fun b1 b2 h ↦ Subtype.ext
      (regGadV_inj (Finset.mem_range.mp (Finset.mem_filter.mp b1.2).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp b2.2).1) (congrArg Subtype.val h)).2),
      Finset.card_attach]
    have htot : ((Finset.range (D + 2)).filter fun b ↦ b ≠ a).card = D + 1 := by
      have hEq :
          ((Finset.range (D + 2)).filter fun b ↦ b ≠ a) = (Finset.range (D + 2)).erase a := by
        ext b; simp [and_comm]
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_range.mpr ha), Finset.card_range]; omega
    have hsplit : ((Finset.range (D + 2)).filter fun b ↦
          b ≠ a ∧ isGadgetNonEdgeSym a b = false).card +
        ((Finset.range (D + 2)).filter fun b ↦
          b ≠ a ∧ isGadgetNonEdgeSym a b = true).card =
        ((Finset.range (D + 2)).filter fun b ↦ b ≠ a).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        cases isGadgetNonEdgeSym a b <;> simp
      · rw [Finset.disjoint_left]; intro b hb1 hb2
        simp only [Finset.mem_filter] at hb1 hb2; rw [hb1.2.2] at hb2; cases hb2.2.2
    have hnn := card_gadget_nonNeighbors hDodd hD3 ha
    split_ifs at hnn ⊢ <;> omega
  by_cases ha1 : a = 1
  · subst ha1
    let hV : {v // v ∈ (regGraph G).vertices} :=
      ⟨regHubV p, (mem_regGraph_vertices G _).mpr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))⟩
    have hEq : (regGraph G).induced.neighborFinset ⟨regGadV D p 1, hu⟩ = insert hV gNbrs := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
      dsimp only
      rw [regGraph_adj_gad_iff G hp ha, Finset.mem_insert, hgNbrs_mem]
      exact ⟨fun h ↦ h.imp (fun h1 ↦ Subtype.ext h1.2) id,
        fun h ↦ h.imp (fun h1 ↦ ⟨rfl, congrArg Subtype.val h1⟩) id⟩
    have hnot : hV ∉ gNbrs := by
      rw [hgNbrs_mem]; rintro ⟨_, _, _, _, heq⟩; exact regHubV_ne_regGadV _ _ _ _ heq
    rw [hEq, Finset.card_insert_of_notMem hnot, hgNbrs_card]
    simp only [↓reduceIte]; omega
  · have hEq : (regGraph G).induced.neighborFinset ⟨regGadV D p a, hu⟩ = gNbrs := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
      dsimp only
      rw [regGraph_adj_gad_iff G hp ha, hgNbrs_mem]
      exact ⟨fun h ↦ h.resolve_left (fun h1 ↦ ha1 h1.1), Or.inr⟩
    rw [hEq, hgNbrs_card]
    simp only [ha1, ↓reduceIte]
    rfl

private theorem regGraph_isRegular (G : Graph) (hn : 1 ≤ G.distinctVertices.length) :
    (regGraph G).induced.IsRegularOfDegree (regDeg G) := by
  intro ⟨u, hu⟩
  rcases (mem_regGraph_vertices G u).mp hu with
    ⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, a, ha, rfl⟩
  · exact regGraph_deg_orig G hi hu
  · exact regGraph_deg_port G hn hp hu
  · exact regGraph_deg_hub G hn hp hu
  · exact regGraph_deg_gad G hp ha hu

/-! #### Domination Number Equivalence `γ(regGraph G) = γ(G) + 2M` -/

private theorem regGraph_gadget_card_ge_two {G : Graph}
    {S : Finset ℕ} (hdom : ∀ v ∈ (regGraph G).vertices,
      v ∈ S ∨ ∃ s ∈ S, (regGraph G).toSimpleGraph.Adj v s)
    {p : ℕ} (hp : p < (regPortOwners G).length) :
    let D := regDeg G
    let B : Finset ℕ := insert (regHubV p) ((Finset.range (D + 2)).image (regGadV D p))
    2 ≤ (S ∩ B).card := by
  set D := regDeg G
  set B : Finset ℕ := insert (regHubV p) ((Finset.range (D + 2)).image (regGadV D p))
  have hDodd : D % 2 = 1 := by dsimp [D, regDeg]; omega
  have hD3 : 3 ≤ D := by dsimp [D, regDeg]; omega
  have hnbr_sub : ∀ a < D + 2, ∀ s : ℕ, (regGraph G).toSimpleGraph.Adj (regGadV D p a) s →
      s ∈ B := by
    intro a ha s hadj
    rcases (regGraph_adj_gad_iff G hp ha).mp hadj with ⟨_, rfl⟩ | ⟨b, hb, _, _, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩)
  have hg0_mem : regGadV D p 0 ∈ (regGraph G).vertices :=
    (mem_regGraph_vertices G _).mpr (Or.inr (Or.inr (Or.inr ⟨p, hp, 0, by omega, rfl⟩)))
  obtain ⟨s1, hs1S, hs1B⟩ : ∃ s1 ∈ S, s1 ∈ B := by
    rcases hdom _ hg0_mem with h0S | ⟨s, hsS, hadj⟩
    · exact ⟨regGadV D p 0, h0S, Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)⟩
    · exact ⟨s, hsS, hnbr_sub 0 (by omega) s hadj⟩
  have hex_miss : ∃ a < D + 2, regGadV D p a ≠ s1 ∧
      ¬ (regGraph G).toSimpleGraph.Adj (regGadV D p a) s1 := by
    rcases Finset.mem_insert.mp hs1B with rfl | hs1G
    · refine ⟨0, by omega, (regHubV_ne_regGadV _ _ _ _).symm, fun hadj ↦ ?_⟩
      rcases (regGraph_adj_gad_iff G hp (by omega)).mp hadj with ⟨h01, _⟩ | ⟨_, _, _, _, hbad⟩
      · omega
      · exact regHubV_ne_regGadV _ _ _ _ hbad
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs1G
      have hb_lt : b < D + 2 := Finset.mem_range.mp hb
      have hnn_pos : 0 < ((Finset.range (D + 2)).filter fun a ↦
          a ≠ b ∧ isGadgetNonEdgeSym b a = true).card := by
        rw [card_gadget_nonNeighbors hDodd hD3 hb_lt]; split_ifs <;> omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hnn_pos
      rw [Finset.mem_filter, Finset.mem_range] at ha
      refine ⟨a, ha.1, fun heq ↦ ha.2.1 (regGadV_inj ha.1 hb_lt heq).2, fun hadj ↦ ?_⟩
      rcases (regGraph_adj_gad_iff G hp ha.1).mp hadj with ⟨_, hbad⟩ | ⟨b', hb', _, hneG, heq⟩
      · exact regHubV_ne_regGadV _ _ _ _ hbad.symm
      · obtain ⟨_, rfl⟩ := regGadV_inj hb_lt hb' heq
        have hsym : isGadgetNonEdgeSym a b = isGadgetNonEdgeSym b a := by
          unfold isGadgetNonEdgeSym
          rcases Nat.lt_or_gt_of_ne ha.2.1 with hlt | hgt
          · simp [hlt, Nat.not_lt_of_gt hlt]
          · simp [hgt, Nat.not_lt_of_gt hgt]
        rw [hsym, ha.2.2] at hneG; cases hneG
  obtain ⟨a, ha, hne1, hnadj1⟩ := hex_miss
  have hga_mem : regGadV D p a ∈ (regGraph G).vertices :=
    (mem_regGraph_vertices G _).mpr (Or.inr (Or.inr (Or.inr ⟨p, hp, a, ha, rfl⟩)))
  obtain ⟨s2, hs2S, hs2B, hs2ne⟩ : ∃ s2 ∈ S, s2 ∈ B ∧ s2 ≠ s1 := by
    rcases hdom _ hga_mem with haS | ⟨s2, hs2S, hadj⟩
    · exact ⟨regGadV D p a, haS, Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩), hne1⟩
    · exact ⟨s2, hs2S, hnbr_sub a ha s2 hadj, fun h ↦ hnadj1 (h ▸ hadj)⟩
  have hsub : {s1, s2} ⊆ S ∩ B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_inter.mpr ⟨hs1S, hs1B⟩
    · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_inter.mpr ⟨hs2S, hs2B⟩
  calc 2 = ({s1, s2} : Finset ℕ).card := (Finset.card_pair hs2ne.symm).symm
    _ ≤ (S ∩ B).card := Finset.card_le_card hsub

/-- Correctness of `domToRegularDom`:
`domToRegularDom x ∈ RegularDominatingSet ↔ x ∈ DominatingSet`. -/
theorem domToRegularDom_mem_iff (x : DominatingSetInstance) :
    domToRegularDom x ∈ RegularDominatingSet ↔ x ∈ DominatingSet := by
  classical
  rcases x with ⟨G, k⟩
  unfold domToRegularDom
  set V0 := G.distinctVertices
  set n := V0.length
  set D := regDeg G
  set owners := regPortOwners G
  set M := owners.length
  have hcardV : G.vertices.toFinset.card = n := G.length_distinctVertices.symm
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte]
    have hVempty : G.vertices = [] := by
      cases hv : G.vertices with
      | nil => rfl
      | cons a _ =>
        have hpos : 0 < n :=
          List.length_pos_of_mem (Graph.mem_distinctVertices.mpr (hv ▸ List.mem_cons_self))
        omega
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, regYesInstance_mem, true_iff]
      rw [mem_DominatingSet_iff]
      exact ⟨∅, by simp, by simp [hVempty], by simp⟩
    · simp only [hk0, ↓reduceIte, regNoInstance_notMem, false_iff]
      intro hdom
      have hk := (mem_DominatingSet_iff_exists_card_le.mp hdom).1
      omega
  · have hn1 : 1 ≤ n := by omega
    have hDM : D ≤ M := regDeg_le_length_portOwners G hn1
    have hD3 : 3 ≤ D := by dsimp [D, regDeg]; omega
    simp only [hn0, ↓reduceIte]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      have hreg_ne : (regGraph G).vertices ≠ [] := by
        intro h
        have h0 : regOrigV 0 ∈ (regGraph G).vertices :=
          (mem_regGraph_vertices G _).mpr (Or.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn1, rfl⟩)
        rw [h] at h0; simp at h0
      have hreg_ex : ∃ d : ℕ, (regGraph G).induced.IsRegularOfDegree d :=
        ⟨D, regGraph_isRegular G hn1⟩
      simp only [RegularDominatingSet, Set.mem_ofPred_eq, hreg_ne, ne_eq, not_false_eq_true,
        true_and, hreg_ex]
      rw [mem_DominatingSet_iff_exists_card_le, mem_DominatingSet_iff_exists_card_le, hcardV]
      have hcard_reg : k + 2 * M ≤ (regGraph G).vertices.toFinset.card := by
        let S0 : Finset ℕ := (Finset.range n).image regOrigV ∪
          (Finset.range M).image regPortV ∪ (Finset.range M).image regHubV
        have hsub : S0 ⊆ (regGraph G).vertices.toFinset := by
          intro w hw
          rw [List.mem_toFinset, mem_regGraph_vertices]
          simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
          rcases hw with (⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
          · exact Or.inl ⟨i, hi, rfl⟩
          · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))
        have hd1 : Disjoint ((Finset.range n).image regOrigV)
            ((Finset.range M).image regPortV) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h2
          exact regOrigV_ne_regPortV i p hp.symm
        have hd2 : Disjoint ((Finset.range n).image regOrigV ∪ (Finset.range M).image regPortV)
            ((Finset.range M).image regHubV) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2
          rcases Finset.mem_union.mp h1 with ha | hb
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha; exact regOrigV_ne_regHubV i q hi
          · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hb; exact regPortV_ne_regHubV p q hp
        have hS0card : S0.card = n + 2 * M := by
          simp only [S0, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_image_of_injective _ (fun _ _ h ↦ regOrigV_inj h),
            Finset.card_image_of_injective _ (fun _ _ h ↦ regPortV_inj h),
            Finset.card_image_of_injective _ (fun _ _ h ↦ regHubV_inj h),
            Finset.card_range]
          omega
        exact (by omega : k + 2 * M ≤ S0.card).trans (Finset.card_le_card hsub)
      simp only [hcard_reg, hkn, true_and]
      constructor
      · rintro ⟨S, _, hSdom, hScard⟩
        let B : ℕ → Finset ℕ := fun p ↦
          insert (regHubV p) ((Finset.range (D + 2)).image (regGadV D p))
        let allB : Finset ℕ := (Finset.range M).biUnion B
        have hBdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) B := by
          intro p1 _ p2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw1 hw2
          rcases Finset.mem_insert.mp hw1 with rfl | hg1
          · rcases Finset.mem_insert.mp hw2 with heq | hg2
            · exact hne (regHubV_inj heq)
            · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hg2
              exact regHubV_ne_regGadV p1 D p2 a ha.symm
          · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hg1
            rcases Finset.mem_insert.mp hw2 with heq | hg2
            · exact regHubV_ne_regGadV p2 D p1 a1 heq.symm
            · obtain ⟨a2, ha2, heq⟩ := Finset.mem_image.mp hg2
              exact hne (regGadV_inj (Finset.mem_range.mp ha1)
                (Finset.mem_range.mp ha2) heq.symm).1
        have hBall_card : 2 * M ≤ (S ∩ allB).card := by
          have hEq : S ∩ allB = (Finset.range M).biUnion fun p ↦ S ∩ B p := by
            ext w
            simp only [allB, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
            exact ⟨fun ⟨h1, a, ha, h2⟩ ↦ ⟨a, ha, h1, h2⟩, fun ⟨a, ha, h1, h2⟩ ↦ ⟨h1, a, ha, h2⟩⟩
          rw [hEq, Finset.card_biUnion]
          · calc 2 * M = ∑ _p ∈ Finset.range M, 2 := by simp [mul_comm]
              _ ≤ ∑ p ∈ Finset.range M, (S ∩ B p).card :=
                Finset.sum_le_sum fun p hp ↦
                  regGraph_gadget_card_ge_two hSdom (Finset.mem_range.mp hp)
          · intro p1 hp1 p2 hp2 hne
            exact (hBdisj hp1 hp2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
        let decode : ℕ → ℕ := fun w ↦
          if w % 4 = 0 then w / 4 else owners.getD (w / 4) 0
        let idxSet : Finset ℕ := ((S \ allB).image decode).filter (· < n)
        let S0 : Finset ℕ := idxSet.image fun i ↦ V0.getD i 0
        have hS0_card : S0.card ≤ k := by
          have h1 : (S \ allB).card + (S ∩ allB).card = S.card :=
            Finset.card_sdiff_add_card_inter S allB
          calc S0.card ≤ idxSet.card := Finset.card_image_le
            _ ≤ ((S \ allB).image decode).card := Finset.card_filter_le _ _
            _ ≤ (S \ allB).card := Finset.card_image_le
            _ ≤ k := by omega
        refine ⟨S0, fun v hv ↦ ?_, fun v hv ↦ ?_, hS0_card⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          have hi_lt : i < n := (Finset.mem_filter.mp hi).2
          have hmem : V0.getD i 0 ∈ V0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
            exact List.getElem_mem hi_lt
          exact Graph.mem_distinctVertices.mp hmem
        · obtain ⟨i, hi, hv_eq⟩ : ∃ i < n, V0.getD i 0 = v := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hv)
            exact ⟨i, hi, List.getD_eq_getElem V0 0 hi⟩
          have hmem_reg : regOrigV i ∈ (regGraph G).vertices :=
            (mem_regGraph_vertices G _).mpr (Or.inl ⟨i, hi, rfl⟩)
          have hnot_allB_orig : ∀ j, regOrigV j ∉ allB := by
            intro j h
            simp only [allB, B, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image] at h
            rcases h with ⟨p, _, heq | ⟨a, _, heq⟩⟩
            · exact regOrigV_ne_regHubV j p heq
            · exact regOrigV_ne_regGadV j D p a heq.symm
          have hnot_allB_port : ∀ p, regPortV p ∉ allB := by
            intro p h
            simp only [allB, B, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image] at h
            rcases h with ⟨q, _, heq | ⟨a, _, heq⟩⟩
            · exact regPortV_ne_regHubV p q heq
            · exact regPortV_ne_regGadV p D q a heq.symm
          rcases hSdom _ hmem_reg with hiS | ⟨s, hsS, hadj⟩
          · left
            refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨regOrigV i, Finset.mem_sdiff.mpr ⟨hiS, hnot_allB_orig i⟩, ?_⟩, hi⟩, hv_eq⟩
            simp [decode, regOrigV]
          · rw [regGraph_adj_iff] at hadj
            rcases hadj with ⟨i', _, j, hj, hadjG, hi_eq, rfl⟩ |
              ⟨p, _, ⟨hi_eq, rfl⟩ | ⟨hbad, _⟩⟩ |
              ⟨_, _, _, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ |
              ⟨_, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ |
              ⟨_, _, _, _, _, _, _, _, hbad, _⟩
            · obtain rfl := regOrigV_inj hi_eq
              right
              refine ⟨V0.getD j 0, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨regOrigV j, Finset.mem_sdiff.mpr
                  ⟨hsS, hnot_allB_orig j⟩, by simp [decode, regOrigV]⟩, hj⟩, rfl⟩,
                hv_eq ▸ hadjG⟩
            · have hieq : owners.getD p 0 = i := (regOrigV_inj hi_eq).symm
              left
              refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                ⟨regPortV p, Finset.mem_sdiff.mpr ⟨hsS, hnot_allB_port p⟩, ?_⟩, hi⟩, hv_eq⟩
              have hmod : regPortV p % 4 = 1 := by unfold regPortV; omega
              have hdiv : regPortV p / 4 = p := by unfold regPortV; omega
              dsimp only [decode]
              rw [hmod, hdiv]
              simpa using hieq
            · exact absurd hbad (regOrigV_ne_regPortV _ _)
            · exact absurd hbad (regOrigV_ne_regHubV _ _)
            · exact absurd hbad (regOrigV_ne_regPortV _ _)
            · exact absurd hbad (regOrigV_ne_regHubV _ _)
            · exact absurd hbad (regOrigV_ne_regGadV _ _ _ _)
            · exact absurd hbad (regOrigV_ne_regGadV _ _ _ _)
      · rintro ⟨S0, hS0V, hS0dom, hS0card⟩
        let origDom : Finset ℕ :=
          ((Finset.range n).filter fun i ↦ V0.getD i 0 ∈ S0).image regOrigV
        let hubDom : Finset ℕ := (Finset.range M).image regHubV
        let gad0Dom : Finset ℕ := (Finset.range M).image (regGadV D · 0)
        let S : Finset ℕ := origDom ∪ hubDom ∪ gad0Dom
        have hSV : ∀ w ∈ S, w ∈ (regGraph G).vertices := by
          intro w hw
          rw [mem_regGraph_vertices]
          simp only [S, origDom, hubDom, gad0Dom, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_range] at hw
          rcases hw with (⟨i, ⟨hi, _⟩, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
          · exact Or.inl ⟨i, hi, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨p, hp, 0, by omega, rfl⟩))
        have hScard : S.card ≤ k + 2 * M := by
          have h1 : origDom.card ≤ S0.card := by
            calc origDom.card ≤ ((Finset.range n).filter fun i ↦ V0.getD i 0 ∈ S0).card :=
                  Finset.card_image_le
              _ ≤ S0.card := by
                  refine Finset.card_le_card_of_injOn (fun i ↦ V0.getD i 0)
                    (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun i hi j hj heq ↦ ?_)
                  have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                  have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
                    List.getElem?_eq_getElem hj', Option.getD_some] at heq
                  exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq
          have h2 : hubDom.card ≤ M := Finset.card_image_le.trans (by simp)
          have h3 : gad0Dom.card ≤ M := Finset.card_image_le.trans (by simp)
          calc S.card ≤ (origDom ∪ hubDom).card + gad0Dom.card := Finset.card_union_le _ _
            _ ≤ origDom.card + hubDom.card + gad0Dom.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ k + 2 * M := by omega
        refine ⟨S, hSV, fun w hw ↦ ?_, hScard⟩
        rcases (mem_regGraph_vertices G w).mp hw with
          ⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, a, ha, rfl⟩
        · have hv_mem : V0.getD i 0 ∈ G.vertices := by
            rw [List.getD_eq_getElem V0 0 hi]
            exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
          rcases hS0dom (V0.getD i 0) hv_mem with hvS0 | ⟨s, hsS0, hadj⟩
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr
                ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hvS0⟩, rfl⟩)))
          · obtain ⟨j, hj, rfl⟩ :=
              List.getElem_of_mem (Graph.mem_distinctVertices.mpr (hS0V s hsS0))
            have hgetj : V0.getD j 0 = V0[j] := List.getD_eq_getElem V0 0 hj
            refine Or.inr ⟨regOrigV j, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hj, hgetj ▸ hsS0⟩, rfl⟩)), ?_⟩
            rw [regGraph_adj_iff]
            exact Or.inl ⟨i, hi, j, hj, hgetj ▸ hadj, rfl, rfl⟩
        · refine Or.inr ⟨regHubV p, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩)), ?_⟩
          rw [regGraph_adj_iff]
          exact Or.inr (Or.inr (Or.inl ⟨p, hp, 0, by omega, Or.inr ⟨by
            simp [Nat.mod_eq_of_lt hp], rfl⟩⟩))
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩)))
        · by_cases ha0 : a = 0
          · subst ha0
            exact Or.inl (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩))
          · by_cases ha1 : a = 1
            · subst ha1
              refine Or.inr ⟨regHubV p, Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩)), ?_⟩
              rw [regGraph_adj_iff]
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩)))
            · refine Or.inr ⟨regGadV D p 0, Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩), ?_⟩
              rw [regGraph_adj_iff]
              refine Or.inr (Or.inr (Or.inr (Or.inr
                ⟨p, hp, a, ha, 0, by omega, ha0, ?_, rfl, rfl⟩)))
              have hnotlt : ¬ a < 0 := Nat.not_lt_zero a
              simp [isGadgetNonEdgeSym, hnotlt, isGadgetNonEdge, ha1]
    · simp only [hkn, ↓reduceIte, regNoInstance_notMem, false_iff]
      intro hdom
      have hk := (mem_DominatingSet_iff_exists_card_le.mp hdom).1
      omega

/-! #### Polynomial-Time Certificate for `domToRegularDom` -/

private theorem computableInPolyTime_regPortOwners :
    ComputableInPolyTime regPortOwners encGraph (encList encUnary) := by
  have hdist := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hrange : ComputableInPolyTime (fun G : Graph ↦ List.range G.distinctVertices.length)
      encGraph (encList encUnary) := by fun_prop
  have hdeg : ComputableInPolyTime (fun p : Graph × ℕ ↦ regOrigDeg p.1 p.2)
      (encPair encGraph encUnary) encUnary := by
    unfold regOrigDeg
    have hv : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices.getD p.2 0)
        (encPair encGraph encUnary) encNat :=
      listGetDWithInput (hdist.comp (by fun_prop)) (by fun_prop) 0
    exact computableInPolyTime_vertexDegBool.comp ((by fun_prop :
      ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1) (encPair encGraph encUnary) encGraph).prod hv)
  have hbody : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        List.replicate (2 * p.1.distinctVertices.length + 3 - regOrigDeg p.1 p.2) p.2)
      (encPair encGraph encUnary) (encList encUnary) := by
    have heq : (fun p : Graph × ℕ ↦
        List.replicate (2 * p.1.distinctVertices.length + 3 - regOrigDeg p.1 p.2) p.2) =
        fun p ↦ (List.range (2 * p.1.distinctVertices.length + 3 - regOrigDeg p.1 p.2)).map
          fun _ ↦ p.2 := by
      funext p; simp
    rw [heq]
    have hn' : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices.length)
        (encPair encGraph encUnary) encUnary := hn.comp (by fun_prop)
    have hcnt : ComputableInPolyTime
        (fun p : Graph × ℕ ↦ 2 * p.1.distinctVertices.length + 3 - regOrigDeg p.1 p.2)
        (encPair encGraph encUnary) encUnary := by fun_prop
    exact mapWithInput (range.comp hcnt) (by fun_prop)
  unfold regPortOwners
  exact flatMapWithInput hrange hbody

private theorem computableInPolyTime_regVertices :
    ComputableInPolyTime regVertices encGraph (encList encNat) := by
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by
    have := Graph.computableInPolyTime_distinctVertices; fun_prop
  have hD : ComputableInPolyTime (fun G : Graph ↦ 2 * G.distinctVertices.length + 3)
      encGraph encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun G : Graph ↦ (regPortOwners G).length)
      encGraph encUnary := (length_list encUnary).comp computableInPolyTime_regPortOwners
  have hV1 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range G.distinctVertices.length).map regOrigV)
      encGraph (encList encNat) :=
    (map (unary_to_binary.comp (show ComputableInPolyTime regOrigV encUnary encUnary by
      unfold regOrigV; fun_prop))).comp (range.comp hn)
  have hV2 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range (regPortOwners G).length).map regPortV)
      encGraph (encList encNat) :=
    (map (unary_to_binary.comp (show ComputableInPolyTime regPortV encUnary encUnary by
      unfold regPortV; fun_prop))).comp (range.comp hM)
  have hV3 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range (regPortOwners G).length).map regHubV)
      encGraph (encList encNat) :=
    (map (unary_to_binary.comp (show ComputableInPolyTime regHubV encUnary encUnary by
      unfold regHubV; fun_prop))).comp (range.comp hM)
  have hV4 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range (regPortOwners G).length).flatMap fun p ↦
        (List.range (2 * G.distinctVertices.length + 3 + 2)).map fun a ↦
          regGadV (2 * G.distinctVertices.length + 3) p a)
      encGraph (encList encNat) := by
    have hD' : ComputableInPolyTime (fun gp : Graph × ℕ ↦ 2 * gp.1.distinctVertices.length + 3)
        (encPair encGraph encUnary) encUnary := hD.comp (by fun_prop)
    have hDq : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ 2 * q.1.1.distinctVertices.length + 3)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := hD'.comp (by fun_prop)
    have hval : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦
          regGadV (2 * q.1.1.distinctVertices.length + 3) q.1.2 q.2)
        (encPair (encPair encGraph encUnary) encUnary) encNat := by
      unfold regGadV; exact unary_to_binary.comp (by fun_prop)
    exact flatMapWithInput (range.comp hM) (mapWithInput (by fun_prop) hval)
  unfold regVertices
  exact listAppend' (listAppend' (listAppend' hV1 hV2) hV3) hV4

private theorem computableInPolyTime_regEdges :
    ComputableInPolyTime regEdges encGraph (encList (encPair encNat encNat)) := by
  have hdist := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hD : ComputableInPolyTime (fun G : Graph ↦ 2 * G.distinctVertices.length + 3)
      encGraph encUnary := by fun_prop
  have howners := computableInPolyTime_regPortOwners
  have hM : ComputableInPolyTime (fun G : Graph ↦ (regPortOwners G).length)
      encGraph encUnary := (length_list encUnary).comp howners
  have hD' : ComputableInPolyTime (fun gp : Graph × ℕ ↦ 2 * gp.1.distinctVertices.length + 3)
      (encPair encGraph encUnary) encUnary := hD.comp (by fun_prop)
  have hE1 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range G.distinctVertices.length).flatMap fun i ↦
        ((List.range G.distinctVertices.length).filter fun j ↦
          decide (i < j) &&
            G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
          fun j ↦ (regOrigV i, regOrigV j))
      encGraph (encList (encPair encNat encNat)) := by
    have hpred : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 < q.2) &&
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by
      have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
      have hV0q := hdist.comp hG
      have hvi := listGetDWithInput hV0q (by fun_prop :
        ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary) 0
      have hvj := listGetDWithInput hV0q (by fun_prop :
        ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary) 0
      have hadj := Graph.computableInPolyTime_adjBool_comp hG hvi hvj
      fun_prop
    have hpair : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ (regOrigV q.1.2, regOrigV q.2))
        (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) := by
      unfold regOrigV
      exact (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact flatMapWithInput (range.comp hn)
      (mapWithInput (filterWithInput (range.comp (hn.comp (by fun_prop))) hpred) hpair)
  have hE2 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range (regPortOwners G).length).map fun p ↦
        (regOrigV ((regPortOwners G).getD p 0), regPortV p))
      encGraph (encList (encPair encNat encNat)) := by
    have hown : ComputableInPolyTime (fun gp : Graph × ℕ ↦ (regPortOwners gp.1).getD gp.2 0)
        (encPair encGraph encUnary) encUnary :=
      listGetDWithInput (howners.comp (by fun_prop)) (by fun_prop) 0
    have hpair : ComputableInPolyTime
        (fun gp : Graph × ℕ ↦ (regOrigV ((regPortOwners gp.1).getD gp.2 0), regPortV gp.2))
        (encPair encGraph encUnary) (encPair encNat encNat) := by
      unfold regOrigV regPortV
      exact (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact mapWithInput (range.comp hM) hpair
  have hE3 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range (regPortOwners G).length).flatMap fun p ↦
        (List.range (2 * G.distinctVertices.length + 3 - 1)).map fun s ↦
          (regHubV p, regPortV ((p + s) % (regPortOwners G).length)))
      encGraph (encList (encPair encNat encNat)) := by
    have hpair : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦
          (regHubV q.1.2, regPortV ((q.1.2 + q.2) % (regPortOwners q.1.1).length)))
        (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) := by
      unfold regHubV regPortV
      have hMq : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ (regPortOwners q.1.1).length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := hM.comp (by fun_prop)
      have hmod := unary_mod' (by fun_prop : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.2 + q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary) hMq
      exact (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact flatMapWithInput (range.comp hM) (mapWithInput (by fun_prop) hpair)
  have hE4 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range (regPortOwners G).length).map fun p ↦
        (regHubV p, regGadV (2 * G.distinctVertices.length + 3) p 1))
      encGraph (encList (encPair encNat encNat)) := by
    have hpair : ComputableInPolyTime
        (fun gp : Graph × ℕ ↦
          (regHubV gp.2, regGadV (2 * gp.1.distinctVertices.length + 3) gp.2 1))
        (encPair encGraph encUnary) (encPair encNat encNat) := by
      unfold regHubV regGadV
      exact (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact mapWithInput (range.comp hM) hpair
  have hE5 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range (regPortOwners G).length).flatMap fun p ↦
        (List.range (2 * G.distinctVertices.length + 3 + 2)).flatMap fun a ↦
          ((List.range (2 * G.distinctVertices.length + 3 + 2)).filter fun b ↦
            decide (a < b) && !isGadgetNonEdge a b).map fun b ↦
              (regGadV (2 * G.distinctVertices.length + 3) p a,
               regGadV (2 * G.distinctVertices.length + 3) p b))
      encGraph (encList (encPair encNat encNat)) := by
    have hrngA : ComputableInPolyTime
        (fun gp : Graph × ℕ ↦ List.range (2 * gp.1.distinctVertices.length + 3 + 2))
        (encPair encGraph encUnary) (encList encUnary) := by fun_prop
    have hpred : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ ↦ decide (r.1.2 < r.2) && !isGadgetNonEdge r.1.2 r.2)
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encBool := by
      have hne : ComputableInPolyTime
          (fun r : ((Graph × ℕ) × ℕ) × ℕ ↦ isGadgetNonEdge r.1.2 r.2)
          (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encBool := by
        have heq_ne : (fun r : ((Graph × ℕ) × ℕ) × ℕ ↦ isGadgetNonEdge r.1.2 r.2) =
            fun r ↦ (decide (r.1.2 = 0) && decide (r.2 = 1)) ||
              (decide (r.1.2 = 1) && decide (r.2 = 2)) ||
              (decide (3 ≤ r.1.2) && decide (r.1.2 % 2 = 1) && decide (r.2 = r.1.2 + 1)) := by
          funext r; unfold isGadgetNonEdge
          simp [Bool.or_assoc, Bool.and_assoc]
        rw [heq_ne]
        have hmod2 : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ ↦ r.1.2 % 2)
            (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
          unary_mod' (by fun_prop) (const 2)
        fun_prop
      fun_prop
    have hpair : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ ↦
          (regGadV (2 * r.1.1.1.distinctVertices.length + 3) r.1.1.2 r.1.2,
           regGadV (2 * r.1.1.1.distinctVertices.length + 3) r.1.1.2 r.2))
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary)
        (encPair encNat encNat) := by
      unfold regGadV
      have hDr : ComputableInPolyTime
          (fun r : ((Graph × ℕ) × ℕ) × ℕ ↦ 2 * r.1.1.1.distinctVertices.length + 3)
          (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
        hD.comp (by fun_prop)
      exact (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
    exact flatMapWithInput (range.comp hM)
      (flatMapWithInput hrngA
        (mapWithInput (filterWithInput (hrngA.comp (by fun_prop)) hpred) hpair))
  unfold regEdges
  exact listAppend' (listAppend' (listAppend' (listAppend' hE1 hE2) hE3) hE4) hE5

private theorem computableInPolyTime_regGraph :
    ComputableInPolyTime regGraph encGraph encGraph :=
  encGraph_mk_polyTime computableInPolyTime_regVertices computableInPolyTime_regEdges

/-- `domToRegularDom` is computable in polynomial time. -/
theorem computableInPolyTime_domToRegularDom :
    ComputableInPolyTime domToRegularDom encDominatingSet encDominatingSet := by
  have hg : ComputableInPolyTime (fun x : DominatingSetInstance ↦ x.graph)
      encDominatingSet encGraph := by fun_prop
  have hb : ComputableInPolyTime (fun x : DominatingSetInstance ↦ x.bound)
      encDominatingSet encNat := by fun_prop
  have hdist : ComputableInPolyTime (fun x : DominatingSetInstance ↦ x.graph.distinctVertices)
      encDominatingSet (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hg
  have hnU : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ x.graph.distinctVertices.length)
      encDominatingSet encUnary := by fun_prop
  have hnB : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ x.graph.distinctVertices.length)
      encDominatingSet encNat := unary_to_binary.comp hnU
  have hM : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ (regPortOwners x.graph).length)
      encDominatingSet encNat :=
    unary_to_binary.comp
      ((length_list encUnary).comp (computableInPolyTime_regPortOwners.comp hg))
  have hn0 : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ decide (x.graph.distinctVertices.length = 0))
      encDominatingSet encBool := by fun_prop
  have hk0 : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ decide (x.bound = 0))
      encDominatingSet encBool := by fun_prop
  have hkn : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ decide (x.bound ≤ x.graph.distinctVertices.length))
      encDominatingSet encBool := binary_le' hb hnB
  have hmain : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        DominatingSetInstance.mk (regGraph x.graph)
          (x.bound + 2 * (regPortOwners x.graph).length))
      encDominatingSet encDominatingSet :=
    encDominatingSet_mk_polyTime
      (computableInPolyTime_regGraph.comp hg)
      (binary_add' hb (binary_mul' (const 2) hM))
  have heq : domToRegularDom = fun x : DominatingSetInstance ↦
      if decide (x.graph.distinctVertices.length = 0) then
        if decide (x.bound = 0) then regYesInstance else regNoInstance
      else if decide (x.bound ≤ x.graph.distinctVertices.length) then
        DominatingSetInstance.mk (regGraph x.graph)
          (x.bound + 2 * (regPortOwners x.graph).length)
      else regNoInstance := by
    funext x
    simp only [domToRegularDom, decide_eq_true_eq]
  rw [heq]
  exact ite' hn0 (ite' hk0 (const regYesInstance) (const regNoInstance))
    (ite' hkn hmain (const regNoInstance))

/-- `DominatingSet` reduces in polynomial time to `RegularDominatingSet`. -/
theorem polyTimeReducible_DominatingSet_RegularDominatingSet :
    PolyTimeReducible encDominatingSet encDominatingSet DominatingSet RegularDominatingSet :=
  ⟨domToRegularDom, computableInPolyTime_domToRegularDom,
    fun x ↦ (domToRegularDom_mem_iff x).symm⟩

/-- **Regular Dominating Set is NP-hard** unconditionally under standard Lean axioms. -/
theorem RegularDominatingSet_npHard : NPHard encDominatingSet RegularDominatingSet :=
  DominatingSet_npHard.trans polyTimeReducible_DominatingSet_RegularDominatingSet

end Papers.arxiv_2112_10973
