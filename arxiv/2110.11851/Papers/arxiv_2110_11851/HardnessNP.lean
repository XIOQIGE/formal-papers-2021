module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.HardnessDefs
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Giotis–Guruswami `NP`-Hardness of `MinDisAgree[2]` (`arXiv:2110.11851`, Theorem 5.1)

Unconditional polynomial-time reduction `SimpleMaxCut ≤_p MinDisAgree2`
(`polyTimeReducible_SimpleMaxCut_MinDisAgree2`, `MinDisAgree2_npHard`) powering **Theorem 5.1**
in `HardnessUG.lean`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section SimpleMaxCutToMinDisAgree2

/-- Executable adjacency predicate on the `2n`-vertex complement graph `H = (G ⊔ G)ᶜ`, where
`u, v < 2n` index copies of `vs = G.distinctVertices`. -/
private def ggIsHEdge (G : Graph) (vs : List ℕ) (n u v : ℕ) : Bool :=
  if u == v then false
  else if u < n && v < n then !G.adjBool (vs.getD u 0) (vs.getD v 0)
  else if n ≤ u && n ≤ v then !G.adjBool (vs.getD (u - n) 0) (vs.getD (v - n) 0)
  else true

private theorem ggIsHEdge_symm (G : Graph) (vs : List ℕ) (n u v : ℕ) :
    ggIsHEdge G vs n u v = ggIsHEdge G vs n v u := by
  unfold ggIsHEdge
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [beq_iff_eq, huv, hvu, ↓reduceIte]
    have hadj_symm : ∀ a b : ℕ, G.adjBool a b = G.adjBool b a := fun a b => by
      cases h1 : G.adjBool a b <;> cases h2 : G.adjBool b a
      · rfl
      · rw [Graph.adjBool_eq_false_iff] at h1; rw [Graph.adjBool_eq_true_iff] at h2
        exact (h1 h2.symm).elim
      · rw [Graph.adjBool_eq_true_iff] at h1; rw [Graph.adjBool_eq_false_iff] at h2
        exact (h2 h1.symm).elim
      · rfl
    by_cases hu : u < n <;> by_cases hv : v < n
    · simp [hu, hv, hadj_symm]
    · have hv' : n ≤ v := by omega
      have hu' : ¬ n ≤ u := by omega
      simp [hu, hv, hu', hv']
    · have hu' : n ≤ u := by omega
      have hv' : ¬ n ≤ v := by omega
      simp [hu, hv, hu', hv']
    · have hu' : n ≤ u := by omega
      have hv' : n ≤ v := by omega
      simp [hu, hv, hu', hv', hadj_symm]

/-- List of ordered pairs `(u, v)` with `u < v < 2n` that are edges of `H = (G ⊔ G)ᶜ`. -/
private def ggHPairs (G : Graph) (vs : List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range (2 * n)).flatMap fun u => (List.range (2 * n)).map fun v => (u, v)).filter
    fun p => decide (p.1 < p.2) && ggIsHEdge G vs n p.1 p.2

/-- Polynomial-time Giotis–Guruswami reduction from `SimpleMaxCut` to `MinDisAgree2`:
blows up each of the `2n` vertices of `H = (G ⊔ G)ᶜ` into a `k`-clique (`k = 4n^2 + 1`) of `+`
edges, places one `+` edge `{(u, 0), (v, 0)}` per `{u, v} ∈ E(H)`, and labels all remaining pairs
`-`. -/
def maxCutToMinDisAgree2 (x : SimpleMaxCutInstance) : MinDisAgree2Instance :=
  let G := x.graph
  let vs := G.distinctVertices
  let n := vs.length
  let K := x.bound
  if K == 0 then
    ⟨2, [], 0⟩
  else if decide (n < 2) || decide (n * (n - 1) < 2 * K) then
    ⟨3, [(0, 1), (1, 2)], 0⟩
  else
    let k := 4 * n * n + 1
    let N := 2 * n * k
    let hPairs := ggHPairs G vs n
    let mH := hPairs.length
    let intraPlus := (List.range (2 * n)).flatMap fun u =>
      ((List.range k).flatMap fun j₁ =>
        (List.range k).map fun j₂ => (u * k + j₁, u * k + j₂)).filter
        fun p => decide (p.1 < p.2)
    let interPlus := hPairs.map fun p => (p.1 * k, p.2 * k)
    let B := n * (n - 1) * k * k + 2 * (n * n - 2 * K) - mH
    ⟨N, intraPlus ++ interPlus, B⟩

/-- `maxCutToMinDisAgree2` is computable in polynomial time. -/
theorem computableInPolyTime_maxCutToMinDisAgree2 :
    ComputableInPolyTime maxCutToMinDisAgree2 encSimpleMaxCut encMinDisAgree2 := by
  have hvs : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices)
      encSimpleMaxCut (encList encNat) := by fun_prop
  have hnU : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := (ComputableInPolyTime.length encNat).comp hvs
  have hnB : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encNat := ComputableInPolyTime.unary_to_binary.comp hnU
  have hkU : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length + 1)
      encSimpleMaxCut encUnary := by
    have h4 : ComputableInPolyTime (fun _ : SimpleMaxCutInstance => (4 : ℕ))
        encSimpleMaxCut encUnary := const 4
    have h1 : ComputableInPolyTime (fun _ : SimpleMaxCutInstance => (1 : ℕ))
        encSimpleMaxCut encUnary := const 1
    exact unary_add.comp ((unary_mul.comp ((unary_mul.comp (h4.prod hnU)).prod hnU)).prod h1)
  have h2nU : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance => 2 * x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary :=
    unary_mul.comp ((const 2).prod hnU)
  have hNU : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        2 * x.graph.distinctVertices.length *
          (4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length + 1))
      encSimpleMaxCut encUnary :=
    unary_mul.comp (h2nU.prod hkU)
  have hggH : ComputableInPolyTime
      (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
        ggIsHEdge p.1.graph p.1.graph.distinctVertices
          p.1.graph.distinctVertices.length p.2.1 p.2.2)
      (encPair encSimpleMaxCut (encPair encUnary encUnary)) encBool := by
    unfold ggIsHEdge
    let encP := encPair encSimpleMaxCut (encPair encUnary encUnary)
    have hfst : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.1) encP encSimpleMaxCut := fst _ _
    have hu : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.1) encP encUnary := (fst _ _).comp' (snd _ _)
    have hv : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.2) encP encUnary := (snd _ _).comp' (snd _ _)
    have hvs' : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.1.graph.distinctVertices)
        encP (encList encNat) := hvs.comp' hfst
    have hn' : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.1.graph.distinctVertices.length)
        encP encUnary := hnU.comp' hfst
    have hG' : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.1.graph) encP encGraph := by fun_prop
    have hget_u : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.1.graph.distinctVertices.getD p.2.1 0)
        encP encNat := listGetDWithInput hvs' hu 0
    have hget_v : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.1.graph.distinctVertices.getD p.2.2 0)
        encP encNat := listGetDWithInput hvs' hv 0
    have hget_un : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
          p.1.graph.distinctVertices.getD (p.2.1 - p.1.graph.distinctVertices.length) 0)
        encP encNat := listGetDWithInput hvs' (unary_sub.comp' (hu.prod hn')) 0
    have hget_vn : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
          p.1.graph.distinctVertices.getD (p.2.2 - p.1.graph.distinctVertices.length) 0)
        encP encNat := listGetDWithInput hvs' (unary_sub.comp' (hv.prod hn')) 0
    have hadj1 : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
          !p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2.1 0)
            (p.1.graph.distinctVertices.getD p.2.2 0)) encP encBool :=
      bool_not.comp' (Graph.computableInPolyTime_adjBool_comp hG' hget_u hget_v)
    have hadj2 : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
          !p.1.graph.adjBool
            (p.1.graph.distinctVertices.getD (p.2.1 - p.1.graph.distinctVertices.length) 0)
            (p.1.graph.distinctVertices.getD (p.2.2 - p.1.graph.distinctVertices.length) 0))
        encP encBool :=
      bool_not.comp' (Graph.computableInPolyTime_adjBool_comp hG' hget_un hget_vn)
    have huB : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.1) encP encNat := unary_to_binary.comp' hu
    have hvB : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.2) encP encNat := unary_to_binary.comp' hv
    have hnB' : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.1.graph.distinctVertices.length)
        encP encNat := unary_to_binary.comp' hn'
    have hc_eq : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.1 == p.2.2) encP encBool :=
      ComputableInPolyTime.beq hu hv
    have hc_lt : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
          decide (p.2.1 < p.1.graph.distinctVertices.length) &&
            decide (p.2.2 < p.1.graph.distinctVertices.length)) encP encBool :=
      bool_and.comp' ((binary_lt' huB hnB').prod (binary_lt' hvB hnB'))
    have hc_ge : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
          decide (p.1.graph.distinctVertices.length ≤ p.2.1) &&
            decide (p.1.graph.distinctVertices.length ≤ p.2.2)) encP encBool :=
      bool_and.comp' ((binary_le' hnB' huB).prod (binary_le' hnB' hvB))
    exact hc_eq.ite' (const false) (hc_lt.ite' hadj1 (hc_ge.ite' hadj2 (const true)))
  have hhPairs : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        ggHPairs x.graph x.graph.distinctVertices x.graph.distinctVertices.length)
      encSimpleMaxCut (encList (encPair encUnary encUnary)) := by
    unfold ggHPairs
    refine filterWithInput ?_ ?_
    · refine flatMapWithInput (unary_range' h2nU) ?_
      refine mapWithInput (unary_range' (h2nU.comp (fst _ _))) ?_
      exact ((snd _ _).comp (fst _ _)).prod (snd _ _)
    · have hlt : ComputableInPolyTime
          (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => decide (p.2.1 < p.2.2))
          (encPair encSimpleMaxCut (encPair encUnary encUnary)) encBool :=
        unary_lt.comp (snd _ _)
      fun_prop
  have hmHB : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        (ggHPairs x.graph x.graph.distinctVertices x.graph.distinctVertices.length).length)
      encSimpleMaxCut encNat :=
    unary_to_binary.comp ((ComputableInPolyTime.length (encPair encUnary encUnary)).comp hhPairs)
  have hintra : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        let k := 4 * n * n + 1
        (List.range (2 * n)).flatMap fun u =>
          ((List.range k).flatMap fun j₁ =>
            (List.range k).map fun j₂ => (u * k + j₁, u * k + j₂)).filter
            fun p => decide (p.1 < p.2))
      encSimpleMaxCut (encList (encPair encUnary encUnary)) := by
    refine flatMapWithInput (unary_range' h2nU) ?_
    refine filterWithInput ?_ ?_
    · refine flatMapWithInput (unary_range' (hkU.comp (fst _ _))) ?_
      refine mapWithInput (unary_range' (hkU.comp ((fst _ _).comp (fst _ _)))) ?_
      have hx : ComputableInPolyTime
          (fun p : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => p.1.1.1)
          (encPair (encPair (encPair encSimpleMaxCut encUnary) encUnary) encUnary)
          encSimpleMaxCut :=
        (fst _ _).comp ((fst _ _).comp (fst _ _))
      have hu : ComputableInPolyTime
          (fun p : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => p.1.1.2)
          (encPair (encPair (encPair encSimpleMaxCut encUnary) encUnary) encUnary) encUnary :=
        (snd _ _).comp ((fst _ _).comp (fst _ _))
      have hj1 : ComputableInPolyTime
          (fun p : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => p.1.2)
          (encPair (encPair (encPair encSimpleMaxCut encUnary) encUnary) encUnary) encUnary :=
        (snd _ _).comp (fst _ _)
      have hj2 : ComputableInPolyTime
          (fun p : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ => p.2)
          (encPair (encPair (encPair encSimpleMaxCut encUnary) encUnary) encUnary) encUnary :=
        snd _ _
      have huk : ComputableInPolyTime
          (fun p : ((SimpleMaxCutInstance × ℕ) × ℕ) × ℕ =>
            p.1.1.2 * (4 * p.1.1.1.graph.distinctVertices.length *
              p.1.1.1.graph.distinctVertices.length + 1))
          (encPair (encPair (encPair encSimpleMaxCut encUnary) encUnary) encUnary) encUnary :=
        unary_mul.comp (hu.prod (hkU.comp hx))
      exact (unary_add.comp (huk.prod hj1)).prod (unary_add.comp (huk.prod hj2))
    · exact unary_lt.comp (snd _ _)
  have hinter : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        let k := 4 * n * n + 1
        (ggHPairs x.graph x.graph.distinctVertices n).map fun p => (p.1 * k, p.2 * k))
      encSimpleMaxCut (encList (encPair encUnary encUnary)) := by
    refine mapWithInput hhPairs ?_
    have hk' : ComputableInPolyTime
        (fun p : SimpleMaxCutInstance × (ℕ × ℕ) =>
          4 * p.1.graph.distinctVertices.length * p.1.graph.distinctVertices.length + 1)
        (encPair encSimpleMaxCut (encPair encUnary encUnary)) encUnary := hkU.comp (fst _ _)
    have hu : ComputableInPolyTime (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.1)
        (encPair encSimpleMaxCut (encPair encUnary encUnary)) encUnary := (fst _ _).comp (snd _ _)
    have hv : ComputableInPolyTime (fun p : SimpleMaxCutInstance × (ℕ × ℕ) => p.2.2)
        (encPair encSimpleMaxCut (encPair encUnary encUnary)) encUnary := (snd _ _).comp (snd _ _)
    exact (unary_mul.comp (hu.prod hk')).prod (unary_mul.comp (hv.prod hk'))
  have hB : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        let k := 4 * n * n + 1
        let mH := (ggHPairs x.graph x.graph.distinctVertices n).length
        n * (n - 1) * k * k + 2 * (n * n - 2 * x.bound) - mH)
      encSimpleMaxCut encNat := by
    have hkB : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length + 1)
        encSimpleMaxCut encNat := unary_to_binary.comp' hkU
    have hK : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound)
        encSimpleMaxCut encNat := by fun_prop
    have ht1 := binary_mul' (binary_mul' (binary_mul' hnB (binary_sub' hnB (const 1))) hkB) hkB
    have ht2 := binary_mul' (const 2)
      (binary_sub' (binary_mul' hnB hnB) (binary_mul' (const 2) hK))
    exact binary_sub' (binary_add' ht1 ht2) hmHB
  have hmain : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        let k := 4 * n * n + 1
        let N := 2 * n * k
        let hPairs := ggHPairs x.graph x.graph.distinctVertices n
        let mH := hPairs.length
        let intraPlus := (List.range (2 * n)).flatMap fun u =>
          ((List.range k).flatMap fun j₁ =>
            (List.range k).map fun j₂ => (u * k + j₁, u * k + j₂)).filter
            fun p => decide (p.1 < p.2)
        let interPlus := hPairs.map fun p => (p.1 * k, p.2 * k)
        let B := n * (n - 1) * k * k + 2 * (n * n - 2 * x.bound) - mH
        (⟨N, intraPlus ++ interPlus, B⟩ : MinDisAgree2Instance))
      encSimpleMaxCut encMinDisAgree2 := by
    have hplus := (listAppend (encPair encUnary encUnary)).comp (hintra.prod hinter)
    exact encMinDisAgree2_mk_polyTime hNU hplus hB
  unfold maxCutToMinDisAgree2
  have hc1 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound == 0)
      encSimpleMaxCut encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        decide (n < 2) || decide (n * (n - 1) < 2 * x.bound))
      encSimpleMaxCut encBool := by
    have hK : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound)
        encSimpleMaxCut encNat := by fun_prop
    have hl1 : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance => decide (x.graph.distinctVertices.length < 2))
        encSimpleMaxCut encBool := unary_lt.comp' (hnU.prod (const 2))
    have hl2 : ComputableInPolyTime
        (fun x : SimpleMaxCutInstance =>
          decide (x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) <
            2 * x.bound))
        encSimpleMaxCut encBool :=
      binary_lt' (binary_mul' hnB (binary_sub' hnB (const 1))) (binary_mul' (const 2) hK)
    exact bool_or.comp' (hl1.prod hl2)
  exact hc1.ite' (const (⟨2, [], 0⟩ : MinDisAgree2Instance))
    (hc2.ite' (const (⟨3, [(0, 1), (1, 2)], 0⟩ : MinDisAgree2Instance)) hmain)

/-- Exact algebraic identity for the Giotis–Guruswami blowup disagreement count. -/
private theorem gg_disagree_identity {n k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin (2 * n)))
    [DecidableRel H.Adj] (x : MinDisAgree2Instance) (hN : x.n = 2 * n * k)
    (hplus : ∀ a b : Fin x.n, a ≠ b →
      (x.isPlus a.val b.val = true ↔
        a.val / k = b.val / k ∨
          (a.val % k = 0 ∧ b.val % k = 0 ∧
            H.Adj ⟨a.val / k,
                Nat.div_lt_of_lt_mul (a.isLt.trans_eq (by rw [hN, mul_comm (2 * n) k]))⟩
              ⟨b.val / k,
                Nat.div_lt_of_lt_mul (b.isLt.trans_eq (by rw [hN, mul_comm (2 * n) k]))⟩)))
    (f : Fin x.n → Bool) :
    let blockCnt : Fin (2 * n) → ℕ := fun u =>
      (Finset.univ.filter fun j : Fin k => f ⟨u.val * k + j.val, by
        have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt u.isLt)
        rw [Nat.succ_mul] at this; omega⟩ = true).card
    let X : ℕ := ∑ u : Fin (2 * n), blockCnt u
    let S0 : Finset (Fin (2 * n)) := Finset.univ.filter fun u : Fin (2 * n) =>
      f ⟨u.val * k, by
        have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt u.isLt)
        rw [Nat.succ_mul] at this; omega⟩ = true
    let cutH : ℕ := (H.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide ((u ∈ S0) ≠ (v ∈ S0)),
        fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
    (x.disagree f : ℤ) + (H.edgeFinset.card : ℤ) =
      (n * (n - 1) * k * k : ℤ) + ((n * k : ℤ) - (X : ℤ)) ^ 2 +
        2 * (∑ u : Fin (2 * n), (blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ))) +
        2 * (cutH : ℤ) := by
  classical
  intro blockCnt X S0 cutH
  -- Identify `Fin x.n` with `Fin (2 * n) × Fin k`.
  let e : Fin (2 * n) × Fin k ≃ Fin x.n :=
    { toFun := fun p => ⟨p.1.val * k + p.2.val, by
        have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.isLt)
        rw [Nat.succ_mul] at this; omega⟩
      invFun := fun a => (⟨a.val / k,
        Nat.div_lt_of_lt_mul (a.isLt.trans_eq (by rw [hN, mul_comm (2 * n) k]))⟩,
        ⟨a.val % k, Nat.mod_lt _ hk⟩)
      left_inv := fun ⟨u, j⟩ => by
        ext
        · dsimp only
          rw [Nat.mul_comm u.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
        · dsimp only
          rw [Nat.mul_comm u.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun a => by
        ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod a.val k }
  let g : Fin (2 * n) × Fin k → Bool := fun p => f (e p)
  -- Express `2 * x.disagree f` as a double sum over distinct pairs `(p, q)`.
  have h2dis : 2 * (x.disagree f : ℤ) =
      ∑ p : Fin (2 * n) × Fin k, ∑ q : Fin (2 * n) × Fin k,
        if p ≠ q then
          if (p.1 = q.1 ∧ g p ≠ g q) ∨
             (p.1 ≠ q.1 ∧ (p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) ∧ g p ≠ g q) ∨
             (p.1 ≠ q.1 ∧ ¬(p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) ∧ g p = g q)
          then (1 : ℤ) else 0
        else 0 := by
    let D : SimpleGraph (Fin x.n) :=
      { Adj := fun a b => a ≠ b ∧
          ((x.isPlus a.val b.val = true ∧ f a ≠ f b) ∨
           (x.isPlus a.val b.val = false ∧ f a = f b))
        symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
          rw [x.isPlus_symm b.val a.val]
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2.symm⟩
          · exact Or.inr ⟨h1, h2.symm⟩⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
    have hDedge : D.edgeFinset.card = x.disagree f := by
      rw [MinDisAgree2Instance.disagree_eq_card]
      congr 1; ext s
      induction s using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
          SimpleGraph.top_adj, Sym2.lift_mk, decide_eq_true_eq, D]
        cases x.isPlus a.val b.val <;> simp
    have hhs : 2 * D.edgeFinset.card = ∑ a : Fin x.n, D.degree a :=
      D.sum_degrees_eq_twice_card_edges.symm
    rw [hDedge] at hhs
    have hhsZ : 2 * (x.disagree f : ℤ) = ∑ a : Fin x.n, ∑ b : Fin x.n,
        if D.Adj a b then (1 : ℤ) else 0 := by
      have hdeg : ∀ a : Fin x.n, (D.degree a : ℤ) =
          ∑ b : Fin x.n, if D.Adj a b then (1 : ℤ) else 0 := fun a => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          show D.neighborFinset a = Finset.univ.filter (D.Adj a) by
            ext b; simp [SimpleGraph.mem_neighborFinset],
          Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl
      have hcast : 2 * (x.disagree f : ℤ) = ∑ a : Fin x.n, (D.degree a : ℤ) := by
        exact_mod_cast hhs
      rw [hcast]
      exact Finset.sum_congr rfl fun a _ => hdeg a
    rw [hhsZ]
    refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
    exact Fintype.sum_equiv e _ _ fun q => by
        by_cases hpq : p = q
        · subst hpq; simp [D]
        · have hab : e p ≠ e q := fun h => hpq (e.injective h)
          have hdiv_p : (e p).val / k = p.1.val := by
            have := congrArg (fun z => z.1.val) (e.left_inv p)
            exact this
          have hmod_p : (e p).val % k = p.2.val := by
            have := congrArg (fun z => z.2.val) (e.left_inv p)
            exact this
          have hdiv_q : (e q).val / k = q.1.val := by
            have := congrArg (fun z => z.1.val) (e.left_inv q)
            exact this
          have hmod_q : (e q).val % k = q.2.val := by
            have := congrArg (fun z => z.2.val) (e.left_inv q)
            exact this
          have hp_iff : x.isPlus (e p).val (e q).val = true ↔
              p.1 = q.1 ∨ (p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) := by
            rw [hplus (e p) (e q) hab]
            simp only [hdiv_p, hdiv_q, hmod_p, hmod_q, Fin.ext_iff, Fin.eta]
          by_cases h1 : p.1 = q.1
          · have hp_t : x.isPlus (e p).val (e q).val = true := hp_iff.mpr (Or.inl h1)
            by_cases hfpq : f (e p) = f (e q) <;> simp [D, g, hpq, hab, h1, hp_t, hfpq]
          · by_cases h2 : p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1
            · have hp_t : x.isPlus (e p).val (e q).val = true := hp_iff.mpr (Or.inr h2)
              by_cases hfpq : f (e p) = f (e q) <;> simp [D, g, hpq, hab, h1, h2, hp_t, hfpq]
            · have hp_f : x.isPlus (e p).val (e q).val = false := by
                cases h : x.isPlus (e p).val (e q).val
                · rfl
                · exfalso; rcases hp_iff.mp h with h' | h'
                  · exact h1 h'
                  · exact h2 h'
              by_cases hfpq : f (e p) = f (e q) <;> simp [D, g, hpq, hab, h1, h2, hp_f, hfpq]
  -- Now split the RHS into: base (all intra `+`, all inter `-`) + flip correction on `H`.
  have hsplit_pt : ∀ p q : Fin (2 * n) × Fin k,
      (if p ≠ q then
        if (p.1 = q.1 ∧ g p ≠ g q) ∨
           (p.1 ≠ q.1 ∧ (p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) ∧ g p ≠ g q) ∨
           (p.1 ≠ q.1 ∧ ¬(p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) ∧ g p = g q)
        then (1 : ℤ) else 0
      else 0) =
      (if p.1 = q.1 ∧ g p ≠ g q then (1 : ℤ) else 0) +
      (if p.1 ≠ q.1 ∧ g p = g q then (1 : ℤ) else 0) +
      (if p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1 then
        if g p ≠ g q then (1 : ℤ) else (-1 : ℤ)
      else 0) := by
    intro p q
    by_cases h1 : p.1 = q.1
    · have hnotadj : ¬ H.Adj p.1 q.1 := by rw [h1]; exact H.loopless.irrefl _
      by_cases hgp : g p = g q <;> by_cases hpq : p = q <;> simp [h1, hgp, hpq]
    · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      by_cases h2 : p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1 <;>
        by_cases hgp : g p = g q <;> simp [h1, hpq, h2, hgp]
  simp_rw [hsplit_pt, Finset.sum_add_distrib] at h2dis
  -- Term 1 (intra-block `+` disagreements): `2 * ∑ u, x_u * (k - x_u)`.
  have hterm1 : ∑ p : Fin (2 * n) × Fin k, ∑ q : Fin (2 * n) × Fin k,
      (if p.1 = q.1 ∧ g p ≠ g q then (1 : ℤ) else 0) =
      2 * ∑ u : Fin (2 * n), (blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hper : ∀ u : Fin (2 * n),
        ∑ j₁ : Fin k, ∑ v : Fin (2 * n), ∑ j₂ : Fin k,
          (if u = v ∧ g (u, j₁) ≠ g (v, j₂) then (1 : ℤ) else 0) =
        2 * ((blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ))) := by
      intro u
      have hcollapse : ∀ j₁ : Fin k,
          ∑ v : Fin (2 * n), ∑ j₂ : Fin k,
            (if u = v ∧ g (u, j₁) ≠ g (v, j₂) then (1 : ℤ) else 0) =
          ∑ j₂ : Fin k, if g (u, j₁) ≠ g (u, j₂) then (1 : ℤ) else 0 := by
        intro j₁
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [Ne.symm hvu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      simp_rw [hcollapse]
      let Tu := Finset.univ.filter fun j : Fin k => g (u, j) = true
      have hTu_card : Tu.card = blockCnt u := rfl
      have hcnt : ∀ j₁ : Fin k,
          ∑ j₂ : Fin k, (if g (u, j₁) ≠ g (u, j₂) then (1 : ℤ) else 0) =
            if g (u, j₁) = true then (k : ℤ) - (blockCnt u : ℤ) else (blockCnt u : ℤ) := by
        intro j₁
        by_cases h1 : g (u, j₁) = true
        · simp only [h1, ↓reduceIte]
          have hcard : (Finset.univ.filter fun j₂ : Fin k => g (u, j₂) ≠ true).card =
              k - blockCnt u := by
            have hcomp : (Finset.univ.filter fun j₂ : Fin k => g (u, j₂) ≠ true) = Tuᶜ := by
              ext j₂; simp [Tu]
            rw [hcomp, Finset.card_compl, Fintype.card_fin, hTu_card]
          have hsum : ∑ j₂ : Fin k, (if true ≠ g (u, j₂) then (1 : ℤ) else 0) =
              ((Finset.univ.filter fun j₂ : Fin k => g (u, j₂) ≠ true).card : ℤ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by
              cases g (u, j₂) <;> simp
          rw [hsum, hcard, Nat.cast_sub (Finset.card_filter_le _ _ |>.trans (by simp))]
        · have hf1 : g (u, j₁) = false := Bool.eq_false_iff.mpr h1
          simp only [hf1, Bool.false_eq_true, ↓reduceIte]
          have hsum : ∑ j₂ : Fin k, (if false ≠ g (u, j₂) then (1 : ℤ) else 0) = (Tu.card : ℤ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by
              cases g (u, j₂) <;> simp
          rw [hsum, hTu_card]
      simp_rw [hcnt]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j₁ : Fin k => g (u, j₁) = true)]
      have hpart1 : ∑ j₁ ∈ Finset.univ.filter (fun j₁ : Fin k => g (u, j₁) = true),
          (if g (u, j₁) = true then (k : ℤ) - (blockCnt u : ℤ) else (blockCnt u : ℤ)) =
          (blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ)) := by
        refine (Finset.sum_congr rfl (g := fun _ => (k : ℤ) - (blockCnt u : ℤ)) fun j₁ hj₁ => by
          simp [(Finset.mem_filter.mp hj₁).2]).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, hTu_card]
      have hpart2 : ∑ j₁ ∈ Finset.univ.filter (fun j₁ : Fin k => ¬ g (u, j₁) = true),
          (if g (u, j₁) = true then (k : ℤ) - (blockCnt u : ℤ) else (blockCnt u : ℤ)) =
          ((k : ℤ) - (blockCnt u : ℤ)) * (blockCnt u : ℤ) := by
        refine (Finset.sum_congr rfl (g := fun _ => (blockCnt u : ℤ)) fun j₁ hj₁ => by
          simp [(Finset.mem_filter.mp hj₁).2]).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcomp : (Finset.univ.filter fun j₁ : Fin k => ¬ g (u, j₁) = true) = Tuᶜ := by
          ext j₁; simp [Tu]
        rw [hcomp, Finset.card_compl, Fintype.card_fin, hTu_card,
          Nat.cast_sub (Finset.card_filter_le _ _ |>.trans (by simp))]
      rw [hpart1, hpart2]; ring
    simp_rw [hper, ← Finset.mul_sum]
  -- Term 2 (inter-block `-` disagreements): `2 n (n - 1) k^2 + 2(nk - X)^2 + 2 ∑ x_u(k - x_u)`.
  have hterm2 : ∑ p : Fin (2 * n) × Fin k, ∑ q : Fin (2 * n) × Fin k,
      (if p.1 ≠ q.1 ∧ g p = g q then (1 : ℤ) else 0) =
      2 * (n * (n - 1) * k * k : ℤ) + 2 * ((n * k : ℤ) - (X : ℤ)) ^ 2 +
        2 * ∑ u : Fin (2 * n), (blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ)) := by
    -- Express as total same-color pairs minus intra-block same-color pairs!
    have hsplit_same : ∀ p q : Fin (2 * n) × Fin k,
        (if p.1 ≠ q.1 ∧ g p = g q then (1 : ℤ) else 0) =
        (if g p = g q then (1 : ℤ) else 0) - (if p.1 = q.1 ∧ g p = g q then (1 : ℤ) else 0) := by
      intro p q; by_cases h1 : p.1 = q.1 <;> by_cases h2 : g p = g q <;> simp [h1, h2]
    simp_rw [hsplit_same, Finset.sum_sub_distrib]
    have htot_same : ∑ p : Fin (2 * n) × Fin k, ∑ q : Fin (2 * n) × Fin k,
        (if g p = g q then (1 : ℤ) else 0) =
        (X : ℤ) ^ 2 + ((2 * n * k : ℤ) - (X : ℤ)) ^ 2 := by
      let T : Finset (Fin (2 * n) × Fin k) := Finset.univ.filter fun p => g p = true
      have hT_card : T.card = X := by
        dsimp only [X, blockCnt]
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro ⟨u, j⟩ hp; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          exact hp
        · intro ⟨u₁, j₁⟩ _ ⟨u₂, j₂⟩ _ h; cases h; rfl
        · intro ⟨u, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp
          exact ⟨(u, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
      have hpt : ∀ p q : Fin (2 * n) × Fin k,
          (if g p = g q then (1 : ℤ) else 0) =
            (if g p = true then (1 : ℤ) else 0) * (if g q = true then 1 else 0) +
            (if g p = false then (1 : ℤ) else 0) * (if g q = false then 1 else 0) := by
        intro p q; cases g p <;> cases g q <;> simp
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsumT : ∑ p : Fin (2 * n) × Fin k, (if g p = true then (1 : ℤ) else 0) = (X : ℤ) := by
        rw [← hT_card, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
      have hsumF : ∑ p : Fin (2 * n) × Fin k, (if g p = false then (1 : ℤ) else 0) =
          (2 * n * k : ℤ) - (X : ℤ) := by
        have hcomp : (Finset.univ.filter fun p : Fin (2 * n) × Fin k => g p = false) = Tᶜ := by
          ext p; simp [T]
        have hle : T.card ≤ 2 * n * k :=
          (Finset.card_le_univ T).trans (by simp [Fintype.card_prod])
        have hcardF : (Finset.univ.filter fun p : Fin (2 * n) × Fin k => g p = false).card =
            2 * n * k - X := by
          rw [hcomp, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            hT_card]
        have hsum : ∑ p : Fin (2 * n) × Fin k, (if g p = false then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun p : Fin (2 * n) × Fin k => g p = false).card : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
        rw [hsum, hcardF, Nat.cast_sub (hT_card ▸ hle)]; push_cast; rfl
      rw [hsumT, hsumF]; ring
    have hintra_same : ∑ p : Fin (2 * n) × Fin k, ∑ q : Fin (2 * n) × Fin k,
        (if p.1 = q.1 ∧ g p = g q then (1 : ℤ) else 0) =
        ∑ u : Fin (2 * n), ((blockCnt u : ℤ) ^ 2 + ((k : ℤ) - (blockCnt u : ℤ)) ^ 2) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hcollapse : ∀ j₁ : Fin k,
          ∑ v : Fin (2 * n), ∑ j₂ : Fin k, (if u = v ∧ g (u, j₁) = g (v, j₂) then (1 : ℤ) else 0) =
          ∑ j₂ : Fin k, if g (u, j₁) = g (u, j₂) then (1 : ℤ) else 0 := by
        intro j₁
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [Ne.symm hvu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      simp_rw [hcollapse]
      have hpt : ∀ j₁ j₂ : Fin k,
          (if g (u, j₁) = g (u, j₂) then (1 : ℤ) else 0) =
            (if g (u, j₁) = true then (1 : ℤ) else 0) * (if g (u, j₂) = true then 1 else 0) +
            (if g (u, j₁) = false then (1 : ℤ) else 0) * (if g (u, j₂) = false then 1 else 0) := by
        intro j₁ j₂; cases g (u, j₁) <;> cases g (u, j₂) <;> simp
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      let Tu := Finset.univ.filter fun j : Fin k => g (u, j) = true
      have hsumT : ∑ j : Fin k, (if g (u, j) = true then (1 : ℤ) else 0) = (blockCnt u : ℤ) := by
        rw [show blockCnt u = Tu.card from rfl, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
      have hsumF : ∑ j : Fin k, (if g (u, j) = false then (1 : ℤ) else 0) =
          (k : ℤ) - (blockCnt u : ℤ) := by
        have hcomp : (Finset.univ.filter fun j : Fin k => g (u, j) = false) = Tuᶜ := by
          ext j; simp [Tu]
        have hle : Tu.card ≤ k := (Finset.card_le_univ Tu).trans (by simp)
        have hcardF : (Finset.univ.filter fun j : Fin k => g (u, j) = false).card =
            k - Tu.card := by
          rw [hcomp, Finset.card_compl, Fintype.card_fin]
        have hsum : ∑ j : Fin k, (if g (u, j) = false then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun j : Fin k => g (u, j) = false).card : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
        rw [hsum, hcardF, Nat.cast_sub hle]; rfl
      rw [hsumT, hsumF]; ring
    rw [htot_same, hintra_same]
    have halg_u : ∀ u : Fin (2 * n),
        (blockCnt u : ℤ) ^ 2 + ((k : ℤ) - (blockCnt u : ℤ)) ^ 2 =
          (k : ℤ) ^ 2 - 2 * ((blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ))) := fun u => by ring
    simp_rw [halg_u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    cases n with
    | zero => simp; ring
    | succ m => push_cast; ring
  -- Term 3 (H-edge flip correction): `4 * cutH - 2 * |E(H)|`.
  have hterm3 : ∑ p : Fin (2 * n) × Fin k, ∑ q : Fin (2 * n) × Fin k,
      (if p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1 then
        if g p ≠ g q then (1 : ℤ) else (-1 : ℤ)
      else 0) = 4 * (cutH : ℤ) - 2 * (H.edgeFinset.card : ℤ) := by
    let j0 : Fin k := ⟨0, hk⟩
    rw [Fintype.sum_prod_type]
    have hcollapse : ∑ u : Fin (2 * n), ∑ j₁ : Fin k, ∑ q : Fin (2 * n) × Fin k,
        (if j₁.val = 0 ∧ q.2.val = 0 ∧ H.Adj u q.1 then
          if g (u, j₁) ≠ g q then (1 : ℤ) else (-1 : ℤ)
        else 0) =
        ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
          if H.Adj u v then
            if g (u, j0) ≠ g (v, j0) then (1 : ℤ) else (-1 : ℤ)
          else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single j0]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single j0]
        · simp [j0]
        · intro j₂ _ hj₂; have : j₂.val ≠ 0 := fun h => hj₂ (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · intro j₁ _ hj₁
        have h1 : j₁.val ≠ 0 := fun h => hj₁ (Fin.ext h)
        simp [h1]
      · intro h; exact absurd (Finset.mem_univ j0) h
    rw [hcollapse]
    have hrew : ∀ u v : Fin (2 * n),
        (if H.Adj u v then if g (u, j0) ≠ g (v, j0) then (1 : ℤ) else (-1 : ℤ) else 0) =
        2 * (if H.Adj u v ∧ g (u, j0) ≠ g (v, j0) then (1 : ℤ) else 0) -
        (if H.Adj u v then (1 : ℤ) else 0) := by
      intro u v; by_cases h1 : H.Adj u v <;> by_cases h2 : g (u, j0) = g (v, j0) <;> simp [h1, h2]
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hH2 : ∑ u : Fin (2 * n), ∑ v : Fin (2 * n), (if H.Adj u v then (1 : ℤ) else 0) =
        2 * (H.edgeFinset.card : ℤ) := by
      have hhs : ∑ u : Fin (2 * n), (H.degree u : ℤ) = 2 * (H.edgeFinset.card : ℤ) := by
        exact_mod_cast H.sum_degrees_eq_twice_card_edges
      rw [← hhs]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        show H.neighborFinset u = Finset.univ.filter (H.Adj u) by
          ext v; simp [SimpleGraph.mem_neighborFinset],
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
    have hCut2 : ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
        (if H.Adj u v ∧ g (u, j0) ≠ g (v, j0) then (1 : ℤ) else 0) = 2 * (cutH : ℤ) := by
      let C : SimpleGraph (Fin (2 * n)) :=
        { Adj := fun u v => H.Adj u v ∧ g (u, j0) ≠ g (v, j0)
          symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun u ⟨h, _⟩ => H.loopless.irrefl u h⟩ }
      have hCedge : C.edgeFinset.card = cutH := by
        dsimp only [cutH]
        congr 1; ext s
        induction s using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
            Sym2.lift_mk, decide_eq_true_eq, C, S0, Finset.mem_univ, true_and, g, e, j0]
          refine and_congr_right fun _ => ?_
          cases f ⟨u.val * k + 0, _⟩ <;> cases f ⟨v.val * k + 0, _⟩ <;> simp
      have hhs : ∑ u : Fin (2 * n), (C.degree u : ℤ) = 2 * (cutH : ℤ) := by
        rw [← hCedge]; exact_mod_cast C.sum_degrees_eq_twice_card_edges
      rw [← hhs]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        show C.neighborFinset u = Finset.univ.filter (C.Adj u) by
          ext v; simp [SimpleGraph.mem_neighborFinset],
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => by dsimp only [C]; split_ifs <;> rfl
    rw [hCut2, hH2]; ring
  rw [hterm1, hterm2, hterm3] at h2dis
  linarith

private theorem gg_mpr_main {n K : ℕ} (hn2 : 2 ≤ n) (Gfin : SimpleGraph (Fin n))
    [DecidableRel Gfin.Adj] (H : SimpleGraph (Fin (2 * n))) [DecidableRel H.Adj]
    (y : MinDisAgree2Instance)
    (hy_n : y.n = 2 * n * (4 * n * n + 1))
    (hy_plus : ∀ a b : Fin y.n, a ≠ b →
      (y.isPlus a.val b.val = true ↔
        a.val / (4 * n * n + 1) = b.val / (4 * n * n + 1) ∨
        (a.val % (4 * n * n + 1) = 0 ∧ b.val % (4 * n * n + 1) = 0 ∧
          H.Adj ⟨a.val / (4 * n * n + 1),
            Nat.div_lt_of_lt_mul (a.isLt.trans_eq (by rw [hy_n, mul_comm]))⟩
            ⟨b.val / (4 * n * n + 1),
            Nat.div_lt_of_lt_mul (b.isLt.trans_eq (by rw [hy_n, mul_comm]))⟩)))
    (hy_bound_Z : (y.bound : ℤ) + (H.edgeFinset.card : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * ((4 * n * n + 1 : ℕ) : ℤ) * ((4 * n * n + 1 : ℕ) : ℤ) +
        2 * ((n : ℤ) * (n : ℤ) - 2 * (K : ℤ)))
    (hcutH_balanced : ∀ S : Finset (Fin (2 * n)), S.card = n →
      let S₁ : Finset (Fin n) :=
        Finset.univ.filter fun u : Fin n => (⟨u.val, by omega⟩ : Fin (2 * n)) ∈ S
      let S₂ : Finset (Fin n) :=
        Finset.univ.filter fun u : Fin n => (⟨u.val + n, by omega⟩ : Fin (2 * n)) ∈ S
      (H.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card +
      (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ S₁) ≠ (v ∈ S₁)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card +
      (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ S₂) ≠ (v ∈ S₂)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card = n * n)
    (f : Fin y.n → Bool) (hf : y.disagree f ≤ y.bound) :
    ∃ T : Finset (Fin n),
      K ≤ (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
  classical
  set k := 4 * n * n + 1
  have hk_pos : 0 < k := by dsimp only [k]; omega
  have hid := gg_disagree_identity hk_pos H y hy_n hy_plus f
  dsimp only at hid
  have hidx_lt : ∀ (u : Fin (2 * n)) (j : Fin k), u.val * k + j.val < y.n := fun u j => by
    have h1 := Nat.mul_le_mul_right k (Nat.succ_le_of_lt u.isLt)
    rw [Nat.succ_mul] at h1
    exact hy_n ▸ lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (u.val * k)) h1
  set blockCnt : Fin (2 * n) → ℕ := fun u =>
    (Finset.univ.filter fun j : Fin k => f ⟨u.val * k + j.val, hidx_lt u j⟩ = true).card
  set X : ℕ := ∑ u : Fin (2 * n), blockCnt u
  set S0 : Finset (Fin (2 * n)) := Finset.univ.filter fun u : Fin (2 * n) =>
    f ⟨u.val * k, hidx_lt u ⟨0, hk_pos⟩⟩ = true
  set cutH : ℕ := (H.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u ∈ S0) ≠ (v ∈ S0)),
      fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
  have hfZ : (y.disagree f : ℤ) ≤ (y.bound : ℤ) := by exact_mod_cast hf
  have hmain_le : ((n * k : ℤ) - (X : ℤ)) ^ 2 +
      2 * (∑ u : Fin (2 * n), (blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ))) +
      2 * (cutH : ℤ) ≤ 2 * ((n * n : ℤ) - 2 * (K : ℤ)) := by
    linarith [hy_bound_Z, hid, hfZ]
  have hblk_le : ∀ u : Fin (2 * n), blockCnt u ≤ k := fun u =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hblk_nn : ∀ u : Fin (2 * n),
      0 ≤ (blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ)) := fun u => by
    have : (blockCnt u : ℤ) ≤ (k : ℤ) := by exact_mod_cast hblk_le u
    nlinarith [Nat.cast_nonneg (α := ℤ) (blockCnt u)]
  have hmono : ∀ u : Fin (2 * n), blockCnt u = 0 ∨ blockCnt u = k := by
    intro u; by_contra h; push Not at h
    have h1 : 1 ≤ blockCnt u := Nat.pos_of_ne_zero h.1
    have h2 : blockCnt u ≤ k - 1 := by have := hblk_le u; omega
    have hprod : (4 * n * n : ℤ) ≤ (blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ)) := by
      have hu1 : (1 : ℤ) ≤ (blockCnt u : ℤ) := by exact_mod_cast h1
      have hu2 : (blockCnt u : ℤ) ≤ (k : ℤ) - 1 := by
        have : (blockCnt u : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast h2
        rw [Nat.cast_sub hk_pos] at this; push_cast at this; exact this
      have hk_eq : (k : ℤ) - 1 = 4 * (n : ℤ) * (n : ℤ) := by dsimp only [k]; push_cast; ring
      nlinarith only [hu1, hu2, hk_eq]
    have hsum_ge : (4 * n * n : ℤ) ≤
        ∑ v : Fin (2 * n), (blockCnt v : ℤ) * ((k : ℤ) - (blockCnt v : ℤ)) :=
      hprod.trans (Finset.single_le_sum (fun v _ => hblk_nn v) (Finset.mem_univ u))
    have hn_pos : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
    nlinarith only [hmain_le, hsum_ge, sq_nonneg ((n * k : ℤ) - (X : ℤ)),
      Nat.cast_nonneg (α := ℤ) cutH, Nat.cast_nonneg (α := ℤ) K, hn_pos]
  have hblk_eq : ∀ u : Fin (2 * n), blockCnt u = if u ∈ S0 then k else 0 := by
    intro u
    rcases hmono u with h0 | hk'
    · have hnot : u ∉ S0 := by
        intro hm
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hmem : (⟨0, hk_pos⟩ : Fin k) ∈ Finset.univ.filter (fun j : Fin k =>
            f ⟨u.val * k + j.val, hidx_lt u j⟩ = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero]; exact hm
        have hpos : 0 < blockCnt u := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      rw [h0, ite_eq_right_iff.mpr fun h => (hnot h).elim]
    · have hmem : u ∈ S0 := by
        have hall : (Finset.univ.filter fun j : Fin k =>
            f ⟨u.val * k + j.val, hidx_lt u j⟩ = true) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hk')
        have h0 : (⟨0, hk_pos⟩ : Fin k) ∈ Finset.univ.filter (fun j : Fin k =>
            f ⟨u.val * k + j.val, hidx_lt u j⟩ = true) := by rw [hall]; exact Finset.mem_univ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at h0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      rw [hk', ite_eq_left_iff.mpr fun h => (h hmem).elim]
  have hX_eq : X = S0.card * k := by
    dsimp only [X]
    simp_rw [hblk_eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul]
  have hsum_nn : 0 ≤ ∑ u : Fin (2 * n), (blockCnt u : ℤ) * ((k : ℤ) - (blockCnt u : ℤ)) :=
    Finset.sum_nonneg fun u _ => hblk_nn u
  have hS0_card : S0.card = n := by
    by_contra hne
    have hdiff : (k : ℤ) ≤ |(n * k : ℤ) - (X : ℤ)| := by
      rw [hX_eq]; push_cast
      rw [show (n : ℤ) * (k : ℤ) - (S0.card : ℤ) * (k : ℤ) =
        ((n : ℤ) - (S0.card : ℤ)) * (k : ℤ) by ring, abs_mul,
        abs_of_nonneg (a := (k : ℤ)) (Nat.cast_nonneg k)]
      exact le_mul_of_one_le_left (Nat.cast_nonneg k)
        (Int.one_le_abs (by omega : (n : ℤ) - (S0.card : ℤ) ≠ 0))
    have hsq : (k : ℤ) ^ 2 ≤ ((n * k : ℤ) - (X : ℤ)) ^ 2 := by
      rw [← sq_abs ((n * k : ℤ) - (X : ℤ))]
      exact pow_le_pow_left₀ (Nat.cast_nonneg k) hdiff 2
    have hk_big : 2 * ((n : ℤ) * (n : ℤ)) < (k : ℤ) ^ 2 := by
      have hk_eq : (k : ℤ) = 4 * (n : ℤ) * (n : ℤ) + 1 := by dsimp only [k]; push_cast; ring
      nlinarith only [hk_eq]
    linarith only [hmain_le, hsq, hsum_nn, Nat.cast_nonneg (α := ℤ) cutH,
      Nat.cast_nonneg (α := ℤ) K, hk_big]
  have hcutH_add : cutH + 2 * K ≤ n * n := by
    have hZ : (cutH : ℤ) + 2 * (K : ℤ) ≤ (n : ℤ) * (n : ℤ) := by
      linarith only [hmain_le, sq_nonneg ((n * k : ℤ) - (X : ℤ)), hsum_nn]
    exact_mod_cast hZ
  let S₁ : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n => (⟨u.val, by omega⟩ : Fin (2 * n)) ∈ S0
  let S₂ : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n => (⟨u.val + n, by omega⟩ : Fin (2 * n)) ∈ S0
  set cut1 : ℕ := (Gfin.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u ∈ S₁) ≠ (v ∈ S₁)),
      fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
  set cut2 : ℕ := (Gfin.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u ∈ S₂) ≠ (v ∈ S₂)),
      fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
  have hbal : cutH + cut1 + cut2 = n * n := hcutH_balanced S0 hS0_card
  by_cases h1 : K ≤ cut1
  · exact ⟨S₁, h1⟩
  · exact ⟨S₂, by omega⟩

/-- Correctness of `maxCutToMinDisAgree2`:
`x ∈ SimpleMaxCut ↔ maxCutToMinDisAgree2 x ∈ MinDisAgree2`. -/
theorem maxCutToMinDisAgree2_mem_iff (x : SimpleMaxCutInstance) :
    x ∈ SimpleMaxCut ↔ maxCutToMinDisAgree2 x ∈ MinDisAgree2 := by
  classical
  let G := x.graph
  let vs := G.distinctVertices
  let n := vs.length
  let K := x.bound
  -- Case 1: `K = 0`.
  by_cases hK0 : K = 0
  · have hc : (K == 0) = true := beq_iff_eq.mpr hK0
    simp only [maxCutToMinDisAgree2, show x.bound = K from rfl, hc, ↓reduceIte]
    constructor
    · intro _
      rw [mem_MinDisAgree2_iff]
      refine ⟨fun u => decide (u.val = 0), ?_⟩
      have h0 : (⟨2, [], 0⟩ : MinDisAgree2Instance).disagree (fun u => decide (u.val = 0)) = 0 := by
        rw [MinDisAgree2Instance.disagree_eq_card]
        simp_rw [MinDisAgree2Instance.isPlus_eq_any]
        decide
      omega
    · intro _
      exact ⟨∅, by rw [show x.bound = K from rfl, hK0]; exact Nat.zero_le _⟩
  have hK0' : (K == 0) = false := beq_false_of_ne hK0
  let Gfin : SimpleGraph (Fin n) := simpleMaxCutFinGraph G
  have hmaxcut_fin : x ∈ SimpleMaxCut ↔
      ∃ T : Finset (Fin n),
        K ≤ (Gfin.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
            fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card :=
    simpleMaxCut_mem_iff_fin x
  -- Case 2: `n < 2` or `n * (n - 1) < 2 * K`.
  by_cases hsmall : n < 2 ∨ n * (n - 1) < 2 * K
  · have hc2 : (decide (n < 2) || decide (n * (n - 1) < 2 * K)) = true := by
      rcases hsmall with h | h <;> simp [h]
    have hred : maxCutToMinDisAgree2 x = ⟨3, [(0, 1), (1, 2)], 0⟩ := by
      unfold maxCutToMinDisAgree2
      dsimp only [G, vs, n, K] at hK0' hc2 ⊢
      simp only [hK0', hc2, Bool.false_eq_true, ↓reduceIte]
    rw [hred]
    have hno_rhs : (⟨3, [(0, 1), (1, 2)], 0⟩ : MinDisAgree2Instance) ∉ MinDisAgree2 := by
      rw [mem_MinDisAgree2_iff]
      rintro ⟨f, hf⟩
      have hpos : 0 < (⟨3, [(0, 1), (1, 2)], 0⟩ : MinDisAgree2Instance).disagree f := by
        have hcases : ∀ f : Fin 3 → Bool,
            0 < (⟨3, [(0, 1), (1, 2)], 0⟩ : MinDisAgree2Instance).disagree f := by
          intro f; rw [MinDisAgree2Instance.disagree_eq_card]
          simp_rw [MinDisAgree2Instance.isPlus_eq_any]
          revert f; decide
        exact hcases f
      dsimp only at hf
      omega
    have hno_lhs : x ∉ SimpleMaxCut := by
      rw [hmaxcut_fin]; rintro ⟨T, hT⟩
      have hle1 : (Gfin.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
            fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card ≤
          (⊤ : SimpleGraph (Fin n)).edgeFinset.card :=
        (Finset.card_filter_le _ _).trans
          (Finset.card_le_card fun e he => by
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            induction e using Sym2.ind with
            | _ a b => exact Gfin.ne_of_adj he)
      have h2m := UniqueGamesInstance.twice_card_edgeFinset_top (V := Fin n)
      simp only [Fintype.card_fin] at h2m
      rcases hsmall with hn2 | hKbig
      · have h0 : n * (n - 1) = 0 := by
          have : n = 0 ∨ n = 1 := by omega
          rcases this with h | h <;> simp [h]
        omega
      · omega
    exact ⟨fun h => (hno_lhs h).elim, fun h => (hno_rhs h).elim⟩
  -- Main case: `2 ≤ n`, `1 ≤ K`, `2 * K ≤ n * (n - 1)`.
  push Not at hsmall
  obtain ⟨hn2, h2Kle⟩ := hsmall
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  have hc2 : (decide (n < 2) || decide (n * (n - 1) < 2 * K)) = false := by
    simp [not_lt.mpr hn2, not_lt.mpr h2Kle]
  set k := 4 * n * n + 1
  have hk_pos : 0 < k := by dsimp only [k]; omega
  set H : SimpleGraph (Fin (2 * n)) :=
    { Adj := fun u v => ggIsHEdge G vs n u.val v.val = true
      symm := ⟨fun u v h => by rw [ggIsHEdge_symm]; exact h⟩
      loopless := ⟨fun u h => by simp [ggIsHEdge] at h⟩ }
  have hH_card : (ggHPairs G vs n).length = H.edgeFinset.card := by
    have hnd : (ggHPairs G vs n).Nodup := by
      unfold ggHPairs
      exact (List.nodup_range.product List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hmem_bounds : ∀ p ∈ (ggHPairs G vs n).toFinset, p.1 < 2 * n ∧ p.2 < 2 * n := by
      intro p hp
      have hm := List.mem_toFinset.mp hp
      simp only [ggHPairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨u, hu, v, hv, hpuv⟩, _, _⟩ := hm
      cases hpuv; exact ⟨hu, hv⟩
    refine Finset.card_bij
      (fun p hp => s(⟨p.1, (hmem_bounds p hp).1⟩, ⟨p.2, (hmem_bounds p hp).2⟩)) ?_ ?_ ?_
    · intro p hp
      have hm := List.mem_toFinset.mp hp
      simp only [ggHPairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨u, hu, v, hv, hpuv⟩, _, hadj⟩ := hm
      cases hpuv
      simpa [H, SimpleGraph.mem_edgeFinset] using hadj
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := List.mem_toFinset.mp hp₁
      have h2 := List.mem_toFinset.mp hp₂
      simp only [ggHPairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
        Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext (congrArg Fin.val e1) (congrArg Fin.val e2)
      · have he1 := congrArg Fin.val e1; have he2 := congrArg Fin.val e2
        dsimp only at he1 he2; omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, H] at he
        have hne : u.val ≠ v.val := fun h => by
          rw [h] at he; simp [ggIsHEdge] at he
        by_cases hlt : u.val < v.val
        · refine ⟨(u.val, v.val), ?_, by simp⟩
          rw [List.mem_toFinset]
          simp only [ggHPairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨u.val, u.isLt, v.val, v.isLt, rfl⟩, hlt, he⟩
        · have hgt : v.val < u.val := by omega
          refine ⟨(v.val, u.val), ?_, by simp⟩
          rw [List.mem_toFinset]
          simp only [ggHPairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨v.val, v.isLt, u.val, u.isLt, rfl⟩, hgt, by rw [ggIsHEdge_symm]; exact he⟩
  -- Unfold `maxCutToMinDisAgree2 x` into the main branch `y`.
  set y : MinDisAgree2Instance := maxCutToMinDisAgree2 x
  have hy_eq : y = ⟨2 * n * k,
      ((List.range (2 * n)).flatMap fun u =>
        ((List.range k).flatMap fun j₁ =>
          (List.range k).map fun j₂ => (u * k + j₁, u * k + j₂)).filter
          fun p => decide (p.1 < p.2)) ++
        ((ggHPairs G vs n).map fun p => (p.1 * k, p.2 * k)),
      n * (n - 1) * k * k + 2 * (n * n - 2 * K) - (ggHPairs G vs n).length⟩ := by
    dsimp only [y]
    unfold maxCutToMinDisAgree2
    dsimp only [G, vs, n, K, k] at hK0' hc2 ⊢
    simp only [hK0', hc2, Bool.false_eq_true, ↓reduceIte]
  have hy_n : y.n = 2 * n * k := by rw [hy_eq]
  have hy_plus : ∀ a b : Fin y.n, a ≠ b →
      (y.isPlus a.val b.val = true ↔
        a.val / k = b.val / k ∨
          (a.val % k = 0 ∧ b.val % k = 0 ∧
            H.Adj ⟨a.val / k, Nat.div_lt_of_lt_mul (a.isLt.trans_eq (by rw [hy_n,
              mul_comm (2 * n) k]))⟩
              ⟨b.val / k, Nat.div_lt_of_lt_mul (b.isLt.trans_eq (by rw [hy_n,
                mul_comm (2 * n) k]))⟩)) := by
    intro a b hab
    have hdiv_lt : ∀ c : Fin y.n, c.val / k < 2 * n := fun c =>
      Nat.div_lt_of_lt_mul (c.isLt.trans_eq (by rw [hy_n, mul_comm (2 * n) k]))
    have hmod_lt : ∀ c : Fin y.n, c.val % k < k := fun c => Nat.mod_lt _ hk_pos
    have hmem_plus : ∀ c d : ℕ, c < 2 * n * k → d < 2 * n * k →
        ((c, d) ∈ y.plusEdges ↔
          (c / k = d / k ∧ c < d) ∨
          (c % k = 0 ∧ d % k = 0 ∧ c / k < d / k ∧ ggIsHEdge G vs n (c / k) (d / k) = true)) := by
      intro c d hc hd
      rw [hy_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        Prod.mk.injEq, decide_eq_true_eq, ggHPairs, Bool.and_eq_true]
      constructor
      · rintro (⟨u, hu, ⟨⟨j₁, hj₁, j₂, hj₂, ⟨rfl, rfl⟩⟩, hlt⟩⟩ |
          ⟨⟨u, v⟩, ⟨⟨⟨u', hu', v', hv', heq⟩, hlt, hadj⟩, hmul1, hmul2⟩⟩)
        · left
          have h1 : (u * k + j₁) / k = u := by
            rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj₁, add_zero]
          have h2 : (u * k + j₂) / k = u := by
            rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj₂, add_zero]
          exact ⟨by rw [h1, h2], hlt⟩
        · right
          cases heq
          subst hmul1; subst hmul2
          rw [Nat.mul_mod_left, Nat.mul_mod_left, Nat.mul_div_cancel _ hk_pos,
            Nat.mul_div_cancel _ hk_pos]
          exact ⟨rfl, rfl, hlt, hadj⟩
      · rintro (⟨hdiv, hlt⟩ | ⟨hm1, hm2, hlt, hadj⟩)
        · left
          refine ⟨c / k, Nat.div_lt_of_lt_mul (hc.trans_eq (mul_comm (2 * n) k)),
            ⟨⟨c % k, Nat.mod_lt _ hk_pos, d % k, Nat.mod_lt _ hk_pos, ?_, ?_⟩, hlt⟩⟩
          · rw [Nat.mul_comm]; exact Nat.div_add_mod c k
          · rw [hdiv, Nat.mul_comm]; exact Nat.div_add_mod d k
        · right
          have hcu : c / k < 2 * n := Nat.div_lt_of_lt_mul (hc.trans_eq (mul_comm (2 * n) k))
          have hdv : d / k < 2 * n := Nat.div_lt_of_lt_mul (hd.trans_eq (mul_comm (2 * n) k))
          refine ⟨(c / k, d / k), ⟨⟨⟨c / k, hcu, d / k, hdv, rfl⟩, hlt, hadj⟩, ?_, ?_⟩⟩
          · have := Nat.div_add_mod c k; rw [hm1, add_zero, Nat.mul_comm] at this; exact this
          · have := Nat.div_add_mod d k; rw [hm2, add_zero, Nat.mul_comm] at this; exact this
    rw [MinDisAgree2Instance.isPlus_iff]
    rw [hmem_plus a.val b.val (hy_n ▸ a.isLt) (hy_n ▸ b.isLt),
      hmem_plus b.val a.val (hy_n ▸ b.isLt) (hy_n ▸ a.isLt)]
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    constructor
    · rintro ((⟨h1, _⟩ | ⟨hm1, hm2, _, hadj⟩) | (⟨h1, _⟩ | ⟨hm1, hm2, _, hadj⟩))
      · exact Or.inl h1
      · exact Or.inr ⟨hm1, hm2, hadj⟩
      · exact Or.inl h1.symm
      · exact Or.inr ⟨hm2, hm1, by dsimp only [H]; rw [ggIsHEdge_symm]; exact hadj⟩
    · rintro (hdiv | ⟨hm1, hm2, hadj⟩)
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (Or.inl ⟨hdiv, hlt⟩)
        · exact Or.inr (Or.inl ⟨hdiv.symm, hgt⟩)
      · have hne_div : a.val / k ≠ b.val / k := fun h => by
          have : (⟨a.val / k, hdiv_lt a⟩ : Fin (2 * n)) = ⟨b.val / k, hdiv_lt b⟩ := Fin.ext h
          rw [this] at hadj; exact H.loopless.irrefl _ hadj
        rcases lt_or_gt_of_ne hne_div with hlt | hgt
        · exact Or.inl (Or.inr ⟨hm1, hm2, hlt, hadj⟩)
        · exact Or.inr (Or.inr ⟨hm2, hm1, hgt, by rw [ggIsHEdge_symm]; exact hadj⟩)
  -- No underflow in `y.bound`!
  have hmH_le : H.edgeFinset.card ≤ n * (n - 1) * k * k := by
    have h1 : H.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card :=
      Finset.card_le_card fun e he => by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ a b => exact H.ne_of_adj he
    have h2 := UniqueGamesInstance.twice_card_edgeFinset_top (V := Fin (2 * n))
    simp only [Fintype.card_fin] at h2
    have h3 : (2 * n) * (2 * n - 1) ≤ 4 * n * n := by
      calc (2 * n) * (2 * n - 1) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 4 * n * n := by ring
    have h3' : H.edgeFinset.card ≤ 2 * n * n := by
      have : 2 * H.edgeFinset.card ≤ 2 * (2 * n * n) := by linarith
      omega
    have h4 : 2 * n * n ≤ n * (n - 1) * k * k := by
      have hk1 : 4 * n * n ≤ k := by dsimp only [k]; omega
      have hn1 : 1 ≤ n - 1 := by omega
      have hk2 : 4 * n * n ≤ k * k := by nlinarith
      nlinarith
    omega
  have h2K_le_n2 : 2 * K ≤ n * n := by
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  have hy_bound_Z : (y.bound : ℤ) + (H.edgeFinset.card : ℤ) =
      (n * (n - 1) * k * k : ℤ) + 2 * ((n * n : ℤ) - 2 * (K : ℤ)) := by
    have hb : y.bound = n * (n - 1) * k * k + 2 * (n * n - 2 * K) - H.edgeFinset.card := by
      rw [hy_eq, ← hH_card]
    rw [hb, Nat.cast_sub (le_trans hmH_le (Nat.le_add_right _ _))]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [Nat.cast_sub h2K_le_n2, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  -- Helper: relate `cutH S` for balanced `S ⊆ Fin (2*n)` (`|S| = n`) to `cut_{Gfin} S₁ + cut_{Gfin}
  -- S₂`.
  have hcutH_balanced : ∀ S : Finset (Fin (2 * n)), S.card = n →
      let S₁ : Finset (Fin n) := Finset.univ.filter fun u : Fin n => ⟨u.val, by omega⟩ ∈ S
      let S₂ : Finset (Fin n) := Finset.univ.filter fun u : Fin n => ⟨u.val + n, by omega⟩ ∈ S
      (H.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card +
      (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ S₁) ≠ (v ∈ S₁)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card +
      (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ S₂) ≠ (v ∈ S₂)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card = n * n := by
    intro S hSc S₁ S₂
    -- `K_{2n}` has exactly `|S| * |Sᶜ| = n * n` crossing edges, partitioned into `H` and `Hᶜ = G ⊔
    -- G`!
    let crossAll := (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)),
        fun u v => by dsimp only; simp only [ne_comm]⟩ e = true
    have hcrossAll_card : crossAll.card = n * n := by
      have hSc_compl : Sᶜ.card = n := by
        rw [Finset.card_compl, Fintype.card_fin, hSc]; omega
      have hbij : crossAll.card = (S ×ˢ Sᶜ).card := by
        refine Finset.card_bij (fun e _ => by
          classical
          exact if h : ∃ p : Fin (2 * n) × Fin (2 * n), p.1 ∈ S ∧ p.2 ∈ Sᶜ ∧ s(p.1, p.2) = e
            then h.choose else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_ ?_
        · intro e he
          simp only [crossAll, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Sym2.lift_mk, decide_eq_true_eq] at he
            have hex : ∃ p : Fin (2 * n) × Fin (2 * n), p.1 ∈ S ∧ p.2 ∈ Sᶜ ∧
              s(p.1, p.2) = s(u, v) := by
              by_cases hu : u ∈ S
              · exact ⟨(u, v), hu, Finset.mem_compl.mpr (by simpa [hu] using he.2), rfl⟩
              · exact ⟨(v, u), by simpa [hu] using he.2, Finset.mem_compl.mpr hu, Sym2.eq_swap⟩
            simp only [hex, ↓reduceDIte]
            exact Finset.mem_product.mpr ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩
        · intro e₁ he₁ e₂ he₂ heq
          have hex : ∀ e ∈ crossAll,
              ∃ p : Fin (2 * n) × Fin (2 * n), p.1 ∈ S ∧ p.2 ∈ Sᶜ ∧ s(p.1, p.2) = e := by
            intro e he
            simp only [crossAll, Finset.mem_filter] at he
            induction e using Sym2.ind with
            | _ u v =>
              simp only [Sym2.lift_mk, decide_eq_true_eq] at he
              by_cases hu : u ∈ S
              · exact ⟨(u, v), hu, Finset.mem_compl.mpr (by simpa [hu] using he.2), rfl⟩
              · exact ⟨(v, u), by simpa [hu] using he.2, Finset.mem_compl.mpr hu, Sym2.eq_swap⟩
          have h1 := hex e₁ he₁; have h2 := hex e₂ he₂
          simp only [h1, h2, ↓reduceDIte] at heq
          rw [← h1.choose_spec.2.2, ← h2.choose_spec.2.2, heq]
        · intro ⟨u, v⟩ huv
          rw [Finset.mem_product, Finset.mem_compl] at huv
          have hne : u ≠ v := fun h => huv.2 (h ▸ huv.1)
          refine ⟨s(u, v), ?_, ?_⟩
          · simp only [crossAll, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, Sym2.lift_mk, decide_eq_true_eq]
            exact ⟨hne, by simp [huv.1, huv.2]⟩
          · have hex : ∃ p : Fin (2 * n) × Fin (2 * n), p.1 ∈ S ∧ p.2 ∈ Sᶜ ∧
            s(p.1, p.2) = s(u, v) :=
              ⟨(u, v), huv.1, Finset.mem_compl.mpr huv.2, rfl⟩
            simp only [hex, ↓reduceDIte]
            obtain ⟨h1, h2, h3⟩ := hex.choose_spec
            rw [Sym2.eq_iff] at h3
            rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Prod.ext e1 e2
            · exfalso; exact huv.2 (e1 ▸ h1)
      rw [hbij, Finset.card_product, hSc, hSc_compl]
    let cutH_set := H.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)),
        fun u v => by dsimp only; simp only [ne_comm]⟩ e = true
    let cut1_set := (Gfin.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide ((u ∈ S₁) ≠ (v ∈ S₁)),
        fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).map
      ⟨Sym2.map (fun u : Fin n => (⟨u.val, by omega⟩ : Fin (2 * n))),
        Sym2.map.injective (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) h))⟩
    let cut2_set := (Gfin.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide ((u ∈ S₂) ≠ (v ∈ S₂)),
        fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).map
      ⟨Sym2.map (fun u : Fin n => (⟨u.val + n, by omega⟩ : Fin (2 * n))),
        Sym2.map.injective (fun _ _ h => Fin.ext (by
          have := congrArg (Fin.val : Fin (2 * n) → ℕ) h; dsimp only at this; omega))⟩
    have hd1 : Disjoint cutH_set cut1_set := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [cut1_set, Finset.mem_map, Function.Embedding.coeFn_mk] at he2
      obtain ⟨e0, he0, rfl⟩ := he2
      induction e0 using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Gfin, simpleMaxCutFinGraph_adj, Sym2.lift_mk, decide_eq_true_eq] at he0
        have hHedge : s((⟨u.val, by omega⟩ : Fin (2 * n)), ⟨v.val, by omega⟩) ∈ H.edgeFinset := by
          have := (Finset.mem_filter.mp he1).1
          simpa only [Sym2.map_mk] using this
        rw [SimpleGraph.mem_edgeFinset] at hHedge
        change ggIsHEdge G vs n u.val v.val = true at hHedge
        unfold ggIsHEdge at hHedge
        have hne : u.val ≠ v.val := fun h => by
          have : u = v := Fin.ext h
          rw [this] at he0
          exact G.toSimpleGraph.loopless.irrefl _ ((Graph.adjBool_eq_true_iff ..).mp he0.1)
        simp only [beq_iff_eq, hne, u.isLt, v.isLt, decide_true, Bool.and_self, ↓reduceIte,
          Bool.not_eq_true', Graph.adjBool_eq_false_iff] at hHedge
        exact hHedge ((Graph.adjBool_eq_true_iff ..).mp he0.1)
    have hd2 : Disjoint (cutH_set ∪ cut1_set) cut2_set := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [cut2_set, Finset.mem_map, Function.Embedding.coeFn_mk] at he2
      obtain ⟨e0, he0, rfl⟩ := he2
      induction e0 using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Gfin, simpleMaxCutFinGraph_adj, Sym2.lift_mk, decide_eq_true_eq] at he0
        rw [Finset.mem_union] at he1
        rcases he1 with hH | h1
        · have hHedge :
              s((⟨u.val + n, by omega⟩ : Fin (2 * n)), ⟨v.val + n, by omega⟩) ∈ H.edgeFinset := by
            have := (Finset.mem_filter.mp hH).1
            simpa only [Sym2.map_mk] using this
          rw [SimpleGraph.mem_edgeFinset] at hHedge
          change ggIsHEdge G vs n (u.val + n) (v.val + n) = true at hHedge
          unfold ggIsHEdge at hHedge
          have hu1 : ¬ u.val + n < n := by omega
          have hu2 : n ≤ u.val + n := by omega
          have hv2 : n ≤ v.val + n := by omega
          have hne : u.val + n ≠ v.val + n := fun h =>
            Gfin.ne_of_adj ((simpleMaxCutFinGraph_adj G u v).mpr he0.1) (Fin.ext (by omega))
          simp only [beq_iff_eq, hne, hu1, hu2, hv2, decide_false, decide_true, Bool.false_and,
            Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Nat.add_sub_cancel,
            Graph.adjBool_eq_false_iff] at hHedge
          exact hHedge ((Graph.adjBool_eq_true_iff ..).mp he0.1)
        · simp only [cut1_set, Finset.mem_map, Function.Embedding.coeFn_mk] at h1
          obtain ⟨e1, _, heq⟩ := h1
          induction e1 using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp only at this; omega)
    have hunion : cutH_set ∪ cut1_set ∪ cut2_set = crossAll := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_union, cutH_set, cut1_set, cut2_set, crossAll, Finset.mem_filter,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
          Sym2.lift_mk, decide_eq_true_eq, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ((⟨hadj, hcr⟩ | ⟨e0, he0, heq⟩) | ⟨e0, he0, heq⟩)
          · exact ⟨H.ne_of_adj hadj, hcr⟩
          · induction e0 using Sym2.ind with
            | _ a b =>
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeSet,
                Sym2.lift_mk, decide_eq_true_eq, S₁, Finset.mem_univ, true_and] at he0
              simp only [Sym2.map_mk, Sym2.eq_iff] at heq
              have hne : a ≠ b := Gfin.ne_of_adj he0.1
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h => hne (Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) h)), he0.2⟩
              · exact ⟨fun h => hne (Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) h).symm),
                  he0.2.symm⟩
          · induction e0 using Sym2.ind with
            | _ a b =>
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeSet,
                Sym2.lift_mk, decide_eq_true_eq, S₂, Finset.mem_univ, true_and] at he0
              simp only [Sym2.map_mk, Sym2.eq_iff] at heq
              have hne : a ≠ b := Gfin.ne_of_adj he0.1
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h => hne (Fin.ext (by
                  have := congrArg (Fin.val : Fin (2 * n) → ℕ) h; dsimp only at this; omega)),
                  he0.2⟩
              · exact ⟨fun h => hne (Fin.ext (by
                  have := congrArg (Fin.val : Fin (2 * n) → ℕ) h; dsimp only at this; omega)),
                  he0.2.symm⟩
        · rintro ⟨hne, hcr⟩
          by_cases hH : H.Adj u v
          · exact Or.inl (Or.inl ⟨hH, hcr⟩)
          · dsimp only [H, ggIsHEdge] at hH
            have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
            simp only [beq_iff_eq, hne', ↓reduceIte] at hH
            by_cases hu : u.val < n <;> by_cases hv : v.val < n
            · simp only [hu, hv, decide_true, Bool.and_self, ↓reduceIte, Bool.not_eq_true',
                Bool.not_eq_false] at hH
              left; right
              refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), ?_, by simp⟩
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeSet,
                Gfin, simpleMaxCutFinGraph_adj, Sym2.lift_mk, decide_eq_true_eq, S₁,
                Finset.mem_univ, true_and]
              exact ⟨hH, hcr⟩
            · simp [hu, hv, show ¬ (n ≤ u.val) by omega] at hH
            · simp [hu, hv, show ¬ (n ≤ v.val) by omega] at hH
            · have hu2 : n ≤ u.val := by omega
              have hv2 : n ≤ v.val := by omega
              simp only [hu, hv, hu2, hv2, decide_false, decide_true, Bool.and_self,
                Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.not_eq_false] at hH
              right
              refine ⟨s(⟨u.val - n, by omega⟩, ⟨v.val - n, by omega⟩), ?_, ?_⟩
              · simp only [Finset.mem_filter, SimpleGraph.mem_edgeSet,
                  Gfin, simpleMaxCutFinGraph_adj, Sym2.lift_mk, decide_eq_true_eq, S₂,
                  Finset.mem_univ, true_and]
                have hu_eq : (⟨u.val - n + n, by omega⟩ : Fin (2 * n)) = u :=
                  Fin.ext (by dsimp only; omega)
                have hv_eq : (⟨v.val - n + n, by omega⟩ : Fin (2 * n)) = v :=
                  Fin.ext (by dsimp only; omega)
                rw [hu_eq, hv_eq]
                exact ⟨hH, hcr⟩
              · simp only [Sym2.map_mk]
                congr 1 <;> exact Fin.ext (by dsimp only; omega)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcrossAll_card,
      Finset.card_map, Finset.card_map] at hcard
    exact hcard
  -- Now prove both directions of `x ∈ SimpleMaxCut ↔ y ∈ MinDisAgree2`!
  rw [hmaxcut_fin, mem_MinDisAgree2_iff]
  constructor
  · rintro ⟨T, hT⟩
    -- Balanced set `S = T ⊔ Tᶜ` on `Fin (2*n)`.
    let S : Finset (Fin (2 * n)) := Finset.univ.filter fun u : Fin (2 * n) =>
      if hu : u.val < n then ⟨u.val, hu⟩ ∈ T else ⟨u.val - n, by omega⟩ ∉ T
    have hSc : S.card = n := by
      let f1 : Fin n ↪ Fin (2 * n) :=
        ⟨fun u => ⟨u.val, by omega⟩, fun _ _ h =>
          Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) h)⟩
      let f2 : Fin n ↪ Fin (2 * n) :=
        ⟨fun u => ⟨u.val + n, by omega⟩, fun _ _ h =>
          Fin.ext (by have := congrArg (Fin.val : Fin (2 * n) → ℕ) h; dsimp only at this; omega)⟩
      have hS_eq : S = T.map f1 ∪ Tᶜ.map f2 := by
        ext u
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Finset.mem_compl]
        by_cases hu : u.val < n
        · simp only [hu, ↓reduceDIte]
          constructor
          · intro h; left; exact ⟨⟨u.val, hu⟩, h, rfl⟩
          · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩)
            · have heq : a = ⟨u.val, hu⟩ :=
                Fin.ext (by have := congrArg (Fin.val : Fin (2 * n) → ℕ) h; exact this)
              rwa [← heq]
            · have hv := congrArg (Fin.val : Fin (2 * n) → ℕ) h
              change a.val + n = u.val at hv; omega
        · simp only [hu, ↓reduceDIte]
          constructor
          · intro h; right
            refine ⟨⟨u.val - n, by omega⟩, h, ?_⟩
            apply Fin.ext; change u.val - n + n = u.val; omega
          · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩)
            · have hv := congrArg (Fin.val : Fin (2 * n) → ℕ) h
              change a.val = u.val at hv; omega
            · have heq : a = ⟨u.val - n, by omega⟩ := by
                apply Fin.ext
                have hv := congrArg (Fin.val : Fin (2 * n) → ℕ) h
                change a.val + n = u.val at hv; dsimp only; omega
              rwa [← heq]
      have hdisj : Disjoint (T.map f1) (Tᶜ.map f2) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨a, _, rfl⟩ := h1; obtain ⟨b, _, hb⟩ := h2
        have hv := congrArg (Fin.val : Fin (2 * n) → ℕ) hb
        change b.val + n = a.val at hv; omega
      rw [hS_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_univ T; simp only [Fintype.card_fin] at this; omega
    have hidx_lt : ∀ (u : Fin (2 * n)) (j : Fin k), u.val * k + j.val < y.n := fun u j => by
      have h1 := Nat.mul_le_mul_right k (Nat.succ_le_of_lt u.isLt)
      rw [Nat.succ_mul] at h1
      have h2 := Nat.add_lt_add_left j.isLt (u.val * k)
      exact hy_n ▸ lt_of_lt_of_le h2 h1
    let f : Fin y.n → Bool := fun a => decide ((⟨a.val / k,
      Nat.div_lt_of_lt_mul (a.isLt.trans_eq (by rw [hy_n, mul_comm (2 * n) k]))⟩ : Fin (2 * n)) ∈ S)
    refine ⟨f, ?_⟩
    have hid := gg_disagree_identity hk_pos H y hy_n hy_plus f
    dsimp only at hid
    have hblk : ∀ u : Fin (2 * n),
        (Finset.univ.filter fun j : Fin k => f ⟨u.val * k + j.val, hidx_lt u j⟩ = true).card =
          if u ∈ S then k else 0 := by
      intro u
      have hev : ∀ j : Fin k, f ⟨u.val * k + j.val, hidx_lt u j⟩ = decide (u ∈ S) := fun j => by
        dsimp only [f]
        have hidx : (⟨(u.val * k + j.val) / k,
            Nat.div_lt_of_lt_mul ((hidx_lt u j).trans_eq (by rw [hy_n, mul_comm]))⟩ :
            Fin (2 * n)) = u := by
          apply Fin.ext; dsimp only
          rw [Nat.mul_comm u.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.isLt, add_zero]
        exact congrArg (fun w => decide (w ∈ S)) hidx
      by_cases hu : u ∈ S <;> simp [hev, hu]
    have hX : ∑ u : Fin (2 * n), (if u ∈ S then k else 0) = n * k := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul, hSc]
    have hzero : ∑ u : Fin (2 * n),
        ((if u ∈ S then k else 0 : ℕ) : ℤ) * ((k : ℤ) - ((if u ∈ S then k else 0 : ℕ) : ℤ)) =
          0 := by
      refine Finset.sum_eq_zero fun u _ => by split_ifs <;> simp
    have hS0 : (Finset.univ.filter fun u : Fin (2 * n) =>
        f ⟨u.val * k, hidx_lt u ⟨0, hk_pos⟩⟩ = true) = S := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq]
      have : (⟨u.val * k / k, by rw [Nat.mul_div_cancel _ hk_pos]; exact u.isLt⟩ : Fin (2 * n)) =
        u :=
        Fin.ext (Nat.mul_div_cancel _ hk_pos)
      rw [this]
    simp_rw [hblk, hX, hzero, hS0] at hid
    have hbal := hcutH_balanced S hSc
    dsimp only at hbal
    have hS1_eq : (Finset.univ.filter fun u : Fin n => (⟨u.val, by omega⟩ : Fin (2 * n)) ∈ S) =
      T := by
      ext u; simp [S]
    have hS2_eq : (Finset.univ.filter fun u : Fin n => (⟨u.val + n, by omega⟩ : Fin (2 * n)) ∈ S) =
      Tᶜ := by
      ext u; simp [S]
    rw [hS1_eq, hS2_eq] at hbal
    have hcompl_cut : (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ Tᶜ) ≠ (v ∈ Tᶜ)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card =
        (Gfin.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
            fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
      congr 1; ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq, Finset.mem_compl]
        by_cases hu : u ∈ T <;> by_cases hv : v ∈ T <;> simp [hu, hv]
    rw [hcompl_cut] at hbal
    have hcutH_Z : ((H.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card : ℤ) ≤
        (n * n : ℤ) - 2 * (K : ℤ) := by
      have hle : (H.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)),
            fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card + 2 * K ≤ n * n := by
              omega
      have hleZ : ((H.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)),
            fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card : ℤ) +
          2 * (K : ℤ) ≤ (n * n : ℤ) := by exact_mod_cast hle
      linarith
    push_cast at hid
    have hZ : (y.disagree f : ℤ) ≤ (y.bound : ℤ) := by linarith only [hy_bound_Z, hid, hcutH_Z]
    exact_mod_cast hZ
  · rintro ⟨f, hf⟩
    exact gg_mpr_main hn2 Gfin H y hy_n hy_plus hy_bound_Z hcutH_balanced f hf

/-- Polynomial-time many-one reduction `SimpleMaxCut ≤_p MinDisAgree[2]` (Giotis–Guruswami 2006). -/
theorem polyTimeReducible_SimpleMaxCut_MinDisAgree2 :
    PolyTimeReducible encSimpleMaxCut encMinDisAgree2 SimpleMaxCut MinDisAgree2 :=
  ⟨maxCutToMinDisAgree2, computableInPolyTime_maxCutToMinDisAgree2, maxCutToMinDisAgree2_mem_iff⟩

/-- `\textsc{MinDisAgree}[2]` is `NP`-hard (unconditional proof from `SimpleMaxCut_npHard`). -/
theorem MinDisAgree2_npHard : NPHard encMinDisAgree2 MinDisAgree2 :=
  SimpleMaxCut_npHard.trans polyTimeReducible_SimpleMaxCut_MinDisAgree2

end SimpleMaxCutToMinDisAgree2

end Papers.arxiv_2110_11851
