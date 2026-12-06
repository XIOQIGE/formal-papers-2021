module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01685.Defs
public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RED-IC Decision Problem, NP Membership, and Polynomial-Time Reduction

Formalizes Section 2 (**Theorem 3**, `paper.md:65–86`) of Devin C. Jean and Suk J. Seo,
*Fault-tolerant Identifying Codes in Special Classes of Graphs* (`arXiv:2112.01685`) under
standard Lean axioms, directly building on `Cslib.Complexity.Graph`, `Cslib.Complexity.EUThreeSAT`,
and `Cslib.Complexity.EUThreeSAT_npComplete` from `CslibFrontier`.

## Main definitions

* `RedICInstance`, `encRedIC`: decision instances `(G, K)` of RED-IC and their binary encoding.
* `RedIC`: the decision language of pairs `(G, K)` with $2 \le K \le |V(G)|$ admitting a redundant
  identifying code of size at most $K$.
* `isRedICBool`: executable polynomial-time Theorem-2 verifier for redundant identifying codes.
* `toRedIC`: polynomial-time Karp reduction from `Cslib.Complexity.EUThreeSAT` to `RedIC`
  constructing variable gadgets $F_i$ ($8$ vertices, $8$ edges) and clause gadgets $H_j$
  ($3$ vertices, $2$ edges) with $8N + 3M$ vertices, $8N + 5M$ edges, and target $K = 7N + 3M$.

## Main results

* `RedIC.mem_NP`: `RedIC ∈ Cslib.Complexity.NP encRedIC`.
* `toRedIC_mem_iff`: `toRedIC φ ∈ RedIC ↔ φ ∈ Cslib.Complexity.EUThreeSAT`.
* `computableInPolyTime_toRedIC`: `toRedIC` is computable in polynomial time.
* `redIC_npHard`, `redIC_npComplete`: **Theorem 3** (`paper.md:68`), `RedIC` is NP-complete.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Decision Problem `RedIC` and Membership in `NP` -/

/-- An instance `(graph, bound)` of the **RED-IC** decision problem (`paper.md:65–67`). -/
@[ext]
structure RedICInstance where
  /-- The input undirected graph $G$. -/
  graph : Graph
  /-- The target upper bound $K$ on code cardinality. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `RedICInstance` as a pair `(graph, bound)`. -/
enc_structure encRedIC : RedICInstance where
  graph : encGraph,
  bound : encNat

attribute [local fun_prop] encRedIC_graph_polyTime encRedIC_bound_polyTime encRedIC_mk_polyTime

/-- The **RED-IC** decision language (`paper.md:65–67`): pairs `(G, K)` with
$2 \le K \le |V(G)|$ such that `G.induced` admits a redundant identifying code of cardinality at
most $K$. -/
@[expose]
def RedIC : Set RedICInstance :=
  {x | 2 ≤ x.bound ∧ x.bound ≤ x.graph.vertices.toFinset.card ∧
    ∃ S : Finset {v // v ∈ x.graph.vertices},
      IsRedundantIdentifyingCode x.graph.induced (S : Set {v // v ∈ x.graph.vertices}) ∧
      S.card ≤ x.bound}

/-- Characterization of `RedIC` via a finite subset `S : Finset ℕ` of declared vertices. -/
theorem mem_RedIC_iff {G : Graph} {k : ℕ} :
    (⟨G, k⟩ : RedICInstance) ∈ RedIC ↔
      2 ≤ k ∧ k ≤ G.vertices.toFinset.card ∧
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
        (∀ v ∈ G.vertices, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
          (a = v ∨ G.toSimpleGraph.Adj v a) ∧ (b = v ∨ G.toSimpleGraph.Adj v b)) ∧
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, u ≠ v →
          ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
            ((a = u ∨ G.toSimpleGraph.Adj u a) ↔ ¬(a = v ∨ G.toSimpleGraph.Adj v a)) ∧
            ((b = u ∨ G.toSimpleGraph.Adj u b) ↔ ¬(b = v ∨ G.toSimpleGraph.Adj v b))) ∧
        S.card ≤ k := by
  simp only [RedIC, Set.mem_ofPred_eq, isRedundantIdentifyingCode_iff_exists_two]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨S, ⟨hdom, hdist⟩, hcard⟩
    refine ⟨S.map (.subtype _), fun v hv ↦ ?_, fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_,
      (Finset.card_map _).trans_le hcard⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
    · obtain ⟨a, ha, b, hb, hab⟩ := hdom ⟨v, hv⟩
      refine ⟨a.1, Finset.mem_map_of_mem _ (Finset.mem_coe.mp ha.2),
        b.1, Finset.mem_map_of_mem _ (Finset.mem_coe.mp hb.2),
        fun h ↦ hab (Subtype.ext h), ?_, ?_⟩
      · rcases ha.1 with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr h
      · rcases hb.1 with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr h
    · obtain ⟨a, ha, b, hb, hab⟩ := hdist (show (⟨u, hu⟩ : {w // w ∈ G.vertices}) ≠ ⟨v, hv⟩ from
        fun h ↦ huv (congrArg Subtype.val h))
      have hsym : ∀ z : {w // w ∈ G.vertices},
          z ∈ identifyingSet G.induced (S : Set _) ⟨u, hu⟩ ∆
            identifyingSet G.induced (S : Set _) ⟨v, hv⟩ →
          z ∈ S ∧ ((z.1 = u ∨ G.toSimpleGraph.Adj u z.1) ↔
            ¬(z.1 = v ∨ G.toSimpleGraph.Adj v z.1)) := by
        intro z hz
        rcases hz with ⟨⟨h1, h2⟩, hnot⟩ | ⟨⟨h1, h2⟩, hnot⟩
        · refine ⟨Finset.mem_coe.mp h2, ⟨fun _ hv1 ↦ hnot ⟨?_, h2⟩, fun h ↦ ?_⟩⟩
          · rcases hv1 with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr h
          · rcases h1 with rfl | h1
            · exact Or.inl rfl
            · exact Or.inr h1
        · refine ⟨Finset.mem_coe.mp h2, ⟨fun hu1 ↦ ?_, fun hn ↦ ?_⟩⟩
          · exfalso; apply hnot
            refine ⟨?_, h2⟩
            rcases hu1 with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr h
          · exfalso; apply hn
            rcases h1 with rfl | h1
            · exact Or.inl rfl
            · exact Or.inr h1
      obtain ⟨haS, haIff⟩ := hsym a ha
      obtain ⟨hbS, hbIff⟩ := hsym b hb
      exact ⟨a.1, Finset.mem_map_of_mem _ haS, b.1, Finset.mem_map_of_mem _ hbS,
        fun h ↦ hab (Subtype.ext h), haIff, hbIff⟩
  · rintro ⟨S, hSV, hdom, hdist, hcard⟩
    refine ⟨S.subtype (· ∈ G.vertices), ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
    · obtain ⟨a, haS, b, hbS, hab, ha, hb⟩ := hdom v.1 v.2
      refine ⟨⟨a, hSV a haS⟩, ⟨?_, Finset.mem_coe.mpr (Finset.mem_subtype.mpr haS)⟩,
        ⟨b, hSV b hbS⟩, ⟨?_, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hbS)⟩,
        fun h ↦ hab (congrArg Subtype.val h)⟩
      · rcases ha with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr h
      · rcases hb with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr h
    · obtain ⟨a, haS, b, hbS, hab, ha, hb⟩ := hdist u.1 u.2 v.1 v.2
        (fun h ↦ huv (Subtype.ext h))
      have hmk : ∀ z (hzS : z ∈ S),
          ((z = u.1 ∨ G.toSimpleGraph.Adj u.1 z) ↔ ¬(z = v.1 ∨ G.toSimpleGraph.Adj v.1 z)) →
          (⟨z, hSV z hzS⟩ : {w // w ∈ G.vertices}) ∈
            identifyingSet G.induced ((S.subtype (· ∈ G.vertices) : Finset _) : Set _) u ∆
              identifyingSet G.induced ((S.subtype (· ∈ G.vertices) : Finset _) : Set _) v := by
        intro z hzS hzIff
        by_cases hzu : z = u.1 ∨ G.toSimpleGraph.Adj u.1 z
        · left
          refine ⟨⟨?_, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hzS)⟩, fun h ↦ ?_⟩
          · rcases hzu with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr h
          · apply hzIff.mp hzu
            rcases h.1 with h | h
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr h
        · right
          have hzv : z = v.1 ∨ G.toSimpleGraph.Adj v.1 z := by
            by_contra hn; exact hzu (hzIff.mpr hn)
          refine ⟨⟨?_, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hzS)⟩, fun h ↦ ?_⟩
          · rcases hzv with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr h
          · apply hzu
            rcases h.1 with h | h
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr h
      exact ⟨⟨a, hSV a haS⟩, hmk a haS ha, ⟨b, hSV b hbS⟩, hmk b hbS hb,
        fun h ↦ hab (congrArg Subtype.val h)⟩
    · have hceq : (S.subtype (· ∈ G.vertices)).card = S.card := by
        rw [← Finset.card_map (.subtype _), Finset.subtype_map, Finset.filter_eq_self.mpr hSV]
      omega

/-- Executable membership test for the closed neighborhood $N[v]$ in an encoded graph `G`. -/
@[expose]
def inClosedNbrBool (G : Graph) (v s : ℕ) : Bool :=
  decide (s = v) || G.adjBool v s

private theorem inClosedNbrBool_eq_true_iff (G : Graph) (v s : ℕ) :
    inClosedNbrBool G v s = true ↔ s = v ∨ G.toSimpleGraph.Adj v s := by
  simp [inClosedNbrBool]

/-- Executable polynomial-time verifier for Theorem 2 (`isRedundantIdentifyingCode_iff_exists_two`):
checks that every declared vertex is at least $2$-dominated and every distinct pair of declared
vertices is $2$-distinguished by `C`. -/
@[expose]
def isRedICBool (G : Graph) (C : List ℕ) : Bool :=
  (G.vertices.all fun v ↦
    C.any fun a ↦ C.any fun b ↦
      decide (a ≠ b) && inClosedNbrBool G v a && inClosedNbrBool G v b) &&
  (G.vertices.all fun u ↦ G.vertices.all fun v ↦
    decide (u = v) ||
      C.any fun a ↦ C.any fun b ↦
        decide (a ≠ b) &&
        ((inClosedNbrBool G u a && !inClosedNbrBool G v a) ||
          (!inClosedNbrBool G u a && inClosedNbrBool G v a)) &&
        ((inClosedNbrBool G u b && !inClosedNbrBool G v b) ||
          (!inClosedNbrBool G u b && inClosedNbrBool G v b)))

private theorem xor_bool_iff (p q : Bool) :
    ((p && !q) || (!p && q)) = true ↔ (p = true ↔ ¬(q = true)) := by
  cases p <;> cases q <;> decide

theorem isRedICBool_eq_true_iff {G : Graph} {C : List ℕ} :
    isRedICBool G C = true ↔
      (∀ v ∈ G.vertices, ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧
        (a = v ∨ G.toSimpleGraph.Adj v a) ∧ (b = v ∨ G.toSimpleGraph.Adj v b)) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, u ≠ v →
        ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧
          ((a = u ∨ G.toSimpleGraph.Adj u a) ↔ ¬(a = v ∨ G.toSimpleGraph.Adj v a)) ∧
          ((b = u ∨ G.toSimpleGraph.Adj u b) ↔ ¬(b = v ∨ G.toSimpleGraph.Adj v b))) := by
  simp only [isRedICBool, Bool.and_eq_true, List.all_eq_true]
  refine and_congr (forall₂_congr fun v _ ↦ ?_) (forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_)
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, inClosedNbrBool_eq_true_iff]
    exact ⟨fun ⟨a, ha, b, hb, ⟨hab, hav⟩, hbv⟩ ↦ ⟨a, ha, b, hb, hab, hav, hbv⟩,
      fun ⟨a, ha, b, hb, hab, hav, hbv⟩ ↦ ⟨a, ha, b, hb, ⟨hab, hav⟩, hbv⟩⟩
  · rw [Bool.or_eq_true, decide_eq_true_eq]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, xor_bool_iff,
      inClosedNbrBool_eq_true_iff]
    constructor
    · intro h huv
      rcases h with rfl | ⟨a, ha, b, hb, ⟨hab, haI⟩, hbI⟩
      · exact absurd rfl huv
      · exact ⟨a, ha, b, hb, hab, haI, hbI⟩
    · intro h
      by_cases huv : u = v
      · exact Or.inl huv
      · right
        obtain ⟨a, ha, b, hb, hab, haI, hbI⟩ := h huv
        exact ⟨a, ha, b, hb, ⟨hab, haI⟩, hbI⟩

@[fun_prop]
private theorem computableInPolyTime_inClosedNbrBool :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ inClosedNbrBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold inClosedNbrBool
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_inClosedNbrBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Graph} {v s : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hv : ComputableInPolyTime v enc encNat)
    (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime (fun c ↦ inClosedNbrBool (G c) (v c) (s c)) enc encBool :=
  computableInPolyTime_inClosedNbrBool.comp ((hG.prod hv).prod hs)

/-- `isRedICBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isRedICBool :
    ComputableInPolyTime (fun p : Graph × List ℕ ↦ isRedICBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isRedICBool
  fun_prop

/-- **NP membership of `RedIC`**: a certificate selects a subset of declared vertices, and the
verifier checks $2 \le K \le |V(G)|$, $|C| \le K$, and `isRedICBool`. -/
theorem RedIC.mem_NP : RedIC ∈ NP encRedIC := by
  have hset : RedIC = {x | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧
      (2 ≤ x.bound ∧ x.bound ≤ x.graph.vertices.toFinset.card ∧ S.card ≤ x.bound ∧
        (∀ v ∈ x.graph.vertices, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
          (a = v ∨ x.graph.toSimpleGraph.Adj v a) ∧ (b = v ∨ x.graph.toSimpleGraph.Adj v b)) ∧
        (∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices, u ≠ v →
          ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
            ((a = u ∨ x.graph.toSimpleGraph.Adj u a) ↔ ¬(a = v ∨ x.graph.toSimpleGraph.Adj v a)) ∧
            ((b = u ∨ x.graph.toSimpleGraph.Adj u b) ↔
              ¬(b = v ∨ x.graph.toSimpleGraph.Adj v b))))} := by
    ext ⟨G, k⟩
    rw [mem_RedIC_iff]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, S, hSV, hdom, hdist, hcard⟩
      exact ⟨S, hSV, h1, h2, hcard, hdom, hdist⟩
    · rintro ⟨S, hSV, h1, h2, hcard, hdom, hdist⟩
      exact ⟨h1, h2, S, hSV, hdom, hdist, hcard⟩
  rw [hset]
  refine mem_NP_of_subsetWitness (encγ := encNat)
    (vs := fun x : RedICInstance ↦ x.graph.vertices)
    (check := fun y : RedICInstance × List ℕ ↦
      decide (2 ≤ y.1.bound) &&
      decide (y.1.bound ≤ y.1.graph.distinctVertices.length) &&
      decide (y.2.length ≤ y.1.bound) &&
      isRedICBool y.1.graph y.2)
    (by fun_prop)
    (by fun_prop) fun x l hl _ ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, isRedICBool_eq_true_iff, List.mem_toFinset,
    List.toFinset_card_of_nodup hl, Graph.length_distinctVertices, and_assoc]

/-! ### 2. Polynomial-Time Reduction from `EUThreeSAT` (`paper.md:68–86`) -/

/-- Variable gadget vertex label: `varV v k = 16 * v + 2 * k` (even).
Roles `k ∈ {0..7}`: `0: x_v`, `1: x̄_v`, `2: y_v`, `3: p_v`, `4: q_v`, `5: z_v`, `6: r_v`,
  `7: s_v`. -/
@[expose]
def varV (v k : ℕ) : ℕ := 16 * v + 2 * k

/-- Clause gadget vertex label: `clauseV j r = 6 * j + 2 * r + 1` (odd).
Roles `r ∈ {0, 1, 2}`: `0: c_j` (center), `1: a_j` (leaf), `2: b_j` (leaf). -/
@[expose]
def clauseV (j r : ℕ) : ℕ := 6 * j + 2 * r + 1

/-- Variable-gadget and clause-gadget vertex labels are always disjoint (even vs odd). -/
theorem varV_ne_clauseV (v k j r : ℕ) : varV v k ≠ clauseV j r := by
  unfold varV clauseV; omega

/-- Injectivity of `varV` on role indices `k < 8`. -/
theorem varV_inj {v₁ v₂ k₁ k₂ : ℕ} (hk₁ : k₁ < 8) (hk₂ : k₂ < 8)
    (h : varV v₁ k₁ = varV v₂ k₂) : v₁ = v₂ ∧ k₁ = k₂ := by
  unfold varV at h; omega

/-- Equality characterization of `varV` on role indices `k < 8`. -/
theorem varV_eq_iff {v₁ v₂ k₁ k₂ : ℕ} (hk₁ : k₁ < 8) (hk₂ : k₂ < 8) :
    varV v₁ k₁ = varV v₂ k₂ ↔ v₁ = v₂ ∧ k₁ = k₂ :=
  ⟨varV_inj hk₁ hk₂, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Injectivity of `clauseV` on role indices `r < 3`. -/
theorem clauseV_inj {j₁ j₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h : clauseV j₁ r₁ = clauseV j₂ r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  unfold clauseV at h; omega

/-- Equality characterization of `clauseV` on role indices `r < 3`. -/
theorem clauseV_eq_iff {j₁ j₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3) :
    clauseV j₁ r₁ = clauseV j₂ r₂ ↔ j₁ = j₂ ∧ r₁ = r₂ :=
  ⟨clauseV_inj hr₁ hr₂, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- The $8$ vertices of the variable gadget $F_v$ for variable `v`. -/
@[expose]
def varGadgetVerts (v : ℕ) : List ℕ :=
  [varV v 0, varV v 1, varV v 2, varV v 3, varV v 4, varV v 5, varV v 6, varV v 7]

/-- The $8$ internal edges of the variable gadget $F_v$: two $P_3$'s (`p-y-q` and `r-z-s`) plus
the $4$-cycle `y - x - z - x̄ - y`. -/
@[expose]
def varGadgetEdges (v : ℕ) : List (ℕ × ℕ) :=
  [(varV v 2, varV v 3), (varV v 2, varV v 4),
   (varV v 5, varV v 6), (varV v 5, varV v 7),
   (varV v 2, varV v 0), (varV v 2, varV v 1),
   (varV v 5, varV v 0), (varV v 5, varV v 1)]

/-- The $3$ vertices of the clause gadget $H_j$ (`c_j`, `a_j`, `b_j`). -/
@[expose]
def clauseGadgetVerts (j : ℕ) : List ℕ :=
  [clauseV j 0, clauseV j 1, clauseV j 2]

/-- The $2$ internal edges of the clause gadget $H_j$ (`c_j - a_j` and `c_j - b_j`). -/
@[expose]
def clauseGadgetEdges (j : ℕ) : List (ℕ × ℕ) :=
  [(clauseV j 0, clauseV j 1), (clauseV j 0, clauseV j 2)]

/-- The clause-literal incidence edge for an occurrence `o`. -/
@[expose]
def occEdge (o : Occurrence ℕ) : ℕ × ℕ :=
  (clauseV o.clause 0, varV o.lit.1 (if o.lit.2 then 0 else 1))

/-- The gadget graph $G_\psi$ constructed from a 3-SAT formula `φ` (`8N + 3M` vertices,
`8N + 5M` edges for well-formed 3-SAT formulas). -/
@[expose]
def redICGraph (φ : CNF ℕ) : Graph :=
  ⟨φ.distinctVars.flatMap varGadgetVerts ++ (List.range φ.length).flatMap clauseGadgetVerts,
   φ.distinctVars.flatMap varGadgetEdges ++
     (List.range φ.length).flatMap clauseGadgetEdges ++
     (occurrences φ).map occEdge⟩

/-- Fixed NO instance `(K_2, 2)` for malformed formulas. -/
@[expose]
def fixedNoRedIC : RedICInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 2⟩

/-- Fixed YES instance `(K_{1,3}, 4)` for the empty formula `[]`. -/
@[expose]
def fixedYesRedIC : RedICInstance :=
  ⟨⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩, 4⟩

/-- The polynomial-time Karp reduction `toRedIC : CNF ℕ → RedICInstance` from `EUThreeSAT` to
`RedIC` (`paper.md:68–86`). -/
@[expose]
def toRedIC (φ : CNF ℕ) : RedICInstance :=
  if EUThreeSAT.syntaxCheck φ then
    if φ.isEmpty then fixedYesRedIC
    else ⟨redICGraph φ, 7 * φ.distinctVars.length + 3 * φ.length⟩
  else fixedNoRedIC

/-! ### 3. Polynomial-Time Computability of `toRedIC` -/

@[fun_prop]
private theorem computableInPolyTime_varV (k : ℕ) :
    ComputableInPolyTime (fun v : ℕ ↦ varV v k) encNat encNat := by
  unfold varV
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_clauseV_unary (r : ℕ) :
    ComputableInPolyTime (fun j : ℕ ↦ clauseV j r) encUnary encNat := by
  have h : (fun j : ℕ ↦ clauseV j r) = (fun j : ℕ ↦ 6 * j + 2 * r + 1) ∘ id := rfl
  have hb : ComputableInPolyTime (fun j : ℕ ↦ 6 * j + 2 * r + 1) encNat encNat := by fun_prop
  exact hb.comp unary_to_binary

@[fun_prop]
private theorem computableInPolyTime_varGadgetVerts :
    ComputableInPolyTime varGadgetVerts encNat (encList encNat) := by
  unfold varGadgetVerts
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_varGadgetEdges :
    ComputableInPolyTime varGadgetEdges encNat (encList (encPair encNat encNat)) := by
  unfold varGadgetEdges
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_clauseGadgetVerts :
    ComputableInPolyTime clauseGadgetVerts encUnary (encList encNat) := by
  unfold clauseGadgetVerts
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_clauseGadgetEdges :
    ComputableInPolyTime clauseGadgetEdges encUnary (encList (encPair encNat encNat)) := by
  unfold clauseGadgetEdges
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_occEdge :
    ComputableInPolyTime occEdge SAT.encOccurrence (encPair encNat encNat) := by
  unfold occEdge
  have hc : ComputableInPolyTime (fun o : Occurrence ℕ ↦ clauseV o.clause 0)
      SAT.encOccurrence encNat :=
    (computableInPolyTime_clauseV_unary 0).comp (by fun_prop)
  have hl : ComputableInPolyTime (fun o : Occurrence ℕ ↦ varV o.lit.1 (if o.lit.2 then 0 else 1))
      SAT.encOccurrence encNat := by
    have hbit : ComputableInPolyTime (fun o : Occurrence ℕ ↦ if o.lit.2 then (0 : ℕ) else 1)
        SAT.encOccurrence encNat := by fun_prop
    have hvar : ComputableInPolyTime (fun o : Occurrence ℕ ↦ o.lit.1)
        SAT.encOccurrence encNat := by fun_prop
    unfold varV
    fun_prop
  exact hc.prod hl

@[fun_prop]
private theorem computableInPolyTime_redICGraph :
    ComputableInPolyTime redICGraph encCNF encGraph := by
  unfold redICGraph
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap varGadgetVerts)
      encCNF (encList encNat) :=
    flatMapWithInput SAT.computableInPolyTime_distinctVars
      (computableInPolyTime_varGadgetVerts.comp (snd encCNF encNat))
  have h2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap clauseGadgetVerts)
      encCNF (encList encNat) := by
    have hr : ComputableInPolyTime (fun φ : CNF ℕ ↦ List.range φ.length)
        encCNF (encList encUnary) := by fun_prop
    exact flatMapWithInput hr (computableInPolyTime_clauseGadgetVerts.comp (snd encCNF encUnary))
  have h3 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap varGadgetEdges)
      encCNF (encList (encPair encNat encNat)) :=
    flatMapWithInput SAT.computableInPolyTime_distinctVars
      (computableInPolyTime_varGadgetEdges.comp (snd encCNF encNat))
  have h4 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap clauseGadgetEdges)
      encCNF (encList (encPair encNat encNat)) := by
    have hr : ComputableInPolyTime (fun φ : CNF ℕ ↦ List.range φ.length)
        encCNF (encList encUnary) := by fun_prop
    exact flatMapWithInput hr (computableInPolyTime_clauseGadgetEdges.comp (snd encCNF encUnary))
  have h5 : ComputableInPolyTime (fun φ : CNF ℕ ↦ (occurrences φ).map occEdge)
      encCNF (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map computableInPolyTime_occEdge).comp
      SAT.computableInPolyTime_occurrences
  have hv : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap varGadgetVerts ++
        (List.range φ.length).flatMap clauseGadgetVerts) encCNF (encList encNat) := by fun_prop
  have he : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap varGadgetEdges ++
        (List.range φ.length).flatMap clauseGadgetEdges ++ (occurrences φ).map occEdge)
      encCNF (encList (encPair encNat encNat)) := by fun_prop
  exact encGraph_mk_polyTime hv he

/-- The reduction `toRedIC` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toRedIC :
    ComputableInPolyTime toRedIC encCNF encRedIC := by
  unfold toRedIC
  have hlen1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encNat :=
    length_list_binary' SAT.computableInPolyTime_distinctVars
  have hlen2 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encNat :=
    unary_to_binary.comp (SAT.computableInPolyTime_length (ComputableInPolyTime.id' (encIn :=
      encCNF)))
  have hbound : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 7 * φ.distinctVars.length + 3 * φ.length) encCNF encNat := by fun_prop
  have hmk : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (⟨redICGraph φ, 7 * φ.distinctVars.length + 3 * φ.length⟩ : RedICInstance))
      encCNF encRedIC := encRedIC_mk_polyTime computableInPolyTime_redICGraph hbound
  fun_prop

/-! ### 4. Structural API for `toRedIC` and `redICGraph` -/

/-- Value of `toRedIC` on a formula failing `EUThreeSAT.syntaxCheck`. -/
theorem toRedIC_of_syntaxCheck_false {φ : CNF ℕ} (h : EUThreeSAT.syntaxCheck φ = false) :
    toRedIC φ = fixedNoRedIC := by
  simp [toRedIC, h]

/-- Value of `toRedIC` on the empty formula. -/
theorem toRedIC_of_isEmpty {φ : CNF ℕ} (hs : EUThreeSAT.syntaxCheck φ = true)
    (he : φ.isEmpty = true) : toRedIC φ = fixedYesRedIC := by
  simp [toRedIC, hs, he]

/-- Value of `toRedIC` on a nonempty syntactically valid 3-SAT formula. -/
theorem toRedIC_of_nonempty {φ : CNF ℕ} (hs : EUThreeSAT.syntaxCheck φ = true)
    (he : φ.isEmpty = false) :
    toRedIC φ = RedICInstance.mk (redICGraph φ) (7 * φ.distinctVars.length + 3 * φ.length) := by
  simp [toRedIC, hs, he]

/-- The fixed NO instance `(K_2, 2)` is not in `RedIC`. -/
theorem fixedNoRedIC_not_mem : fixedNoRedIC ∉ RedIC := by
  rw [fixedNoRedIC, mem_RedIC_iff]
  rintro ⟨_, _, S, hSV, _, hdist, _⟩
  obtain ⟨a, haS, _, _, _, haIff, _⟩ := hdist 0 (by simp) 1 (by simp) (by decide)
  have ha01 : a = 0 ∨ a = 1 := by simpa using hSV a haS
  have h01 : (⟨[0, 1], [(0, 1)]⟩ : Graph).toSimpleGraph.Adj 0 1 := by
    rw [Graph.toSimpleGraph_adj]; exact ⟨by decide, Or.inl (by simp)⟩
  have h10 : (⟨[0, 1], [(0, 1)]⟩ : Graph).toSimpleGraph.Adj 1 0 := h01.symm
  rcases ha01 with rfl | rfl
  · exact (haIff.mp (Or.inl rfl)) (Or.inr h10)
  · exact (haIff.mp (Or.inr h01)) (Or.inl rfl)

/-- The fixed YES instance `(K_{1,3}, 4)` belongs to `RedIC`. -/
theorem fixedYesRedIC_mem : fixedYesRedIC ∈ RedIC := by
  rw [fixedYesRedIC, mem_RedIC_iff]
  have hok : isRedICBool ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩ [0, 1, 2, 3] = true := by decide
  obtain ⟨hdom, hdist⟩ := isRedICBool_eq_true_iff.mp hok
  refine ⟨by norm_num, by decide, ([0, 1, 2, 3] : List ℕ).toFinset,
    fun v hv ↦ List.mem_toFinset.mp hv, ?_, ?_, by decide⟩
  · simpa only [List.mem_toFinset] using hdom
  · simpa only [List.mem_toFinset] using hdist

/-- Vertex membership characterization for `redICGraph φ`. -/
theorem mem_redICGraph_vertices {φ : CNF ℕ} {w : ℕ} :
    w ∈ (redICGraph φ).vertices ↔
      (∃ v ∈ φ.distinctVars, ∃ k < 8, w = varV v k) ∨
      (∃ j < φ.length, ∃ r < 3, w = clauseV j r) := by
  simp only [redICGraph, List.mem_append, List.mem_flatMap, List.mem_range,
    varGadgetVerts, clauseGadgetVerts, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨j, hj, h⟩)
    · left; refine ⟨v, hv, ?_⟩
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, by omega, rfl⟩
    · right; refine ⟨j, hj, ?_⟩
      rcases h with rfl | rfl | rfl <;> exact ⟨_, by omega, rfl⟩
  · rintro (⟨v, hv, k, hk, rfl⟩ | ⟨j, hj, r, hr, rfl⟩)
    · left; exact ⟨v, hv, by interval_cases k <;> simp⟩
    · right; exact ⟨j, hj, by interval_cases r <;> simp⟩

/-- The declared vertex list of `redICGraph φ` has no duplicates. -/
theorem nodup_redICGraph_vertices (φ : CNF ℕ) : (redICGraph φ).vertices.Nodup := by
  unfold redICGraph
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ ↦ ?_, ?_⟩
    · unfold varGadgetVerts
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      · intro h; unfold varV at h; omega
    · refine List.Pairwise.imp_of_mem (fun {v₁ v₂} _ _ hne w hw₁ hw₂ ↦ ?_) φ.nodup_distinctVars
      simp only [varGadgetVerts, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
      rcases hw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hw₂ with h | h | h | h | h | h | h | h <;>
        (unfold varV at h; omega)
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · unfold clauseGadgetVerts
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (intro h; unfold clauseV at h; omega)
    · refine List.Pairwise.imp_of_mem (fun {j₁ j₂} _ _ hne w hw₁ hw₂ ↦ ?_) (List.nodup_range)
      simp only [clauseGadgetVerts, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
      rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with h | h | h <;>
        (unfold clauseV at h; omega)
  · intro a ha b hb heq
    subst heq
    rw [List.mem_flatMap] at ha hb
    obtain ⟨v, _, hv⟩ := ha
    obtain ⟨j, _, hj⟩ := hb
    simp only [varGadgetVerts, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [clauseGadgetVerts, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with h | h | h <;>
      exact varV_ne_clauseV _ _ _ _ h

/-- The gadget graph `redICGraph φ` has exactly `8N + 3M` distinct vertices. -/
theorem card_redICGraph_vertices (φ : CNF ℕ) :
    (redICGraph φ).vertices.toFinset.card = 8 * φ.distinctVars.length + 3 * φ.length := by
  rw [List.toFinset_card_of_nodup (nodup_redICGraph_vertices φ)]
  simp only [redICGraph, List.length_append, List.length_flatMap, varGadgetVerts, clauseGadgetVerts,
    List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_range]
  ring

/-- Complete adjacency characterization in `redICGraph φ`. -/
theorem redICGraph_adj_iff {φ : CNF ℕ} {a b : ℕ} :
    (redICGraph φ).toSimpleGraph.Adj a b ↔
      (∃ v ∈ φ.distinctVars,
        ((a = varV v 2 ∧ (b = varV v 3 ∨ b = varV v 4 ∨ b = varV v 0 ∨ b = varV v 1)) ∨
         (b = varV v 2 ∧ (a = varV v 3 ∨ a = varV v 4 ∨ a = varV v 0 ∨ a = varV v 1)) ∨
         (a = varV v 5 ∧ (b = varV v 6 ∨ b = varV v 7 ∨ b = varV v 0 ∨ b = varV v 1)) ∨
         (b = varV v 5 ∧ (a = varV v 6 ∨ a = varV v 7 ∨ a = varV v 0 ∨ a = varV v 1)))) ∨
      (∃ j < φ.length,
        ((a = clauseV j 0 ∧ (b = clauseV j 1 ∨ b = clauseV j 2)) ∨
         (b = clauseV j 0 ∧ (a = clauseV j 1 ∨ a = clauseV j 2)))) ∨
      (∃ o ∈ occurrences φ,
        (a = clauseV o.clause 0 ∧ b = varV o.lit.1 (if o.lit.2 then 0 else 1)) ∨
        (b = clauseV o.clause 0 ∧ a = varV o.lit.1 (if o.lit.2 then 0 else 1))) := by
  rw [Graph.toSimpleGraph_adj]
  simp only [redICGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    varGadgetEdges, clauseGadgetEdges, occEdge, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, h⟩
    rcases h with ((⟨v, hv, he⟩ | ⟨j, hj, he⟩) | ⟨o, ho, he⟩) |
        ((⟨v, hv, he⟩ | ⟨j, hj, he⟩) | ⟨o, ho, he⟩)
    · left; refine ⟨v, hv, ?_⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))
      · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩))
    · right; left; refine ⟨j, hj, ?_⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · right; right; exact ⟨o, ho, Or.inl ⟨he.1.symm, he.2.symm⟩⟩
    · left; refine ⟨v, hv, ?_⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩))
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩))
    · right; left; refine ⟨j, hj, ?_⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
    · right; right; exact ⟨o, ho, Or.inr ⟨he.1.symm, he.2.symm⟩⟩
  · rintro (⟨v, hv, h⟩ | ⟨j, hj, h⟩ | ⟨o, ho, h⟩)
    · rcases h with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ |
        ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ <;>
      refine ⟨by unfold varV; omega, ?_⟩
      · left; left; left; exact ⟨v, hv, by simp⟩
      · left; left; left; exact ⟨v, hv, by simp⟩
      · left; left; left; exact ⟨v, hv, by simp⟩
      · left; left; left; exact ⟨v, hv, by simp⟩
      · right; left; left; exact ⟨v, hv, by simp⟩
      · right; left; left; exact ⟨v, hv, by simp⟩
      · right; left; left; exact ⟨v, hv, by simp⟩
      · right; left; left; exact ⟨v, hv, by simp⟩
      · left; left; left; exact ⟨v, hv, by simp⟩
      · left; left; left; exact ⟨v, hv, by simp⟩
      · left; left; left; exact ⟨v, hv, by simp⟩
      · left; left; left; exact ⟨v, hv, by simp⟩
      · right; left; left; exact ⟨v, hv, by simp⟩
      · right; left; left; exact ⟨v, hv, by simp⟩
      · right; left; left; exact ⟨v, hv, by simp⟩
      · right; left; left; exact ⟨v, hv, by simp⟩
    · rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      refine ⟨by unfold clauseV; omega, ?_⟩
      · left; left; right; exact ⟨j, hj, by simp⟩
      · left; left; right; exact ⟨j, hj, by simp⟩
      · right; left; right; exact ⟨j, hj, by simp⟩
      · right; left; right; exact ⟨j, hj, by simp⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(varV_ne_clauseV _ _ _ _).symm, Or.inl (Or.inr ⟨o, ho, rfl, rfl⟩)⟩
      · refine ⟨varV_ne_clauseV _ _ _ _, Or.inr (Or.inr ⟨o, ho, rfl, rfl⟩)⟩

end Papers.arxiv_2112_01685
