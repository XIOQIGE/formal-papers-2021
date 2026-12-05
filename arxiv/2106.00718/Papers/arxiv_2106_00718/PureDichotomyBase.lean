module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00718.Defs
public import CslibFrontier.Computability.Complexity.Problems.Graph.Arborescences
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.XORSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ModelCount

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pure Nash Equilibria in Directed Public Goods Games — Tractable Cases & Gadget Compiler

Formalizes the decision language `publicGoodsPureNELang`, membership in `NP`, the polynomial-time
algorithms for flat, steep, and alternating utilities (**Lemmas 3.2 & 3.3**, Section 3), and the
polynomial-time unified gadget compiler used in the NP-completeness proofs (**Theorems 3.1 & 3.4**)
of *Public Goods Games in Directed Networks* (`arXiv:2106.00718`).

## Main definitions

* `Papers.arxiv_2106_00718.publicGoodsPureNELang`: decision problem for pure Nash equilibrium
  existence on encoded directed networks `Cslib.Complexity.Graph`.
* `Papers.arxiv_2106_00718.toAlternatingXORSAT`: polynomial-time compiler from alternating
  public goods games to $\mathbb{F}_2$ linear systems (`Cslib.Complexity.XORSAT`).
* `Papers.arxiv_2106_00718.noEquilibriumGraph`,
  `Papers.arxiv_2106_00718.cnfToPureNEGraphRaw`, `Papers.arxiv_2106_00718.cnfToPureNEGraph`:
  gadget constructions encoding 3-literal CNF instances into directed public goods networks.

## Main results

* `Papers.arxiv_2106_00718.publicGoodsPureNELang_mem_NP`,
  `Papers.arxiv_2106_00718.maxPublicGoodsPureNELang_mem_NP`: membership in `NP`.
* `Papers.arxiv_2106_00718.publicGoodsPureNELang_mem_P_of_isFlat`,
  `Papers.arxiv_2106_00718.publicGoodsPureNELang_mem_P_of_isSteep`: **Lemma 3.2**
  (`main.tex:562-564`).
* `Papers.arxiv_2106_00718.publicGoodsPureNELang_mem_P_of_isAlternating`: **Lemma 3.3**
  (`main.tex:568-585`).
* `Papers.arxiv_2106_00718.computableInPolyTime_cnfToPureNEGraph`,
  `Papers.arxiv_2106_00718.not_hasPureNash_noEquilibriumGraph`: polynomial-time computability
  and no-equilibrium fallback gadget soundness.
-/

public section

namespace Papers.arxiv_2106_00718

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Decidable adjacency for `G.toDigraph` induced by list membership in `G.edges`. -/
@[instance_reducible, expose] def graphDigraphDec (G : Graph) : DecidableRel G.toDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1, v.1) ∈ G.edges))

/-- Local decidability instance for `G.toDigraph.Adj` in `PureDichotomyBase`. -/
local instance instDecidableRelGraphToDigraph (G : Graph) : DecidableRel G.toDigraph.Adj :=
  graphDigraphDec G

/-! ### Decision Language and Membership in NP -/

/-- The decision problem of determining whether the directed network `G.toDigraph` admits a pure
Nash equilibrium in the indivisible public goods game `(X, p)`. -/
@[expose] def publicGoodsPureNELang (X : ℕ → ℝ) (p : ℝ) : Set Graph :=
  {G | @HasPureNash _ _ _ G.toDigraph (graphDigraphDec G) X p}

private def hasEdgeBool (G : Graph) (u v : ℕ) : Bool :=
  G.edges.any fun e ↦ decide (e.1 = u ∧ e.2 = v)

private theorem hasEdgeBool_eq_true_iff (G : Graph) (u v : ℕ) :
    hasEdgeBool G u v = true ↔ (u, v) ∈ G.edges := by
  simp only [hasEdgeBool, List.any_eq_true, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
  · intro h; exact ⟨u, v, h, rfl, rfl⟩

@[fun_prop]
private theorem computableInPolyTime_hasEdgeBool :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ hasEdgeBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold hasEdgeBool
  fun_prop

private def listInCount (G : Graph) (S : List ℕ) (v : ℕ) : ℕ :=
  G.distinctVertices.countP fun u ↦ decide (u ≠ v) && hasEdgeBool G u v && decide (u ∈ S)

private theorem listInCount_eq_inNeighborCount (G : Graph) (S : List ℕ)
    (v : {x // x ∈ G.vertices}) :
    listInCount G S v.1 = inNeighborCount G.toDigraph (fun x ↦ decide (x.1 ∈ S)) v := by
  unfold listInCount
  rw [inNeighborCount_eq_card]
  rw [List.countP_eq_length_filter]
  have hnd : (G.distinctVertices.filter fun u ↦
      decide (u ≠ v.1) && hasEdgeBool G u v.1 && decide (u ∈ S)).Nodup :=
    G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun u hu ↦ ⟨u, ?_⟩) ?_ ?_ ?_
  · simp only [List.mem_toFinset, List.mem_filter] at hu
    exact Graph.mem_distinctVertices.mp hu.1
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      hasEdgeBool_eq_true_iff] at hu
    simp only [Finset.mem_filter, mem_inNeighbors, decide_eq_true_eq]
    exact ⟨⟨fun heq ↦ hu.2.1.1 (congrArg Subtype.val heq), hu.2.1.2⟩, hu.2.2⟩
  · intro u₁ _ u₂ _ heq
    exact congrArg Subtype.val heq
  · intro w hw
    simp only [Finset.mem_filter, mem_inNeighbors, decide_eq_true_eq] at hw
    refine ⟨w.1, ?_, rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      hasEdgeBool_eq_true_iff, Graph.mem_distinctVertices]
    exact ⟨w.2, ⟨fun heq ↦ hw.1.1 (Subtype.ext heq), hw.1.2⟩, hw.2⟩

private def pureNECheck (stayTrue stayFalse : ℕ → Bool) (x : Graph × List ℕ) : Bool :=
  x.1.distinctVertices.all fun v ↦
    let c := listInCount x.1 x.2 v
    if decide (v ∈ x.2) then stayTrue c else stayFalse c

/-- Membership in `NP` for any indivisible public goods game `(X, p)` whose stay-true and
stay-false threshold predicates on unary neighbor counts are computable in polynomial time. -/
theorem publicGoodsPureNELang_mem_NP {X : ℕ → ℝ} {p : ℝ}
    {stayTrue stayFalse : ℕ → Bool}
    (hT : ComputableInPolyTime stayTrue encUnary encBool)
    (hF : ComputableInPolyTime stayFalse encUnary encBool)
    (hT_spec : ∀ k : ℕ, stayTrue k = true ↔ X k ≤ X (k + 1) - p)
    (hF_spec : ∀ k : ℕ, stayFalse k = true ↔ X (k + 1) - p ≤ X k) :
    publicGoodsPureNELang X p ∈ NP encGraph := by
  have hmem : ComputableInPolyTime (fun q : ℕ × List ℕ ↦ decide (q.1 ∈ q.2))
      (encPair encNat (encList encNat)) encBool := by
    have h1 : ComputableInPolyTime (fun q : ℕ × List ℕ ↦ q.2.any fun w ↦ decide (w = q.1))
        (encPair encNat (encList encNat)) encBool := by fun_prop
    exact h1.of_enc_eq fun q ↦ congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hcnt : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ ↦ listInCount q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary := by
    unfold listInCount
    let encR := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
    have hGraph : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦ r.1.1.1) encR encGraph :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hList : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦ r.1.1.2) encR (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hV : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦ r.1.2) encR encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hU : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦ r.2) encR encNat :=
      ComputableInPolyTime.snd _ _
    have hpred : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦
          decide (r.2 ≠ r.1.2) && hasEdgeBool r.1.1.1 r.2 r.1.2 && decide (r.2 ∈ r.1.1.2))
        encR encBool := by
      have hne : ComputableInPolyTime
          (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦ decide (r.2 ≠ r.1.2)) encR encBool := by
        have h' : ComputableInPolyTime
            (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦ !decide (r.2 = r.1.2)) encR encBool := by
          fun_prop
        exact h'.of_enc_eq fun r ↦ congrArg encBool (by simp)
      have hedge : ComputableInPolyTime
          (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦ hasEdgeBool r.1.1.1 r.2 r.1.2) encR encBool :=
        computableInPolyTime_hasEdgeBool.comp ((hGraph.prod hU).prod hV)
      have hin : ComputableInPolyTime
          (fun r : ((Graph × List ℕ) × ℕ) × ℕ ↦ decide (r.2 ∈ r.1.1.2)) encR encBool :=
        hmem.comp (hU.prod hList)
      fun_prop
    exact ComputableInPolyTime.countPWithInput
      (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)) hpred
  have hcheck : ComputableInPolyTime (pureNECheck stayTrue stayFalse)
      (encWithEntries encGraph encNat) encBool := by
    unfold pureNECheck
    let encQ := encPair (encPair encGraph (encList encNat)) encNat
    have hbody : ComputableInPolyTime
        (fun q : (Graph × List ℕ) × ℕ ↦
          if decide (q.2 ∈ q.1.2) then stayTrue (listInCount q.1.1 q.1.2 q.2)
          else stayFalse (listInCount q.1.1 q.1.2 q.2))
        encQ encBool := by
      have hV : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ ↦ q.2) encQ encNat :=
        ComputableInPolyTime.snd _ _
      have hL : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ ↦ q.1.2) encQ (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hcnd : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ ↦ decide (q.2 ∈ q.1.2))
          encQ encBool :=
        hmem.comp (hV.prod hL)
      have h1 : ComputableInPolyTime
          (fun q : (Graph × List ℕ) × ℕ ↦ stayTrue (listInCount q.1.1 q.1.2 q.2))
          encQ encBool := hT.comp hcnt
      have h2 : ComputableInPolyTime
          (fun q : (Graph × List ℕ) × ℕ ↦ stayFalse (listInCount q.1.1 q.1.2 q.2))
          encQ encBool := hF.comp hcnt
      fun_prop
    exact ComputableInPolyTime.allWithInput
      (Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst _ _)) hbody
  have hlang : publicGoodsPureNELang X p =
      {G : Graph | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.distinctVertices) ∧
        IsPureNash G.toDigraph X p (fun x ↦ decide (x.1 ∈ S))} := by
    ext G
    change HasPureNash G.toDigraph X p ↔ _
    rw [hasPureNash_iff]
    constructor
    · rintro ⟨s, hs⟩
      let S : Finset ℕ := (G.distinctVertices.filter fun v ↦
        if hv : v ∈ G.vertices then s ⟨v, hv⟩ else false).toFinset
      refine ⟨S, fun v hv ↦ ?_, ?_⟩
      · simp only [S, List.mem_toFinset, List.mem_filter] at hv
        exact hv.1
      · have heq : (fun x : {v // v ∈ G.vertices} ↦ decide (x.1 ∈ S)) = s := by
          funext x
          have hmem' : x.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr x.2
          simp only [S, List.mem_toFinset, List.mem_filter, hmem', true_and, x.2, dite_true,
            Bool.decide_eq_true]
        rwa [heq]
    · rintro ⟨S, _, hS⟩
      exact ⟨_, hS⟩
  rw [hlang]
  refine mem_NP_of_subsetWitness Graph.computableInPolyTime_distinctVertices hcheck ?_
  intro G l _ _
  rw [isPureNash_iff]
  simp only [pureNECheck, List.all_eq_true]
  constructor
  · intro h x
    have hx := h x.1 (Graph.mem_distinctVertices.mpr x.2)
    have hcntEq := listInCount_eq_inNeighborCount G l x
    have hcount' : inNeighborCount G.toDigraph (fun y ↦ decide (y.1 ∈ l.toFinset)) x =
        listInCount G l x.1 := by
      rw [hcntEq]
      congr 1; funext y; simp
    rw [hcount']
    constructor
    · intro htrue
      have hxl : x.1 ∈ l := by simpa using htrue
      simp only [decide_eq_true hxl, ↓reduceIte] at hx
      exact (hT_spec _).mp hx
    · intro hfalse
      have hxl : x.1 ∉ l := by simpa using hfalse
      simp only [decide_eq_false hxl, Bool.false_eq_true, ↓reduceIte] at hx
      exact (hF_spec _).mp hx
  · intro h v hv
    let x : {u // u ∈ G.vertices} := ⟨v, Graph.mem_distinctVertices.mp hv⟩
    have hx := h x
    have hcount' : inNeighborCount G.toDigraph (fun y ↦ decide (y.1 ∈ l.toFinset)) x =
        listInCount G l v := by
      rw [listInCount_eq_inNeighborCount G l x]
      congr 1; funext y; simp
    rw [hcount'] at hx
    by_cases hvl : v ∈ l
    · simp only [decide_eq_true hvl, ↓reduceIte]
      exact (hT_spec _).mpr (hx.1 (by simpa [x] using hvl))
    · simp only [decide_eq_false hvl, Bool.false_eq_true, ↓reduceIte]
      exact (hF_spec _).mpr (hx.2 (by simpa [x] using hvl))

/-- Membership in `NP` for the max social composition function with `0 < p < 1`. -/
theorem maxPublicGoodsPureNELang_mem_NP {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    publicGoodsPureNELang maxComposition p ∈ NP encGraph := by
  refine publicGoodsPureNELang_mem_NP
    (stayTrue := fun k ↦ decide (k = 0)) (stayFalse := fun k ↦ !decide (k = 0))
    (by fun_prop) (by fun_prop) ?_ ?_
  · intro k
    cases k with
    | zero => simp; linarith
    | succ k => simp; linarith
  · intro k
    cases k with
    | zero => simp; linarith
    | succ k => simp; linarith

/-! ### Lemma 3.2: Flat and Steep Utility Functions Are in P -/

/-- **Lemma 3.2 (flat case, `main.tex:562-564`)**: If `X 0 = 0` and `X` is flat, then deciding
pure Nash equilibrium existence is in `P` (every network admits the all-zero equilibrium). -/
theorem publicGoodsPureNELang_mem_P_of_isFlat {X : ℕ → ℝ} {p : ℝ} (h0 : X 0 = 0)
    (hflat : IsFlat X p) : publicGoodsPureNELang X p ∈ P encGraph := by
  refine ⟨fun _ ↦ true, ComputableInPolyTime.const true, fun G ↦ ?_⟩
  simp only [iff_true]
  exact ⟨fun _ ↦ false, isPureNash_const_false_of_isFlat G.toDigraph h0 hflat⟩

/-- **Lemma 3.2 (steep case, `main.tex:562-564`)**: If `X` is steep, then deciding pure Nash
equilibrium existence is in `P` (every network admits the all-ones equilibrium). -/
theorem publicGoodsPureNELang_mem_P_of_isSteep {X : ℕ → ℝ} {p : ℝ} (hsteep : IsSteep X p) :
    publicGoodsPureNELang X p ∈ P encGraph := by
  refine ⟨fun _ ↦ true, ComputableInPolyTime.const true, fun G ↦ ?_⟩
  simp only [iff_true]
  exact ⟨fun _ ↦ true, isPureNash_const_true_of_isSteep G.toDigraph hsteep⟩

/-! ### Lemma 3.3: Alternating Utility Functions Are in P (via XORSAT) -/

/-- Compile a directed network `G` into the $\mathbb{F}_2$ linear system
$s_v + \sum_{(u, v) \in E, u \neq v} s_u = 1 \pmod 2$ (`main.tex:583`). -/
def toAlternatingXORSAT (G : Graph) : XORSAT.System :=
  G.distinctVertices.map fun v ↦
    ⟨v :: G.distinctVertices.filter (fun u ↦ decide (u ≠ v) && hasEdgeBool G u v), true⟩

private theorem list_sum_bool_eq_odd_countP (l : List Bool) :
    l.sum = decide (Odd (l.countP id)) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.sum_cons, ih, List.countP_cons]
    cases b <;> simp only [id_eq, Bool.false_eq_true, ↓reduceIte, Bool.add_eq_xor]
    · simp
    · by_cases h : Odd (bs.countP id)
      · have hne : ¬ Odd (bs.countP id + 1) := by
          rcases h with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
        simp [h, hne]
      · have hodd : Odd (bs.countP id + 1) := by
          rw [Nat.not_odd_iff_even] at h
          rcases h with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        simp [h, hodd]

theorem noTies_of_isAlternating {X : ℕ → ℝ} {p : ℝ} (halt : IsAlternating X p) : NoTies X p := by
  intro k
  rcases Nat.even_or_odd k with he | ho
  · exact ne_of_gt ((halt k).1 he)
  · exact ne_of_lt ((halt k).2 ho)

/-- Exact equivalence between pure Nash equilibria of an alternating game on `G` and solutions of
the compiled `XORSAT` system `toAlternatingXORSAT G`. -/
theorem mem_XORSAT_toAlternatingXORSAT_iff {X : ℕ → ℝ} {p : ℝ} (halt : IsAlternating X p)
    (G : Graph) : G ∈ publicGoodsPureNELang X p ↔ toAlternatingXORSAT G ∈ XORSAT := by
  rw [mem_XORSAT]
  change HasPureNash G.toDigraph X p ↔ XORSAT.Satisfiable (toAlternatingXORSAT G)
  rw [hasPureNash_iff]
  unfold XORSAT.Satisfiable
  constructor
  · rintro ⟨s, hs⟩
    rw [isPureNash_iff_of_noTies G.toDigraph (noTies_of_isAlternating halt)] at hs
    refine ⟨fun v ↦ if hv : v ∈ G.vertices then s ⟨v, hv⟩ else false, ?_⟩
    intro e he
    simp only [toAlternatingXORSAT, List.mem_map] at he
    rcases he with ⟨v, hv, rfl⟩
    have hv' : v ∈ G.vertices := Graph.mem_distinctVertices.mp hv
    let x : {u // u ∈ G.vertices} := ⟨v, hv'⟩
    simp only [AffineEquation.Holds, List.map_cons, List.sum_cons, hv', dite_true]
    have hsum : ((G.distinctVertices.filter fun u ↦ decide (u ≠ v) && hasEdgeBool G u v).map
        (fun u ↦ if hu : u ∈ G.vertices then s ⟨u, hu⟩ else false)).sum =
        decide (Odd (inNeighborCount G.toDigraph s x)) := by
      rw [list_sum_bool_eq_odd_countP]
      congr 2
      rw [List.countP_map, List.countP_eq_length_filter, List.filter_filter]
      simp only [Function.comp_def, id_eq]
      have hnd : (G.distinctVertices.filter fun u ↦
          (if hu : u ∈ G.vertices then s ⟨u, hu⟩ else false) &&
            (decide (u ≠ v) && hasEdgeBool G u v)).Nodup :=
        G.nodup_distinctVertices.filter _
      rw [← List.toFinset_card_of_nodup hnd, inNeighborCount_eq_card]
      refine Finset.card_bij (fun u hu ↦ ⟨u, ?_⟩) ?_ ?_ ?_
      · simp only [List.mem_toFinset, List.mem_filter] at hu
        exact Graph.mem_distinctVertices.mp hu.1
      · intro u hu
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          hasEdgeBool_eq_true_iff] at hu
        have hu' : u ∈ G.vertices := Graph.mem_distinctVertices.mp hu.1
        simp only [hu', dite_true] at hu
        simp only [Finset.mem_filter, mem_inNeighbors]
        exact ⟨⟨fun heq ↦ hu.2.2.1 (congrArg Subtype.val heq), hu.2.2.2⟩, hu.2.1⟩
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val heq
      · intro w hw
        simp only [Finset.mem_filter, mem_inNeighbors] at hw
        refine ⟨w.1, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          hasEdgeBool_eq_true_iff, Graph.mem_distinctVertices, w.2, dite_true, true_and]
        exact ⟨hw.2, fun heq ↦ hw.1.1 (Subtype.ext heq), hw.1.2⟩
    rw [hsum]
    have hx := hs x
    have hiff : s x = true ↔ Even (inNeighborCount G.toDigraph s x) := by
      rw [hx]
      rcases Nat.even_or_odd (inNeighborCount G.toDigraph s x) with he | ho
      · simp [he, (halt _).1 he]
      · have hnot : ¬ Even (inNeighborCount G.toDigraph s x) := Nat.not_even_iff_odd.mpr ho
        have hnotlt : ¬ (X (inNeighborCount G.toDigraph s x) + p <
            X (inNeighborCount G.toDigraph s x + 1)) := by linarith [(halt _).2 ho]
        simp [hnot, hnotlt]
    cases hsx : s x
    · have hodd : Odd (inNeighborCount G.toDigraph s x) := by
        rw [← Nat.not_even_iff_odd]; intro he; exact Bool.noConfusion (hsx ▸ hiff.mpr he)
      simp [hodd, Bool.add_eq_xor]
    · have heven : Even (inNeighborCount G.toDigraph s x) := hiff.mp hsx
      have hnodd : ¬ Odd (inNeighborCount G.toDigraph s x) := Nat.not_odd_iff_even.mpr heven
      simp [hnodd, Bool.add_eq_xor]
  · rintro ⟨a, ha⟩
    refine ⟨fun x ↦ a x.1, ?_⟩
    rw [isPureNash_iff_of_noTies G.toDigraph (noTies_of_isAlternating halt)]
    intro x
    have heq := ha ⟨x.1 :: G.distinctVertices.filter
      (fun u ↦ decide (u ≠ x.1) && hasEdgeBool G u x.1), true⟩
      (List.mem_map.mpr ⟨x.1, Graph.mem_distinctVertices.mpr x.2, rfl⟩)
    simp only [AffineEquation.Holds, List.map_cons, List.sum_cons] at heq
    have hsum : ((G.distinctVertices.filter fun u ↦ decide (u ≠ x.1) && hasEdgeBool G u x.1).map
        a).sum = decide (Odd (inNeighborCount G.toDigraph (fun y ↦ a y.1) x)) := by
      rw [list_sum_bool_eq_odd_countP]
      congr 2
      rw [List.countP_map, List.countP_eq_length_filter, List.filter_filter]
      simp only [Function.comp_def, id_eq]
      have hnd : (G.distinctVertices.filter fun u ↦
          a u && (decide (u ≠ x.1) && hasEdgeBool G u x.1)).Nodup :=
        G.nodup_distinctVertices.filter _
      rw [← List.toFinset_card_of_nodup hnd, inNeighborCount_eq_card]
      refine Finset.card_bij (fun u hu ↦ ⟨u, ?_⟩) ?_ ?_ ?_
      · simp only [List.mem_toFinset, List.mem_filter] at hu
        exact Graph.mem_distinctVertices.mp hu.1
      · intro u hu
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          hasEdgeBool_eq_true_iff] at hu
        simp only [Finset.mem_filter, mem_inNeighbors]
        exact ⟨⟨fun heq ↦ hu.2.2.1 (congrArg Subtype.val heq), hu.2.2.2⟩, hu.2.1⟩
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val heq
      · intro w hw
        simp only [Finset.mem_filter, mem_inNeighbors] at hw
        refine ⟨w.1, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          hasEdgeBool_eq_true_iff, Graph.mem_distinctVertices]
        exact ⟨w.2, hw.2, fun heq ↦ hw.1.1 (Subtype.ext heq), hw.1.2⟩
    rw [hsum] at heq
    rcases Nat.even_or_odd (inNeighborCount G.toDigraph (fun y ↦ a y.1) x) with he | ho
    · have hnodd : ¬ Odd (inNeighborCount G.toDigraph (fun y ↦ a y.1) x) :=
        Nat.not_odd_iff_even.mpr he
      simp only [decide_eq_false hnodd, Bool.add_eq_xor, Bool.xor_false] at heq
      simp [heq, (halt _).1 he]
    · simp only [decide_eq_true ho, Bool.add_eq_xor, Bool.xor_true, Bool.not_eq_true'] at heq
      have hnotlt : ¬ (X (inNeighborCount G.toDigraph (fun y ↦ a y.1) x) + p <
          X (inNeighborCount G.toDigraph (fun y ↦ a y.1) x + 1)) := by linarith [(halt _).2 ho]
      simp [heq, hnotlt]

/-- `toAlternatingXORSAT` is computable in polynomial time. -/
theorem computableInPolyTime_toAlternatingXORSAT :
    ComputableInPolyTime toAlternatingXORSAT encGraph XORSAT.encoding := by
  unfold toAlternatingXORSAT XORSAT.encoding
  have hfilt : ComputableInPolyTime
      (fun q : Graph × ℕ ↦ q.1.distinctVertices.filter fun u ↦
        decide (u ≠ q.2) && hasEdgeBool q.1 u q.2)
      (encPair encGraph encNat) (encList encNat) := by
    let encR := encPair (encPair encGraph encNat) encNat
    have hG : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦ r.1.1) encR encGraph :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hV : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦ r.1.2) encR encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hU : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ ↦ r.2) encR encNat :=
      ComputableInPolyTime.snd _ _
    have hpred : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ℕ ↦ decide (r.2 ≠ r.1.2) && hasEdgeBool r.1.1 r.2 r.1.2)
        encR encBool := by
      have hne : ComputableInPolyTime
          (fun r : (Graph × ℕ) × ℕ ↦ decide (r.2 ≠ r.1.2)) encR encBool := by
        have h' : ComputableInPolyTime
            (fun r : (Graph × ℕ) × ℕ ↦ !decide (r.2 = r.1.2)) encR encBool := by fun_prop
        exact h'.of_enc_eq fun r ↦ congrArg encBool (by simp)
      have hedge : ComputableInPolyTime
          (fun r : (Graph × ℕ) × ℕ ↦ hasEdgeBool r.1.1 r.2 r.1.2) encR encBool :=
        computableInPolyTime_hasEdgeBool.comp ((hG.prod hU).prod hV)
      fun_prop
    exact ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst _ _)) hpred
  have hbody : ComputableInPolyTime
      (fun q : Graph × ℕ ↦
        AffineEquation.mk (q.2 :: q.1.distinctVertices.filter fun u ↦
          decide (u ≠ q.2) && hasEdgeBool q.1 u q.2) true)
      (encPair encGraph encNat) (encAffineEquation encNat) := by
    have hvars : ComputableInPolyTime
        (fun q : Graph × ℕ ↦
          q.2 :: q.1.distinctVertices.filter fun u ↦ decide (u ≠ q.2) && hasEdgeBool q.1 u q.2)
        (encPair encGraph encNat) (encList encNat) :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _) hfilt
    exact encAffineEquation_mk_polyTime encNat hvars (ComputableInPolyTime.const true)
  exact ComputableInPolyTime.mapWithInput Graph.computableInPolyTime_distinctVertices hbody

/-- **Lemma 3.3 (`main.tex:568-585`)**: If `X` is alternating, then deciding pure Nash
equilibrium existence in directed networks is in `P`. -/
theorem publicGoodsPureNELang_mem_P_of_isAlternating {X : ℕ → ℝ} {p : ℝ}
    (halt : IsAlternating X p) : publicGoodsPureNELang X p ∈ P encGraph := by
  have hred : PolyTimeReducible encGraph XORSAT.encoding (publicGoodsPureNELang X p) XORSAT :=
    ⟨toAlternatingXORSAT, computableInPolyTime_toAlternatingXORSAT,
      mem_XORSAT_toAlternatingXORSAT_iff halt⟩
  exact hred.mem_P XORSAT.mem_P

/-! ### Unified Gadget Compiler for Theorems 3.1 & 3.4 -/

/-- Vertex ID of global source node `r` (`0 mod 4`). -/
@[expose] def vSrc (r : ℕ) : ℕ := 4 * r

/-- Vertex ID of positive literal node for variable `v` (`1 mod 4`). -/
@[expose] def vPos (v : ℕ) : ℕ := 4 * v + 1

/-- Vertex ID of negative literal node for variable `v` (`2 mod 4`). -/
@[expose] def vNeg (v : ℕ) : ℕ := 4 * v + 2

/-- Vertex ID of slot `slot ∈ {0..4}` inside clause gadget `idx` (`3 mod 4`). -/
@[expose] def vC (idx slot : ℕ) : ℕ := 4 * (5 * idx + slot) + 3

theorem vSrc_mod (r : ℕ) : vSrc r % 4 = 0 := by unfold vSrc; omega
theorem vPos_mod (v : ℕ) : vPos v % 4 = 1 := by unfold vPos; omega
theorem vNeg_mod (v : ℕ) : vNeg v % 4 = 2 := by unfold vNeg; omega
theorem vC_mod (idx slot : ℕ) : vC idx slot % 4 = 3 := by unfold vC; omega

theorem vC_inj {i₁ s₁ i₂ s₂ : ℕ} (hs₁ : s₁ < 5) (hs₂ : s₂ < 5)
    (h : vC i₁ s₁ = vC i₂ s₂) : i₁ = i₂ ∧ s₁ = s₂ := by
  unfold vC at h; omega

theorem vPos_inj {a b : ℕ} (h : vPos a = vPos b) : a = b := by unfold vPos at h; omega
theorem vNeg_inj {a b : ℕ} (h : vNeg a = vNeg b) : a = b := by unfold vNeg at h; omega
theorem vSrc_inj {a b : ℕ} (h : vSrc a = vSrc b) : a = b := by unfold vSrc at h; omega

theorem vPos_div_four (v : ℕ) : vPos v / 4 = v := by unfold vPos; omega
theorem vNeg_div_four (v : ℕ) : vNeg v / 4 = v := by unfold vNeg; omega

theorem vPos_ne_vNeg (u v : ℕ) : vPos u ≠ vNeg v := fun h ↦ by
  have hm := congrArg (· % 4) h; rw [vPos_mod, vNeg_mod] at hm; omega

theorem vC_div_four_mod_five {idx slot : ℕ} (hslot : slot < 5) : (vC idx slot / 4) % 5 = slot := by
  unfold vC; omega

theorem vC_ne_of_ne {idx s₁ s₂ : ℕ} (hs₁ : s₁ < 5) (hs₂ : s₂ < 5) (h : s₁ ≠ s₂) :
    vC idx s₁ ≠ vC idx s₂ := fun heq ↦ h (vC_inj hs₁ hs₂ heq).2

/-- Edges from the first `m` global source nodes into target vertex `tgt`. -/
@[expose] def srcEdgesTo (m tgt : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun r ↦ (vSrc r, tgt)

theorem mem_srcEdgesTo_iff {m tgt u w : ℕ} :
    (u, w) ∈ srcEdgesTo m tgt ↔ w = tgt ∧ ∃ r < m, u = vSrc r := by
  simp only [srcEdgesTo, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, rfl, rfl⟩; exact ⟨rfl, r, hr, rfl⟩
  · rintro ⟨rfl, r, hr, rfl⟩; exact ⟨r, hr, rfl, rfl⟩

/-- Fixed gadget graph with `k` sources feeding a directed 3-cycle; admits no pure NE whenever
`X 0 + p < X 1`, `X k + p < X (k + 1)`, and `X (k + 2) < X (k + 1) + p`. -/
@[expose] def noEquilibriumGraph (k : ℕ) : Graph where
  vertices := (List.range k).map vSrc ++ [vC 0 2, vC 0 3, vC 0 4]
  edges :=
    [(vC 0 2, vC 0 3), (vC 0 3, vC 0 4), (vC 0 4, vC 0 2)] ++
    srcEdgesTo k (vC 0 2) ++ srcEdgesTo k (vC 0 3) ++ srcEdgesTo k (vC 0 4)

/-- Node representing literal `l`, optionally inverted when `flipLit = true`. -/
@[expose] def litNode (flipLit : Bool) (l : Literal ℕ) : ℕ :=
  if (l.2 != flipLit) then vPos l.1 else vNeg l.1

theorem litNode_of_bne_true {flipLit : Bool} {l : Literal ℕ} (h : (l.2 != flipLit) = true) :
    litNode flipLit l = vPos l.1 := by
  simp [litNode, h]

theorem litNode_of_bne_false {flipLit : Bool} {l : Literal ℕ} (h : (l.2 != flipLit) = false) :
    litNode flipLit l = vNeg l.1 := by
  simp [litNode, h]

theorem litNode_mod (flipLit : Bool) (l : Literal ℕ) :
    litNode flipLit l % 4 = 1 ∨ litNode flipLit l % 4 = 2 := by
  unfold litNode
  split_ifs
  · exact Or.inl (vPos_mod _)
  · exact Or.inr (vNeg_mod _)

theorem litNode_inj_of_fst_ne {flipLit : Bool} {l₁ l₂ : Literal ℕ}
    (hne : l₁.1 ≠ l₂.1) : litNode flipLit l₁ ≠ litNode flipLit l₂ := by
  intro heq
  unfold litNode at heq
  split_ifs at heq with h1 h2 h2
  · exact hne (vPos_inj heq)
  · have hm := congrArg (· % 4) heq; rw [vPos_mod, vNeg_mod] at hm; omega
  · have hm := congrArg (· % 4) heq; rw [vNeg_mod, vPos_mod] at hm; omega
  · exact hne (vNeg_inj heq)

/-- The 5 internal vertices of clause gadget `idx` (nodes `3..7` in Figure 2). -/
@[expose] def clauseVertices (idx : ℕ) : List ℕ :=
  [vC idx 0, vC idx 1, vC idx 2, vC idx 3, vC idx 4]

/-- Directed edges belonging to clause gadget `idx` for clause `c`. -/
@[expose] def clauseEdges (k clauseOffset : ℕ) (flipLit : Bool) (c : Clause ℕ) (idx : ℕ) :
    List (ℕ × ℕ) :=
  let n3 := vC idx 0
  let n4 := vC idx 1
  let n5 := vC idx 2
  let n6 := vC idx 3
  let n7 := vC idx 4
  (c.map fun l ↦ (litNode flipLit l, n3)) ++
    [(n3, n4), (n4, n5), (n5, n6), (n6, n7), (n7, n5)] ++
    srcEdgesTo clauseOffset n3 ++
    srcEdgesTo k n4 ++ srcEdgesTo k n5 ++ srcEdgesTo k n6 ++ srcEdgesTo k n7

/-- Unified gadget compiler mapping a CNF formula `φ` (with exact-3 distinct-variable clauses)
into a directed public goods network using `k` global source nodes, `clauseOffset` source edges
into each clause's disjunction node, and optional literal polarity inversion `flipLit`. -/
@[expose] def cnfToPureNEGraphRaw (k clauseOffset : ℕ) (flipLit : Bool) (φ : CNF ℕ) : Graph where
  vertices :=
    (List.range k).map vSrc ++
    φ.distinctVars.flatMap (fun v ↦ [vPos v, vNeg v]) ++
    φ.zipIdx.flatMap (fun p ↦ clauseVertices p.2)
  edges :=
    φ.distinctVars.flatMap (fun v ↦
      [(vPos v, vNeg v), (vNeg v, vPos v)] ++ srcEdgesTo k (vPos v) ++ srcEdgesTo k (vNeg v)) ++
    φ.zipIdx.flatMap (fun p ↦ clauseEdges k clauseOffset flipLit p.1 p.2)

/-- Syntax-guarded reduction from 3-literal CNF problems to directed public goods networks. -/
@[expose] def cnfToPureNEGraph (guard : CNF ℕ → Bool) (k clauseOffset : ℕ) (flipLit : Bool)
    (φ : CNF ℕ) : Graph :=
  if guard φ then cnfToPureNEGraphRaw k clauseOffset flipLit φ else noEquilibriumGraph k

theorem cnfToPureNEGraph_of_guard_eq_true {guard : CNF ℕ → Bool} {k clauseOffset : ℕ}
    {flipLit : Bool} {φ : CNF ℕ} (h : guard φ = true) :
    cnfToPureNEGraph guard k clauseOffset flipLit φ =
      cnfToPureNEGraphRaw k clauseOffset flipLit φ := by
  simp [cnfToPureNEGraph, h]

theorem cnfToPureNEGraph_of_guard_eq_false {guard : CNF ℕ → Bool} {k clauseOffset : ℕ}
    {flipLit : Bool} {φ : CNF ℕ} (h : guard φ = false) :
    cnfToPureNEGraph guard k clauseOffset flipLit φ = noEquilibriumGraph k := by
  simp [cnfToPureNEGraph, h]

theorem mem_clauseVertices_iff {idx w : ℕ} :
    w ∈ clauseVertices idx ↔
      w = vC idx 0 ∨ w = vC idx 1 ∨ w = vC idx 2 ∨ w = vC idx 3 ∨ w = vC idx 4 := by
  simp [clauseVertices]

theorem vC_mem_clauseVertices {idx slot : ℕ} (hslot : slot < 5) :
    vC idx slot ∈ clauseVertices idx := by
  rw [mem_clauseVertices_iff]
  unfold vC
  omega

theorem mem_cnfToPureNEGraphRaw_vertices_iff {k clauseOffset : ℕ} {flipLit : Bool} {φ : CNF ℕ}
    {z : ℕ} :
    z ∈ (cnfToPureNEGraphRaw k clauseOffset flipLit φ).vertices ↔
      (∃ r < k, z = vSrc r) ∨
      (∃ v ∈ φ.distinctVars, z = vPos v ∨ z = vNeg v) ∨
      (∃ pr ∈ φ.zipIdx, z ∈ clauseVertices pr.2) := by
  simp only [cnfToPureNEGraphRaw, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, eq_comm, or_assoc]

theorem mem_cnfToPureNEGraphRaw_edges_iff {k clauseOffset : ℕ} {flipLit : Bool} {φ : CNF ℕ}
    {u w : ℕ} :
    (u, w) ∈ (cnfToPureNEGraphRaw k clauseOffset flipLit φ).edges ↔
      (∃ v ∈ φ.distinctVars,
        (u = vPos v ∧ w = vNeg v) ∨ (u = vNeg v ∧ w = vPos v) ∨
        (w = vPos v ∧ ∃ r < k, u = vSrc r) ∨ (w = vNeg v ∧ ∃ r < k, u = vSrc r)) ∨
      (∃ pr ∈ φ.zipIdx,
        (w = vC pr.2 0 ∧ ∃ l ∈ pr.1, u = litNode flipLit l) ∨
        (u = vC pr.2 0 ∧ w = vC pr.2 1) ∨
        (u = vC pr.2 1 ∧ w = vC pr.2 2) ∨
        (u = vC pr.2 2 ∧ w = vC pr.2 3) ∨
        (u = vC pr.2 3 ∧ w = vC pr.2 4) ∨
        (u = vC pr.2 4 ∧ w = vC pr.2 2) ∨
        (w = vC pr.2 0 ∧ ∃ r < clauseOffset, u = vSrc r) ∨
        (w = vC pr.2 1 ∧ ∃ r < k, u = vSrc r) ∨
        (w = vC pr.2 2 ∧ ∃ r < k, u = vSrc r) ∨
        (w = vC pr.2 3 ∧ ∃ r < k, u = vSrc r) ∨
        (w = vC pr.2 4 ∧ ∃ r < k, u = vSrc r)) := by
  simp only [cnfToPureNEGraphRaw, List.mem_append, List.mem_flatMap, clauseEdges, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, mem_srcEdgesTo_iff, List.mem_map, or_assoc]
  refine or_congr Iff.rfl (exists_congr fun pr ↦ and_congr_right fun _ ↦ ?_)
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨l, hl, rfl, rfl⟩; exact ⟨rfl, l, hl, rfl⟩
  · rintro ⟨rfl, l, hl, rfl⟩; exact ⟨l, hl, rfl, rfl⟩

private theorem computableInPolyTime_srcEdgesTo {α : Type} {enc : α ↪ List Bool}
    (m : ℕ) {tgt : α → ℕ} (htgt : ComputableInPolyTime tgt enc encNat) :
    ComputableInPolyTime (fun a ↦ srcEdgesTo m (tgt a)) enc (encList (encPair encNat encNat)) := by
  unfold srcEdgesTo
  have hconst : ComputableInPolyTime (fun _ : α ↦ (List.range m).map vSrc) enc (encList encNat) :=
    ComputableInPolyTime.const _
  have h1 : ComputableInPolyTime
      (fun a ↦ ((List.range m).map vSrc).map fun src ↦ (src, tgt a))
      enc (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput hconst (by fun_prop)
  exact h1.of_enc_eq fun a ↦ congrArg (encList (encPair encNat encNat))
    (by simp [List.map_map, Function.comp_def])

theorem computableInPolyTime_cnfToPureNEGraphRaw (k clauseOffset : ℕ) (flipLit : Bool) :
    ComputableInPolyTime (cnfToPureNEGraphRaw k clauseOffset flipLit) encCNF encGraph := by
  have hvPos : ComputableInPolyTime vPos encNat encNat := by
    unfold vPos
    have hmul : ComputableInPolyTime (fun v : ℕ ↦ 4 * v) encNat encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id'
    exact ComputableInPolyTime.binary_add' hmul (ComputableInPolyTime.const 1)
  have hvNeg : ComputableInPolyTime vNeg encNat encNat := by
    unfold vNeg
    have hmul : ComputableInPolyTime (fun v : ℕ ↦ 4 * v) encNat encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id'
    exact ComputableInPolyTime.binary_add' hmul (ComputableInPolyTime.const 2)
  have hvC : ∀ slot : ℕ, ComputableInPolyTime (fun idx : ℕ ↦ vC idx slot) encUnary encNat := by
    intro slot
    unfold vC
    have hidx : ComputableInPolyTime (fun idx : ℕ ↦ idx) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary
    have h5 : ComputableInPolyTime (fun idx : ℕ ↦ 5 * idx) encUnary encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 5) hidx
    have h5s : ComputableInPolyTime (fun idx : ℕ ↦ 5 * idx + slot) encUnary encNat :=
      ComputableInPolyTime.binary_add' h5 (ComputableInPolyTime.const slot)
    have h4 : ComputableInPolyTime (fun idx : ℕ ↦ 4 * (5 * idx + slot)) encUnary encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) h5s
    exact ComputableInPolyTime.binary_add' h4 (ComputableInPolyTime.const 3)
  have hlit : ComputableInPolyTime (litNode flipLit) (encPair encNat encBool) encNat := by
    unfold litNode
    have hcnd : ComputableInPolyTime (fun l : ℕ × Bool ↦ l.2 != flipLit)
        (encPair encNat encBool) encBool := by fun_prop
    have hp : ComputableInPolyTime (fun l : ℕ × Bool ↦ vPos l.1) (encPair encNat encBool) encNat :=
      hvPos.comp (ComputableInPolyTime.fst _ _)
    have hn : ComputableInPolyTime (fun l : ℕ × Bool ↦ vNeg l.1) (encPair encNat encBool) encNat :=
      hvNeg.comp (ComputableInPolyTime.fst _ _)
    fun_prop
  have hverts : ComputableInPolyTime
      (fun φ ↦ (cnfToPureNEGraphRaw k clauseOffset flipLit φ).vertices)
      encCNF (encList encNat) := by
    dsimp only [cnfToPureNEGraphRaw]
    have h1 : ComputableInPolyTime (fun _ : CNF ℕ ↦ (List.range k).map vSrc) encCNF
        (encList encNat) := ComputableInPolyTime.const _
    have h2body : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ [vPos p.2, vNeg p.2])
        (encPair encCNF encNat) (encList encNat) := by
      have hp : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ vPos p.2)
          (encPair encCNF encNat) encNat := hvPos.comp (ComputableInPolyTime.snd _ _)
      have hn : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ vNeg p.2)
          (encPair encCNF encNat) encNat := hvNeg.comp (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.cons' hp
        (ComputableInPolyTime.cons' hn (ComputableInPolyTime.const []))
    have h2 : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap fun v ↦ [vPos v, vNeg v]) encCNF (encList encNat) :=
      ComputableInPolyTime.flatMapWithInput SAT.computableInPolyTime_distinctVars h2body
    have h3body : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ clauseVertices p.2.2)
        (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encList encNat) := by
      unfold clauseVertices
      have hc : ∀ s, ComputableInPolyTime
          (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ vC p.2.2 s)
          (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary)) encNat := fun s ↦
        (hvC s).comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.cons' (hc 0)
        (ComputableInPolyTime.cons' (hc 1)
          (ComputableInPolyTime.cons' (hc 2)
            (ComputableInPolyTime.cons' (hc 3)
              (ComputableInPolyTime.cons' (hc 4) (ComputableInPolyTime.const [])))))
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.zipIdx)
        encCNF (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
      ComputableInPolyTime.zipIdx (encList (encPair encNat encBool))
    have h3 : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun p ↦ clauseVertices p.2) encCNF (encList encNat) :=
      ComputableInPolyTime.flatMapWithInput hzip h3body
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' h1 h2) h3
  have hedges : ComputableInPolyTime
      (fun φ ↦ (cnfToPureNEGraphRaw k clauseOffset flipLit φ).edges)
      encCNF (encList (encPair encNat encNat)) := by
    dsimp only [cnfToPureNEGraphRaw]
    have h1body : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦
          [(vPos p.2, vNeg p.2), (vNeg p.2, vPos p.2)] ++
            srcEdgesTo k (vPos p.2) ++ srcEdgesTo k (vNeg p.2))
        (encPair encCNF encNat) (encList (encPair encNat encNat)) := by
      have hp : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ vPos p.2)
          (encPair encCNF encNat) encNat := hvPos.comp (ComputableInPolyTime.snd _ _)
      have hn : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ vNeg p.2)
          (encPair encCNF encNat) encNat := hvNeg.comp (ComputableInPolyTime.snd _ _)
      have hpair := ComputableInPolyTime.cons' (hp.prod hn)
        (ComputableInPolyTime.cons' (hn.prod hp) (ComputableInPolyTime.const []))
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hpair (computableInPolyTime_srcEdgesTo k hp))
        (computableInPolyTime_srcEdgesTo k hn)
    have h1 : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap fun v ↦
          [(vPos v, vNeg v), (vNeg v, vPos v)] ++ srcEdgesTo k (vPos v) ++ srcEdgesTo k (vNeg v))
        encCNF (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.flatMapWithInput SAT.computableInPolyTime_distinctVars h1body
    have h2body : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ clauseEdges k clauseOffset flipLit p.2.1 p.2.2)
        (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encList (encPair encNat encNat)) := by
      unfold clauseEdges
      have hc : ∀ s, ComputableInPolyTime
          (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ vC p.2.2 s)
          (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary)) encNat := fun s ↦
        (hvC s).comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      have hlits : ComputableInPolyTime
          (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ p.2.1.map fun l ↦ (litNode flipLit l, vC p.2.2 0))
          (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encList (encPair encNat encNat)) :=
        ComputableInPolyTime.mapWithInput
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
          ((hlit.comp (ComputableInPolyTime.snd _ _)).prod
            ((hc 0).comp (ComputableInPolyTime.fst _ _)))
      have hcore : ComputableInPolyTime
          (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦
            [(vC p.2.2 0, vC p.2.2 1), (vC p.2.2 1, vC p.2.2 2),
             (vC p.2.2 2, vC p.2.2 3), (vC p.2.2 3, vC p.2.2 4),
             (vC p.2.2 4, vC p.2.2 2)])
          (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encList (encPair encNat encNat)) :=
        ComputableInPolyTime.cons' ((hc 0).prod (hc 1))
          (ComputableInPolyTime.cons' ((hc 1).prod (hc 2))
            (ComputableInPolyTime.cons' ((hc 2).prod (hc 3))
              (ComputableInPolyTime.cons' ((hc 3).prod (hc 4))
                (ComputableInPolyTime.cons' ((hc 4).prod (hc 2))
                  (ComputableInPolyTime.const [])))))
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend'
              (ComputableInPolyTime.listAppend'
                (ComputableInPolyTime.listAppend' hlits hcore)
                (computableInPolyTime_srcEdgesTo clauseOffset (hc 0)))
              (computableInPolyTime_srcEdgesTo k (hc 1)))
            (computableInPolyTime_srcEdgesTo k (hc 2)))
          (computableInPolyTime_srcEdgesTo k (hc 3)))
        (computableInPolyTime_srcEdgesTo k (hc 4))
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.zipIdx)
        encCNF (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
      ComputableInPolyTime.zipIdx (encList (encPair encNat encBool))
    have h2 : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun p ↦ clauseEdges k clauseOffset flipLit p.1 p.2)
        encCNF (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.flatMapWithInput hzip h2body
    exact ComputableInPolyTime.listAppend' h1 h2
  exact encGraph_mk_polyTime hverts hedges

theorem computableInPolyTime_cnfToPureNEGraph {guard : CNF ℕ → Bool}
    (hguard : ComputableInPolyTime guard encCNF encBool)
    (k clauseOffset : ℕ) (flipLit : Bool) :
    ComputableInPolyTime (cnfToPureNEGraph guard k clauseOffset flipLit) encCNF encGraph := by
  unfold cnfToPureNEGraph
  have hraw := computableInPolyTime_cnfToPureNEGraphRaw k clauseOffset flipLit
  have hno : ComputableInPolyTime (fun _ : CNF ℕ ↦ noEquilibriumGraph k) encCNF encGraph :=
    ComputableInPolyTime.const _
  fun_prop

theorem inNeighborCount_eq_card_nat {G : Graph} {s : {x // x ∈ G.vertices} → Bool}
    {v : {x // x ∈ G.vertices}} {S : Finset ℕ}
    (hS : ∀ u : ℕ,
      u ∈ S ↔ ∃ hu : u ∈ G.vertices, u ≠ v.1 ∧ (u, v.1) ∈ G.edges ∧ s ⟨u, hu⟩ = true) :
    inNeighborCount G.toDigraph s v = S.card := by
  rw [inNeighborCount_eq_card]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_inNeighbors] at hw
    exact (hS w.1).mpr ⟨w.2, fun heq ↦ hw.1.1 (Subtype.ext heq), hw.1.2, hw.2⟩
  · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
  · intro u hu
    obtain ⟨huV, hne, hedge, hs⟩ := (hS u).mp hu
    refine ⟨⟨u, huV⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_inNeighbors]
    exact ⟨⟨fun heq ↦ hne (congrArg Subtype.val heq), hedge⟩, hs⟩

/-- `noEquilibriumGraph k` has no pure Nash equilibrium whenever `X 0 + p < X 1`,
`X k + p < X (k + 1)`, and `X (k + 2) < X (k + 1) + p`. -/
theorem not_hasPureNash_noEquilibriumGraph {X : ℕ → ℝ} {p : ℝ} (hnt : NoTies X p)
    {k : ℕ} (hb0 : X 0 + p < X 1) (hbk : X k + p < X (k + 1))
    (hbk1 : X (k + 2) < X (k + 1) + p) :
    ¬ @HasPureNash _ _ _ (noEquilibriumGraph k).toDigraph
        (graphDigraphDec (noEquilibriumGraph k)) X p := by
  let G := noEquilibriumGraph k
  rintro ⟨s, hs⟩
  rw [isPureNash_iff_of_noTies G.toDigraph hnt] at hs
  have hvSrc : ∀ r < k, vSrc r ∈ G.vertices := fun r hr ↦ by
    simp only [G, noEquilibriumGraph, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨r, hr, rfl⟩
  have hv2 : vC 0 2 ∈ G.vertices := by simp [G, noEquilibriumGraph]
  have hv3 : vC 0 3 ∈ G.vertices := by simp [G, noEquilibriumGraph]
  have hv4 : vC 0 4 ∈ G.vertices := by simp [G, noEquilibriumGraph]
  have hedge_noEq : ∀ u w : ℕ, (u, w) ∈ G.edges ↔
      (u = vC 0 2 ∧ w = vC 0 3) ∨ (u = vC 0 3 ∧ w = vC 0 4) ∨ (u = vC 0 4 ∧ w = vC 0 2) ∨
      (w = vC 0 2 ∧ ∃ r < k, u = vSrc r) ∨
      (w = vC 0 3 ∧ ∃ r < k, u = vSrc r) ∨
      (w = vC 0 4 ∧ ∃ r < k, u = vSrc r) := by
    intro u w
    simp only [G, noEquilibriumGraph, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, mem_srcEdgesTo_iff, or_assoc]
  have hsSrc : ∀ r (hr : r < k), s ⟨vSrc r, hvSrc r hr⟩ = true := by
    intro r hr
    apply (hs ⟨vSrc r, hvSrc r hr⟩).mpr
    have hcnt : inNeighborCount G.toDigraph s ⟨vSrc r, hvSrc r hr⟩ = 0 := by
      rw [inNeighborCount_eq_card_nat (S := ∅)]
      · simp
      · intro u
        simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
        intro _ _ hedge _
        rw [hedge_noEq] at hedge
        rcases hedge with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          · have hmod := congrArg (· % 4) h
            rw [vSrc_mod, vC_mod] at hmod
            omega
    rw [hcnt]; exact hb0
  have hcycle : ∀ (u w : ℕ) (hu : u ∈ G.vertices) (hw : w ∈ G.vertices),
      u ≠ w → u % 4 = 3 → w % 4 = 3 →
      (∀ z, (z, w) ∈ G.edges ↔ z = u ∨ ∃ r < k, z = vSrc r) →
      s ⟨w, hw⟩ = !s ⟨u, hu⟩ := by
    intro u w hu hw hne hu3 hw3 hpred
    have hcnt : inNeighborCount G.toDigraph s ⟨w, hw⟩ =
        k + if s ⟨u, hu⟩ then 1 else 0 := by
      let S0 : Finset ℕ := (Finset.range k).image vSrc
      have hcard0 : S0.card = k := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ vSrc_inj hab), Finset.card_range]
      have huNot : u ∉ S0 := by
        simp only [S0, Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro r _ hru
        have hm := congrArg (· % 4) hru
        rw [vSrc_mod, hu3] at hm; omega
      by_cases hsu : s ⟨u, hu⟩ = true
      · rw [inNeighborCount_eq_card_nat (S := insert u S0)]
        · rw [Finset.card_insert_of_notMem huNot, hcard0, hsu]; simp
        · intro z
          simp only [Finset.mem_insert, S0, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro (rfl | ⟨r, hr, rfl⟩)
            · exact ⟨hu, hne, (hpred z).mpr (Or.inl rfl), hsu⟩
            · exact ⟨hvSrc r hr,
                fun heq ↦ by have hm := congrArg (· % 4) heq; rw [vSrc_mod, hw3] at hm; omega,
                (hpred _).mpr (Or.inr ⟨r, hr, rfl⟩), hsSrc r hr⟩
          · rintro ⟨_, _, hedge, _⟩
            rcases (hpred z).mp hedge with rfl | ⟨r, hr, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨r, hr, rfl⟩
      · rw [inNeighborCount_eq_card_nat (S := S0)]
        · rw [hcard0]; simp [hsu]
        · intro z
          simp only [S0, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨r, hr, rfl⟩
            exact ⟨hvSrc r hr,
              fun heq ↦ by have hm := congrArg (· % 4) heq; rw [vSrc_mod, hw3] at hm; omega,
              (hpred _).mpr (Or.inr ⟨r, hr, rfl⟩), hsSrc r hr⟩
          · rintro ⟨_, _, hedge, hsz⟩
            rcases (hpred z).mp hedge with rfl | ⟨r, hr, rfl⟩
            · exact absurd hsz hsu
            · exact ⟨r, hr, rfl⟩
    have hsw := hs ⟨w, hw⟩
    rw [hcnt] at hsw
    cases hsu : s ⟨u, hu⟩
    · rw [hsu] at hsw
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hbk, iff_true] at hsw
      simp [hsw]
    · rw [hsu] at hsw
      simp only [↓reduceIte] at hsw
      have hnot : ¬ (X (k + 1) + p < X (k + 1 + 1)) := by linarith
      simp only [hnot, iff_false, Bool.not_eq_true] at hsw
      simp [hsw]
  have h5 : s ⟨vC 0 2, hv2⟩ = !s ⟨vC 0 4, hv4⟩ := by
    apply hcycle (vC 0 4) (vC 0 2) hv4 hv2 (by unfold vC; omega) (vC_mod 0 4) (vC_mod 0 2)
    intro z
    rw [hedge_noEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · unfold vC at h; omega
      · unfold vC at h; omega
      · exact Or.inl rfl
      · exact Or.inr h
      · unfold vC at h; omega
      · unfold vC at h; omega
    · rintro (rfl | h)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
  have h6 : s ⟨vC 0 3, hv3⟩ = !s ⟨vC 0 2, hv2⟩ := by
    apply hcycle (vC 0 2) (vC 0 3) hv2 hv3 (by unfold vC; omega) (vC_mod 0 2) (vC_mod 0 3)
    intro z
    rw [hedge_noEq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact Or.inl rfl
      · unfold vC at h; omega
      · unfold vC at h; omega
      · unfold vC at h; omega
      · exact Or.inr h
      · unfold vC at h; omega
    · rintro (rfl | h)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
  have h7 : s ⟨vC 0 4, hv4⟩ = !s ⟨vC 0 3, hv3⟩ := by
    apply hcycle (vC 0 3) (vC 0 4) hv3 hv4 (by unfold vC; omega) (vC_mod 0 3) (vC_mod 0 4)
    intro z
    rw [hedge_noEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
      · unfold vC at h; omega
      · exact Or.inl rfl
      · unfold vC at h; omega
      · unfold vC at h; omega
      · unfold vC at h; omega
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))
  rw [h7, h6, Bool.not_not] at h5
  cases h : s ⟨vC 0 2, hv2⟩ <;> simp [h] at h5

end Papers.arxiv_2106_00718
