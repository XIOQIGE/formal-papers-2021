module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Diamond.Defs
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Completeness
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Diamond
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.FlatMapRange
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Parsimonious #P-hardness of Directed Hamiltonian Path Counting

This module establishes the first stage of Theorem 1 in Yuya Sasaki, *Cost-constrained Minimal
Steiner Tree Enumeration by Binary Decision Diagram* (`arXiv:2104.06696`, Section 2):
parsimonious `#P`-hardness of counting directed Hamiltonian `s`-`t` paths.

The reduction chain is:
1. `#3SAT` (`Cslib.Complexity.SharpThreeSAT_sharpPComplete`) reduces parsimoniously to
   `#Positive1in3SAT-3` (`Cslib.Complexity.SharpPositiveOneInExactThreeSATThree`) via
   `Cslib.Complexity.parsimoniousReducible_SharpThreeSAT_SharpPositiveOneInExactThreeSATThree`.
2. `#Positive1in3SAT-3` reduces parsimoniously to `#DirHamPath` (`SharpDirHamPath`) via an
   exact-one variant of Sipser's diamond graph (`Cslib.Complexity.Diamond`) built on the distinct
   variables of `φ` with rightward bypass arcs removed at every clause slot. Removing those bypass
   arcs forces every true variable to take the clause detour, ensuring both exact-one satisfaction
   and a unique Hamiltonian path per exact-one satisfying assignment.

## Main definitions

* `Papers.arxiv_2104_06696.SharpDirHamPath`: counting function for directed Hamiltonian `s`-`t`
  paths.
* `Papers.arxiv_2104_06696.toExactOneDirHamPath`: parsimonious reduction from
  `SharpPositiveOneInExactThreeSATThree` to `SharpDirHamPath`.

## Main results

* `Papers.arxiv_2104_06696.parsimoniousReducible_PositiveOneInExactThreeSATThree_DirHamPath`:
  parsimonious reduction from `#Positive1in3SAT-3` to `#DirHamPath`.
* `Papers.arxiv_2104_06696.sharpDirHamPath_sharpPHard`: `#DirHamPath` is parsimoniously
  `#P`-hard.
-/

public section

namespace Papers.arxiv_2104_06696

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Counting directed Hamiltonian paths -/

/-- Number of directed Hamiltonian paths from `x.source` to `x.target` in `x.graph`. -/
noncomputable def SharpDirHamPath (x : PathInstance) : ℕ :=
  Nat.card {p : List ℕ // x.graph.IsDirHamPath x.source x.target p}

/-- Characterization of `SharpDirHamPath`. -/
theorem sharpDirHamPath_eq_natCard (x : PathInstance) :
    SharpDirHamPath x = Nat.card {p : List ℕ // x.graph.IsDirHamPath x.source x.target p} := by
  rfl

/-- Any list of distinct elements enumerating a finite list `V` belongs to a finite type. -/
theorem finite_list_of_nodup_mem {V : List ℕ} :
    Finite {p : List ℕ // p.Nodup ∧ ∀ v, v ∈ p ↔ v ∈ V} := by
  let f : {p : List ℕ // p.Nodup ∧ ∀ v, v ∈ p ↔ v ∈ V} →
      (Fin V.dedup.length → {v : ℕ // v ∈ V}) := fun ⟨p, hnd, hmem⟩ i =>
    have hlen : p.length = V.dedup.length :=
      ((List.perm_ext_iff_of_nodup hnd (List.nodup_dedup V)).2 fun v => by
        rw [List.mem_dedup]; exact hmem v).length_eq
    ⟨p[i.1]'(by omega), (hmem _).1 (List.getElem_mem _)⟩
  have hfin : Finite {v : ℕ // v ∈ V} := by
    have : {v : ℕ // v ∈ V} ≃ V.toFinset :=
      Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
    exact Finite.of_equiv _ this.symm
  refine Finite.of_injective f fun ⟨p₁, hnd₁, hmem₁⟩ ⟨p₂, hnd₂, hmem₂⟩ h => ?_
  have hl₁ : p₁.length = V.dedup.length :=
    ((List.perm_ext_iff_of_nodup hnd₁ (List.nodup_dedup V)).2 fun v => by
      rw [List.mem_dedup]; exact hmem₁ v).length_eq
  have hl₂ : p₂.length = V.dedup.length :=
    ((List.perm_ext_iff_of_nodup hnd₂ (List.nodup_dedup V)).2 fun v => by
      rw [List.mem_dedup]; exact hmem₂ v).length_eq
  apply Subtype.ext
  refine List.ext_getElem (hl₁.trans hl₂.symm) fun i hi₁ hi₂ => ?_
  have hiV : i < V.dedup.length := hl₁ ▸ hi₁
  have hi := congrArg (fun g => (g ⟨i, hiV⟩).1) h
  simpa [f] using hi

/-- The set of directed Hamiltonian paths of any `PathInstance` is finite. -/
theorem finite_isDirHamPath (x : PathInstance) :
    Finite {p : List ℕ // x.graph.IsDirHamPath x.source x.target p} := by
  have _ := finite_list_of_nodup_mem (V := x.graph.vertices)
  refine Finite.of_injective
    (fun q : {p : List ℕ // x.graph.IsDirHamPath x.source x.target p} =>
      (⟨q.1, q.2.1, q.2.2.1⟩ : {p : List ℕ // p.Nodup ∧ ∀ v, v ∈ p ↔ v ∈ x.graph.vertices}))
    fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)

/-! ### Step 1: `#Positive1in3SAT-3` is parsimoniously `#P`-hard -/

private theorem sharpPositiveOneInExactThreeSATThree_sharpPHard :
    SharpPHard encCNF SharpPositiveOneInExactThreeSATThree :=
  SharpThreeSAT_sharpPComplete.2.trans
    parsimoniousReducible_SharpThreeSAT_SharpPositiveOneInExactThreeSATThree

/-! ### Step 2: Parsimonious reduction `#Positive1in3SAT-3 ≤_pars #DirHamPath` -/

/-- Distinct occurring variables of `φ`, in order of first occurrence. -/
def distinctVars (φ : CNF ℕ) : List ℕ :=
  selectDistinct φ.vars (List.replicate φ.vars.length true)

private theorem mem_distinctVars {φ : CNF ℕ} {v : ℕ} : v ∈ distinctVars φ ↔ v ∈ φ.vars :=
  mem_selectDistinct_replicate

private theorem nodup_distinctVars (φ : CNF ℕ) : (distinctVars φ).Nodup :=
  nodup_selectDistinct _ _

private theorem computableInPolyTime_distinctVars :
    ComputableInPolyTime distinctVars encCNF (encList encNat) := by
  unfold distinctVars
  have hvars : ComputableInPolyTime CNF.vars encCNF (encList encNat) :=
    SAT.computableInPolyTime_vars
  have := bitsReplicate true
  fun_prop

/-- Detours of the exact-one diamond graph: each literal `(v, _)` of clause `j` creates a
left-to-right detour through `clauseNode j` across slot `j` of the row of `v` in
`distinctVars φ`. -/
def exactOneDetours (φ : CNF ℕ) : List Diamond.Detour :=
  let V := distinctVars φ
  φ.zipIdx.flatMap fun c => c.1.map fun l => ⟨c.2, V.idxOf l.1, c.2, true⟩

/-- Test whether an arc `e` is the direct rightward bypass across a slot with a detour in `D`. -/
def isBypassArc (D : List Diamond.Detour) (e : ℕ × ℕ) : Bool :=
  D.any fun d =>
    decide (e = (Diamond.rowNode d.row (3 * d.slot + 2),
      Diamond.rowNode d.row (3 * d.slot + 3)))

/-- Arcs of the exact-one diamond graph: all arcs of `Diamond.arcs` except the direct rightward
bypass arcs across detour slots. -/
def exactOneArcs (N M : ℕ) (D : List Diamond.Detour) : List (ℕ × ℕ) :=
  (Diamond.arcs N (fun _ => M) D).filter fun e => !(isBypassArc D e)

/-- The exact-one diamond graph on `N` variable rows and `M` clause nodes. -/
def exactOneGraph (N M : ℕ) (D : List Diamond.Detour) : Graph :=
  ⟨Diamond.vertices N (fun _ => M) M, exactOneArcs N M D⟩

/-- A fixed instance with zero directed Hamiltonian paths, used when syntax checks fail. -/
def noDirHamPathInstance : PathInstance :=
  ⟨⟨[0, 1], []⟩, 0, 1⟩

/-- Parsimonious reduction from `SharpPositiveOneInExactThreeSATThree` to `SharpDirHamPath`. -/
def toExactOneDirHamPath (φ : CNF ℕ) : PathInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    let V := distinctVars φ
    ⟨exactOneGraph V.length φ.length (exactOneDetours φ),
      Diamond.topNode 0, Diamond.topNode V.length⟩
  else
    noDirHamPathInstance

private theorem sharpDirHamPath_noDirHamPathInstance :
    SharpDirHamPath noDirHamPathInstance = 0 := by
  have hempty : IsEmpty {p : List ℕ // noDirHamPathInstance.graph.IsDirHamPath
      noDirHamPathInstance.source noDirHamPathInstance.target p} := by
    refine ⟨fun ⟨p, hnd, hcov, hs, ht, hch⟩ => ?_⟩
    rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [noDirHamPathInstance] at hs
    · simp only [noDirHamPathInstance, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at hs ht
      omega
    · have hab := (List.isChain_cons_cons.1 hch).1
      simp [noDirHamPathInstance] at hab
  let _ : Fintype {p : List ℕ // noDirHamPathInstance.graph.IsDirHamPath
      noDirHamPathInstance.source noDirHamPathInstance.target p} := Fintype.ofIsEmpty
  rw [SharpDirHamPath, Nat.card_eq_fintype_card, Fintype.card_eq_zero]

/-! #### Polynomial-time computability of `toExactOneDirHamPath` -/

private theorem computableInPolyTime_exactOneDetours :
    ComputableInPolyTime exactOneDetours encCNF (encList Diamond.encDetour) := by
  have hdv := computableInPolyTime_distinctVars
  unfold exactOneDetours
  fun_prop

private theorem computableInPolyTime_isBypassArc :
    ComputableInPolyTime (fun p : List Diamond.Detour × (ℕ × ℕ) => isBypassArc p.1 p.2)
      (encPair (encList Diamond.encDetour) (encPair encNat encNat)) encBool := by
  unfold isBypassArc
  fun_prop

/-- `toExactOneDirHamPath` is computable in polynomial time. -/
theorem computableInPolyTime_toExactOneDirHamPath :
    ComputableInPolyTime toExactOneDirHamPath encCNF encPathInstance := by
  have hdv := computableInPolyTime_distinctVars
  have hdet := computableInPolyTime_exactOneDetours
  have hbyp := computableInPolyTime_isBypassArc
  have hN : ComputableInPolyTime (fun φ : CNF ℕ => (distinctVars φ).length) encCNF encUnary := by
    fun_prop
  have hM : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary := by
    fun_prop
  have hdg : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        Diamond.graph (distinctVars φ).length (fun _ => φ.length) φ.length (exactOneDetours φ))
      encCNF encGraph :=
    Diamond.computableInPolyTime_graph hN (hM.comp (fst _ _)) hM hdet
  have harcs : ComputableInPolyTime
      (fun φ : CNF ℕ => exactOneArcs (distinctVars φ).length φ.length (exactOneDetours φ))
      encCNF (encList (encPair encNat encNat)) := by
    refine filterWithInput (encGraph_edges_polyTime hdg) ?_
    exact bool_not.comp (hbyp.comp ((hdet.comp (fst _ _)).prod (snd _ _)))
  have heg : ComputableInPolyTime
      (fun φ : CNF ℕ => exactOneGraph (distinctVars φ).length φ.length (exactOneDetours φ))
      encCNF encGraph :=
    encGraph_mk_polyTime (encGraph_vertices_polyTime hdg) harcs
  have hpi : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (⟨exactOneGraph (distinctVars φ).length φ.length (exactOneDetours φ),
          Diamond.topNode 0, Diamond.topNode (distinctVars φ).length⟩ : PathInstance))
      encCNF encPathInstance :=
    encPathInstance_mk_polyTime heg (const (Diamond.topNode 0))
      (Diamond.computableInPolyTime_topNode.comp hN)
  unfold toExactOneDirHamPath
  exact PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck.ite hpi
    (const noDirHamPathInstance)

/-! #### Exact-one diamond graph combinatorics -/

private structure ExactOneWF (N M : ℕ) (D : List Diamond.Detour) : Prop where
  clause_lt : ∀ d ∈ D, d.clause < M
  row_lt : ∀ d ∈ D, d.row < N
  slot_eq : ∀ d ∈ D, d.slot = d.clause
  ltr : ∀ d ∈ D, d.leftToRight = true

private theorem ExactOneWF.toDiamondWF {N M : ℕ} {D : List Diamond.Detour}
    (h : ExactOneWF N M D) : Diamond.WellFormed N (fun _ => M) M D where
  clause_lt := h.clause_lt
  row_lt := h.row_lt
  slot_lt d hd := by rw [h.slot_eq d hd]; exact h.clause_lt d hd
  clause_eq d hd d' hd' _ hslot := by rw [← h.slot_eq d hd, ← h.slot_eq d' hd', hslot]

private theorem mem_exactOneArcs {N M : ℕ} {D : List Diamond.Detour} {u v : ℕ} :
    (u, v) ∈ exactOneArcs N M D ↔
      (u, v) ∈ Diamond.arcs N (fun _ => M) D ∧
        ∀ d ∈ D, ¬(u = Diamond.rowNode d.row (3 * d.slot + 2) ∧
          v = Diamond.rowNode d.row (3 * d.slot + 3)) := by
  simp [exactOneArcs, isBypassArc, Prod.mk.injEq]

/-- Row-direction vector `dir : Fin N → Bool` satisfies every clause `j < M` through a unique
row `i` with a detour `⟨j, i, j, true⟩ ∈ D`. -/
private def IsExactOneDir (N M : ℕ) (D : List Diamond.Detour) (dir : Fin N → Bool) : Prop :=
  ∀ j < M, ∃! i : Fin N, (⟨j, i.1, j, true⟩ : Diamond.Detour) ∈ D ∧ dir i = true

private theorem exactOne_detour_mem_iff {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {d : Diamond.Detour} (hd : d ∈ D) :
    d = ⟨d.clause, d.row, d.clause, true⟩ := by
  rcases d with ⟨c, r, s, b⟩
  have hs := hW.slot_eq _ hd
  have hb := hW.ltr _ hd
  simp only at hs hb
  subst hs; subst hb; rfl

/-! ##### Forward construction: `dir → Hamiltonian path` -/

private def hasDetour (D : List Diamond.Detour) (i s : ℕ) : Bool :=
  D.any fun d => decide (d = ⟨s, i, s, true⟩)

private theorem hasDetour_eq_true_iff {D : List Diamond.Detour} {i s : ℕ} :
    hasDetour D i s = true ↔ (⟨s, i, s, true⟩ : Diamond.Detour) ∈ D := by
  simp [hasDetour]

private def exactOneStep (D : List Diamond.Detour) (i a : ℕ) : List ℕ :=
  if a % 3 = 2 ∧ hasDetour D i (a / 3) = true then
    [Diamond.rowNode i a, Diamond.clauseNode (a / 3)]
  else
    [Diamond.rowNode i a]

private def exactOneRowPath (M : ℕ) (D : List Diamond.Detour) (b : Bool) (i : ℕ) : List ℕ :=
  if b then
    (List.range (3 * M + 3)).flatMap (exactOneStep D i)
  else
    (List.range (3 * M + 3)).reverse.map (Diamond.rowNode i)

private def exactOnePath (N M : ℕ) (D : List Diamond.Detour) (dir : Fin N → Bool) : List ℕ :=
  (List.range N).flatMap (fun i =>
    Diamond.topNode i :: exactOneRowPath M D (if h : i < N then dir ⟨i, h⟩ else false) i) ++
    [Diamond.topNode N]

private theorem mem_exactOneStep {D : List Diamond.Detour} {i a x : ℕ} :
    x ∈ exactOneStep D i a ↔
      x = Diamond.rowNode i a ∨
        (a % 3 = 2 ∧ (⟨a / 3, i, a / 3, true⟩ : Diamond.Detour) ∈ D ∧
          x = Diamond.clauseNode (a / 3)) := by
  unfold exactOneStep
  split_ifs with h
  · simp [hasDetour_eq_true_iff.1 h.2, h.1]
  · simp only [List.mem_singleton]
    exact ⟨Or.inl, fun h' => h'.elim id fun ⟨h1, h2, _⟩ =>
      (h ⟨h1, hasDetour_eq_true_iff.2 h2⟩).elim⟩

private theorem exactOneStep_ne_nil (D : List Diamond.Detour) (i a : ℕ) :
    exactOneStep D i a ≠ [] := by
  unfold exactOneStep; split_ifs <;> simp

private theorem head?_exactOneStep (D : List Diamond.Detour) (i a : ℕ) :
    (exactOneStep D i a).head? = some (Diamond.rowNode i a) := by
  unfold exactOneStep; split_ifs <;> rfl

private theorem mem_exactOneRowPath {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {b : Bool} {i v : ℕ} :
    v ∈ exactOneRowPath M D b i ↔
      (∃ a < 3 * M + 3, v = Diamond.rowNode i a) ∨
        (b = true ∧ ∃ s < M, (⟨s, i, s, true⟩ : Diamond.Detour) ∈ D ∧
          v = Diamond.clauseNode s) := by
  unfold exactOneRowPath
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse, List.mem_range,
      false_and, or_false, eq_comm (b := v)]
  · simp only [↓reduceIte, true_and, List.mem_flatMap, List.mem_range, mem_exactOneStep]
    constructor
    · rintro ⟨a, ha, rfl | ⟨hmod, hd, rfl⟩⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a / 3, hW.clause_lt _ hd, hd, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨s, hs, hd, rfl⟩)
      · exact ⟨a, ha, Or.inl rfl⟩
      · refine ⟨3 * s + 2, by omega, Or.inr ⟨by omega, ?_, ?_⟩⟩
        · simpa [show (3 * s + 2) / 3 = s by omega] using hd
        · simp [show (3 * s + 2) / 3 = s by omega]

private theorem nodup_exactOneRowPath {M : ℕ} {D : List Diamond.Detour} {b : Bool} {i : ℕ} :
    (exactOneRowPath M D b i).Nodup := by
  unfold exactOneRowPath
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (List.nodup_reverse.2 List.nodup_range).map fun _ _ h => (Diamond.rowNode_inj.1 h).2
  · simp only [↓reduceIte, List.nodup_flatMap]
    refine ⟨fun a _ => by unfold exactOneStep; split_ifs <;> simp,
      List.nodup_range.pairwise_of_forall_ne fun a _ a' _ haa' x hx hx' => ?_⟩
    rw [mem_exactOneStep] at hx hx'
    rcases hx with rfl | ⟨hm, -, rfl⟩ <;> rcases hx' with h | ⟨hm', -, h⟩ <;>
      simp only [Diamond.rowNode_inj, Diamond.clauseNode_inj, Diamond.rowNode_ne_clauseNode,
        Diamond.clauseNode_ne_rowNode] at h
    · exact haa' h.2
    · omega

private theorem arc_of_diamond_not_bypass {N M : ℕ} {D : List Diamond.Detour}
    {u v : ℕ} (h1 : (u, v) ∈ Diamond.arcs N (fun _ => M) D)
    (h2 : ∀ d ∈ D, ¬(u = Diamond.rowNode d.row (3 * d.slot + 2) ∧
      v = Diamond.rowNode d.row (3 * d.slot + 3))) :
    (u, v) ∈ exactOneArcs N M D :=
  mem_exactOneArcs.2 ⟨h1, h2⟩

private theorem exactOneRowPath_spec {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {b : Bool} {i : ℕ} (hi : i < N) :
    (exactOneRowPath M D b i).IsChain (fun u v => (u, v) ∈ exactOneArcs N M D) ∧
    (∀ x ∈ (exactOneRowPath M D b i).head?, (Diamond.topNode i, x) ∈ exactOneArcs N M D) ∧
    (∀ x ∈ (exactOneRowPath M D b i).getLast?,
      (x, Diamond.topNode (i + 1)) ∈ exactOneArcs N M D) ∧
    exactOneRowPath M D b i ≠ [] := by
  have hrl : Diamond.rowLength (fun _ => M) i = 3 * M + 3 := rfl
  have hrl1 : Diamond.rowLength (fun _ => M) i - 1 = 3 * M + 2 := by simp [Diamond.rowLength]
  have hdiam : ∀ {u v}, (u, v) ∈ Diamond.diamondArcs (fun _ => M) i →
      (u, v) ∈ Diamond.arcs N (fun _ => M) D := fun h =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, h⟩)
  unfold exactOneRowPath
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, by simp⟩
    · rw [List.isChain_map, List.isChain_iff_getElem]
      intro k hk
      simp only [List.length_reverse, List.length_range] at hk
      have hk1 : (List.range (3 * M + 3)).reverse[k] = 3 * M + 2 - k := by
        simp only [List.getElem_reverse, List.length_range, List.getElem_range]; omega
      have hk2 : (List.range (3 * M + 3)).reverse[k + 1] = 3 * M + 1 - k := by
        simp only [List.getElem_reverse, List.length_range, List.getElem_range]; omega
      rw [hk1, hk2]
      refine arc_of_diamond_not_bypass ?_ fun d _ ⟨h1, h2⟩ => ?_
      · refine hdiam (List.mem_append_right _ (List.mem_flatMap.2
          ⟨3 * M + 1 - k, List.mem_range.2 (by omega), ?_⟩))
        have heq : 3 * M + 1 - k + 1 = 3 * M + 2 - k := by omega
        simp [heq]
      · simp only [Diamond.rowNode_inj] at h1 h2; omega
    · intro x hx
      rw [List.head?_map, List.head?_reverse, List.getLast?_range] at hx
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Option.map_some, Option.mem_def, Option.some.injEq] at hx
      subst hx
      refine arc_of_diamond_not_bypass (hdiam ?_) fun d _ ⟨h1, _⟩ => by simp at h1
      simp [Diamond.diamondArcs, hrl1]
    · intro x hx
      rw [List.getLast?_map, List.getLast?_reverse, List.head?_range] at hx
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Option.map_some, Option.mem_def, Option.some.injEq] at hx
      subst hx
      refine arc_of_diamond_not_bypass (hdiam ?_) fun d _ ⟨_, h2⟩ => by simp at h2
      simp [Diamond.diamondArcs]
  · simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine List.isChain_flatMap_range (fun a _ => exactOneStep_ne_nil D i a) ?_ ?_
      · intro a _
        unfold exactOneStep
        split_ifs with h
        · refine List.IsChain.cons_cons ?_ (List.IsChain.singleton _)
          have hd := hasDetour_eq_true_iff.1 h.2
          have hda : 3 * (a / 3) + 2 = a := by omega
          refine arc_of_diamond_not_bypass
            (Diamond.mem_arcs.2 (Or.inr ⟨⟨a / 3, i, a / 3, true⟩, hd, Or.inl ⟨rfl,
              Or.inl ⟨by simp [hda], rfl⟩⟩⟩))
            fun d _ ⟨_, h2⟩ => by simp at h2
        · exact List.IsChain.singleton _
      · intro a ha x hx y hy
        rw [head?_exactOneStep, Option.mem_some_iff] at hy
        subst hy
        unfold exactOneStep at hx
        split_ifs at hx with h
        · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at hx
          subst hx
          have hd := hasDetour_eq_true_iff.1 h.2
          have hda : 3 * (a / 3) + 3 = a + 1 := by omega
          refine arc_of_diamond_not_bypass
            (Diamond.mem_arcs.2 (Or.inr ⟨⟨a / 3, i, a / 3, true⟩, hd, Or.inl ⟨rfl,
              Or.inr ⟨rfl, by simp [hda]⟩⟩⟩))
            fun d _ ⟨h1, _⟩ => by simp at h1
        · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
          subst hx
          refine arc_of_diamond_not_bypass
            (hdiam (List.mem_append_right _ (List.mem_flatMap.2
              ⟨a, List.mem_range.2 (by omega), by simp⟩)))
            fun d hd ⟨h1, h2⟩ => ?_
          simp only [Diamond.rowNode_inj] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩
          have hd' := exactOne_detour_mem_iff hW hd
          have hs := hW.slot_eq d hd
          refine h ⟨by omega, hasDetour_eq_true_iff.2 ?_⟩
          have hdiv : (3 * d.slot + 2) / 3 = d.slot := by omega
          rw [hdiv, hs]
          exact hd' ▸ hd
    · intro x hx
      rw [List.head?_flatMap_range (by omega) (exactOneStep_ne_nil D i 0),
        head?_exactOneStep, Option.mem_some_iff] at hx
      subst hx
      refine arc_of_diamond_not_bypass (hdiam ?_) fun d _ ⟨h1, _⟩ => by simp at h1
      simp [Diamond.diamondArcs]
    · intro x hx
      rw [List.getLast?_flatMap_range (by omega) (exactOneStep_ne_nil D i _)] at hx
      have hnot : ¬((3 * M + 3 - 1) % 3 = 2 ∧ hasDetour D i ((3 * M + 3 - 1) / 3) = true) := by
        rintro ⟨_, hd⟩
        have hlt := hW.clause_lt _ (hasDetour_eq_true_iff.1 hd)
        dsimp only at hlt
        omega
      simp only [exactOneStep, hnot, ↓reduceIte, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hx
      subst hx
      refine arc_of_diamond_not_bypass (hdiam ?_) fun d _ ⟨_, h2⟩ => by simp at h2
      simp [Diamond.diamondArcs, hrl1]
    · simp only [ne_eq, List.flatMap_eq_nil_iff, List.mem_range, not_forall]
      exact ⟨0, by omega, exactOneStep_ne_nil D i 0⟩

private theorem isDirHamPath_exactOnePath {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {dir : Fin N → Bool} (hdir : IsExactOneDir N M D dir) :
    (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N)
      (exactOnePath N M D dir) := by
  let b : ℕ → Bool := fun i => if h : i < N then dir ⟨i, h⟩ else false
  let block : ℕ → List ℕ := fun i => Diamond.topNode i :: exactOneRowPath M D (b i) i
  have hmem_block : ∀ {i v}, v ∈ block i ↔ v = Diamond.topNode i ∨
      (∃ a < 3 * M + 3, v = Diamond.rowNode i a) ∨
      (b i = true ∧ ∃ s < M, (⟨s, i, s, true⟩ : Diamond.Detour) ∈ D ∧
        v = Diamond.clauseNode s) := fun {_ _} =>
    List.mem_cons.trans (or_congr_right (mem_exactOneRowPath hW))
  refine ⟨?_, fun v => ?_, ?_, ?_, ?_⟩
  · rw [exactOnePath, List.nodup_append, List.nodup_flatMap]
    refine ⟨⟨fun i _ => List.nodup_cons.2 ⟨fun h => ?_, nodup_exactOneRowPath⟩,
      List.nodup_range.pairwise_of_forall_ne fun i hi i' hi' hii' x hx hx' => ?_⟩,
      List.nodup_singleton _, fun v hv w hw => ?_⟩
    · rcases (mem_exactOneRowPath hW).1 h with ⟨_, -, h⟩ | ⟨-, _, -, -, h⟩ <;> simp at h
    · rw [List.mem_range] at hi hi'
      rw [hmem_block] at hx hx'
      rcases hx with rfl | ⟨a, -, rfl⟩ | ⟨hbi, s, hs, hd, rfl⟩ <;>
        rcases hx' with h | ⟨a', -, h⟩ | ⟨hbi', s', hs', hd', h⟩ <;>
        simp only [Diamond.topNode_inj, Diamond.rowNode_inj, Diamond.clauseNode_inj,
          Diamond.topNode_ne_rowNode, Diamond.rowNode_ne_topNode, Diamond.topNode_ne_clauseNode,
          Diamond.clauseNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
          Diamond.clauseNode_ne_rowNode] at h
      · exact hii' h
      · exact hii' h.1
      · subst h
        have hbi1 : dir ⟨i, hi⟩ = true := by simpa [b, hi] using hbi
        have hbi2 : dir ⟨i', hi'⟩ = true := by simpa [b, hi'] using hbi'
        obtain ⟨u, _, hu⟩ := hdir s hs
        have e1 := hu ⟨i, hi⟩ ⟨hd, hbi1⟩
        have e2 := hu ⟨i', hi'⟩ ⟨hd', hbi2⟩
        exact hii' (congrArg Fin.val (e1.trans e2.symm))
    · obtain rfl := List.mem_singleton.1 hw
      obtain ⟨i, hi, hv⟩ := List.mem_flatMap.1 hv
      rcases hmem_block.1 hv with rfl | ⟨_, -, rfl⟩ | ⟨-, _, -, -, rfl⟩ <;>
        simp [(List.mem_range.1 hi).ne]
  · change v ∈ exactOnePath N M D dir ↔ v ∈ Diamond.vertices N (fun _ => M) M
    rw [Diamond.mem_vertices, exactOnePath, List.mem_append, List.mem_flatMap, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, hv⟩ | rfl)
      · rw [List.mem_range] at hi
        rcases hmem_block.1 hv with rfl | ⟨a, ha, rfl⟩ | ⟨-, s, hs, -, rfl⟩
        · exact Or.inl ⟨i, hi.le, rfl⟩
        · exact Or.inr (Or.inl ⟨i, hi, a, ha, rfl⟩)
        · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
      · exact Or.inl ⟨N, le_rfl, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, a, ha, rfl⟩ | ⟨s, hs, rfl⟩)
      · rcases hi.lt_or_eq with hi | rfl
        · exact Or.inl ⟨i, List.mem_range.2 hi, hmem_block.2 (Or.inl rfl)⟩
        · exact Or.inr rfl
      · exact Or.inl ⟨i, List.mem_range.2 hi, hmem_block.2 (Or.inr (Or.inl ⟨a, ha, rfl⟩))⟩
      · obtain ⟨⟨i, hi⟩, ⟨hd, hbi⟩, _⟩ := hdir s hs
        exact Or.inl ⟨i, List.mem_range.2 hi,
          hmem_block.2 (Or.inr (Or.inr ⟨by simp [b, hi, hbi], s, hs, hd, rfl⟩))⟩
  · rw [exactOnePath]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (List.head?_append_of_ne_nil _ (by simpa using ⟨0, hN⟩)).trans
        (List.head?_flatMap_range hN (List.cons_ne_nil _ _))
  · exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
  · rw [exactOnePath, List.isChain_append]
    refine ⟨List.isChain_flatMap_range (fun _ _ => List.cons_ne_nil _ _)
      (fun i hi => ?_) (fun i hi => ?_), List.IsChain.singleton _, ?_⟩
    · obtain ⟨hch, hhead, -, -⟩ := exactOneRowPath_spec hW (b := b i) hi
      exact List.isChain_cons.2 ⟨hhead, hch⟩
    · intro x hx y hy
      obtain ⟨-, -, hlast, hne⟩ := exactOneRowPath_spec hW (b := b i) (i := i) (by omega)
      rw [← List.singleton_append, List.getLast?_append_of_ne_nil _ hne] at hx
      exact (Option.mem_some_iff.1 hy) ▸ hlast x hx
    · intro x hx y hy
      obtain rfl := Option.mem_some_iff.1 hy
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp at hx
      · obtain ⟨-, -, hlast, hne⟩ := exactOneRowPath_spec hW (b := b (N - 1)) (i := N - 1)
          (by omega)
        rw [List.getLast?_flatMap_range hN (List.cons_ne_nil _ _), ← List.singleton_append,
          List.getLast?_append_of_ne_nil _ hne] at hx
        exact Nat.sub_add_cancel hN ▸ hlast x hx

/-! ##### Backward analysis and uniqueness via `Follows` -/

private def Follows (p : List ℕ) (u v : ℕ) : Prop :=
  ∃ k, p[k]? = some u ∧ p[k + 1]? = some v

private theorem Follows.rel {R : ℕ → ℕ → Prop} {p : List ℕ} (hp : p.IsChain R) {u v : ℕ}
    (h : Follows p u v) : R u v := by
  obtain ⟨k, hu, hv⟩ := h
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hv
  exact List.isChain_iff_getElem.1 hp k hk'

private theorem Follows.right_unique {p : List ℕ} (hnd : p.Nodup) {u v v' : ℕ}
    (h : Follows p u v) (h' : Follows p u v') : v = v' := by
  obtain ⟨i, hu, hv⟩ := h
  obtain ⟨j, hu', hv'⟩ := h'
  obtain rfl : i = j :=
    (hnd.getElem?_inj (List.getElem?_eq_some_iff.1 hu).1).1 (hu.trans hu'.symm)
  exact Option.some_injective _ (hv.symm.trans hv')

private theorem Follows.left_unique {p : List ℕ} (hnd : p.Nodup) {u u' v : ℕ}
    (h : Follows p u v) (h' : Follows p u' v) : u = u' := by
  obtain ⟨i, hu, hv⟩ := h
  obtain ⟨j, hu', hv'⟩ := h'
  have hij := (hnd.getElem?_inj (List.getElem?_eq_some_iff.1 hv).1).1 (hv.trans hv'.symm)
  exact Option.some_injective _ ((Nat.succ.inj hij ▸ hu).symm.trans hu')

private theorem Follows.asymm {p : List ℕ} (hnd : p.Nodup) {u v : ℕ} (h : Follows p u v) :
    ¬Follows p v u := by
  rintro ⟨j, hv', hu'⟩
  obtain ⟨i, hu, hv⟩ := h
  have h1 := (hnd.getElem?_inj (List.getElem?_eq_some_iff.1 hu).1).1 (hu.trans hu'.symm)
  have h2 := (hnd.getElem?_inj (List.getElem?_eq_some_iff.1 hv).1).1 (hv.trans hv'.symm)
  omega

private theorem exists_follows_of_ne_getLast {p : List ℕ} {v : ℕ} (hv : v ∈ p)
    (hlast : p.getLast? ≠ some v) : ∃ w, Follows p v w := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
  have hilt := (List.getElem?_eq_some_iff.1 hi).1
  have hi' : i + 1 < p.length := Nat.lt_of_not_ge fun h =>
    hlast (by rw [List.getLast?_eq_getElem?, show p.length - 1 = i by omega, hi])
  exact ⟨p[i + 1], i, hi, List.getElem?_eq_getElem hi'⟩

private theorem exists_follows_of_ne_head {p : List ℕ} {v : ℕ} (hv : v ∈ p)
    (hhead : p.head? ≠ some v) : ∃ u, Follows p u v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
  cases i with
  | zero => exact (hhead (by rw [List.head?_eq_getElem?, hi])).elim
  | succ i =>
    have := (List.getElem?_eq_some_iff.1 hi).1
    exact ⟨p[i], i, List.getElem?_eq_getElem (by omega), hi⟩

private theorem follows_topNode_rowNode_exactOnePath {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {dir : Fin N → Bool} (hdir : IsExactOneDir N M D dir) (i : Fin N) :
    Follows (exactOnePath N M D dir) (Diamond.topNode i.1) (Diamond.rowNode i.1 0) ↔
      dir i = true := by
  have hp := isDirHamPath_exactOnePath hW hdir
  have hmem_head : ∀ (b : Bool),
      Follows (Diamond.topNode i.1 :: exactOneRowPath M D b i.1) (Diamond.topNode i.1)
        (if b then Diamond.rowNode i.1 0 else Diamond.rowNode i.1 (3 * M + 2)) := by
    intro b
    refine ⟨0, rfl, ?_⟩
    cases b
    · simp [exactOneRowPath]
    · simp only [↓reduceIte, List.getElem?_cons_succ, ← List.head?_eq_getElem?, exactOneRowPath,
        List.head?_flatMap_range (by omega : 0 < 3 * M + 3) (exactOneStep_ne_nil D i.1 0),
        head?_exactOneStep]
  have hsub : ∀ {u v}, Follows (Diamond.topNode i.1 :: exactOneRowPath M D (dir i) i.1) u v →
      Follows (exactOnePath N M D dir) u v := by
    intro u v ⟨k, hk1, hk2⟩
    have hsplit : List.range N = List.range i.1 ++ i.1 :: (List.range N).drop (i.1 + 1) := by
      have hi : i.1 < (List.range N).length := by simp [i.2]
      conv_lhs => rw [← List.take_append_drop i.1 (List.range N), List.drop_eq_getElem_cons hi]
      simp [List.take_range]
    let f : ℕ → List ℕ := fun r =>
      Diamond.topNode r :: exactOneRowPath M D (if h : r < N then dir ⟨r, h⟩ else false) r
    have hflat : exactOnePath N M D dir =
        (List.range i.1).flatMap f ++ (f i.1 ++
          ((List.range N).drop (i.1 + 1)).flatMap f ++ [Diamond.topNode N]) := by
      unfold exactOnePath
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
      simp [f, List.append_assoc]
    have hfi : f i.1 = Diamond.topNode i.1 :: exactOneRowPath M D (dir i) i.1 := by
      simp [f, i.2]
    set P := (List.range i.1).flatMap f
    have hk1' : k < (f i.1).length := (List.getElem?_eq_some_iff.1 (hfi.symm ▸ hk1)).1
    have hk2' : k + 1 < (f i.1).length := (List.getElem?_eq_some_iff.1 (hfi.symm ▸ hk2)).1
    refine ⟨P.length + k, ?_, ?_⟩
    · rw [hflat, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hk1', hfi, hk1]
    · rw [show P.length + k + 1 = P.length + (k + 1) by omega, hflat,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hk2', hfi, hk2]
  have hf := hsub (hmem_head (dir i))
  cases hdi : dir i
  · simp only [hdi, Bool.false_eq_true, ↓reduceIte, iff_false] at hf ⊢
    intro hf0
    have heq := hf0.right_unique hp.1 hf
    simp only [Diamond.rowNode_inj] at heq
    omega
  · simp only [hdi, ↓reduceIte, iff_true] at hf ⊢
    exact hf

/-! ##### Neighbor characterizations in `exactOneArcs` -/

private theorem topNode_out_nbrs {N M : ℕ} {D : List Diamond.Detour} {i w : ℕ}
    (h : (Diamond.topNode i, w) ∈ exactOneArcs N M D) :
    w = Diamond.rowNode i 0 ∨ w = Diamond.rowNode i (3 * M + 2) := by
  have hd := (mem_exactOneArcs.1 h).1
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨h1, h2 | h2⟩ | ⟨h1 | h1, -⟩ | ⟨a', -, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ |
      ⟨d, -, ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ <;>
    simp only [Diamond.topNode_inj, Diamond.topNode_ne_rowNode, Diamond.topNode_ne_clauseNode] at h1
  · exact Or.inl (h1 ▸ h2)
  · rw [Diamond.rowLength_sub_one] at h2; exact Or.inr (h1 ▸ h2)

private theorem separator_nbrs_exactOne {N M : ℕ} {D : List Diamond.Detour} {i s u : ℕ}
    (h : (u, Diamond.rowNode i (3 * s + 1)) ∈ exactOneArcs N M D ∨
      (Diamond.rowNode i (3 * s + 1), u) ∈ exactOneArcs N M D) :
    u = Diamond.rowNode i (3 * s) ∨ u = Diamond.rowNode i (3 * s + 2) := by
  rcases h with h | h <;> have hd := (mem_exactOneArcs.1 h).1
  · rcases Diamond.mem_arcs.1 hd with
        ⟨i', -, ⟨-, h2 | h2⟩ | ⟨-, h2⟩ | ⟨a', -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ |
        ⟨d, -, ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩ | ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩⟩ <;>
      simp only [Diamond.rowNode_inj, Diamond.rowNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
        Diamond.rowLength_sub_one] at h2
    · omega
    · omega
    · rcases h2 with ⟨rfl, ha⟩; left; simp [h1]; omega
    · rcases h2 with ⟨rfl, ha⟩; right; simp [h1]; omega
    · omega
    · omega
  · rcases Diamond.mem_arcs.1 hd with
        ⟨i', -, ⟨h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨a', -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ |
        ⟨d, -, ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ <;>
      simp only [Diamond.rowNode_inj, Diamond.rowNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
        Diamond.rowLength_sub_one] at h1
    · omega
    · omega
    · rcases h1 with ⟨rfl, ha⟩; right; simp [h2]; omega
    · rcases h1 with ⟨rfl, ha⟩; left; simp [h2]; omega
    · omega
    · omega

private theorem leftEnd_in_nbrs {N M : ℕ} {D : List Diamond.Detour} {i u : ℕ}
    (h : (u, Diamond.rowNode i 0) ∈ exactOneArcs N M D) :
    u = Diamond.topNode i ∨ u = Diamond.rowNode i 1 := by
  have hd := (mem_exactOneArcs.1 h).1
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨h1, h2 | h2⟩ | ⟨-, h2⟩ | ⟨a', -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ |
      ⟨d, -, ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩ | ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩⟩ <;>
    simp only [Diamond.rowNode_inj, Diamond.rowNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
      Diamond.rowLength_sub_one] at h2
  · exact Or.inl (h2.1 ▸ h1)
  · omega
  · omega
  · rcases h2 with ⟨rfl, ha⟩; exact Or.inr (by simp [h1, ha])
  · omega
  · omega

private theorem leftEnd_out_nbrs {N M : ℕ} {D : List Diamond.Detour} {i w : ℕ}
    (h : (Diamond.rowNode i 0, w) ∈ exactOneArcs N M D) :
    w = Diamond.rowNode i 1 ∨ w = Diamond.topNode (i + 1) := by
  have hd := (mem_exactOneArcs.1 h).1
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨h1, -⟩ | ⟨h1 | h1, h2⟩ | ⟨a', -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ |
      ⟨d, -, ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ <;>
    simp only [Diamond.rowNode_inj, Diamond.rowNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
      Diamond.rowLength_sub_one] at h1
  · exact Or.inr (h1.1 ▸ h2)
  · omega
  · rcases h1 with ⟨rfl, ha⟩; exact Or.inl (by simp [h2, ha])
  · omega
  · omega
  · omega

private theorem rightEnd_out_nbrs {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {i w : ℕ}
    (h : (Diamond.rowNode i (3 * M + 2), w) ∈ exactOneArcs N M D) :
    w = Diamond.rowNode i (3 * M + 1) ∨ w = Diamond.topNode (i + 1) := by
  have hd := (mem_exactOneArcs.1 h).1
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨h1, -⟩ | ⟨h1 | h1, h2⟩ | ⟨a', ha', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ |
      ⟨d, hdD, ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ <;>
    simp only [Diamond.rowNode_inj, Diamond.rowNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
      Diamond.rowLength_sub_one] at h1
  · omega
  · exact Or.inr (h1.1 ▸ h2)
  · rw [Diamond.rowLength_sub_one] at ha'; omega
  · rcases h1 with ⟨rfl, ha⟩; exact Or.inl (by simp [h2]; omega)
  · have hlt := hW.clause_lt d hdD
    have hs := hW.slot_eq d hdD
    omega
  · have hlt := hW.clause_lt d hdD
    have hs := hW.slot_eq d hdD
    omega

private theorem pairLeft_out_nbrs {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {i s w : ℕ} (hs : s < M)
    (h : (Diamond.rowNode i (3 * s + 2), w) ∈ exactOneArcs N M D) :
    w = Diamond.rowNode i (3 * s + 1) ∨
      ((⟨s, i, s, true⟩ : Diamond.Detour) ∉ D ∧ w = Diamond.rowNode i (3 * s + 3)) ∨
      ((⟨s, i, s, true⟩ : Diamond.Detour) ∈ D ∧ w = Diamond.clauseNode s) := by
  obtain ⟨hd, hnb⟩ := mem_exactOneArcs.1 h
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨a', -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ |
      ⟨d, hdD, ⟨hb, ⟨h1, h2⟩ | ⟨h1, -⟩⟩ | ⟨hb, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ <;>
    simp only [Diamond.rowNode_inj, Diamond.rowNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
      Diamond.rowLength_sub_one] at h1
  · omega
  · omega
  · rcases h1 with ⟨rfl, rfl⟩
    right; left
    refine ⟨fun hd' => hnb _ hd' ⟨rfl, by simp [h2]⟩, by simp [h2]⟩
  · rcases h1 with ⟨rfl, ha⟩
    left; simp [h2]; omega
  · rcases h1 with ⟨rfl, ha⟩
    have hse := hW.slot_eq d hdD
    have hcs : d.clause = s := by omega
    have hdeq : d = ⟨s, d.row, s, true⟩ := by
      have := exactOne_detour_mem_iff hW hdD
      rwa [hcs] at this
    right; right
    exact ⟨hdeq ▸ hdD, hcs ▸ h2⟩
  · have := hW.ltr d hdD; simp [hb] at this

private theorem pairLeft_in_nbrs {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {i s u : ℕ} (hs : s < M)
    (h : (u, Diamond.rowNode i (3 * s + 2)) ∈ exactOneArcs N M D) :
    u = Diamond.rowNode i (3 * s + 1) ∨ u = Diamond.rowNode i (3 * s + 3) := by
  have hd := (mem_exactOneArcs.1 h).1
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨-, h2 | h2⟩ | ⟨-, h2⟩ | ⟨a', -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ |
      ⟨d, hdD, ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩ | ⟨hb, ⟨-, h2⟩ | ⟨-, h2⟩⟩⟩ <;>
    simp only [Diamond.rowNode_inj, Diamond.rowNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
      Diamond.rowLength_sub_one] at h2
  · omega
  · omega
  · rcases h2 with ⟨rfl, ha⟩; left; simp [h1]; omega
  · rcases h2 with ⟨rfl, ha⟩; right; simp [h1]; omega
  · omega
  · have := hW.ltr d hdD; simp [hb] at this

private theorem pairRight_out_nbrs {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {i s w : ℕ}
    (h : (Diamond.rowNode i (3 * s + 3), w) ∈ exactOneArcs N M D) :
    w = Diamond.rowNode i (3 * s + 2) ∨ w = Diamond.rowNode i (3 * s + 4) := by
  have hd := (mem_exactOneArcs.1 h).1
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨a', -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ |
      ⟨d, hdD, ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨hb, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ <;>
    simp only [Diamond.rowNode_inj, Diamond.rowNode_ne_topNode, Diamond.rowNode_ne_clauseNode,
      Diamond.rowLength_sub_one] at h1
  · omega
  · omega
  · rcases h1 with ⟨rfl, rfl⟩; right; simp [h2]
  · rcases h1 with ⟨rfl, ha⟩; left; simp [h2]; omega
  · omega
  · have := hW.ltr d hdD; simp [hb] at this

private theorem clauseNode_in_nbrs {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {j u : ℕ}
    (h : (u, Diamond.clauseNode j) ∈ exactOneArcs N M D) :
    ∃ i < N, (⟨j, i, j, true⟩ : Diamond.Detour) ∈ D ∧ u = Diamond.rowNode i (3 * j + 2) := by
  have hd := (mem_exactOneArcs.1 h).1
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨-, h2 | h2⟩ | ⟨-, h2⟩ | ⟨a', -, ⟨-, h2⟩ | ⟨-, h2⟩⟩⟩ |
      ⟨d, hdD, ⟨-, ⟨h1, h2⟩ | ⟨-, h2⟩⟩ | ⟨hb, ⟨-, h2⟩ | ⟨-, h2⟩⟩⟩ <;>
    simp only [Diamond.clauseNode_inj, Diamond.clauseNode_ne_topNode,
      Diamond.clauseNode_ne_rowNode] at h2
  · subst h2
    have hse := hW.slot_eq d hdD
    have hdeq := exactOne_detour_mem_iff hW hdD
    exact ⟨d.row, hW.row_lt d hdD, hdeq ▸ hdD, hse ▸ h1⟩
  · have := hW.ltr d hdD; simp [hb] at this

private theorem clauseNode_out_nbrs {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) {j w : ℕ}
    (h : (Diamond.clauseNode j, w) ∈ exactOneArcs N M D) :
    ∃ i < N, (⟨j, i, j, true⟩ : Diamond.Detour) ∈ D ∧ w = Diamond.rowNode i (3 * j + 3) := by
  have hd := (mem_exactOneArcs.1 h).1
  rcases Diamond.mem_arcs.1 hd with
      ⟨i', -, ⟨h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨a', -, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ |
      ⟨d, hdD, ⟨-, ⟨h1, -⟩ | ⟨h1, h2⟩⟩ | ⟨hb, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩ <;>
    simp only [Diamond.clauseNode_inj, Diamond.clauseNode_ne_topNode,
      Diamond.clauseNode_ne_rowNode] at h1
  · subst h1
    have hse := hW.slot_eq d hdD
    have hdeq := exactOne_detour_mem_iff hW hdD
    exact ⟨d.row, hW.row_lt d hdD, hdeq ▸ hdD, hse ▸ h2⟩
  · have := hW.ltr d hdD; simp [hb] at this

/-! ##### Consistent row directions & uniqueness of Hamiltonian path -/

private theorem exists_pred_exactOne {N M : ℕ} {D : List Diamond.Detour} {p : List ℕ}
    (hp : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p)
    {v : ℕ} (hv : v ∈ Diamond.vertices N (fun _ => M) M) (hne : v ≠ Diamond.topNode 0) :
    ∃ u, Follows p u v :=
  exists_follows_of_ne_head ((hp.2.1 v).2 hv) fun h =>
    hne (Option.some_injective _ (h.symm.trans hp.2.2.1))

private theorem exists_succ_exactOne {N M : ℕ} {D : List Diamond.Detour} {p : List ℕ}
    (hp : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p)
    {v : ℕ} (hv : v ∈ Diamond.vertices N (fun _ => M) M) (hne : v ≠ Diamond.topNode N) :
    ∃ w, Follows p v w :=
  exists_follows_of_ne_getLast ((hp.2.1 v).2 hv) fun h =>
    hne (Option.some_injective _ (h.symm.trans hp.2.2.2.1))

private theorem rowNode_mem_verts {N M i a : ℕ} (hi : i < N) (ha : a < 3 * M + 3) :
    Diamond.rowNode i a ∈ Diamond.vertices N (fun _ => M) M :=
  Diamond.mem_vertices.2 (Or.inr (Or.inl ⟨i, hi, a, ha, rfl⟩))

private theorem separator_dir_exactOne {N M : ℕ} {D : List Diamond.Detour} {p : List ℕ}
    (hp : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p)
    {i s : ℕ} (hi : i < N) (hs : s ≤ M) :
    (Follows p (Diamond.rowNode i (3 * s)) (Diamond.rowNode i (3 * s + 1)) ∧
        Follows p (Diamond.rowNode i (3 * s + 1)) (Diamond.rowNode i (3 * s + 2))) ∨
      (Follows p (Diamond.rowNode i (3 * s + 2)) (Diamond.rowNode i (3 * s + 1)) ∧
        Follows p (Diamond.rowNode i (3 * s + 1)) (Diamond.rowNode i (3 * s))) := by
  have hmem := rowNode_mem_verts (N := N) (M := M) hi (a := 3 * s + 1) (by omega)
  obtain ⟨u, hu⟩ := exists_pred_exactOne hp hmem (Diamond.rowNode_ne_topNode _ _ _)
  obtain ⟨w, hw⟩ := exists_succ_exactOne hp hmem (Diamond.rowNode_ne_topNode _ _ _)
  rcases separator_nbrs_exactOne (Or.inl (hu.rel hp.2.2.2.2)) with rfl | rfl <;>
    rcases separator_nbrs_exactOne (Or.inr (hw.rel hp.2.2.2.2)) with rfl | rfl
  exacts [absurd hw (hu.asymm hp.1), Or.inl ⟨hu, hw⟩, Or.inr ⟨hu, hw⟩, absurd hw (hu.asymm hp.1)]

private theorem separator_dir_succ_exactOne {N M : ℕ} {D : List Diamond.Detour} {p : List ℕ}
    (hp : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p)
    {i s : ℕ} (hi : i < N) (hs : s < M) :
    (Follows p (Diamond.rowNode i (3 * s + 3)) (Diamond.rowNode i (3 * s + 4)) ∧
        Follows p (Diamond.rowNode i (3 * s + 4)) (Diamond.rowNode i (3 * s + 5))) ∨
      (Follows p (Diamond.rowNode i (3 * s + 5)) (Diamond.rowNode i (3 * s + 4)) ∧
        Follows p (Diamond.rowNode i (3 * s + 4)) (Diamond.rowNode i (3 * s + 3))) := by
  have h := separator_dir_exactOne hp hi (s := s + 1) (by omega)
  rwa [show 3 * (s + 1) = 3 * s + 3 by ring, show 3 * s + 3 + 1 = 3 * s + 4 by ring,
    show 3 * s + 3 + 2 = 3 * s + 5 by ring] at h

private theorem rightwards_iff_exactOne {N M : ℕ} {D : List Diamond.Detour} {p : List ℕ}
    (hW : ExactOneWF N M D)
    (hp : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p)
    {i : ℕ} (hi : i < N) :
    ∀ s ≤ M, (Follows p (Diamond.rowNode i (3 * s + 1)) (Diamond.rowNode i (3 * s + 2)) ↔
      Follows p (Diamond.rowNode i 1) (Diamond.rowNode i 2))
  | 0, _ => Iff.rfl
  | s + 1, hs => by
    have ih := rightwards_iff_exactOne hW hp hi s (by omega)
    rw [show 3 * (s + 1) + 1 = 3 * s + 4 by ring, show 3 * (s + 1) + 2 = 3 * s + 5 by ring,
      ← ih]
    have hnd := hp.1
    have hch := hp.2.2.2.2
    have hsm : s < M := by omega
    constructor
    · intro h
      by_contra hs'
      rcases separator_dir_exactOne hp hi (s := s) (by omega) with ⟨-, h'⟩ | ⟨hl, -⟩
      · exact hs' h'
      · rcases separator_dir_succ_exactOne hp hi hsm with ⟨hr, -⟩ | ⟨-, h''⟩
        · obtain ⟨u, hu⟩ := exists_pred_exactOne hp
            (rowNode_mem_verts hi (a := 3 * s + 2) (by omega)) (Diamond.rowNode_ne_topNode _ _ _)
          rcases pairLeft_in_nbrs hW hsm (hu.rel hch) with rfl | rfl
          · exact hu.asymm hnd hl
          · simpa using hu.right_unique hnd hr
        · simpa using h''.right_unique hnd h
    · intro h
      obtain ⟨w', hw'⟩ := exists_succ_exactOne hp
        (rowNode_mem_verts hi (a := 3 * s + 3) (by omega)) (Diamond.rowNode_ne_topNode _ _ _)
      rcases pairRight_out_nbrs hW (hw'.rel hch) with rfl | rfl
      · simpa using hw'.left_unique hnd h
      · exact (separator_dir_succ_exactOne hp hi hsm).elim And.right fun ⟨_, h'⟩ =>
          absurd h' (hw'.asymm hnd)

private theorem rightwards_iff_top_exactOne {N M : ℕ} {D : List Diamond.Detour} {p : List ℕ}
    (hp : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p)
    {i : ℕ} (hi : i < N) :
    Follows p (Diamond.rowNode i 1) (Diamond.rowNode i 2) ↔
      Follows p (Diamond.topNode i) (Diamond.rowNode i 0) := by
  have hnd := hp.1
  have h0 := separator_dir_exactOne hp hi (s := 0) (Nat.zero_le _)
  simp only [mul_zero, zero_add] at h0
  refine ⟨fun h => ?_,
    fun h => h0.elim And.right fun ⟨_, h1⟩ => by simpa using h.left_unique hnd h1⟩
  rcases h0 with ⟨h1, -⟩ | ⟨-, h1⟩
  · obtain ⟨u, hu⟩ := exists_pred_exactOne hp
      (rowNode_mem_verts hi (a := 0) (by omega)) (Diamond.rowNode_ne_topNode _ _ _)
    exact (leftEnd_in_nbrs (hu.rel hp.2.2.2.2)).elim (fun he => he ▸ hu) fun he =>
      (hu.asymm hnd (he ▸ h1)).elim
  · simpa using h.right_unique hnd h1

private theorem isExactOneDir_of_hamPath {N M : ℕ} {D : List Diamond.Detour} {p : List ℕ}
    (hW : ExactOneWF N M D)
    (hp : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p) :
    IsExactOneDir N M D (fun i : Fin N =>
      @decide (Follows p (Diamond.topNode i.1) (Diamond.rowNode i.1 0))
        (Classical.propDecidable _)) := by
  classical
  intro j hj
  have hnd := hp.1
  have hch := hp.2.2.2.2
  -- Existence: predecessor of `clauseNode j` gives a detour whose row goes rightwards.
  obtain ⟨u, hu⟩ := exists_pred_exactOne hp
    (Diamond.mem_vertices.2 (Or.inr (Or.inr ⟨j, hj, rfl⟩))) (Diamond.clauseNode_ne_topNode _ _)
  obtain ⟨i₀, hi₀, hd₀, rfl⟩ := clauseNode_in_nbrs hW (hu.rel hch)
  have hdir₀ : Follows p (Diamond.topNode i₀) (Diamond.rowNode i₀ 0) := by
    rw [← rightwards_iff_top_exactOne hp hi₀, ← rightwards_iff_exactOne hW hp hi₀ j hj.le]
    exact (separator_dir_exactOne hp hi₀ hj.le).elim And.right fun ⟨h1, _⟩ =>
      by simpa using hu.right_unique hnd h1
  refine ⟨⟨i₀, hi₀⟩, ⟨hd₀, by simp [hdir₀]⟩, ?_⟩
  -- Uniqueness: any rightward row with a detour at slot `j` MUST detour to `clauseNode j`.
  rintro ⟨i, hi⟩ ⟨hd, hdir⟩
  simp only [decide_eq_true_eq] at hdir
  have hsep : Follows p (Diamond.rowNode i (3 * j + 1)) (Diamond.rowNode i (3 * j + 2)) :=
    (rightwards_iff_exactOne hW hp hi j hj.le).2 ((rightwards_iff_top_exactOne hp hi).2 hdir)
  obtain ⟨w, hw⟩ := exists_succ_exactOne hp
    (rowNode_mem_verts hi (a := 3 * j + 2) (by omega)) (Diamond.rowNode_ne_topNode _ _ _)
  have hw_cl : w = Diamond.clauseNode j := by
    rcases pairLeft_out_nbrs hW hj (hw.rel hch) with rfl | ⟨hnot, _⟩ | ⟨_, rfl⟩
    · exact (hw.asymm hnd hsep).elim
    · exact (hnot hd).elim
    · rfl
  subst hw_cl
  have heq := hw.left_unique hnd hu
  simp only [Diamond.rowNode_inj] at heq
  exact Fin.ext heq.1

/-- Given two Hamiltonian paths of `exactOneGraph` with identical row directions, every vertex has
the exact same successor in both paths. -/
private theorem follows_eq_of_same_dir {N M : ℕ} {D : List Diamond.Detour} {p₁ p₂ : List ℕ}
    (hW : ExactOneWF N M D)
    (hp₁ : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p₁)
    (hp₂ : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p₂)
    (hsame : ∀ i < N, Follows p₁ (Diamond.topNode i) (Diamond.rowNode i 0) ↔
      Follows p₂ (Diamond.topNode i) (Diamond.rowNode i 0))
    {v w₁ w₂ : ℕ} (hv : v ∈ Diamond.vertices N (fun _ => M) M) (hne : v ≠ Diamond.topNode N)
    (h₁ : Follows p₁ v w₁) (h₂ : Follows p₂ v w₂) : w₁ = w₂ := by
  have hnd₁ := hp₁.1; have hch₁ := hp₁.2.2.2.2
  have hnd₂ := hp₂.1; have hch₂ := hp₂.2.2.2.2
  rcases Diamond.mem_vertices.1 hv with ⟨i, hi, rfl⟩ | ⟨i, hi, a, ha, rfl⟩ | ⟨j, hj, rfl⟩
  · -- Top node `topNode i` (`i < N`)
    have hi' : i < N := lt_of_le_of_ne hi fun he => hne (he ▸ rfl)
    rcases topNode_out_nbrs (h₁.rel hch₁) with rfl | rfl <;>
      rcases topNode_out_nbrs (h₂.rel hch₂) with rfl | rfl
    · rfl
    · have := (hsame i hi').1 h₁
      exact (by simpa using this.right_unique hnd₂ h₂)
    · have := (hsame i hi').2 h₂
      exact (by simpa using this.right_unique hnd₁ h₁)
    · rfl
  · -- Row node `rowNode i a` (`i < N`, `a < 3 * M + 3`)
    have hrl : a < 3 * M + 3 := ha
    by_cases hdir : Follows p₁ (Diamond.topNode i) (Diamond.rowNode i 0)
    · -- Row `i` goes rightwards in BOTH `p₁` and `p₂`.
      have hdir₂ : Follows p₂ (Diamond.topNode i) (Diamond.rowNode i 0) := (hsame i hi).1 hdir
      have hsep₁ : ∀ s ≤ M,
          Follows p₁ (Diamond.rowNode i (3 * s)) (Diamond.rowNode i (3 * s + 1)) ∧
          Follows p₁ (Diamond.rowNode i (3 * s + 1)) (Diamond.rowNode i (3 * s + 2)) := by
        intro s hs
        have hright := (rightwards_iff_exactOne hW hp₁ hi s hs).2
          ((rightwards_iff_top_exactOne hp₁ hi).2 hdir)
        exact (separator_dir_exactOne hp₁ hi hs).resolve_right fun ⟨hl, _⟩ =>
          absurd hright (hl.asymm hnd₁)
      have hsep₂ : ∀ s ≤ M,
          Follows p₂ (Diamond.rowNode i (3 * s)) (Diamond.rowNode i (3 * s + 1)) ∧
          Follows p₂ (Diamond.rowNode i (3 * s + 1)) (Diamond.rowNode i (3 * s + 2)) := by
        intro s hs
        have hright := (rightwards_iff_exactOne hW hp₂ hi s hs).2
          ((rightwards_iff_top_exactOne hp₂ hi).2 hdir₂)
        exact (separator_dir_exactOne hp₂ hi hs).resolve_right fun ⟨hl, _⟩ =>
          absurd hright (hl.asymm hnd₂)
      have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · obtain ⟨s, rfl⟩ : ∃ s, a = 3 * s := ⟨a / 3, by omega⟩
        have hs : s ≤ M := by omega
        exact (h₁.right_unique hnd₁ (hsep₁ s hs).1).trans
          (h₂.right_unique hnd₂ (hsep₂ s hs).1).symm
      · obtain ⟨s, rfl⟩ : ∃ s, a = 3 * s + 1 := ⟨a / 3, by omega⟩
        have hs : s ≤ M := by omega
        exact (h₁.right_unique hnd₁ (hsep₁ s hs).2).trans
          (h₂.right_unique hnd₂ (hsep₂ s hs).2).symm
      · obtain ⟨s, rfl⟩ : ∃ s, a = 3 * s + 2 := ⟨a / 3, by omega⟩
        by_cases hsm : s < M
        · rcases pairLeft_out_nbrs hW hsm (h₁.rel hch₁) with rfl | ⟨hn1, rfl⟩ | ⟨hd1, rfl⟩
          · exact ((hsep₁ s hsm.le).2.asymm hnd₁ h₁).elim
          · rcases pairLeft_out_nbrs hW hsm (h₂.rel hch₂) with rfl | ⟨_, rfl⟩ | ⟨hd2, _⟩
            · exact ((hsep₂ s hsm.le).2.asymm hnd₂ h₂).elim
            · rfl
            · exact (hn1 hd2).elim
          · rcases pairLeft_out_nbrs hW hsm (h₂.rel hch₂) with rfl | ⟨hn2, _⟩ | ⟨_, rfl⟩
            · exact ((hsep₂ s hsm.le).2.asymm hnd₂ h₂).elim
            · exact (hn2 hd1).elim
            · rfl
        · have hsM : s = M := by omega
          subst hsM
          rcases rightEnd_out_nbrs hW (h₁.rel hch₁) with rfl | rfl
          · exact ((hsep₁ s le_rfl).2.asymm hnd₁ h₁).elim
          · rcases rightEnd_out_nbrs hW (h₂.rel hch₂) with rfl | rfl
            · exact ((hsep₂ s le_rfl).2.asymm hnd₂ h₂).elim
            · rfl
    · -- Row `i` goes leftwards in BOTH `p₁` and `p₂`.
      have hdir₂ : ¬Follows p₂ (Diamond.topNode i) (Diamond.rowNode i 0) := mt (hsame i hi).2 hdir
      have hsep₁ : ∀ s ≤ M,
          Follows p₁ (Diamond.rowNode i (3 * s + 2)) (Diamond.rowNode i (3 * s + 1)) ∧
          Follows p₁ (Diamond.rowNode i (3 * s + 1)) (Diamond.rowNode i (3 * s)) := by
        intro s hs
        refine (separator_dir_exactOne hp₁ hi hs).resolve_left fun ⟨_, hr⟩ => hdir ?_
        exact (rightwards_iff_top_exactOne hp₁ hi).1 ((rightwards_iff_exactOne hW hp₁ hi s hs).1 hr)
      have hsep₂ : ∀ s ≤ M,
          Follows p₂ (Diamond.rowNode i (3 * s + 2)) (Diamond.rowNode i (3 * s + 1)) ∧
          Follows p₂ (Diamond.rowNode i (3 * s + 1)) (Diamond.rowNode i (3 * s)) := by
        intro s hs
        refine (separator_dir_exactOne hp₂ hi hs).resolve_left fun ⟨_, hr⟩ => hdir₂ ?_
        exact (rightwards_iff_top_exactOne hp₂ hi).1 ((rightwards_iff_exactOne hW hp₂ hi s hs).1 hr)
      have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · rcases Nat.eq_zero_or_pos a with rfl | ha0
        · rcases leftEnd_out_nbrs (h₁.rel hch₁) with rfl | rfl
          · exact ((hsep₁ 0 (Nat.zero_le _)).2.asymm hnd₁ h₁).elim
          · rcases leftEnd_out_nbrs (h₂.rel hch₂) with rfl | rfl
            · exact ((hsep₂ 0 (Nat.zero_le _)).2.asymm hnd₂ h₂).elim
            · rfl
        · obtain ⟨s, rfl⟩ : ∃ s, a = 3 * s + 3 := ⟨a / 3 - 1, by omega⟩
          have hs : s + 1 ≤ M := by omega
          have h3 : 3 * (s + 1) = 3 * s + 3 := by ring
          have h4 : 3 * (s + 1) + 1 = 3 * s + 4 := by ring
          have hp1' := (hsep₁ (s + 1) hs).2
          have hp2' := (hsep₂ (s + 1) hs).2
          rw [h4, h3] at hp1' hp2'
          rcases pairRight_out_nbrs hW (h₁.rel hch₁) with rfl | rfl
          · rcases pairRight_out_nbrs hW (h₂.rel hch₂) with rfl | rfl
            · rfl
            · exact (hp2'.asymm hnd₂ h₂).elim
          · exact (hp1'.asymm hnd₁ h₁).elim
      · obtain ⟨s, rfl⟩ : ∃ s, a = 3 * s + 1 := ⟨a / 3, by omega⟩
        have hs : s ≤ M := by omega
        exact (h₁.right_unique hnd₁ (hsep₁ s hs).2).trans
          (h₂.right_unique hnd₂ (hsep₂ s hs).2).symm
      · obtain ⟨s, rfl⟩ : ∃ s, a = 3 * s + 2 := ⟨a / 3, by omega⟩
        have hs : s ≤ M := by omega
        exact (h₁.right_unique hnd₁ (hsep₁ s hs).1).trans
          (h₂.right_unique hnd₂ (hsep₂ s hs).1).symm
  · -- Clause node `clauseNode j` (`j < M`)
    obtain ⟨i₁, hi₁, hd₁, rfl⟩ := clauseNode_out_nbrs hW (h₁.rel hch₁)
    obtain ⟨i₂, hi₂, hd₂, rfl⟩ := clauseNode_out_nbrs hW (h₂.rel hch₂)
    have hdir₁ : Follows p₁ (Diamond.topNode i₁) (Diamond.rowNode i₁ 0) := by
      by_contra hno
      have hsep : Follows p₁ (Diamond.rowNode i₁ (3 * (j + 1) + 1))
          (Diamond.rowNode i₁ (3 * (j + 1))) :=
        ((separator_dir_exactOne hp₁ hi₁ (s := j + 1) (by omega)).resolve_left fun ⟨_, hr⟩ =>
          hno ((rightwards_iff_top_exactOne hp₁ hi₁).1
            ((rightwards_iff_exactOne hW hp₁ hi₁ (j + 1) (by omega)).1 hr))).2
      rw [show 3 * (j + 1) = 3 * j + 3 by ring] at hsep
      exact Diamond.clauseNode_ne_rowNode _ _ _ (h₁.left_unique hnd₁ hsep)
    have hdir₂ : Follows p₂ (Diamond.topNode i₂) (Diamond.rowNode i₂ 0) := by
      by_contra hno
      have hsep : Follows p₂ (Diamond.rowNode i₂ (3 * (j + 1) + 1))
          (Diamond.rowNode i₂ (3 * (j + 1))) :=
        ((separator_dir_exactOne hp₂ hi₂ (s := j + 1) (by omega)).resolve_left fun ⟨_, hr⟩ =>
          hno ((rightwards_iff_top_exactOne hp₂ hi₂).1
            ((rightwards_iff_exactOne hW hp₂ hi₂ (j + 1) (by omega)).1 hr))).2
      rw [show 3 * (j + 1) = 3 * j + 3 by ring] at hsep
      exact Diamond.clauseNode_ne_rowNode _ _ _ (h₂.left_unique hnd₂ hsep)
    have hdir₂' : Follows p₁ (Diamond.topNode i₂) (Diamond.rowNode i₂ 0) := (hsame i₂ hi₂).2 hdir₂
    have hex := isExactOneDir_of_hamPath hW hp₁ j hj
    obtain ⟨u, _, hu⟩ := hex
    have e1 := hu ⟨i₁, hi₁⟩ ⟨hd₁, by simp [hdir₁]⟩
    have e2 := hu ⟨i₂, hi₂⟩ ⟨hd₂, by simp [hdir₂']⟩
    have hi : i₁ = i₂ := congrArg Fin.val (e1.trans e2.symm)
    rw [hi]

private theorem eq_of_same_dir {N M : ℕ} {D : List Diamond.Detour} {p₁ p₂ : List ℕ}
    (hW : ExactOneWF N M D)
    (hp₁ : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p₁)
    (hp₂ : (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p₂)
    (hsame : ∀ i < N, Follows p₁ (Diamond.topNode i) (Diamond.rowNode i 0) ↔
      Follows p₂ (Diamond.topNode i) (Diamond.rowNode i 0)) : p₁ = p₂ := by
  have hlen : p₁.length = p₂.length :=
    ((List.perm_ext_iff_of_nodup hp₁.1 hp₂.1).2 fun v =>
      (hp₁.2.1 v).trans (hp₂.2.1 v).symm).length_eq
  refine List.ext_getElem hlen fun k hk₁ hk₂ => ?_
  induction k with
  | zero =>
    have h1 : p₁[0]? = some (Diamond.topNode 0) := by rw [← List.head?_eq_getElem?, hp₁.2.2.1]
    have h2 : p₂[0]? = some (Diamond.topNode 0) := by rw [← List.head?_eq_getElem?, hp₂.2.2.1]
    rw [List.getElem?_eq_getElem hk₁] at h1
    rw [List.getElem?_eq_getElem hk₂] at h2
    exact Option.some_injective _ (h1.trans h2.symm)
  | succ k ih =>
    have hk₁' : k < p₁.length := by omega
    have hk₂' : k < p₂.length := by omega
    have hvk := ih hk₁' hk₂'
    have hmem : p₁[k] ∈ Diamond.vertices N (fun _ => M) M :=
      (hp₁.2.1 _).1 (List.getElem_mem hk₁')
    have hne : p₁[k] ≠ Diamond.topNode N := by
      intro heq
      have hlast : p₁[p₁.length - 1]? = some (Diamond.topNode N) := by
        rw [← List.getLast?_eq_getElem?, hp₁.2.2.2.1]
      have hpk : p₁[k]? = some (Diamond.topNode N) := by
        rw [List.getElem?_eq_getElem hk₁', heq]
      have := (hp₁.1.getElem?_inj hk₁').1 (hpk.trans hlast.symm)
      omega
    have hf₁ : Follows p₁ p₁[k] p₁[k + 1] :=
      ⟨k, List.getElem?_eq_getElem hk₁', List.getElem?_eq_getElem hk₁⟩
    have hf₂ : Follows p₂ p₁[k] p₂[k + 1] :=
      ⟨k, hvk ▸ List.getElem?_eq_getElem hk₂', List.getElem?_eq_getElem hk₂⟩
    exact follows_eq_of_same_dir hW hp₁ hp₂ hsame hmem hne hf₁ hf₂

private noncomputable def exactOneDirEquivHamPath {N M : ℕ} {D : List Diamond.Detour}
    (hW : ExactOneWF N M D) :
    {dir : Fin N → Bool // IsExactOneDir N M D dir} ≃
      {p : List ℕ //
        (exactOneGraph N M D).IsDirHamPath (Diamond.topNode 0) (Diamond.topNode N) p} where
  toFun := fun ⟨dir, hdir⟩ => ⟨exactOnePath N M D dir, isDirHamPath_exactOnePath hW hdir⟩
  invFun := fun ⟨p, hp⟩ => by
    classical
    exact ⟨fun i => decide (Follows p (Diamond.topNode i.1) (Diamond.rowNode i.1 0)),
      isExactOneDir_of_hamPath hW hp⟩
  left_inv := fun ⟨dir, hdir⟩ => by
    classical
    apply Subtype.ext
    funext i
    simp [follows_topNode_rowNode_exactOnePath hW hdir i]
  right_inv := fun ⟨p, hp⟩ => by
    classical
    apply Subtype.ext
    refine eq_of_same_dir hW (isDirHamPath_exactOnePath hW (isExactOneDir_of_hamPath hW hp)) hp ?_
    intro i hi
    simp [follows_topNode_rowNode_exactOnePath hW (isExactOneDir_of_hamPath hW hp) ⟨i, hi⟩]

/-! #### Exact model count equality for `PositiveOneInExactThreeSATThree` -/

private theorem mem_exactOneDetours {φ : CNF ℕ} {d : Diamond.Detour} :
    d ∈ exactOneDetours φ ↔
      ∃ (j : ℕ) (hj : j < φ.length), ∃ l ∈ φ[j],
        d = ⟨j, (distinctVars φ).idxOf l.1, j, true⟩ := by
  simp only [exactOneDetours, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨c, j⟩, hc, l, hl, rfl⟩
    obtain ⟨hj, hcj⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hc)
    exact ⟨j, hj, l, hcj ▸ hl, rfl⟩
  · rintro ⟨j, hj, l, hl, rfl⟩
    exact ⟨(φ[j], j), List.mem_zipIdx_iff_getElem?.2 (by simp [hj]), l, hl, rfl⟩

private theorem exactOneWF_of_cnf (φ : CNF ℕ) :
    ExactOneWF (distinctVars φ).length φ.length (exactOneDetours φ) where
  clause_lt d hd := by
    obtain ⟨j, hj, _, _, rfl⟩ := mem_exactOneDetours.1 hd
    exact hj
  row_lt d hd := by
    obtain ⟨j, hj, l, hl, rfl⟩ := mem_exactOneDetours.1 hd
    refine List.idxOf_lt_length_iff.2 (mem_distinctVars.2 ?_)
    exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨_, List.getElem_mem hj, hl⟩, rfl⟩
  slot_eq d hd := by
    obtain ⟨j, _, _, _, rfl⟩ := mem_exactOneDetours.1 hd
    rfl
  ltr d hd := by
    obtain ⟨j, _, _, _, rfl⟩ := mem_exactOneDetours.1 hd
    rfl

private theorem exactOne_evalOne_iff {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (σ : ℕ → Bool) :
    φ.evalOne σ = true ↔
      IsExactOneDir (distinctVars φ).length φ.length (exactOneDetours φ)
        (fun i : Fin (distinctVars φ).length => σ (distinctVars φ)[i.1]) := by
  obtain ⟨hexact, hpos, _⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).1 hsyn
  have hpos' := (OneSAT.positiveCheck_iff φ).1 hpos
  have hndV := nodup_distinctVars φ
  rw [CNF.evalOne_eq_true_iff]
  constructor
  · intro hσ j hj
    have hc := hσ φ[j] (List.getElem_mem hj)
    have hndc : (φ[j].map Prod.fst).Nodup := (hexact φ[j] (List.getElem_mem hj)).2
    have hcount : φ[j].countP (Literal.eval σ) = 1 := by
      simpa [Clause.evalOne] using hc
    have hfilt : (φ[j].filter (Literal.eval σ)).length = 1 := by
      rw [← List.countP_eq_length_filter]; exact hcount
    obtain ⟨l, hfl⟩ := List.length_eq_one_iff.1 hfilt
    have hlmem : l ∈ φ[j] ∧ Literal.eval σ l = true := by
      have : l ∈ φ[j].filter (Literal.eval σ) := by rw [hfl]; simp
      exact List.mem_filter.1 this
    have hlpos : l.2 = true := hpos' φ[j] (List.getElem_mem hj) l hlmem.1
    have hσl : σ l.1 = true := by simpa [Literal.eval, hlpos] using hlmem.2
    have hlv : l.1 ∈ distinctVars φ := mem_distinctVars.2
      (List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨_, List.getElem_mem hj, hlmem.1⟩, rfl⟩)
    have hidx : (distinctVars φ).idxOf l.1 < (distinctVars φ).length :=
      List.idxOf_lt_length_iff.2 hlv
    refine ⟨⟨(distinctVars φ).idxOf l.1, hidx⟩,
      ⟨mem_exactOneDetours.2 ⟨j, hj, l, hlmem.1, rfl⟩,
        by dsimp only; rw [List.getElem_idxOf hidx]; exact hσl⟩, ?_⟩
    rintro ⟨i, hi⟩ ⟨hdi, hσi⟩
    obtain ⟨j', hj', l', hl', hdeq⟩ := mem_exactOneDetours.1 hdi
    have hjj' : j = j' := congrArg Diamond.Detour.clause hdeq
    subst hjj'
    have hri : i = (distinctVars φ).idxOf l'.1 := congrArg Diamond.Detour.row hdeq
    have hl'v : l'.1 ∈ distinctVars φ := mem_distinctVars.2
      (List.mem_map.2 ⟨l', List.mem_flatten.2 ⟨_, List.getElem_mem hj, hl'⟩, rfl⟩)
    have hidx' : (distinctVars φ).idxOf l'.1 < (distinctVars φ).length :=
      List.idxOf_lt_length_iff.2 hl'v
    have hveq : (distinctVars φ)[i] = l'.1 := by
      simp only [hri, List.getElem_idxOf hidx']
    have hl'pos : l'.2 = true := hpos' φ[j] (List.getElem_mem hj) l' hl'
    have heval' : Literal.eval σ l' = true := by
      simp only [Literal.eval, hl'pos, beq_true, ← hveq]; exact hσi
    have hmemf : l' ∈ φ[j].filter (Literal.eval σ) := List.mem_filter.2 ⟨hl', heval'⟩
    rw [hfl, List.mem_singleton] at hmemf
    subst hmemf
    exact Fin.ext hri
  · intro hdir c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨⟨i₀, hi₀⟩, ⟨hd₀, hσ₀⟩, huniq⟩ := hdir j hj
    have hndc : (φ[j].map Prod.fst).Nodup := (hexact φ[j] (List.getElem_mem hj)).2
    obtain ⟨j', hj', l₀, hl₀, hdeq₀⟩ := mem_exactOneDetours.1 hd₀
    have hjj' : j = j' := congrArg Diamond.Detour.clause hdeq₀
    subst hjj'
    have hi₀eq : i₀ = (distinctVars φ).idxOf l₀.1 := congrArg Diamond.Detour.row hdeq₀
    have hl₀v : l₀.1 ∈ distinctVars φ := mem_distinctVars.2
      (List.mem_map.2 ⟨l₀, List.mem_flatten.2 ⟨_, List.getElem_mem hj, hl₀⟩, rfl⟩)
    have hσl₀ : σ l₀.1 = true := by
      have := hσ₀
      simp only [hi₀eq, List.getElem_idxOf (List.idxOf_lt_length_iff.2 hl₀v)] at this
      exact this
    have hl₀pos : l₀.2 = true := hpos' φ[j] (List.getElem_mem hj) l₀ hl₀
    have hcount_eq : ∀ l ∈ φ[j], Literal.eval σ l = true → l = l₀ := by
      intro l hl hev
      have hlpos : l.2 = true := hpos' φ[j] (List.getElem_mem hj) l hl
      have hσl : σ l.1 = true := by simpa [Literal.eval, hlpos] using hev
      have hlv : l.1 ∈ distinctVars φ := mem_distinctVars.2
        (List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨_, List.getElem_mem hj, hl⟩, rfl⟩)
      have hidx : (distinctVars φ).idxOf l.1 < (distinctVars φ).length :=
        List.idxOf_lt_length_iff.2 hlv
      have hdet : (⟨j, (distinctVars φ).idxOf l.1, j, true⟩ : Diamond.Detour) ∈
          exactOneDetours φ := mem_exactOneDetours.2 ⟨j, hj, l, hl, rfl⟩
      have hfin := huniq ⟨(distinctVars φ).idxOf l.1, hidx⟩
        ⟨hdet, by dsimp only; rw [List.getElem_idxOf hidx]; exact hσl⟩
      have hidx_eq : (distinctVars φ).idxOf l.1 = (distinctVars φ).idxOf l₀.1 :=
        (congrArg Fin.val hfin).trans hi₀eq
      have hfst : l.1 = l₀.1 := (List.idxOf_inj hlv).1 hidx_eq
      exact Prod.ext hfst (hlpos.trans hl₀pos.symm)
    have hnd_lit : φ[j].Nodup := List.Nodup.of_map Prod.fst hndc
    have hfilt_eq : φ[j].filter (Literal.eval σ) = [l₀] := by
      have hndf : (φ[j].filter (Literal.eval σ)).Nodup := hnd_lit.filter _
      have hmemf : ∀ l, l ∈ φ[j].filter (Literal.eval σ) ↔ l ∈ [l₀] := by
        intro l
        simp only [List.mem_filter, List.mem_singleton]
        exact ⟨fun ⟨hl, hev⟩ => hcount_eq l hl hev,
          fun heq => heq ▸ ⟨hl₀, by simp [Literal.eval, hl₀pos, hσl₀]⟩⟩
      exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hndf (List.nodup_singleton _)).2
        hmemf)
    simp only [Clause.evalOne, beq_iff_eq, List.countP_eq_length_filter, hfilt_eq,
      List.length_singleton]

/-- Exact count preservation for `toExactOneDirHamPath`. -/
theorem sharpDirHamPath_toExactOneDirHamPath (φ : CNF ℕ) :
    SharpDirHamPath (toExactOneDirHamPath φ) = SharpPositiveOneInExactThreeSATThree φ := by
  classical
  unfold toExactOneDirHamPath SharpPositiveOneInExactThreeSATThree
  split_ifs with hsyn
  · change SharpDirHamPath _ = φ.oneModelCount
    set V := distinctVars φ
    set D := exactOneDetours φ
    have hW := exactOneWF_of_cnf φ
    have hcount : φ.oneModelCount =
        (Finset.univ.filter (IsExactOneDir V.length φ.length D)).card := by
      refine CNF.oneModelCount_eq_card_filter
        (fun σ (i : Fin V.length) => σ V[i.1]) (IsExactOneDir V.length φ.length D) ?_ ?_
      · intro σ τ _ _
        constructor
        · intro h v hv
          have hv' : v ∈ V := mem_distinctVars.2 hv
          have hidx := List.idxOf_lt_length_iff.2 hv'
          have := congrFun h ⟨V.idxOf v, hidx⟩
          simpa [List.getElem_idxOf hidx] using this
        · intro h
          funext i
          exact h V[i.1] (mem_distinctVars.1 (List.getElem_mem i.2))
      · intro dir
        constructor
        · intro hdir
          refine ⟨fun v => if h : v ∈ V then dir ⟨V.idxOf v, List.idxOf_lt_length_iff.2 h⟩
              else false, ?_, ?_⟩
          · rw [exactOne_evalOne_iff hsyn]
            have hfun : (fun i : Fin V.length =>
                if h : V[i.1] ∈ V then dir ⟨V.idxOf V[i.1], List.idxOf_lt_length_iff.2 h⟩
                else false) = dir := by
              funext i
              have hmem := List.getElem_mem i.2
              simp only [hmem, ↓reduceDIte]
              congr 1
              exact Fin.ext ((nodup_distinctVars φ).idxOf_getElem i.1 i.2)
            rwa [hfun]
          · funext i
            have hmem := List.getElem_mem i.2
            simp only [hmem, ↓reduceDIte]
            congr 1
            exact Fin.ext ((nodup_distinctVars φ).idxOf_getElem i.1 i.2)
        · rintro ⟨σ, hσ, rfl⟩
          exact (exactOne_evalOne_iff hsyn σ).1 hσ
    rw [hcount, SharpDirHamPath, ← Nat.card_congr (exactOneDirEquivHamPath hW),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · exact sharpDirHamPath_noDirHamPathInstance

/-- `#Positive1in3SAT-3` reduces parsimoniously to `#DirHamPath`. -/
theorem parsimoniousReducible_PositiveOneInExactThreeSATThree_DirHamPath :
    ParsimoniousReducible encCNF encPathInstance
      SharpPositiveOneInExactThreeSATThree SharpDirHamPath :=
  ⟨toExactOneDirHamPath, computableInPolyTime_toExactOneDirHamPath,
    fun φ => (sharpDirHamPath_toExactOneDirHamPath φ).symm⟩

/-- `#DirHamPath` is parsimoniously `#P`-hard. -/
theorem sharpDirHamPath_sharpPHard : SharpPHard encPathInstance SharpDirHamPath :=
  sharpPositiveOneInExactThreeSATThree_sharpPHard.trans
    parsimoniousReducible_PositiveOneInExactThreeSATThree_DirHamPath

end Papers.arxiv_2104_06696

end
