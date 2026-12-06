module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_37.Algorithm
public import Papers.lipics_icalp_2021_37.RandomMinor
import Papers.lipics_icalp_2021_37.ThresholdMinors
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional NP-Hardness and Dichotomy of Boolean Ordered PCSPs

This module formalizes Section 4.2 (Definitions 19–20, Conjecture 21, Theorem 22) and the main
dichotomy theorem (Theorem 1) of Brakensiek, Guruswami, and Sandeep (ICALP 2021).

* **Definitions 19–20 & Conjecture 21**: Label Cover (`Cslib.Complexity.GapLabelCover`),
  Rich 2-to-1 Label Cover instances (`IsRichTwoToOne`, `GapRichTwoToOne`), and the Rich 2-to-1
  Conjecture with Perfect Completeness (`RichTwoToOneConjecture`).
* **Long-Code Reduction (`richTwoToOneToPCSP`)**: An explicit polynomial-time Karp reduction from
  `GapRichTwoToOne S ε` to `PCSP(Γ)` for any finite Boolean Ordered PCSP template `Γ`.
* **Theorem 22 (`theorem22_hardness`)**: Assuming `RichTwoToOneConjecture`, if every polymorphism
  of a finite Boolean Ordered PCSP template `Γ` has a coordinate of Shapley value at least `λ > 0`,
  then `PCSP(Γ)` is NP-hard (`PromiseProblem.NPHard`).
* **Theorem 1 (`theorem1_dichotomy`, `theorem1_dichotomy_or`)**: Assuming `RichTwoToOneConjecture`,
  every finite Boolean Ordered PCSP is either in `PromiseP` (precisely when it admits polymorphisms
  of arbitrarily small maximum Shapley value, equivalently threshold polymorphisms of arbitrarily
  large arities) or `PromiseProblem.NPHard`.
-/

namespace Papers.lipics_icalp_2021_37

open Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open Finset

public section

/-! ### Definitions 19–20 & Conjecture 21: Rich 2-to-1 Label Cover -/

/-- A Label Cover instance `g : Graph (Fin (2 * S) → Fin S)` is a **rich 2-to-1 instance**
(Definition 20) if:
1. Every edge constraint `d.constraint` is a 2-to-1 function `Fin (2 * S) → Fin S`;
2. For every left vertex `u : ℕ`, the multiset of edge constraints incident on `u` is uniformly
   distributed over `twoToOneFinset S` (every 2-to-1 function occurs with equal multiplicity). -/
@[expose] def IsRichTwoToOne {S : ℕ} (g : Graph (Fin (2 * S) → Fin S)) : Prop :=
  (∀ d ∈ g.edges, IsTwoToOne d.constraint) ∧
  ∀ u : ℕ, ∀ π₁ ∈ twoToOneFinset S, ∀ π₂ ∈ twoToOneFinset S,
    (g.edges.filter fun d => decide (d.src = u ∧ d.constraint = π₁)).length =
    (g.edges.filter fun d => decide (d.src = u ∧ d.constraint = π₂)).length

/-- The gap promise problem for Rich 2-to-1 Label Cover with perfect completeness `1` and soundness
`s` on alphabet sizes `(2 * S, S)`. -/
@[expose] noncomputable def GapRichTwoToOne (S : ℕ) (s : ℝ) :
    PromiseProblem (Graph (Fin (2 * S) → Fin S)) :=
  (GapLabelCover (Fin (2 * S)) (Fin S) 1 s).restrict {g | IsRichTwoToOne g}

/-- **Conjecture 21 (Rich 2-to-1 Conjecture with Perfect Completeness, Braverman--Khot--Minzer):**
For every `0 < ε < 1`, there exists `S > 0` such that `GapRichTwoToOne S ε` is NP-hard under the
standard constraint-graph encoding `Graph.encoding (encPi (encFinEnum (Fin S)))`. -/
@[expose] def RichTwoToOneConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ S : ℕ, 0 < S ∧
    PromiseProblem.NPHard (Graph.encoding (encPi (encFinEnum (Fin S))))
      (GapRichTwoToOne S ε)

/-! ### Executable Bit-Vector Enumeration and Long-Code Indexing -/

/-- Encode a Boolean vector `x : Fin k → Bool` as a natural number `< 2 ^ k` via binary digits. -/
@[expose] def bitsToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, x => (if x 0 then 1 else 0) + 2 * bitsToNat (fun i => x i.succ)

private lemma bitsToNat_lt : ∀ {k : ℕ} (x : Fin k → Bool), bitsToNat x < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, x => by
    have ih := bitsToNat_lt (fun i : Fin k => x i.succ)
    simp only [bitsToNat, pow_succ]
    cases x 0 <;> simp <;> omega

private lemma testBit_bitsToNat : ∀ {k : ℕ} (x : Fin k → Bool) (i : Fin k),
    (bitsToNat x).testBit i.1 = x i
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [bitsToNat, Fin.val_zero]
      cases h0 : x 0
      · simp
      · simp
    · intro j
      have ih := testBit_bitsToNat (fun t : Fin k => x t.succ) j
      simp only [bitsToNat, Fin.val_succ, Nat.testBit_succ]
      cases h0 : x 0
      · simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using ih
      · have hdiv : (1 + 2 * bitsToNat (fun t : Fin k => x t.succ)) / 2 =
            bitsToNat (fun t : Fin k => x t.succ) := by omega
        simpa [hdiv] using ih

/-- Enumerate all Boolean vectors `Fin k → Bool`. -/
@[expose] def allBitVecs : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (allBitVecs k).flatMap fun x => [Fin.cons false x, Fin.cons true x]

private lemma mem_allBitVecs : ∀ {k : ℕ} (x : Fin k → Bool), x ∈ allBitVecs k
  | 0, x => by
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [allBitVecs, hx]
  | k + 1, x => by
    rw [allBitVecs, List.mem_flatMap]
    refine ⟨fun i => x i.succ, mem_allBitVecs _, ?_⟩
    have hx : x = Fin.cons (x 0) (fun i => x i.succ) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    cases h0 : x 0
    · rw [h0] at hx; exact List.mem_cons.2 (Or.inl hx)
    · rw [h0] at hx; exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl hx)))

/-- Enumerate all Boolean matrices `Fin a → Fin k → Bool`. -/
@[expose] def allBoolMatrices : (a k : ℕ) → List (Fin a → Fin k → Bool)
  | 0, _ => [Fin.elim0]
  | a + 1, k =>
    (allBoolMatrices a k).flatMap fun M => (allBitVecs k).map fun row => Fin.cons row M

private lemma mem_allBoolMatrices : ∀ {a k : ℕ} (M : Fin a → Fin k → Bool),
    M ∈ allBoolMatrices a k
  | 0, _, M => by
    have hM : M = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [allBoolMatrices, hM]
  | a + 1, k, M => by
    rw [allBoolMatrices, List.mem_flatMap]
    refine ⟨fun i => M i.succ, mem_allBoolMatrices _, List.mem_map.2 ⟨M 0, mem_allBitVecs _, ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Variable index for the left Long-Code table entry `(u, idx)` (even natural numbers). -/
@[expose] def lcLeftVar (S u idx : ℕ) : ℕ :=
  2 * (u * 2 ^ (2 * S) + idx)

/-- Variable index for the right Long-Code table entry `(v, idx)` (odd natural numbers). -/
@[expose] def lcRightVar (S v idx : ℕ) : ℕ :=
  2 * (v * 2 ^ S + idx) + 1

/-- Fixed list of polymorphism constraint templates `(r, [bitsToNat (M 0), ...])` for a left
vertex's Long-Code table of dimension `2 * S`. -/
@[expose] def leftPolyTemplates {Rel : Type} (rels : List Rel) (Γ : BooleanPCSPTemplate Rel)
    (S : ℕ) : List (Rel × List ℕ) :=
  rels.flatMap fun r =>
    ((allBoolMatrices (Γ.arity r) (2 * S)).filter fun M =>
      (List.finRange (2 * S)).all fun j => Γ.semA r (List.ofFn fun i => M i j)).map fun M =>
        (r, List.ofFn fun i => bitsToNat (M i))

/-- Edge consistency index pairs `(bitsToNat y, bitsToNat (y ∘ π))` for a projection
`π : Fin (2 * S) → Fin S`. -/
@[expose] def edgeOrderTemplates (S : ℕ) (π : Fin (2 * S) → Fin S) : List (ℕ × ℕ) :=
  (allBitVecs S).map fun y => (bitsToNat y, bitsToNat (y ∘ π))

/-- Constraints emitted by the Long-Code reduction for a single Label Cover edge `d`. -/
@[expose] def edgeToPCSP {Rel : Type} (rels : List Rel) (Γ : BooleanPCSPTemplate Rel)
    (rOrd : Rel) (S : ℕ) (d : Edge (Fin (2 * S) → Fin S)) : CSP Rel ℕ :=
  let leftCs : CSP Rel ℕ := (leftPolyTemplates rels Γ S).map fun tpl =>
    ⟨tpl.1, tpl.2.map fun idx => lcLeftVar S d.src idx⟩
  let orderCs : CSP Rel ℕ := (edgeOrderTemplates S d.constraint).flatMap fun p =>
    [⟨rOrd, [lcRightVar S d.dst p.1, lcLeftVar S d.src p.2]⟩,
     ⟨rOrd, [lcLeftVar S d.src p.2, lcRightVar S d.dst p.1]⟩]
  leftCs ++ orderCs

/-- **Long-Code reduction from Rich 2-to-1 Label Cover to `PCSP(Γ)`** (Theorem 22).
Given an enumeration `rels` of all relation symbols, a Boolean Ordered template `Γ` with order
relation `rOrd`, and alphabet size `S`, maps each Label Cover graph `g` to a `CSP Rel ℕ`
instance. -/
@[expose] def richTwoToOneToPCSP {Rel : Type} (rels : List Rel) (Γ : BooleanPCSPTemplate Rel)
    (rOrd : Rel) (S : ℕ) (g : Graph (Fin (2 * S) → Fin S)) : CSP Rel ℕ :=
  g.edges.flatMap (edgeToPCSP rels Γ rOrd S)

/-! ### Polynomial-Time Computability of the Long-Code Reduction -/

private lemma lcLeftVar_polyTime (S : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => lcLeftVar S p.1 p.2)
      (encPair encUnary encNat) encNat := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.fst encUnary encNat)
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encNat) encNat :=
    .snd encUnary encNat
  exact ComputableInPolyTime.binary_mul' (.const 2)
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' h1 (.const (2 ^ (2 * S)))) h2)

private lemma lcRightVar_polyTime (S : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => lcRightVar S p.1 p.2)
      (encPair encUnary encNat) encNat := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.fst encUnary encNat)
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encNat) encNat :=
    .snd encUnary encNat
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (.const 2)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' h1 (.const (2 ^ S))) h2))
    (.const 1)

private lemma edgeLeft_polyTime {Rel C : Type} (encRel : Rel ↪ List Bool) (encC : C ↪ List Bool)
    (tpls : List (Rel × List ℕ)) (S : ℕ) :
    ComputableInPolyTime
      (fun d : Edge C =>
        tpls.map fun tpl =>
          (⟨tpl.1, tpl.2.map fun idx => lcLeftVar S d.src idx⟩ : Constraint Rel ℕ))
      (Edge.encoding encC) (encCSP encRel encNat) := by
  let encE := Edge.encoding encC
  let encTpl := encPair encRel (encList encNat)
  have hsrc : ComputableInPolyTime (fun d : Edge C => d.src) encE encUnary :=
    Edge.isPolyTime_src .id'
  have hScope : ComputableInPolyTime
      (fun p : Edge C × (Rel × List ℕ) =>
        p.2.2.map fun idx => lcLeftVar S p.1.src idx)
      (encPair encE encTpl) (encList encNat) := by
    have hxs : ComputableInPolyTime
        (fun p : Edge C × (Rel × List ℕ) => p.2.2)
        (encPair encE encTpl) (encList encNat) :=
      (ComputableInPolyTime.snd encRel (encList encNat)).comp (ComputableInPolyTime.snd encE encTpl)
    have hstep : ComputableInPolyTime
        (fun q : (Edge C × (Rel × List ℕ)) × ℕ =>
          lcLeftVar S q.1.1.src q.2)
        (encPair (encPair encE encTpl) encNat) encNat :=
      (lcLeftVar_polyTime S).comp
        ((hsrc.comp ((ComputableInPolyTime.fst encE encTpl).comp
          (ComputableInPolyTime.fst (encPair encE encTpl) encNat))).prod
          (ComputableInPolyTime.snd (encPair encE encTpl) encNat))
    exact ComputableInPolyTime.mapWithInput hxs hstep
  have hLeftElem : ComputableInPolyTime
      (fun p : Edge C × (Rel × List ℕ) =>
        (⟨p.2.1, p.2.2.map fun idx => lcLeftVar S p.1.src idx⟩ : Constraint Rel ℕ))
      (encPair encE encTpl) (encConstraint encRel encNat) :=
    encConstraint_mk_polyTime
      ((ComputableInPolyTime.fst encRel (encList encNat)).comp
        (ComputableInPolyTime.snd encE encTpl)) hScope
  exact ComputableInPolyTime.mapWithInput (.const tpls) hLeftElem

private lemma polyTime_pairList {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x => [f x, g x]) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp
    (hf.prod ((ComputableInPolyTime.cons encB).comp (hg.prod (.const []))))

private lemma edgeOrderPair_polyTime {Rel C : Type} (encRel : Rel ↪ List Bool)
    (encC : C ↪ List Bool) (rOrd : Rel) (S : ℕ) :
    ComputableInPolyTime
      (fun q : Edge C × (ℕ × ℕ) =>
        ([⟨rOrd, [lcRightVar S q.1.dst q.2.1, lcLeftVar S q.1.src q.2.2]⟩,
          ⟨rOrd, [lcLeftVar S q.1.src q.2.2, lcRightVar S q.1.dst q.2.1]⟩] : CSP Rel ℕ))
      (encPair (Edge.encoding encC) (encPair encNat encNat))
      (encCSP encRel encNat) := by
  let encE := Edge.encoding encC
  let encIn := encPair encE (encPair encNat encNat)
  have hsrc : ComputableInPolyTime (fun d : Edge C => d.src) encE encUnary :=
    Edge.isPolyTime_src .id'
  have hdst : ComputableInPolyTime (fun d : Edge C => d.dst) encE encUnary :=
    Edge.isPolyTime_dst .id'
  have hRVar : ComputableInPolyTime
      (fun q : Edge C × (ℕ × ℕ) => lcRightVar S q.1.dst q.2.1)
      encIn encNat :=
    (lcRightVar_polyTime S).comp
      ((hdst.comp (ComputableInPolyTime.fst encE (encPair encNat encNat))).prod
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encE (encPair encNat encNat))))
  have hLVar : ComputableInPolyTime
      (fun q : Edge C × (ℕ × ℕ) => lcLeftVar S q.1.src q.2.2)
      encIn encNat :=
    (lcLeftVar_polyTime S).comp
      ((hsrc.comp (ComputableInPolyTime.fst encE (encPair encNat encNat))).prod
        ((ComputableInPolyTime.snd encNat encNat).comp
          (ComputableInPolyTime.snd encE (encPair encNat encNat))))
  have hC1 : ComputableInPolyTime
      (fun q : Edge C × (ℕ × ℕ) =>
        (⟨rOrd, [lcRightVar S q.1.dst q.2.1, lcLeftVar S q.1.src q.2.2]⟩ : Constraint Rel ℕ))
      encIn (encConstraint encRel encNat) :=
    encConstraint_mk_polyTime (.const rOrd) (polyTime_pairList hRVar hLVar)
  have hC2 : ComputableInPolyTime
      (fun q : Edge C × (ℕ × ℕ) =>
        (⟨rOrd, [lcLeftVar S q.1.src q.2.2, lcRightVar S q.1.dst q.2.1]⟩ : Constraint Rel ℕ))
      encIn (encConstraint encRel encNat) :=
    encConstraint_mk_polyTime (.const rOrd) (polyTime_pairList hLVar hRVar)
  exact polyTime_pairList hC1 hC2

private lemma edgeOrder_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) (rOrd : Rel) (S : ℕ) :
    ComputableInPolyTime
      (fun d : Edge (Fin (2 * S) → Fin S) =>
        (edgeOrderTemplates S d.constraint).flatMap fun p =>
          ([⟨rOrd, [lcRightVar S d.dst p.1, lcLeftVar S d.src p.2]⟩,
            ⟨rOrd, [lcLeftVar S d.src p.2, lcRightVar S d.dst p.1]⟩] : CSP Rel ℕ))
      (Edge.encoding (encPi (Index := Fin (2 * S)) (encFinEnum (Fin S))))
      (encCSP encRel encNat) := by
  let encC := encPi (Index := Fin (2 * S)) (encFinEnum (Fin S))
  let encE := Edge.encoding encC
  have hcon : ComputableInPolyTime (fun d : Edge (Fin (2 * S) → Fin S) => d.constraint)
      encE encC :=
    Edge.isPolyTime_constraint .id'
  have hOrdTpls : ComputableInPolyTime
      (fun d : Edge (Fin (2 * S) → Fin S) => edgeOrderTemplates S d.constraint)
      encE (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.of_finite (edgeOrderTemplates S)).comp hcon
  exact ComputableInPolyTime.flatMapWithInput hOrdTpls (edgeOrderPair_polyTime encRel encC rOrd S)

private lemma edgeToPCSP_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) (rels : List Rel)
    (Γ : BooleanPCSPTemplate Rel) (rOrd : Rel) (S : ℕ) :
    ComputableInPolyTime (edgeToPCSP rels Γ rOrd S)
      (Edge.encoding (encPi (Index := Fin (2 * S)) (encFinEnum (Fin S))))
      (encCSP encRel encNat) :=
  ComputableInPolyTime.listAppend'
    (edgeLeft_polyTime encRel (encPi (Index := Fin (2 * S)) (encFinEnum (Fin S)))
      (leftPolyTemplates rels Γ S) S)
    (edgeOrder_polyTime encRel rOrd S)

/-- The Long-Code reduction `richTwoToOneToPCSP` is computable in deterministic polynomial time. -/
theorem richTwoToOneToPCSP_computableInPolyTime {Rel : Type} (encRel : Rel ↪ List Bool)
    (rels : List Rel) (Γ : BooleanPCSPTemplate Rel) (rOrd : Rel) (S : ℕ) :
    ComputableInPolyTime (richTwoToOneToPCSP rels Γ rOrd S)
      (Graph.encoding (encPi (encFinEnum (Fin S)))) (encCSP encRel encNat) := by
  let encG := Graph.encoding (encPi (Index := Fin (2 * S)) (encFinEnum (Fin S)))
  let encE := Edge.encoding (encPi (Index := Fin (2 * S)) (encFinEnum (Fin S)))
  have hedges : ComputableInPolyTime (fun g : Graph (Fin (2 * S) → Fin S) => g.edges)
      encG (encList encE) :=
    Graph.isPolyTime_edges .id'
  exact ComputableInPolyTime.flatMapWithInput hedges
    ((edgeToPCSP_polyTime encRel rels Γ rOrd S).comp (.snd encG encE))

/-! ### Well-Formedness and Completeness of the Long-Code Reduction -/

private lemma richTwoToOneToPCSP_wellFormed {Rel : Type} (rels : List Rel)
    (Γ : BooleanPCSPTemplate Rel) {rOrd : Rel} (hrOrd : Γ.arity rOrd = 2)
    (S : ℕ) (g : Graph (Fin (2 * S) → Fin S)) :
    (richTwoToOneToPCSP rels Γ rOrd S g).WellFormed Γ.arity := by
  intro c hc
  simp only [richTwoToOneToPCSP, edgeToPCSP, List.mem_flatMap, List.mem_append, List.mem_map] at hc
  obtain ⟨d, _, hcs⟩ := hc
  rcases hcs with ⟨tpl, htpl, rfl⟩ | ⟨p, _, hp⟩
  · simp only [leftPolyTemplates, List.mem_flatMap, List.mem_map, List.mem_filter] at htpl
    obtain ⟨r, _, M, _, rfl⟩ := htpl
    simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [hrOrd]

private lemma richTwoToOneToPCSP_complete {Rel : Type} (rels : List Rel)
    (Γ : BooleanPCSPTemplate Rel) {rOrd : Rel} (hrOrd : Γ.arity rOrd = 2)
    (hOrdA : ∀ a b : Bool, Γ.semA rOrd [a, b] = true ↔ a ≤ b)
    (S : ℕ) {g : Graph (Fin (2 * S) → Fin S)}
    (hSat : (g.toGraph projectionEval).Satisfiable) :
    (richTwoToOneToPCSP rels Γ rOrd S g).WellFormed Γ.arity ∧
      (richTwoToOneToPCSP rels Γ rOrd S g).Satisfiable Γ.semA := by
  refine ⟨richTwoToOneToPCSP_wellFormed rels Γ hrOrd S g, ?_⟩
  rw [satisfiable_toGraph_projectionEval_iff] at hSat
  obtain ⟨ℓ, rLab, hℓr⟩ := hSat
  let σ : ℕ → Bool := fun w =>
    if w % 2 = 0 then
      ((w / 2) % 2 ^ (2 * S)).testBit (ℓ ((w / 2) / 2 ^ (2 * S))).1
    else
      ((w / 2) % 2 ^ S).testBit (rLab ((w / 2) / 2 ^ S)).1
  have hσ_left : ∀ (u : ℕ) (x : Fin (2 * S) → Bool),
      σ (lcLeftVar S u (bitsToNat x)) = x (ℓ u) := by
    intro u x
    have hlt := bitsToNat_lt x
    have hpos : 0 < 2 ^ (2 * S) := by positivity
    have hmod2 : lcLeftVar S u (bitsToNat x) % 2 = 0 := by
      unfold lcLeftVar; omega
    have hdiv2 : lcLeftVar S u (bitsToNat x) / 2 = u * 2 ^ (2 * S) + bitsToNat x := by
      unfold lcLeftVar; omega
    have hmodP : (u * 2 ^ (2 * S) + bitsToNat x) % 2 ^ (2 * S) = bitsToNat x := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdivP : (u * 2 ^ (2 * S) + bitsToNat x) / 2 ^ (2 * S) = u := by
      rw [mul_comm u, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
    simp only [σ, hmod2, ↓reduceIte, hdiv2, hmodP, hdivP]
    exact testBit_bitsToNat x (ℓ u)
  have hσ_right : ∀ (v : ℕ) (y : Fin S → Bool),
      σ (lcRightVar S v (bitsToNat y)) = y (rLab v) := by
    intro v y
    have hlt := bitsToNat_lt y
    have hpos : 0 < 2 ^ S := by positivity
    have hmod2 : lcRightVar S v (bitsToNat y) % 2 ≠ 0 := by
      unfold lcRightVar; omega
    have hdiv2 : lcRightVar S v (bitsToNat y) / 2 = v * 2 ^ S + bitsToNat y := by
      unfold lcRightVar; omega
    have hmodP : (v * 2 ^ S + bitsToNat y) % 2 ^ S = bitsToNat y := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdivP : (v * 2 ^ S + bitsToNat y) / 2 ^ S = v := by
      rw [mul_comm v, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
    simp only [σ, hmod2, ↓reduceIte, hdiv2, hmodP, hdivP]
    exact testBit_bitsToNat y (rLab v)
  refine ⟨σ, ?_⟩
  simp only [CSP.eval, List.all_eq_true]
  intro c hc
  simp only [richTwoToOneToPCSP, edgeToPCSP, List.mem_flatMap, List.mem_append, List.mem_map] at hc
  obtain ⟨d, hd_mem, hcs⟩ := hc
  rcases hcs with ⟨tpl, htpl, rfl⟩ | ⟨p, hp_mem, hc_eq⟩
  · simp only [leftPolyTemplates, List.mem_flatMap, List.mem_map, List.mem_filter] at htpl
    obtain ⟨r, _, M, ⟨_, hM_all⟩, rfl⟩ := htpl
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hM_all
    simp only [Constraint.eval, Function.comp_def, List.map_ofFn]
    have hlist : (List.ofFn fun i : Fin (Γ.arity r) => σ (lcLeftVar S d.src (bitsToNat (M i)))) =
        List.ofFn fun i : Fin (Γ.arity r) => M i (ℓ d.src) := by
      congr 1; funext i; exact hσ_left d.src (M i)
    rw [hlist]
    exact hM_all (ℓ d.src)
  · simp only [edgeOrderTemplates, List.mem_map] at hp_mem
    obtain ⟨y, _, rfl⟩ := hp_mem
    have hed := hℓr d hd_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_eq
    rcases hc_eq with rfl | rfl
    · simp only [Constraint.eval, List.map_cons, List.map_nil, hσ_right, hσ_left,
        Function.comp_apply, hed, hOrdA, le_rfl]
    · simp only [Constraint.eval, List.map_cons, List.map_nil, hσ_right, hσ_left,
        Function.comp_apply, hed, hOrdA, le_rfl]

/-! ### Soundness of the Long-Code Reduction -/

/-- Averaging over constant right-labelings shows every nonempty Label Cover instance with right
alphabet `Fin S` has value at least `1 / S`. -/
private lemma inv_le_one_sub_unsatVal_of_nonempty {S : ℕ} (hS : 0 < S)
    {g : Graph (Fin (2 * S) → Fin S)} (hne : g.edges ≠ []) :
    1 / (S : ℝ) ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  classical
  let G := g.toGraph projectionEval
  let τ : Fin S → ℕ → Fin (2 * S) × Fin S := fun c _ => (⟨0, by omega⟩, c)
  have hm_pos : (0 : ℝ) < (g.edges.length : ℝ) := by
    exact_mod_cast List.length_pos_iff.2 hne
  have hsum_sat : ∑ c : Fin S, (1 - G.unsatFrac (τ c)) = 1 := by
    have hunsat : ∀ c : Fin S, 1 - G.unsatFrac (τ c) =
        (∑ i : Fin g.edges.length,
          if (g.edges.get i).constraint ⟨0, by omega⟩ = c then (1 : ℝ) else 0) /
          (g.edges.length : ℝ) := by
      intro c
      unfold G ConstraintGraph.unsatFrac ConstraintGraph.unsatEdges
      have hcardE : (Fintype.card (Fin g.edges.length) : ℝ) = (g.edges.length : ℝ) := by simp
      simp only [hcardE]
      have hpart : (∑ i : Fin g.edges.length,
            if (g.edges.get i).constraint ⟨0, by omega⟩ = c then (1 : ℝ) else 0) +
          ((Finset.univ.filter fun i : Fin g.edges.length =>
            ¬ (g.toGraph projectionEval).Satisfies (τ c) i).card : ℝ) =
          (g.edges.length : ℝ) := by
        have h1 : (∑ i : Fin g.edges.length,
            if (g.edges.get i).constraint ⟨0, by omega⟩ = c then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun i : Fin g.edges.length =>
              (g.toGraph projectionEval).Satisfies (τ c) i).card : ℝ) := by
          rw [Finset.sum_boole]
          congr 2
          ext i
          simp [satisfies_toGraph_projectionEval_iff, τ]
        rw [h1, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
        simp
      have hne0 : (g.edges.length : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hsub : (g.edges.length : ℝ) -
          ((Finset.univ.filter fun i : Fin g.edges.length =>
            ¬ (g.toGraph projectionEval).Satisfies (τ c) i).card : ℝ) =
          ∑ i : Fin g.edges.length,
            if (g.edges.get i).constraint ⟨0, by omega⟩ = c then (1 : ℝ) else 0 := by linarith
      rw [one_sub_div hne0, hsub]
    simp_rw [hunsat]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ i : Fin g.edges.length,
        (∑ c : Fin S, if (g.edges.get i).constraint ⟨0, by omega⟩ = c then (1 : ℝ) else 0) = 1 :=
      fun i => by simp
    simp_rw [hinner]
    simp [ne_of_gt hm_pos]
  have hle_sum : (1 : ℝ) ≤ ∑ _c : Fin S, (1 - G.unsatVal) := by
    calc (1 : ℝ) = ∑ c : Fin S, (1 - G.unsatFrac (τ c)) := hsum_sat.symm
      _ ≤ ∑ _c : Fin S, (1 - G.unsatVal) :=
          Finset.sum_le_sum fun c _ => sub_le_sub_left (G.unsatVal_le (τ c)) 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_sum
  rw [div_le_iff₀ (Nat.cast_pos.2 hS)]
  linarith

/-- Conjugated version of Lemma 18 for an arbitrary coordinate `i₀ : Fin (2 * S)`. -/
private lemma lemma18_any_coord {S : ℕ} (hS : 0 < S) {f : (Fin (2 * S) → Bool) → Bool}
    (hf : Monotone f) {i₀ : Fin (2 * S)} {lam : ℝ}
    (hPhi : lam ≤ shapleyValue f i₀) (hlam : 1 / (S : ℝ) ≤ lam) :
    lam / 4 * ((twoToOneFinset S).card : ℝ) ≤
      ∑ π ∈ twoToOneFinset S, shapleyValue (minorOf f π) (π i₀) := by
  let z0 : Fin (2 * S) := ⟨0, by omega⟩
  let τ : Equiv.Perm (Fin (2 * S)) := Equiv.swap z0 i₀
  let f' : (Fin (2 * S) → Bool) → Bool := fun x => f (x ∘ τ)
  have hf'_mono : Monotone f' := fun x y hxy => hf fun j => hxy (τ j)
  have hf'_Phi : lam ≤ shapleyValue f' z0 := by
    have hperm := shapleyValue_comp_perm f τ z0
    have hsymm : τ.symm z0 = i₀ := by simp [τ]
    rw [hsymm] at hperm
    simpa [f', hperm] using hPhi
  have h18 := lemma18_random_two_to_one hS hf'_mono hf'_Phi hlam
  have hcard_pos : (0 : ℝ) < ((twoToOneFinset S).card : ℝ) := by
    have hmem : canonicalTwoToOne S ∈ twoToOneFinset S :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, isTwoToOne_canonicalTwoToOne S⟩
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  have hmul : lam / 4 * ((twoToOneFinset S).card : ℝ) ≤
      ∑ π ∈ twoToOneFinset S, shapleyValue (minorOf f' π) (π z0) :=
    (le_div_iff₀ hcard_pos).1 h18
  refine hmul.trans_eq ?_
  refine Finset.sum_bij (fun π _ => π ∘ τ) ?_ ?_ ?_ ?_
  · intro π hπ
    have h2 : IsTwoToOne π := (Finset.mem_filter.1 hπ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩
    have hbij : (Finset.univ.filter fun a : Fin (2 * S) => (π ∘ τ) a = j).card =
        (Finset.univ.filter fun b : Fin (2 * S) => π b = j).card := by
      refine Finset.card_bij (fun a _ => τ a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ha ⊢
        exact ha
      · intro a₁ _ a₂ _ hEq; exact τ.injective hEq
      · intro b hb
        refine ⟨τ.symm b, ?_, τ.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Equiv.apply_symm_apply] at hb ⊢
        exact hb
    rw [hbij]
    exact h2 j
  · intro π₁ _ π₂ _ hEq
    funext a
    have := congrFun hEq (τ.symm a)
    simpa using this
  · intro π hπ
    refine ⟨π ∘ τ.symm, ?_, by funext a; simp⟩
    have h2 : IsTwoToOne π := (Finset.mem_filter.1 hπ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩
    have hbij : (Finset.univ.filter fun a : Fin (2 * S) => (π ∘ τ.symm) a = j).card =
        (Finset.univ.filter fun b : Fin (2 * S) => π b = j).card := by
      refine Finset.card_bij (fun a _ => τ.symm a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ha ⊢
        exact ha
      · intro a₁ _ a₂ _ hEq; exact τ.symm.injective hEq
      · intro b hb
        refine ⟨τ b, ?_, τ.symm_apply_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Equiv.symm_apply_apply] at hb ⊢
        exact hb
    rw [hbij]
    exact h2 j
  · intro π _
    have hmin : minorOf f' π = minorOf f (π ∘ τ) := by
      funext x; rfl
    have hval : (π ∘ τ) i₀ = π z0 := by simp [τ]
    rw [hmin, hval]

/-- Probabilistic rounding over independent right-vertex distributions: for any finite set `R` of
right vertices and probability distributions `p v` on `Fin S`, the expected number of edges
`(i, c_i)` satisfied by an independent random assignment `r : ↥R → Fin S` equals
`∑ i, p (v_i) (c_i)`. -/
private lemma exists_right_assignment_ge_sum {S m : ℕ} (R : Finset ℕ)
    (v : Fin m → ↥R) (c : Fin m → Fin S) (p : ℕ → Fin S → ℝ)
    (hp_nn : ∀ u j, 0 ≤ p u j) (hp_sum : ∀ u, ∑ j : Fin S, p u j = 1) :
    ∃ r : ↥R → Fin S,
      ∑ i : Fin m, p (v i).1 (c i) ≤
        ∑ i : Fin m, if r (v i) = c i then (1 : ℝ) else 0 := by
  let W : (↥R → Fin S) → ℝ := fun r => ∏ u : ↥R, p u.1 (r u)
  have hW_nn : ∀ r, 0 ≤ W r := fun r => Finset.prod_nonneg fun u _ => hp_nn u.1 (r u)
  have hW_sum : ∑ r : ↥R → Fin S, W r = 1 := by
    have hps := Fintype.prod_sum (fun (u : ↥R) (j : Fin S) => p u.1 j)
    rw [← hps]
    exact Finset.prod_eq_one fun u _ => hp_sum u.1
  have hmargin : ∀ (u₀ : ↥R) (c₀ : Fin S),
      ∑ r : ↥R → Fin S, W r * (if r u₀ = c₀ then (1 : ℝ) else 0) = p u₀.1 c₀ := by
    intro u₀ c₀
    let q : (u : ↥R) → Fin S → ℝ := fun u j =>
      if u = u₀ then (if j = c₀ then p u.1 j else 0) else p u.1 j
    have hprod_eq : ∀ r : ↥R → Fin S,
        W r * (if r u₀ = c₀ then (1 : ℝ) else 0) = ∏ u : ↥R, q u (r u) := by
      intro r
      by_cases hr : r u₀ = c₀
      · simp only [hr, ↓reduceIte, mul_one, W]
        refine Finset.prod_congr rfl fun u _ => ?_
        by_cases hu : u = u₀
        · subst hu; simp [q, hr]
        · simp [q, hu]
      · simp only [hr, ↓reduceIte, mul_zero]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [q, hr])
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum q]
    have hterm : ∀ u : ↥R, ∑ j : Fin S, q u j = if u = u₀ then p u₀.1 c₀ else 1 := by
      intro u
      by_cases hu : u = u₀
      · subst hu; simp [q]
      · simp [q, hu, hp_sum u.1]
    simp_rw [hterm]
    simp
  have hexp : ∑ r : ↥R → Fin S,
      W r * (∑ i : Fin m, if r (v i) = c i then (1 : ℝ) else 0) =
      ∑ i : Fin m, p (v i).1 (c i) := by
    calc _ = ∑ r : ↥R → Fin S, ∑ i : Fin m,
              W r * (if r (v i) = c i then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, ∑ r : ↥R → Fin S,
              W r * (if r (v i) = c i then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ i : Fin m, p (v i).1 (c i) := by
            refine Finset.sum_congr rfl fun i _ => hmargin (v i) (c i)
  by_contra hlt
  push Not at hlt
  have hstrict : ∑ r : ↥R → Fin S,
      W r * (∑ i : Fin m, if r (v i) = c i then (1 : ℝ) else 0) <
      ∑ r : ↥R → Fin S, W r * (∑ i : Fin m, p (v i).1 (c i)) := by
    obtain ⟨r₀, hr₀_pos⟩ : ∃ r₀ : ↥R → Fin S, 0 < W r₀ := by
      by_contra h0
      push Not at h0
      have hzero : ∑ r : ↥R → Fin S, W r = 0 :=
        Finset.sum_eq_zero fun r _ => le_antisymm (h0 r) (hW_nn r)
      linarith
    exact Finset.sum_lt_sum
      (fun r _ => mul_le_mul_of_nonneg_left (le_of_lt (hlt r)) (hW_nn r))
      ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left (hlt r₀) hr₀_pos⟩
  rw [← Finset.sum_mul, hW_sum, one_mul, hexp] at hstrict
  exact lt_irrefl _ hstrict

private lemma richTwoToOneToPCSP_sound {Rel : Type} (rels : List Rel) (hrels : ∀ r : Rel, r ∈ rels)
    (Γ : BooleanPCSPTemplate Rel) (hOrd : Γ.IsOrdered) {rOrd : Rel} (hrOrd : Γ.arity rOrd = 2)
    (hOrdB : ∀ a b : Bool, Γ.semB rOrd [a, b] = true ↔ a ≤ b)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hHigh : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      Γ.IsPolymorphism f → ∃ i : Fin n, lam ≤ shapleyValue f i)
    {S : ℕ} (hS : 0 < S) {ε : ℝ} (hε_le : ε ≤ lam / 8) (hε_lt : ε < 1)
    {g : Graph (Fin (2 * S) → Fin S)} (hNo : g ∈ (GapRichTwoToOne S ε).no) :
    (richTwoToOneToPCSP rels Γ rOrd S g).WellFormed Γ.arity ∧
      ¬ (richTwoToOneToPCSP rels Γ rOrd S g).Satisfiable Γ.semB := by
  classical
  refine ⟨richTwoToOneToPCSP_wellFormed rels Γ hrOrd S g, ?_⟩
  obtain ⟨hgap, hRich⟩ := hNo
  rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hgap
  have hval_le : 1 - (g.toGraph projectionEval).unsatVal ≤ ε := hgap.1
  have hne : g.edges ≠ [] := by
    intro hempty
    have : IsEmpty (Fin g.edges.length) := by simp [hempty]
    have h0 : (g.toGraph projectionEval).unsatVal = 0 :=
      (g.toGraph projectionEval).unsatVal_of_isEmpty
    linarith
  have hm_pos : (0 : ℝ) < (g.edges.length : ℝ) := by
    exact_mod_cast List.length_pos_iff.2 hne
  have hinv_le : 1 / (S : ℝ) ≤ lam := by
    have h1 := inv_le_one_sub_unsatVal_of_nonempty hS hne
    linarith
  intro ⟨σ, hσ⟩
  simp only [CSP.eval, List.all_eq_true] at hσ
  let f : ℕ → (Fin (2 * S) → Bool) → Bool := fun u x => σ (lcLeftVar S u (bitsToNat x))
  let h : ℕ → (Fin S → Bool) → Bool := fun v y => σ (lcRightVar S v (bitsToNat y))
  -- Every left vertex appearing on an edge carries a polymorphism of `Γ`.
  have hf_poly : ∀ d ∈ g.edges, Γ.IsPolymorphism (f d.src) := by
    intro d hd r M hM
    have htpl_mem : (r, List.ofFn fun i => bitsToNat (M i)) ∈ leftPolyTemplates rels Γ S := by
      unfold leftPolyTemplates
      rw [List.mem_flatMap]
      refine ⟨r, hrels r, List.mem_map.2 ⟨M, ?_, rfl⟩⟩
      rw [List.mem_filter]
      refine ⟨mem_allBoolMatrices M, ?_⟩
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      exact hM
    have hc_mem : (⟨r, (List.ofFn fun i => bitsToNat (M i)).map
        (fun idx => lcLeftVar S d.src idx)⟩ : Constraint Rel ℕ) ∈
        richTwoToOneToPCSP rels Γ rOrd S g := by
      unfold richTwoToOneToPCSP edgeToPCSP
      rw [List.mem_flatMap]
      exact ⟨d, hd, List.mem_append_left _ (List.mem_map.2 ⟨_, htpl_mem, rfl⟩)⟩
    have hsat := hσ _ hc_mem
    simpa only [Constraint.eval, List.map_map, Function.comp_def, List.map_ofFn, f] using hsat
  -- Every edge enforces `h d.dst = minorOf (f d.src) d.constraint`.
  have hminor : ∀ d ∈ g.edges, h d.dst = minorOf (f d.src) d.constraint := by
    intro d hd
    funext y
    have hp_mem : (bitsToNat y, bitsToNat (y ∘ d.constraint)) ∈
        edgeOrderTemplates S d.constraint :=
      List.mem_map.2 ⟨y, mem_allBitVecs y, rfl⟩
    have hc1 : (⟨rOrd, [lcRightVar S d.dst (bitsToNat y),
        lcLeftVar S d.src (bitsToNat (y ∘ d.constraint))]⟩ : Constraint Rel ℕ) ∈
        richTwoToOneToPCSP rels Γ rOrd S g := by
      unfold richTwoToOneToPCSP edgeToPCSP
      rw [List.mem_flatMap]
      exact ⟨d, hd, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hp_mem, by simp⟩)⟩
    have hc2 : (⟨rOrd, [lcLeftVar S d.src (bitsToNat (y ∘ d.constraint)),
        lcRightVar S d.dst (bitsToNat y)]⟩ : Constraint Rel ℕ) ∈
        richTwoToOneToPCSP rels Γ rOrd S g := by
      unfold richTwoToOneToPCSP edgeToPCSP
      rw [List.mem_flatMap]
      exact ⟨d, hd, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hp_mem, by simp⟩)⟩
    have h1 := hσ _ hc1
    have h2 := hσ _ hc2
    simp only [Constraint.eval, List.map_cons, List.map_nil, hOrdB] at h1 h2
    exact le_antisymm h1 h2
  -- Pick a high-Shapley coordinate `ℓ u` for each active left vertex `u`.
  let ℓ : ℕ → Fin (2 * S) := fun u =>
    if hu : ∃ d ∈ g.edges, d.src = u then
      Classical.choose (hHigh (2 * S) (f u) (by
        obtain ⟨d, hd, rfl⟩ := hu; exact hf_poly d hd))
    else ⟨0, by omega⟩
  have hℓ_high : ∀ d ∈ g.edges, lam ≤ shapleyValue (f d.src) (ℓ d.src) := by
    intro d hd
    have hu : ∃ e ∈ g.edges, e.src = d.src := ⟨d, hd, rfl⟩
    simp only [ℓ, dite_eq_left hu]
    exact Classical.choose_spec (hHigh (2 * S) (f d.src) (hf_poly d hd))
  -- Right-vertex probability distributions dominating `shapleyValue (h v)`.
  let j0 : Fin S := ⟨0, hS⟩
  let p : ℕ → Fin S → ℝ := fun v j =>
    if _hv : ∃ d ∈ g.edges, d.dst = v then
      shapleyValue (h v) j + (if j = j0 then 1 - ∑ k : Fin S, shapleyValue (h v) k else 0)
    else
      if j = j0 then 1 else 0
  have hh_mono : ∀ d ∈ g.edges, Monotone (h d.dst) := by
    intro d hd
    rw [hminor d hd]
    intro x y hxy
    exact Γ.monotone_of_isPolymorphism hOrd (hf_poly d hd) fun i => hxy (d.constraint i)
  have hp_nn : ∀ v j, 0 ≤ p v j := by
    intro v j
    by_cases hv : ∃ d ∈ g.edges, d.dst = v
    · simp only [p, dite_eq_left hv]
      obtain ⟨d, hd, rfl⟩ := hv
      have hsum_le : ∑ k : Fin S, shapleyValue (h d.dst) k ≤ 1 :=
        sum_shapleyValue_le_one (hh_mono d hd)
      have hsh_nn : 0 ≤ shapleyValue (h d.dst) j := shapleyValue_nonneg _ j
      split_ifs <;> linarith
    · simp only [p, dite_eq_right hv]
      split_ifs <;> norm_num
  have hp_sum : ∀ v, ∑ j : Fin S, p v j = 1 := by
    intro v
    by_cases hv : ∃ d ∈ g.edges, d.dst = v
    · simp only [p, dite_eq_left hv]
      rw [Finset.sum_add_distrib]
      simp
    · simp only [p, dite_eq_right hv]
      simp
  have hp_ge : ∀ d ∈ g.edges, ∀ j : Fin S, shapleyValue (h d.dst) j ≤ p d.dst j := by
    intro d hd j
    have hv : ∃ e ∈ g.edges, e.dst = d.dst := ⟨d, hd, rfl⟩
    simp only [p, dite_eq_left hv]
    have hsum_le : ∑ k : Fin S, shapleyValue (h d.dst) k ≤ 1 :=
      sum_shapleyValue_le_one (hh_mono d hd)
    split_ifs <;> linarith
  -- Lower bound the sum of `p d.dst (d.constraint (ℓ d.src))` over all edges via Lemma 18.
  let U : Finset ℕ := (g.edges.map Edge.src).toFinset
  have hsum_edges : lam / 4 * (g.edges.length : ℝ) ≤
      ∑ i : Fin g.edges.length,
        p (g.edges.get i).dst ((g.edges.get i).constraint (ℓ (g.edges.get i).src)) := by
    have hpart_edge : ∑ i : Fin g.edges.length,
        p (g.edges.get i).dst ((g.edges.get i).constraint (ℓ (g.edges.get i).src)) =
        ∑ u ∈ U, ∑ i ∈ Finset.univ.filter (fun i : Fin g.edges.length => (g.edges.get i).src = u),
          p (g.edges.get i).dst ((g.edges.get i).constraint (ℓ u)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin g.edges.length => (g.edges.get i).src)
        (fun i _ => List.mem_toFinset.2 (List.mem_map.2 ⟨g.edges.get i, List.get_mem _ _, rfl⟩))]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    have hpart_len : (g.edges.length : ℝ) =
        ∑ u ∈ U, ((Finset.univ.filter
          (fun i : Fin g.edges.length => (g.edges.get i).src = u)).card : ℝ) := by
      have hnat : g.edges.length =
          ∑ u ∈ U, (Finset.univ.filter
            (fun i : Fin g.edges.length => (g.edges.get i).src = u)).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun i : Fin g.edges.length => (g.edges.get i).src)
          (s := (Finset.univ : Finset (Fin g.edges.length))) (t := U)
          (fun i _ => List.mem_toFinset.2 (List.mem_map.2 ⟨g.edges.get i, List.get_mem _ _, rfl⟩))
        simpa using hfib
      exact_mod_cast hnat
    rw [hpart_edge, hpart_len, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    obtain ⟨d₀, hd₀_mem, hd₀_src⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
    let Eu := Finset.univ.filter (fun i : Fin g.edges.length => (g.edges.get i).src = u)
    have hdeg_eq : ∀ π₁ ∈ twoToOneFinset S, ∀ π₂ ∈ twoToOneFinset S,
        (Eu.filter fun i => (g.edges.get i).constraint = π₁).card =
        (Eu.filter fun i => (g.edges.get i).constraint = π₂).card := by
      intro π₁ hπ₁ π₂ hπ₂
      have hcard_filter : ∀ π : Fin (2 * S) → Fin S,
          (Eu.filter fun i => (g.edges.get i).constraint = π).card =
          (g.edges.filter fun d => decide (d.src = u ∧ d.constraint = π)).length := by
        intro π
        have hfin_eq : (Eu.filter fun i => (g.edges.get i).constraint = π) =
            ((List.finRange g.edges.length).filter fun i =>
              decide ((g.edges.get i).src = u ∧ (g.edges.get i).constraint = π)).toFinset := by
          ext i; simp [Eu]
        rw [hfin_eq, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        have hmap : g.edges = (List.finRange g.edges.length).map g.edges.get :=
          (List.map_get_finRange g.edges).symm
        conv_rhs => rw [hmap, List.filter_map, List.length_map]
        rfl
      rw [hcard_filter π₁, hcard_filter π₂]
      exact hRich.2 u π₁ hπ₁ π₂ hπ₂
    let π₀ := canonicalTwoToOne S
    have hπ₀_mem : π₀ ∈ twoToOneFinset S :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, isTwoToOne_canonicalTwoToOne S⟩
    let deg : ℕ := (Eu.filter fun i => (g.edges.get i).constraint = π₀).card
    have hEu_card : Eu.card = deg * (twoToOneFinset S).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun i : Fin g.edges.length => (g.edges.get i).constraint)
        (s := Eu) (t := twoToOneFinset S)
        (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hRich.1 _ (List.get_mem _ _)⟩)
      rw [hfib]
      have hconst : ∀ π ∈ twoToOneFinset S,
          (Eu.filter fun i => (g.edges.get i).constraint = π).card = deg :=
        fun π hπ => hdeg_eq π hπ π₀ hπ₀_mem
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hstep1 : ∑ i ∈ Eu,
        shapleyValue (minorOf (f u) (g.edges.get i).constraint) ((g.edges.get i).constraint (ℓ u)) ≤
        ∑ i ∈ Eu, p (g.edges.get i).dst ((g.edges.get i).constraint (ℓ u)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hisrc : (g.edges.get i).src = u := (Finset.mem_filter.1 hi).2
      have hmin := hminor (g.edges.get i) (List.get_mem _ _)
      rw [hisrc] at hmin
      rw [← hmin]
      exact hp_ge (g.edges.get i) (List.get_mem _ _) _
    have hstep2 : ∑ i ∈ Eu,
        shapleyValue (minorOf (f u) (g.edges.get i).constraint) ((g.edges.get i).constraint (ℓ u)) =
        (deg : ℝ) * ∑ π ∈ twoToOneFinset S, shapleyValue (minorOf (f u) π) (π (ℓ u)) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun i : Fin g.edges.length => (g.edges.get i).constraint)
        (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hRich.1 _ (List.get_mem _ _)⟩)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hcongr : ∑ i ∈ Eu.filter (fun i => (g.edges.get i).constraint = π),
          shapleyValue (minorOf (f u) (g.edges.get i).constraint)
            ((g.edges.get i).constraint (ℓ u)) =
          ∑ _i ∈ Eu.filter (fun i => (g.edges.get i).constraint = π),
            shapleyValue (minorOf (f u) π) (π (ℓ u)) :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
      rw [hcongr, Finset.sum_const, hdeg_eq π hπ π₀ hπ₀_mem, nsmul_eq_mul]
    have hf_mono_u : Monotone (f u) := by
      rw [← hd₀_src]
      exact Γ.monotone_of_isPolymorphism hOrd (hf_poly d₀ hd₀_mem)
    have hPhi_u : lam ≤ shapleyValue (f u) (ℓ u) := by
      rw [← hd₀_src]
      exact hℓ_high d₀ hd₀_mem
    have h18 := lemma18_any_coord hS hf_mono_u hPhi_u hinv_le
    calc lam / 4 * (Eu.card : ℝ)
        = (deg : ℝ) * (lam / 4 * ((twoToOneFinset S).card : ℝ)) := by
          rw [hEu_card]; push_cast; ring
      _ ≤ (deg : ℝ) * ∑ π ∈ twoToOneFinset S, shapleyValue (minorOf (f u) π) (π (ℓ u)) :=
          mul_le_mul_of_nonneg_left h18 (Nat.cast_nonneg deg)
      _ = ∑ i ∈ Eu, shapleyValue (minorOf (f u) (g.edges.get i).constraint)
            ((g.edges.get i).constraint (ℓ u)) := hstep2.symm
      _ ≤ ∑ i ∈ Eu, p (g.edges.get i).dst ((g.edges.get i).constraint (ℓ u)) := hstep1
  -- Extract a deterministic right labeling `r₀` via the probabilistic method.
  let R : Finset ℕ := (g.edges.map Edge.dst).toFinset
  let vEdge : Fin g.edges.length → ↥R := fun i =>
    ⟨(g.edges.get i).dst,
      List.mem_toFinset.2 (List.mem_map.2 ⟨g.edges.get i, List.get_mem _ _, rfl⟩)⟩
  let cEdge : Fin g.edges.length → Fin S := fun i =>
    (g.edges.get i).constraint (ℓ (g.edges.get i).src)
  obtain ⟨r₀, hr₀⟩ := exists_right_assignment_ge_sum R vEdge cEdge p hp_nn hp_sum
  let rFull : ℕ → Fin S := fun v => if hv : v ∈ R then r₀ ⟨v, hv⟩ else j0
  let τ : ℕ → Fin (2 * S) × Fin S := fun v => (ℓ v, rFull v)
  have hsat_ge : lam / 4 * (g.edges.length : ℝ) ≤
      ((Finset.univ.filter fun i : Fin g.edges.length =>
        (g.toGraph projectionEval).Satisfies τ i).card : ℝ) := by
    have hcard_eq : ((Finset.univ.filter fun i : Fin g.edges.length =>
        (g.toGraph projectionEval).Satisfies τ i).card : ℝ) =
        ∑ i : Fin g.edges.length, if r₀ (vEdge i) = cEdge i then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      congr 2
      ext i
      have hmem : (g.edges.get i).dst ∈ R := (vEdge i).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        satisfies_toGraph_projectionEval_iff, τ, rFull, dite_eq_left hmem, vEdge, cEdge]
      exact eq_comm
    rw [hcard_eq]
    exact hsum_edges.trans hr₀
  have hunsat_le : (g.toGraph projectionEval).unsatFrac τ ≤ 1 - lam / 4 := by
    unfold ConstraintGraph.unsatFrac ConstraintGraph.unsatEdges
    have hcardE : (Fintype.card (Fin g.edges.length) : ℝ) = (g.edges.length : ℝ) := by simp
    simp only [hcardE]
    have hpart : ((Finset.univ.filter fun i : Fin g.edges.length =>
          (g.toGraph projectionEval).Satisfies τ i).card : ℝ) +
        ((Finset.univ.filter fun i : Fin g.edges.length =>
          ¬ (g.toGraph projectionEval).Satisfies τ i).card : ℝ) = (g.edges.length : ℝ) := by
      rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
      simp
    rw [div_le_iff₀ hm_pos]
    linarith
  have hval_ge : lam / 4 ≤ 1 - (g.toGraph projectionEval).unsatVal := by
    have hle := (g.toGraph projectionEval).unsatVal_le τ
    linarith
  linarith

/-! ### Theorem 22 and Theorem 1 -/

/-- **Theorem 22** (Brakensiek--Guruswami--Sandeep, ICALP 2021):
Assuming the Rich 2-to-1 Conjecture (`RichTwoToOneConjecture`), if `Γ` is a finite Boolean Ordered
PCSP template such that every polymorphism of `Γ` has a coordinate of Shapley value at least
`λ > 0`, then `PCSP(Γ)` is NP-hard (`PromiseProblem.NPHard`). -/
theorem theorem22_hardness {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    {Γ : BooleanPCSPTemplate Rel} (hOrd : Γ.IsOrdered)
    (hConj : RichTwoToOneConjecture)
    {lam : ℝ} (hlam : 0 < lam)
    (hHigh : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      Γ.IsPolymorphism f → ∃ i : Fin n, lam ≤ shapleyValue f i) :
    PromiseProblem.NPHard (encCSP encRel encNat) Γ.problem := by
  let _ : Fintype Rel := Fintype.ofFinite Rel
  obtain ⟨rOrd, hrOrd, hOrdA, hOrdB⟩ := hOrd
  let ε : ℝ := min (lam / 8) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_lt : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ lam / 8 := min_le_left _ _
  obtain ⟨S, hS, hHard⟩ := hConj ε hε_pos hε_lt
  have : Nonempty (Fin (2 * S) × Fin S) := ⟨(⟨0, by omega⟩, ⟨0, hS⟩)⟩
  let rels : List Rel := Finset.univ.toList
  have hrels : ∀ r : Rel, r ∈ rels := fun r => Finset.mem_toList.2 (Finset.mem_univ r)
  refine hHard.trans ⟨richTwoToOneToPCSP rels Γ rOrd S,
    richTwoToOneToPCSP_computableInPolyTime encRel rels Γ rOrd S, ?_, ?_⟩
  · intro g hg
    obtain ⟨hgap, _⟩ := hg
    rw [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hgap
    have h0 : (g.toGraph projectionEval).unsatVal = 0 :=
      le_antisymm (by linarith) (g.toGraph projectionEval).unsatVal_nonneg
    rw [ConstraintGraph.unsatVal_eq_zero_iff] at h0
    exact richTwoToOneToPCSP_complete rels Γ hrOrd hOrdA S h0
  · intro g hg
    exact richTwoToOneToPCSP_sound rels hrels Γ ⟨rOrd, hrOrd, hOrdA, hOrdB⟩ hrOrd hOrdB
      hlam hHigh hS hε_le hε_lt hg

/-- **Theorem 1 (Conditional Dichotomy of Boolean Ordered Promise CSPs)**
(Brakensiek--Guruswami--Sandeep, ICALP 2021):
Assuming the Rich 2-to-1 Conjecture (`RichTwoToOneConjecture`), every finite Boolean Ordered PCSP
template `Γ` falls into exactly one of two mutually exclusive structural cases:
1. For every `ε > 0`, `Γ` has a polymorphism whose maximum Shapley value is at most `ε`
   (equivalently, `Γ` has threshold polymorphisms of arbitrarily large arities), in which case
   `PCSP(Γ)` is solvable in deterministic polynomial time (`PromiseP`);
2. There exists `λ > 0` such that every polymorphism of `Γ` has a coordinate of Shapley value at
   least `λ`, in which case `PCSP(Γ)` is NP-hard (`PromiseProblem.NPHard`). -/
theorem theorem1_dichotomy {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    {Γ : BooleanPCSPTemplate Rel} (hOrd : Γ.IsOrdered)
    (hConj : RichTwoToOneConjecture) :
    ((∀ ε > 0, ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
        Γ.IsPolymorphism f ∧ ∀ i : Fin n, shapleyValue f i ≤ ε) ∧
      (∀ L₀ : ℕ, ∃ L τ : ℕ, L₀ ≤ L ∧ τ ≤ L + 1 ∧ Γ.IsPolymorphism (thresholdFn L τ)) ∧
      Γ.problem ∈ PromiseP (encCSP encRel encNat)) ∨
    ((∃ lam > 0, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
        Γ.IsPolymorphism f → ∃ i : Fin n, lam ≤ shapleyValue f i) ∧
      PromiseProblem.NPHard (encCSP encRel encNat) Γ.problem) := by
  by_cases hLow : ∀ ε > 0, ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      Γ.IsPolymorphism f ∧ ∀ i : Fin n, shapleyValue f i ≤ ε
  · exact Or.inl ⟨hLow, (lowShapley_iff_threshold_polymorphisms hOrd).1 hLow,
      theorem14_algorithm encRel hOrd hLow⟩
  · push Not at hLow
    obtain ⟨lam, hlam, hHigh⟩ := hLow
    have hHigh' : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
        Γ.IsPolymorphism f → ∃ i : Fin n, lam ≤ shapleyValue f i := by
      intro n f hf
      obtain ⟨i, hi⟩ := hHigh n f hf
      exact ⟨i, le_of_lt hi⟩
    exact Or.inr ⟨⟨lam, hlam, hHigh'⟩, theorem22_hardness encRel hOrd hConj hlam hHigh'⟩

/-- Complexity dichotomy corollary of Theorem 1: assuming the Rich 2-to-1 Conjecture, every finite
Boolean Ordered PCSP is either in `PromiseP` or `PromiseProblem.NPHard`. -/
theorem theorem1_dichotomy_or {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    {Γ : BooleanPCSPTemplate Rel} (hOrd : Γ.IsOrdered)
    (hConj : RichTwoToOneConjecture) :
    Γ.problem ∈ PromiseP (encCSP encRel encNat) ∨
      PromiseProblem.NPHard (encCSP encRel encNat) Γ.problem := by
  rcases theorem1_dichotomy encRel hOrd hConj with ⟨_, _, hP⟩ | ⟨_, hNP⟩
  · exact Or.inl hP
  · exact Or.inr hNP

end

end Papers.lipics_icalp_2021_37
