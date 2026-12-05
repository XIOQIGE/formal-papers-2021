module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Peñaloza, "An Upper Bound for
   Provenance in ELHr", arXiv:2108.12774, https://arxiv.org/abs/2108.12774. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12774.ComplexityEncodings
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Theorem 4: Commutative $\mathcal{ELH}^r$ Provenance Is in `NP`

This module proves **Theorem 4** (`main.tex:1159-1161`) of `arXiv:2108.12774`: deciding whether
$\mathcal{T} \models (A_0 \sqsubseteq B_0, m)$ in the commutative Trio provenance semiring belongs
to `Cslib.Complexity.NP`, for both normalized TBoxes (`thm_commProvenanceNorm_mem_NP`) and
arbitrary annotated $\mathcal{ELH}^r$ TBoxes (`thm_commProvenance_mem_NP`).

Following Section 5 (`main.tex:1145-1161`), the NP witness is a duplicate-free ordering
$\sigma = \sigma_1, \dots, \sigma_k$ of the provenance variables in $m$. Given $\sigma$, a
polynomial-time monotonic fixpoint computation (`commReach`) computes the exact product
reachability between the Table 1 WTA `elhrWTA T A₀ B₀` and the $(k + 1)$-state ordering NFA
`orderNFA σ` of Equation (1), deciding whether `elhrWTA T A₀ B₀` derives a word $w$ with
`firstOcc w = σ`.

## Main definitions

* `commReach`: polynomial-time least-fixpoint reachability table for `elhrWTA × orderNFA`.
* `commCheck`: polynomial-time NP witness verifier checking that `σ` is a valid ordering of `m`
  and `((A₀ ⊑ B₀), (0, σ.length)) ∈ commReach`.

## Main results

* `commCheck_eq_true_iff`: soundness and completeness of `commCheck` relative to `elhrWTA` and
  `orderNFA`.
* `computableInPolyTime_commCheck`: native multi-tape Turing-machine polynomial-time certificate.
* `thm_commProvenanceNorm_mem_NP`: `CommProvenanceNorm ∈ Cslib.Complexity.NP encNormProvQuery`.
* `thm_commProvenance_mem_NP`: **Theorem 4**: `CommProvenance ∈ Cslib.Complexity.NP encProvQuery`.
-/

public section

namespace Papers.arxiv_2108_12774

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Dynamic-Programming Item Encoding and Constructors -/

/-- Parameter tuple `((T, (A₀, B₀)), σ)` for the commutative WTA × `orderNFA` product DP. -/
abbrev CommDPPar := (NormTBox × (ℕ × ℕ)) × List ℕ

/-- Binary encoding of `CommDPPar`. -/
abbrev encCommDPPar : CommDPPar ↪ List Bool :=
  encPair (encPair encNormTBox (encPair encNat encNat)) (encList encNat)

/-- Flat item `(((tag, x), y), (i, j))` representing an internal `CommState` (`tag ∈ {0,1,2,3}`)
paired with a state transition `(i, j)` of `orderNFA σ`. -/
abbrev CommDPItem := ((ℕ × OptConcept) × OptConcept) × (ℕ × ℕ)

/-- Binary encoding of `CommDPItem` (tags and NFA indices in unary; names in binary). -/
abbrev encCommDPItem : CommDPItem ↪ List Bool :=
  encPair (encPair (encPair encUnary (encOption encNat)) (encOption encNat))
    (encPair encUnary encUnary)

/-- Constructor for a flat commutative DP item `(((tag, x), y), (i, j))`. -/
@[expose] def mkCommItem (tag : ℕ) (x y : OptConcept) (i j : ℕ) : CommDPItem :=
  (((tag, x), y), (i, j))

@[fun_prop]
private theorem computableInPolyTime_mkCommItem {γ : Type} {encIn : γ ↪ List Bool}
    (tag : ℕ) {x y : γ → OptConcept} {i j : γ → ℕ}
    (hx : ComputableInPolyTime x encIn (encOption encNat))
    (hy : ComputableInPolyTime y encIn (encOption encNat))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => mkCommItem tag (x a) (y a) (i a) (j a)) encIn encCommDPItem := by
  unfold mkCommItem encCommDPItem
  fun_prop

/-- Flat state code `((tag, x), y)` for internal `CommState`s (`tag ∈ {0, 1, 2, 3}`). -/
abbrev CommStateCode := (ℕ × OptConcept) × OptConcept

/-- Binary encoding of `CommStateCode`. -/
abbrev encCommStateCode : CommStateCode ↪ List Bool :=
  encPair (encPair encUnary (encOption encNat)) (encOption encNat)

/-- Internal state list of `elhrWTA T A₀ B₀`. -/
@[expose] def commStates (par : CommDPPar) : List CommStateCode :=
  let T := par.1.1; let A₀ := par.1.2.1; let B₀ := par.1.2.2
  let opts := optConceptsList T A₀ B₀; let cs := conceptsList T A₀ B₀; let rs := rolesList T
  (opts.flatMap fun x => opts.map fun y => ((0, x), y)) ++
  (opts.flatMap fun x => rs.map fun r => ((1, x), some r)) ++
  (rs.flatMap fun r => rs.map fun s => ((2, some r), some s)) ++
  (rs.flatMap fun r => cs.map fun a => ((3, some r), some a))

/-- Polynomial-size universe list of all internal `(CommState, i, j)` product items. -/
@[expose] def commUniverse (par : CommDPPar) : List CommDPItem :=
  let idx := List.range (par.2.length + 1)
  (commStates par).flatMap fun q => idx.flatMap fun i => idx.map fun j => (q, (i, j))

/-- Base exit-weight reachability for an internal `CommState` item in `elhrWTA × orderNFA`. -/
@[expose] def commBase (par : CommDPPar) (item : CommDPItem) : Bool :=
  let T := par.1.1
  let σ := par.2
  let tag := item.1.1.1
  let x := item.1.1.2
  let y := item.1.2
  let i := item.2.1
  let j := item.2.2
  let taut := (tag == 0 || tag == 2) && (x == y) && (i == j)
  let direct := T.any fun p =>
    let c := p.1.toCode
    let ok :=
      if tag == 0 then c.1.1 == 0 && c.1.2 == x && some c.2.2 == y
      else if tag == 1 then c.1.1 == 3 && c.1.2 == x && some c.2.2 == y
      else if tag == 2 then c.1.1 == 4 && c.1.2 == x && some c.2.2 == y
      else c.1.1 == 5 && c.1.2 == x && some c.2.2 == y
    ok && orderStepAnn σ p.2 i j
  taut || direct

/-- One-step Table 1 rule closure for `tag = 0` (`subConcept x y`). -/
@[expose] def commRuleSubC (par : CommDPPar) (S : List CommDPItem)
    (x y : OptConcept) (i j : ℕ) : Bool :=
  let T := par.1.1
  let A₀ := par.1.2.1
  let B₀ := par.1.2.2
  let σ := par.2
  let opts := optConceptsList T A₀ B₀
  let cs := conceptsList T A₀ B₀
  let rs := rolesList T
  let idx := List.range (σ.length + 1)
  let r4 := opts.any fun b => idx.any fun m =>
    S.contains (mkCommItem 0 x b i m) && S.contains (mkCommItem 0 b y m j)
  let r6 := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 1 && some c.2.2 == y &&
      idx.any fun m₁ => idx.any fun m₂ =>
        S.contains (mkCommItem 0 x c.1.2 i m₁) &&
        S.contains (mkCommItem 0 x c.2.1 m₁ m₂) &&
        orderStepAnn σ p.2 m₂ j
  let r8l := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 1 && c.1.2 == x && some c.2.2 == y &&
      idx.any fun m =>
        orderStepAnn σ p.2 i m && S.contains (mkCommItem 0 none c.2.1 m j)
  let r8r := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 1 && c.2.1 == x && some c.2.2 == y &&
      idx.any fun m =>
        orderStepAnn σ p.2 i m && S.contains (mkCommItem 0 none c.1.2 m j)
  let r9 := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 2 && some c.2.2 == y &&
      rs.any fun s => cs.any fun b =>
        idx.any fun m₁ => idx.any fun m₂ => idx.any fun m₃ => idx.any fun m₄ =>
          S.contains (mkCommItem 1 x (some s) i m₁) &&
          S.contains (mkCommItem 3 (some s) (some b) m₁ m₂) &&
          S.contains (mkCommItem 0 (some b) c.2.1 m₂ m₃) &&
          S.contains (mkCommItem 2 (some s) c.1.2 m₃ m₄) &&
          orderStepAnn σ p.2 m₄ j
  let r10 := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 2 && some c.2.2 == y &&
      idx.any fun m₁ => idx.any fun m₂ =>
        S.contains (mkCommItem 1 x c.1.2 i m₁) &&
        S.contains (mkCommItem 0 none c.2.1 m₁ m₂) &&
        orderStepAnn σ p.2 m₂ j
  r4 || r6 || r8l || r8r || r9 || r10

/-- One-step Table 1 rule closure for `tag = 1, 2, 3` (`subExists`, `roleSub`, `ranSub`). -/
@[expose] def commRuleOther (par : CommDPPar) (S : List CommDPItem)
    (tag : ℕ) (x y : OptConcept) (i j : ℕ) : Bool :=
  let T := par.1.1
  let A₀ := par.1.2.1
  let B₀ := par.1.2.2
  let σ := par.2
  let opts := optConceptsList T A₀ B₀
  let cs := conceptsList T A₀ B₀
  let rs := rolesList T
  let idx := List.range (σ.length + 1)
  if tag == 1 then
    (rs.any fun r => idx.any fun m =>
      S.contains (mkCommItem 1 x (some r) i m) && S.contains (mkCommItem 2 (some r) y m j)) ||
    (opts.any fun b => idx.any fun m =>
      S.contains (mkCommItem 0 x b i m) && S.contains (mkCommItem 1 b y m j))
  else if tag == 2 then
    rs.any fun r₂ => idx.any fun m =>
      S.contains (mkCommItem 2 x (some r₂) i m) && S.contains (mkCommItem 2 (some r₂) y m j)
  else
    (rs.any fun s => idx.any fun m =>
      S.contains (mkCommItem 2 x (some s) i m) && S.contains (mkCommItem 3 (some s) y m j)) ||
    (T.any fun p =>
      let c := p.1.toCode
      c.1.1 == 1 && some c.2.2 == y &&
        cs.any fun b₁ => cs.any fun b₂ =>
          idx.any fun m₁ => idx.any fun m₂ => idx.any fun m₃ => idx.any fun m₄ =>
            S.contains (mkCommItem 3 x (some b₁) i m₁) &&
            S.contains (mkCommItem 3 x (some b₂) m₁ m₂) &&
            S.contains (mkCommItem 0 (some b₁) c.1.2 m₂ m₃) &&
            S.contains (mkCommItem 0 (some b₂) c.2.1 m₃ m₄) &&
            orderStepAnn σ p.2 m₄ j)

/-- Combined one-step derivation predicate on `CommDPItem`. -/
@[expose] def commDerived (par : CommDPPar) (S : List CommDPItem) (item : CommDPItem) : Bool :=
  S.contains item || commBase par item ||
    if item.1.1.1 == 0 then
      commRuleSubC par S item.1.1.2 item.1.2 item.2.1 item.2.2
    else
      commRuleOther par S item.1.1.1 item.1.1.2 item.1.2 item.2.1 item.2.2

/-- One monotonic fixpoint pass filtering `commUniverse par`. -/
@[expose] def commStep (par : CommDPPar) (S : List CommDPItem) : List CommDPItem :=
  (commUniverse par).filter fun item => commDerived par S item

/-- Iterated reachability list after `n` passes. -/
@[expose] def commReachFrom (par : CommDPPar) (n : ℕ) : List CommDPItem :=
  (commStep par)^[n] []

/-- Least fixpoint of `commStep par`. -/
@[expose] def commReach (par : CommDPPar) : List CommDPItem :=
  commReachFrom par ((commUniverse par).length + 1)

/-- Polynomial-time NP witness check for `CommProvenanceNorm`: verifies that `σ` is a
duplicate-free ordering of the variables of `q.2.2` and that `elhrWTA` derives a word accepted by
`orderNFA σ`. -/
@[expose] def commCheck (p : NormProvQuery × List ℕ) : Bool :=
  let q := p.1
  let σ := p.2
  σ.all (fun x => σ.count x == 1) &&
  σ.all (fun x => q.2.2.contains x) &&
  q.2.2.all (fun x => σ.contains x) &&
  (commReach ((q.1, q.2.1), σ)).contains
    (mkCommItem 0 (some q.2.1.1) (some q.2.1.2) 0 σ.length)

/-! ### Fixpoint Stabilization of `commReach` -/

private theorem commReachFrom_sublist (par : CommDPPar) (n : ℕ) :
    List.Sublist (commReachFrom par n) (commUniverse par) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ k =>
    simp only [commReachFrom, Function.iterate_succ_apply', commStep]
    exact List.filter_sublist

private theorem commReachFrom_subset_succ (par : CommDPPar) (n : ℕ) :
    commReachFrom par n ⊆ commReachFrom par (n + 1) := by
  intro item hmem
  rw [commReachFrom, Function.iterate_succ_apply', commStep, List.mem_filter]
  refine ⟨(commReachFrom_sublist par n).subset hmem, ?_⟩
  simp only [commDerived, Bool.or_eq_true, List.contains_iff_mem]
  exact Or.inl (Or.inl hmem)

private theorem commDerived_congr (par : CommDPPar) {S₁ S₂ : List CommDPItem}
    (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) (item : CommDPItem) :
    commDerived par S₁ item = commDerived par S₂ item := by
  have hc : ∀ x, S₁.contains x = S₂.contains x := fun x => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h x
  simp only [commDerived, commRuleSubC, commRuleOther, hc]

private theorem commStep_congr (par : CommDPPar) {S₁ S₂ : List CommDPItem}
    (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : commStep par S₁ = commStep par S₂ := by
  simp only [commStep]
  exact List.filter_congr fun item _ => commDerived_congr par h item

private theorem commReach_fixed (par : CommDPPar) :
    commStep par (commReach par) = commReach par := by
  let s (n : ℕ) := (commReachFrom par n).toFinset
  have hincl (n : ℕ) : s n ⊆ s (n + 1) := fun x hx =>
    List.mem_toFinset.mpr (commReachFrom_subset_succ par n (List.mem_toFinset.mp hx))
  have hmono : Monotone fun n => (s n).card :=
    monotone_nat_of_le_succ fun n => Finset.card_le_card (hincl n)
  have hbound (n : ℕ) : (s n).card ≤ (commUniverse par).length := by
    have hsub : s n ⊆ (commUniverse par).toFinset := fun x hx =>
      List.mem_toFinset.mpr ((commReachFrom_sublist par n).subset (List.mem_toFinset.mp hx))
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  have hnext (n : ℕ) (heq : (s n).card = (s (n + 1)).card) :
      commReachFrom par (n + 1) = commReachFrom par (n + 2) := by
    have hs : s n = s (n + 1) := Finset.eq_of_subset_of_card_le (hincl n) heq.ge
    have hm : ∀ x, x ∈ commReachFrom par n ↔ x ∈ commReachFrom par (n + 1) := fun x => by
      simpa only [s, List.mem_toFinset] using Finset.ext_iff.mp hs x
    simpa only [commReachFrom, Function.iterate_succ_apply'] using commStep_congr par hm
  have hstab (n : ℕ) (heq : (s n).card = (s (n + 1)).card) :
      (s (n + 1)).card = (s (n + 2)).card := by
    simp only [s, hnext n heq]
  have hc := Nat.stabilises_of_monotone hmono hbound hstab
    (n := (commUniverse par).length + 1) (by omega)
  simpa only [commReach, commReachFrom, Function.iterate_succ_apply'] using
    (hnext (commUniverse par).length hc.symm).symm

/-! ### Semantics: Exact Equivalence of `commReach` with `elhrWTA × orderNFA` -/

/-- Encode an internal `CommState` into its flat `((tag, x), y)` representation. -/
private def encodeCommState {T : NormTBox} {A₀ B₀ : ℕ} :
    CommState (conceptsOf T A₀ B₀) (rolesOf T) → Option ((ℕ × OptConcept) × OptConcept)
  | .subConcept x y => some ((0, optSubToConcept x), optSubToConcept y)
  | .subExists x r => some ((1, optSubToConcept x), some r.val)
  | .roleSub r s => some ((2, some r.val), some s.val)
  | .ranSub r a => some ((3, some r.val), some a.val)
  | _ => none

private theorem mem_commUniverse_of_encode {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)} {qc : (ℕ × OptConcept) × OptConcept}
    (hq : encodeCommState q = some qc) (i j : Fin (σ.length + 1)) :
    (qc, (i.val, j.val)) ∈ commUniverse ((T, (A₀, B₀)), σ) := by
  have hmem_idx : ∀ k : Fin (σ.length + 1), k.val ∈ List.range (σ.length + 1) := fun k =>
    List.mem_range.mpr k.isLt
  have hmem_opt : ∀ X : Option (conceptsOf T A₀ B₀),
      optSubToConcept X ∈ optConceptsList T A₀ B₀ := fun X => by
    cases X with
    | none => simp
    | some A =>
      exact some_mem_optConceptsList_of_mem ((mem_conceptsList_iff T A₀ B₀ A.val).mpr A.property)
  simp only [commUniverse, commStates, List.mem_flatMap, List.mem_map, List.mem_append]
  refine ⟨qc, ?_, i.val, hmem_idx i, j.val, hmem_idx j, rfl⟩
  cases q with
  | subConcept x y =>
    injection hq with hq'; subst hq'
    left; left; left
    exact ⟨optSubToConcept x, hmem_opt x, optSubToConcept y, hmem_opt y, rfl⟩
  | subExists x r =>
    injection hq with hq'; subst hq'
    left; left; right
    exact ⟨optSubToConcept x, hmem_opt x, r.val, (mem_rolesList_iff T r.val).mpr r.property, rfl⟩
  | roleSub r s =>
    injection hq with hq'; subst hq'
    left; right
    exact ⟨r.val, (mem_rolesList_iff T r.val).mpr r.property, s.val,
      (mem_rolesList_iff T s.val).mpr s.property, rfl⟩
  | ranSub r a =>
    injection hq with hq'; subst hq'
    right
    exact ⟨r.val, (mem_rolesList_iff T r.val).mpr r.property, a.val,
      (mem_conceptsList_iff T A₀ B₀ a.val).mpr a.property, rfl⟩
  | box => cases hq
  | andSub _ _ _ => cases hq
  | existsSub _ _ _ => cases hq

/-- Semantic meaning of an item `(((tag, x), y), (i, j))` in `elhrWTA × orderNFA`. -/
private def CommItemValid (T : NormTBox) (A₀ B₀ : ℕ) (σ : List ℕ) (item : CommDPItem) : Prop :=
  ∃ (q : CommState (conceptsOf T A₀ B₀) (rolesOf T))
    (i j : Fin (σ.length + 1)),
    encodeCommState q = some item.1 ∧
    item.2 = (i.val, j.val) ∧
    ∃ w ∈ (elhrWTA T A₀ B₀).stateWeight q, j ∈ (orderNFA σ).evalFrom {i} w

private theorem optSubToConcept_injective {C : Finset ℕ} :
    Function.Injective (optSubToConcept (C := C))
  | none, none, _ => rfl
  | none, some _, h => by cases h
  | some _, none, h => by cases h
  | some _, some _, h => congrArg some (Subtype.ext (Option.some.inj h))

private theorem commItemValid_unique {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)} {qc : (ℕ × OptConcept) × OptConcept}
    (hq : encodeCommState q = some qc) (i j : Fin (σ.length + 1))
    (hv : CommItemValid T A₀ B₀ σ (qc, (i.val, j.val))) :
    ∃ w ∈ (elhrWTA T A₀ B₀).stateWeight q, j ∈ (orderNFA σ).evalFrom {i} w := by
  rcases hv with ⟨q', i', j', hq', hij', w, hw, heval⟩
  have hi : i' = i := Fin.ext (Prod.mk.inj hij').1.symm
  have hj : j' = j := Fin.ext (Prod.mk.inj hij').2.symm
  subst hi; subst hj
  have hqq' : q' = q := by
    have h : encodeCommState q' = encodeCommState q := hq'.trans hq.symm
    cases q <;> cases q' <;> dsimp only [encodeCommState] at h hq hq' <;> try first
      | contradiction
      | (have ht := (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).1).1
         exact absurd ht (by decide))
    · have hp := Option.some.inj h
      exact congrArg₂ _ (optSubToConcept_injective (Prod.mk.inj (Prod.mk.inj hp).1).2)
        (optSubToConcept_injective (Prod.mk.inj hp).2)
    · have hp := Option.some.inj h
      exact congrArg₂ _ (optSubToConcept_injective (Prod.mk.inj (Prod.mk.inj hp).1).2)
        (Subtype.ext (Option.some.inj (Prod.mk.inj hp).2))
    · have hp := Option.some.inj h
      exact congrArg₂ _ (Subtype.ext (Option.some.inj (Prod.mk.inj (Prod.mk.inj hp).1).2))
        (Subtype.ext (Option.some.inj (Prod.mk.inj hp).2))
    · have hp := Option.some.inj h
      exact congrArg₂ _ (Subtype.ext (Option.some.inj (Prod.mk.inj (Prod.mk.inj hp).1).2))
        (Subtype.ext (Option.some.inj (Prod.mk.inj hp).2))
  subst hqq'
  exact ⟨w, hw, heval⟩

private theorem elhrWTA_stateWeight_exit {T : NormTBox} {A₀ B₀ : ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)} {w : List ℕ}
    (hw : w ∈ (elhrWTA T A₀ B₀).exit q) :
    w ∈ (elhrWTA T A₀ B₀).stateWeight q :=
  (WTA.mem_stateWeight_iff _).mpr ⟨.leaf q, rfl, hw⟩

private theorem elhrWTA_stateWeight_rule {T : NormTBox} {A₀ B₀ : ℕ}
    {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)}
    {cs : Fin 5 → CommState (conceptsOf T A₀ B₀) (rolesOf T)}
    (hrule : Table1Rule true q cs) {ws : Fin 5 → List ℕ}
    (hws : ∀ k : Fin 5, ws k ∈ (elhrWTA T A₀ B₀).stateWeight (cs k)) :
    ws 0 ++ ws 1 ++ ws 2 ++ ws 3 ++ ws 4 ∈ (elhrWTA T A₀ B₀).stateWeight q := by
  choose ρs hroots hrun using fun k => (WTA.mem_stateWeight_iff _).mp (hws k)
  refine (WTA.mem_stateWeight_iff _).mpr ⟨.node q ρs, rfl, ?_⟩
  simp only [WTA.runWeight_node]
  have htr : ([] : List ℕ) ∈ (elhrWTA T A₀ B₀).trans q (fun k => (ρs k).root) := by
    have hfn : (fun k => (ρs k).root) = cs := funext hroots
    rw [hfn]; exact ⟨rfl, hrule⟩
  have hmul := Language.append_mem_mul htr (mem_finProd_language.mpr ⟨ws, hrun, rfl⟩)
  have hflat : ((List.finRange 5).map ws).flatten = ws 0 ++ ws 1 ++ ws 2 ++ ws 3 ++ ws 4 := by
    have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
    rw [hfr]; simp [List.append_assoc]
  simpa [hflat] using hmul

private theorem elhrWTA_stateWeight_box {T : NormTBox} {A₀ B₀ : ℕ} :
    ([] : List ℕ) ∈
      (elhrWTA T A₀ B₀).stateWeight (.box : CommState (conceptsOf T A₀ B₀) (rolesOf T)) :=
  elhrWTA_stateWeight_exit (Or.inr ⟨rfl, trivial⟩)

private theorem commUniverse_decode {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ} {item : CommDPItem}
    (hmem : item ∈ commUniverse ((T, (A₀, B₀)), σ)) :
    ∃ (q : CommState (conceptsOf T A₀ B₀) (rolesOf T)) (i j : Fin (σ.length + 1)),
      encodeCommState q = some item.1 ∧ item.2 = (i.val, j.val) := by
  simp only [commUniverse, commStates, List.mem_flatMap, List.mem_map, List.mem_append,
    List.mem_range] at hmem
  rcases hmem with ⟨qc, hqc, i, hi, j, hj, rfl⟩
  rcases hqc with ((⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, r, hr, rfl⟩) | ⟨r, hr, s, hs, rfl⟩) |
      ⟨r, hr, a, ha, rfl⟩
  · exact ⟨.subConcept (liftOptConcept x ((mem_optConceptsList_iff T A₀ B₀ x).mp hx))
        (liftOptConcept y ((mem_optConceptsList_iff T A₀ B₀ y).mp hy)),
      ⟨i, hi⟩, ⟨j, hj⟩, by simp [encodeCommState, optSubToConcept_liftOptConcept], rfl⟩
  · exact ⟨.subExists (liftOptConcept x ((mem_optConceptsList_iff T A₀ B₀ x).mp hx))
        ⟨r, (mem_rolesList_iff T r).mp hr⟩,
      ⟨i, hi⟩, ⟨j, hj⟩, by simp [encodeCommState, optSubToConcept_liftOptConcept], rfl⟩
  · exact ⟨.roleSub ⟨r, (mem_rolesList_iff T r).mp hr⟩ ⟨s, (mem_rolesList_iff T s).mp hs⟩,
      ⟨i, hi⟩, ⟨j, hj⟩, rfl, rfl⟩
  · exact ⟨.ranSub ⟨r, (mem_rolesList_iff T r).mp hr⟩ ⟨a, (mem_conceptsList_iff T A₀ B₀ a).mp ha⟩,
      ⟨i, hi⟩, ⟨j, hj⟩, rfl, rfl⟩

private theorem commReachFrom_sound (T : NormTBox) (A₀ B₀ : ℕ) (σ : List ℕ) :
    ∀ (n : ℕ) {item : CommDPItem}, item ∈ commReachFrom ((T, (A₀, B₀)), σ) n →
      CommItemValid T A₀ B₀ σ item
  | 0, _, h => by cases h
  | n + 1, item, h => by
    rw [commReachFrom, Function.iterate_succ_apply', commStep, List.mem_filter] at h
    rcases h with ⟨huniv, hder⟩
    obtain ⟨q, i, j, hq_enc, hij⟩ := commUniverse_decode huniv
    have ih : ∀ it ∈ commReachFrom ((T, (A₀, B₀)), σ) n, CommItemValid T A₀ B₀ σ it :=
      fun _ hm => commReachFrom_sound T A₀ B₀ σ n hm
    have hitem_eq : item = (item.1, (i.val, j.val)) := Prod.ext rfl hij
    simp only [commDerived, Bool.or_eq_true, List.contains_iff_mem] at hder
    rcases hder with (hprev | hbase) | hrule
    · exact ih item hprev
    · -- Base case (`commBase`)
      refine ⟨q, i, j, hq_enc, hij, ?_⟩
      simp only [commBase, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hbase
      rcases hbase with ⟨⟨htag, hxy⟩, hji⟩ | ⟨p, hpT, hok, hstep⟩
      · rw [hij] at hji
        have hji' : i = j := Fin.ext hji
        subst hji'
        refine ⟨[], elhrWTA_stateWeight_exit (Or.inr ⟨rfl, ?_⟩), by simp⟩
        cases q with
        | subConcept x y =>
          simp only [encodeCommState, Option.some.injEq] at hq_enc
          rw [← hq_enc] at hxy
          exact optSubToConcept_injective hxy
        | roleSub r s =>
          simp only [encodeCommState, Option.some.injEq] at hq_enc
          rw [← hq_enc] at hxy
          exact Subtype.ext (Option.some.inj hxy)
        | subExists _ _ =>
          simp only [encodeCommState, Option.some.injEq] at hq_enc
          rw [← hq_enc] at htag; simp at htag
        | ranSub _ _ =>
          simp only [encodeCommState, Option.some.injEq] at hq_enc
          rw [← hq_enc] at htag; simp at htag
        | _ => cases hq_enc
      · have heval : j ∈ (orderNFA σ).evalFrom {i} p.2.toWord := by
          rw [hij] at hstep
          exact (orderStepAnn_eq_true_iff σ p.2 i j).mp hstep
        refine ⟨p.2.toWord, elhrWTA_stateWeight_exit (Or.inl ⟨p.1, p.2, hpT, ?_, rfl⟩), heval⟩
        cases q with
        | subConcept x y =>
          simp only [encodeCommState, Option.some.injEq] at hq_enc
          rw [← hq_enc] at hok
          simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
          cases hax : p.1 <;> (
            rw [hax] at hok
            simp only [NormAxiom.toCode_subConcept, NormAxiom.toCode_andSub,
              NormAxiom.toCode_existsSub, NormAxiom.toCode_subExists, NormAxiom.toCode_roleSub,
              NormAxiom.toCode_ranSub] at hok
            try exact absurd hok.1.1 (by decide))
          rcases hok with ⟨⟨_, h1⟩, h2⟩
          cases y with
          | none => cases h2
          | some c =>
            simp only [optSubToConcept_some, Option.some.injEq] at h2
            simp [h1, h2]
        | subExists x r =>
          simp only [encodeCommState, Option.some.injEq] at hq_enc
          rw [← hq_enc] at hok
          simp only [↓reduceIte] at hok
          cases hax : p.1 <;> simp [hax] at hok
          simp [hok.1, hok.2]
        | roleSub r s =>
          simp only [encodeCommState, Option.some.injEq] at hq_enc
          rw [← hq_enc] at hok
          simp only [↓reduceIte] at hok
          cases hax : p.1 <;> simp [hax] at hok
          simp [hok.1, hok.2]
        | ranSub r a =>
          simp only [encodeCommState, Option.some.injEq] at hq_enc
          rw [← hq_enc] at hok
          cases hax : p.1 <;> simp [hax] at hok
          simp [hok.1, hok.2]
        | _ => cases hq_enc
    · -- Inductive rule step
      refine ⟨q, i, j, hq_enc, hij, ?_⟩
      have hsub_ax : ∀ {p : NormAxiom × Annotation}, p ∈ T →
          ∀ {q_ax : CommState (conceptsOf T A₀ B₀) (rolesOf T)},
          q_ax.toNormAxiom? = some p.1 →
          p.2.toWord ∈ (elhrWTA T A₀ B₀).stateWeight q_ax := fun {p} hp {q_ax} hqax =>
        elhrWTA_stateWeight_exit (Or.inl ⟨p.1, p.2, hp, hqax, rfl⟩)
      have hCsub_p : ∀ {p : NormAxiom × Annotation}, p ∈ T →
          normAxiomConcepts p.1 ⊆ conceptsOf T A₀ B₀ := fun hp =>
        normAxiomConcepts_subset_conceptsOf hp
      have hRsub_p : ∀ {p : NormAxiom × Annotation}, p ∈ T →
          normAxiomRoles p.1 ⊆ rolesOf T := fun hp =>
        normAxiomRoles_subset_rolesOf hp
      cases q with
      | subConcept x y =>
        simp only [encodeCommState, Option.some.injEq] at hq_enc
        rw [← hq_enc, hij] at hrule
        simp only [beq_self_eq_true, ↓reduceIte, commRuleSubC, Bool.or_eq_true,
          List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
          List.mem_range] at hrule
        rcases hrule with (((((⟨b, hb, m, hm, h1, h2⟩ |
            ⟨p, hpT, ⟨hc1, hcy⟩, m₁, hm₁, m₂, hm₂, ⟨h1, h2⟩, h3⟩) |
            ⟨p, hpT, ⟨⟨hc1, hcx⟩, hcy⟩, m, hm, h1, h2⟩) |
            ⟨p, hpT, ⟨⟨hc1, hcx⟩, hcy⟩, m, hm, h1, h2⟩) |
            ⟨p, hpT, ⟨hc1, hcy⟩, s, hs, b, hb, m₁, hm₁, m₂, hm₂, m₃, hm₃, m₄, hm₄,
              ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) |
            ⟨p, hpT, ⟨hc1, hcy⟩, m₁, hm₁, m₂, hm₂, ⟨h1, h2⟩, h3⟩)
        · -- Rule 4
          let bC := liftOptConcept b ((mem_optConceptsList_iff T A₀ B₀ b).mp hb)
          have hbeq : optSubToConcept bC = b := optSubToConcept_liftOptConcept b _
          obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .subConcept x bC)
            (by simp [encodeCommState, hbeq]) i ⟨m, hm⟩ (ih _ h1)
          obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .subConcept bC y)
            (by simp [encodeCommState, hbeq]) ⟨m, hm⟩ j (ih _ h2)
          refine ⟨w₁ ++ w₂ ++ [] ++ [] ++ [],
            elhrWTA_stateWeight_rule (Table1Rule.r4 x bC y)
              (ws := ![w₁, w₂, [], [], []]) (fun k => by fin_cases k <;>
                first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
          simp only [List.append_nil]
          exact (orderNFA_evalFrom_append_iff σ i j w₁ w₂).mpr ⟨⟨m, hm⟩, he₁, he₂⟩
        · -- Rule 6
          cases hax : p.1 <;> (
            rw [hax] at hc1 hcy h1 h2
            simp only [NormAxiom.toCode_subConcept, NormAxiom.toCode_andSub,
              NormAxiom.toCode_existsSub, NormAxiom.toCode_subExists, NormAxiom.toCode_roleSub,
              NormAxiom.toCode_ranSub] at hc1 hcy h1 h2
            try exact absurd hc1 (by decide))
          rename_i l₁ l₂ c
          cases y with
          | none => cases hcy
          | some cC =>
            simp only [optSubToConcept_some, Option.some.injEq] at hcy; subst hcy
            have hCsub := hCsub_p hpT; rw [hax] at hCsub
            let l₁C := liftOptConcept l₁
              ((Finset.subset_union_left.trans Finset.subset_union_left).trans hCsub)
            let l₂C := liftOptConcept l₂
              ((Finset.subset_union_right.trans Finset.subset_union_left).trans hCsub)
            have hl1 : optSubToConcept l₁C = l₁ := optSubToConcept_liftOptConcept l₁ _
            have hl2 : optSubToConcept l₂C = l₂ := optSubToConcept_liftOptConcept l₂ _
            obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .subConcept x l₁C)
              (by simp [encodeCommState, hl1]) i ⟨m₁, hm₁⟩ (ih _ h1)
            obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .subConcept x l₂C)
              (by simp [encodeCommState, hl2]) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
            have hw₃ : p.2.toWord ∈ (elhrWTA T A₀ B₀).stateWeight (.andSub l₁C l₂C cC) :=
              hsub_ax hpT (by simp [hax, hl1, hl2])
            have he₃ := (orderStepAnn_eq_true_iff σ p.2 ⟨m₂, hm₂⟩ j).mp h3
            refine ⟨w₁ ++ w₂ ++ p.2.toWord ++ [] ++ [],
              elhrWTA_stateWeight_rule (Table1Rule.r6 x l₁C l₂C cC)
                (ws := ![w₁, w₂, p.2.toWord, [], []]) (fun k => by fin_cases k <;>
                  first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
            simp only [List.append_nil]
            exact (orderNFA_evalFrom_append_iff σ i j (w₁ ++ w₂) p.2.toWord).mpr
              ⟨⟨m₂, hm₂⟩, (orderNFA_evalFrom_append_iff σ i ⟨m₂, hm₂⟩ w₁ w₂).mpr
                ⟨⟨m₁, hm₁⟩, he₁, he₂⟩, he₃⟩
        · -- Rule 8l
          cases hax : p.1 <;> (
            rw [hax] at hc1 hcx hcy h2
            simp only [NormAxiom.toCode_subConcept, NormAxiom.toCode_andSub,
              NormAxiom.toCode_existsSub, NormAxiom.toCode_subExists, NormAxiom.toCode_roleSub,
              NormAxiom.toCode_ranSub] at hc1 hcx hcy h2
            try exact absurd hc1 (by decide))
          rename_i l₁ l₂ c
          cases y with
          | none => cases hcy
          | some cC =>
            simp only [optSubToConcept_some, Option.some.injEq] at hcy; subst hcy
            have hCsub := hCsub_p hpT; rw [hax] at hCsub
            let l₂C := liftOptConcept l₂
              ((Finset.subset_union_right.trans Finset.subset_union_left).trans hCsub)
            have hl2 : optSubToConcept l₂C = l₂ := optSubToConcept_liftOptConcept l₂ _
            have hw₁ : p.2.toWord ∈ (elhrWTA T A₀ B₀).stateWeight (.andSub x l₂C cC) :=
              hsub_ax hpT (by simp [hax, hcx, hl2])
            have he₁ := (orderStepAnn_eq_true_iff σ p.2 i ⟨m, hm⟩).mp h1
            obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .subConcept none l₂C)
              (by simp only [encodeCommState, hl2]; rfl) ⟨m, hm⟩ j (ih _ h2)
            refine ⟨p.2.toWord ++ w₂ ++ [] ++ [] ++ [],
              elhrWTA_stateWeight_rule (Table1Rule.r8l x l₂C cC)
                (ws := ![p.2.toWord, w₂, [], [], []]) (fun k => by fin_cases k <;>
                  first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
            simp only [List.append_nil]
            exact (orderNFA_evalFrom_append_iff σ i j p.2.toWord w₂).mpr ⟨⟨m, hm⟩, he₁, he₂⟩
        · -- Rule 8r
          cases hax : p.1 <;> (
            rw [hax] at hc1 hcx hcy h2
            simp only [NormAxiom.toCode_subConcept, NormAxiom.toCode_andSub,
              NormAxiom.toCode_existsSub, NormAxiom.toCode_subExists, NormAxiom.toCode_roleSub,
              NormAxiom.toCode_ranSub] at hc1 hcx hcy h2
            try exact absurd hc1 (by decide))
          rename_i l₁ l₂ c
          cases y with
          | none => cases hcy
          | some cC =>
            simp only [optSubToConcept_some, Option.some.injEq] at hcy; subst hcy
            have hCsub := hCsub_p hpT; rw [hax] at hCsub
            let l₁C := liftOptConcept l₁
              ((Finset.subset_union_left.trans Finset.subset_union_left).trans hCsub)
            have hl1 : optSubToConcept l₁C = l₁ := optSubToConcept_liftOptConcept l₁ _
            have hw₁ : p.2.toWord ∈ (elhrWTA T A₀ B₀).stateWeight (.andSub l₁C x cC) :=
              hsub_ax hpT (by simp [hax, hcx, hl1])
            have he₁ := (orderStepAnn_eq_true_iff σ p.2 i ⟨m, hm⟩).mp h1
            obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .subConcept none l₁C)
              (by simp only [encodeCommState, hl1]; rfl) ⟨m, hm⟩ j (ih _ h2)
            refine ⟨p.2.toWord ++ w₂ ++ [] ++ [] ++ [],
              elhrWTA_stateWeight_rule (Table1Rule.r8r rfl x l₁C cC)
                (ws := ![p.2.toWord, w₂, [], [], []]) (fun k => by fin_cases k <;>
                  first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
            simp only [List.append_nil]
            exact (orderNFA_evalFrom_append_iff σ i j p.2.toWord w₂).mpr ⟨⟨m, hm⟩, he₁, he₂⟩
        · -- Rule 9
          cases hax : p.1 <;> (
            rw [hax] at hc1 hcy h3 h4
            simp only [NormAxiom.toCode_subConcept, NormAxiom.toCode_andSub,
              NormAxiom.toCode_existsSub, NormAxiom.toCode_subExists, NormAxiom.toCode_roleSub,
              NormAxiom.toCode_ranSub] at hc1 hcy h3 h4
            try exact absurd hc1 (by decide))
          rename_i r f d
          cases y with
          | none => cases hcy
          | some dC =>
            simp only [optSubToConcept_some, Option.some.injEq] at hcy; subst hcy
            have hCsub := hCsub_p hpT; rw [hax] at hCsub
            have hRsub := hRsub_p hpT; rw [hax] at hRsub
            let rR : rolesOf T := ⟨r, hRsub (by simp)⟩
            let sR : rolesOf T := ⟨s, (mem_rolesList_iff T s).mp hs⟩
            let bC : conceptsOf T A₀ B₀ := ⟨b, (mem_conceptsList_iff T A₀ B₀ b).mp hb⟩
            let fC := liftOptConcept f (Finset.subset_union_left.trans hCsub)
            have hf : optSubToConcept fC = f := optSubToConcept_liftOptConcept f _
            obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .subExists x sR)
              (by simp [encodeCommState, sR]) i ⟨m₁, hm₁⟩ (ih _ h1)
            obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .ranSub sR bC)
              (by simp [encodeCommState, sR, bC]) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
            obtain ⟨w₃, hw₃, he₃⟩ := commItemValid_unique (q := .subConcept (some bC) fC)
              (by simp only [encodeCommState, hf]; rfl) ⟨m₂, hm₂⟩ ⟨m₃, hm₃⟩ (ih _ h3)
            obtain ⟨w₄, hw₄, he₄⟩ := commItemValid_unique (q := .roleSub sR rR)
              (by simp [encodeCommState, sR, rR]) ⟨m₃, hm₃⟩ ⟨m₄, hm₄⟩ (ih _ h4)
            have hw₅ : p.2.toWord ∈ (elhrWTA T A₀ B₀).stateWeight (.existsSub rR fC dC) :=
              hsub_ax hpT (by simp [hax, rR, hf])
            have he₅ := (orderStepAnn_eq_true_iff σ p.2 ⟨m₄, hm₄⟩ j).mp h5
            refine ⟨w₁ ++ w₂ ++ w₃ ++ w₄ ++ p.2.toWord,
              elhrWTA_stateWeight_rule (Table1Rule.r9 x sR rR bC fC dC)
                (ws := ![w₁, w₂, w₃, w₄, p.2.toWord]) (fun k => by fin_cases k <;> assumption), ?_⟩
            exact (orderNFA_evalFrom_append_iff σ i j _ p.2.toWord).mpr
              ⟨⟨m₄, hm₄⟩, (orderNFA_evalFrom_append_iff σ i ⟨m₄, hm₄⟩ _ w₄).mpr
                ⟨⟨m₃, hm₃⟩, (orderNFA_evalFrom_append_iff σ i ⟨m₃, hm₃⟩ _ w₃).mpr
                  ⟨⟨m₂, hm₂⟩, (orderNFA_evalFrom_append_iff σ i ⟨m₂, hm₂⟩ w₁ w₂).mpr
                    ⟨⟨m₁, hm₁⟩, he₁, he₂⟩, he₃⟩, he₄⟩, he₅⟩
        · -- Rule 10
          cases hax : p.1 <;> (
            rw [hax] at hc1 hcy h1 h2
            simp only [NormAxiom.toCode_subConcept, NormAxiom.toCode_andSub,
              NormAxiom.toCode_existsSub, NormAxiom.toCode_subExists, NormAxiom.toCode_roleSub,
              NormAxiom.toCode_ranSub] at hc1 hcy h1 h2
            try exact absurd hc1 (by decide))
          rename_i r f d
          cases y with
          | none => cases hcy
          | some dC =>
            simp only [optSubToConcept_some, Option.some.injEq] at hcy; subst hcy
            have hCsub := hCsub_p hpT; rw [hax] at hCsub
            have hRsub := hRsub_p hpT; rw [hax] at hRsub
            let rR : rolesOf T := ⟨r, hRsub (by simp)⟩
            let fC := liftOptConcept f (Finset.subset_union_left.trans hCsub)
            have hf : optSubToConcept fC = f := optSubToConcept_liftOptConcept f _
            obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .subExists x rR)
              (by simp [encodeCommState, rR]) i ⟨m₁, hm₁⟩ (ih _ h1)
            obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .subConcept none fC)
              (by simp only [encodeCommState, hf]; rfl) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
            have hw₃ : p.2.toWord ∈ (elhrWTA T A₀ B₀).stateWeight (.existsSub rR fC dC) :=
              hsub_ax hpT (by simp [hax, rR, hf])
            have he₃ := (orderStepAnn_eq_true_iff σ p.2 ⟨m₂, hm₂⟩ j).mp h3
            refine ⟨w₁ ++ w₂ ++ p.2.toWord ++ [] ++ [],
              elhrWTA_stateWeight_rule (Table1Rule.r10 x fC rR dC)
                (ws := ![w₁, w₂, p.2.toWord, [], []]) (fun k => by fin_cases k <;>
                  first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
            simp only [List.append_nil]
            exact (orderNFA_evalFrom_append_iff σ i j (w₁ ++ w₂) p.2.toWord).mpr
              ⟨⟨m₂, hm₂⟩, (orderNFA_evalFrom_append_iff σ i ⟨m₂, hm₂⟩ w₁ w₂).mpr
                ⟨⟨m₁, hm₁⟩, he₁, he₂⟩, he₃⟩
      | subExists x s =>
        simp only [encodeCommState, Option.some.injEq] at hq_enc
        rw [← hq_enc, hij] at hrule
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, commRuleOther, beq_self_eq_true,
          Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem,
          List.mem_range] at hrule
        rcases hrule with ⟨r, hr, m, hm, h1, h2⟩ | ⟨b, hb, m, hm, h1, h2⟩
        · let rR : rolesOf T := ⟨r, (mem_rolesList_iff T r).mp hr⟩
          obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .subExists x rR)
            (by simp [encodeCommState, rR]) i ⟨m, hm⟩ (ih _ h1)
          obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .roleSub rR s)
            (by simp [encodeCommState, rR]) ⟨m, hm⟩ j (ih _ h2)
          refine ⟨w₁ ++ w₂ ++ [] ++ [] ++ [],
            elhrWTA_stateWeight_rule (Table1Rule.r3 x rR s)
              (ws := ![w₁, w₂, [], [], []]) (fun k => by fin_cases k <;>
                first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
          simp only [List.append_nil]
          exact (orderNFA_evalFrom_append_iff σ i j w₁ w₂).mpr ⟨⟨m, hm⟩, he₁, he₂⟩
        · let bC := liftOptConcept b ((mem_optConceptsList_iff T A₀ B₀ b).mp hb)
          have hbeq : optSubToConcept bC = b := optSubToConcept_liftOptConcept b _
          obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .subConcept x bC)
            (by simp [encodeCommState, hbeq]) i ⟨m, hm⟩ (ih _ h1)
          obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .subExists bC s)
            (by simp [encodeCommState, hbeq]) ⟨m, hm⟩ j (ih _ h2)
          refine ⟨w₁ ++ w₂ ++ [] ++ [] ++ [],
            elhrWTA_stateWeight_rule (Table1Rule.r5 x bC s)
              (ws := ![w₁, w₂, [], [], []]) (fun k => by fin_cases k <;>
                first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
          simp only [List.append_nil]
          exact (orderNFA_evalFrom_append_iff σ i j w₁ w₂).mpr ⟨⟨m, hm⟩, he₁, he₂⟩
      | roleSub r₁ r₃ =>
        simp only [encodeCommState, Option.some.injEq] at hq_enc
        rw [← hq_enc, hij] at hrule
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, commRuleOther, beq_self_eq_true,
          List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_range] at hrule
        rcases hrule with ⟨r₂, hr₂, m, hm, h1, h2⟩
        let r₂R : rolesOf T := ⟨r₂, (mem_rolesList_iff T r₂).mp hr₂⟩
        obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .roleSub r₁ r₂R)
          (by simp [encodeCommState, r₂R]) i ⟨m, hm⟩ (ih _ h1)
        obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .roleSub r₂R r₃)
          (by simp [encodeCommState, r₂R]) ⟨m, hm⟩ j (ih _ h2)
        refine ⟨w₁ ++ w₂ ++ [] ++ [] ++ [],
          elhrWTA_stateWeight_rule (Table1Rule.r1 r₁ r₂R r₃)
            (ws := ![w₁, w₂, [], [], []]) (fun k => by fin_cases k <;>
              first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
        simp only [List.append_nil]
        exact (orderNFA_evalFrom_append_iff σ i j w₁ w₂).mpr ⟨⟨m, hm⟩, he₁, he₂⟩
      | ranSub r cC =>
        simp only [encodeCommState, Option.some.injEq] at hq_enc
        rw [← hq_enc, hij] at hrule
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, commRuleOther, Bool.or_eq_true,
          List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
          List.mem_range] at hrule
        rcases hrule with ⟨s, hs, m, hm, h1, h2⟩ |
            ⟨p, hpT, ⟨hc1, hcy⟩, b₁, hb₁, b₂, hb₂, m₁, hm₁, m₂, hm₂, m₃, hm₃, m₄, hm₄,
              ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        · let sR : rolesOf T := ⟨s, (mem_rolesList_iff T s).mp hs⟩
          obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .roleSub r sR)
            (by simp [encodeCommState, sR]) i ⟨m, hm⟩ (ih _ h1)
          obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .ranSub sR cC)
            (by simp [encodeCommState, sR]) ⟨m, hm⟩ j (ih _ h2)
          refine ⟨w₁ ++ w₂ ++ [] ++ [] ++ [],
            elhrWTA_stateWeight_rule (Table1Rule.r2 r sR cC)
              (ws := ![w₁, w₂, [], [], []]) (fun k => by fin_cases k <;>
                first | assumption | exact elhrWTA_stateWeight_box), ?_⟩
          simp only [List.append_nil]
          exact (orderNFA_evalFrom_append_iff σ i j w₁ w₂).mpr ⟨⟨m, hm⟩, he₁, he₂⟩
        · cases hax : p.1 <;> (
            rw [hax] at hc1 hcy h3 h4
            simp only [NormAxiom.toCode_subConcept, NormAxiom.toCode_andSub,
              NormAxiom.toCode_existsSub, NormAxiom.toCode_subExists, NormAxiom.toCode_roleSub,
              NormAxiom.toCode_ranSub, Option.some.injEq] at hc1 hcy h3 h4
            try exact absurd hc1 (by decide))
          rename_i c₁ c₂ c
          subst hcy
          have hCsub := hCsub_p hpT; rw [hax] at hCsub
          let b₁C : conceptsOf T A₀ B₀ := ⟨b₁, (mem_conceptsList_iff T A₀ B₀ b₁).mp hb₁⟩
          let b₂C : conceptsOf T A₀ B₀ := ⟨b₂, (mem_conceptsList_iff T A₀ B₀ b₂).mp hb₂⟩
          let c₁C := liftOptConcept c₁
            ((Finset.subset_union_left.trans Finset.subset_union_left).trans hCsub)
          let c₂C := liftOptConcept c₂
            ((Finset.subset_union_right.trans Finset.subset_union_left).trans hCsub)
          have hc₁eq : optSubToConcept c₁C = c₁ := optSubToConcept_liftOptConcept c₁ _
          have hc₂eq : optSubToConcept c₂C = c₂ := optSubToConcept_liftOptConcept c₂ _
          obtain ⟨w₁, hw₁, he₁⟩ := commItemValid_unique (q := .ranSub r b₁C)
            (by simp [encodeCommState, b₁C]) i ⟨m₁, hm₁⟩ (ih _ h1)
          obtain ⟨w₂, hw₂, he₂⟩ := commItemValid_unique (q := .ranSub r b₂C)
            (by simp [encodeCommState, b₂C]) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
          obtain ⟨w₃, hw₃, he₃⟩ := commItemValid_unique (q := .subConcept (some b₁C) c₁C)
            (by simp only [encodeCommState, hc₁eq]; rfl) ⟨m₂, hm₂⟩ ⟨m₃, hm₃⟩ (ih _ h3)
          obtain ⟨w₄, hw₄, he₄⟩ := commItemValid_unique (q := .subConcept (some b₂C) c₂C)
            (by simp only [encodeCommState, hc₂eq]; rfl) ⟨m₃, hm₃⟩ ⟨m₄, hm₄⟩ (ih _ h4)
          have hw₅ : p.2.toWord ∈ (elhrWTA T A₀ B₀).stateWeight (.andSub c₁C c₂C cC) :=
            hsub_ax hpT (by simp [hax, hc₁eq, hc₂eq])
          have he₅ := (orderStepAnn_eq_true_iff σ p.2 ⟨m₄, hm₄⟩ j).mp h5
          refine ⟨w₁ ++ w₂ ++ w₃ ++ w₄ ++ p.2.toWord,
            elhrWTA_stateWeight_rule (Table1Rule.r7 r b₁C b₂C c₁C c₂C cC)
              (ws := ![w₁, w₂, w₃, w₄, p.2.toWord]) (fun k => by fin_cases k <;> assumption), ?_⟩
          exact (orderNFA_evalFrom_append_iff σ i j _ p.2.toWord).mpr
            ⟨⟨m₄, hm₄⟩, (orderNFA_evalFrom_append_iff σ i ⟨m₄, hm₄⟩ _ w₄).mpr
              ⟨⟨m₃, hm₃⟩, (orderNFA_evalFrom_append_iff σ i ⟨m₃, hm₃⟩ _ w₃).mpr
                ⟨⟨m₂, hm₂⟩, (orderNFA_evalFrom_append_iff σ i ⟨m₂, hm₂⟩ w₁ w₂).mpr
                  ⟨⟨m₁, hm₁⟩, he₁, he₂⟩, he₃⟩, he₄⟩, he₅⟩
      | _ => cases hq_enc

private theorem elhrWTA_runWeight_box {T : NormTBox} {A₀ B₀ : ℕ}
    (ρ : KRun (CommState (conceptsOf T A₀ B₀) (rolesOf T)) 5)
    (hroot : ρ.root = .box) {w : List ℕ} (hw : w ∈ (elhrWTA T A₀ B₀).runWeight ρ) :
    w = [] := by
  cases ρ with
  | leaf q =>
    subst hroot
    rcases hw with ⟨ax, ann, _, hnone, _⟩ | ⟨rfl, _⟩
    · cases hnone
    · rfl
  | node q ch =>
    subst hroot
    simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw
    rcases hw with ⟨_, ⟨_, hrule⟩, _, _, _⟩
    cases hrule

private theorem elhrWTA_runWeight_andSub {T : NormTBox} {A₀ B₀ : ℕ}
    (ρ : KRun (CommState (conceptsOf T A₀ B₀) (rolesOf T)) 5)
    {l₁ l₂ : Option (conceptsOf T A₀ B₀)} {c : conceptsOf T A₀ B₀}
    (hroot : ρ.root = .andSub l₁ l₂ c) {w : List ℕ}
    (hw : w ∈ (elhrWTA T A₀ B₀).runWeight ρ) :
    ∃ ann : Annotation, (.andSub (optSubToConcept l₁) (optSubToConcept l₂) c.val, ann) ∈ T ∧
      w = ann.toWord := by
  cases ρ with
  | leaf q =>
    subst hroot
    rcases hw with ⟨ax, ann, hpT, hax, rfl⟩ | ⟨_, hfalse⟩
    · simp only [CommState.toNormAxiom?_andSub, Option.some.injEq] at hax
      subst hax; exact ⟨ann, hpT, rfl⟩
    · cases hfalse
  | node q ch =>
    subst hroot
    simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw
    rcases hw with ⟨_, ⟨_, hrule⟩, _, _, _⟩
    cases hrule

private theorem elhrWTA_runWeight_existsSub {T : NormTBox} {A₀ B₀ : ℕ}
    (ρ : KRun (CommState (conceptsOf T A₀ B₀) (rolesOf T)) 5)
    {r : rolesOf T} {f : Option (conceptsOf T A₀ B₀)} {d : conceptsOf T A₀ B₀}
    (hroot : ρ.root = .existsSub r f d) {w : List ℕ}
    (hw : w ∈ (elhrWTA T A₀ B₀).runWeight ρ) :
    ∃ ann : Annotation, (.existsSub r.val (optSubToConcept f) d.val, ann) ∈ T ∧
      w = ann.toWord := by
  cases ρ with
  | leaf q =>
    subst hroot
    rcases hw with ⟨ax, ann, hpT, hax, rfl⟩ | ⟨_, hfalse⟩
    · simp only [CommState.toNormAxiom?_existsSub, Option.some.injEq] at hax
      subst hax; exact ⟨ann, hpT, rfl⟩
    · cases hfalse
  | node q ch =>
    subst hroot
    simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw
    rcases hw with ⟨_, ⟨_, hrule⟩, _, _, _⟩
    cases hrule

private theorem commReach_complete (T : NormTBox) (A₀ B₀ : ℕ) (σ : List ℕ)
    (ρ : KRun (CommState (conceptsOf T A₀ B₀) (rolesOf T)) 5) :
    ∀ {qc : (ℕ × OptConcept) × OptConcept}, encodeCommState ρ.root = some qc →
      ∀ {w : List ℕ} (i j : Fin (σ.length + 1)),
        w ∈ (elhrWTA T A₀ B₀).runWeight ρ →
        j ∈ (orderNFA σ).evalFrom {i} w →
        (qc, (i.val, j.val)) ∈ commReach ((T, (A₀, B₀)), σ) := by
  have hmem_of_der : ∀ {q : CommState (conceptsOf T A₀ B₀) (rolesOf T)}
      {qc : (ℕ × OptConcept) × OptConcept},
      encodeCommState q = some qc →
      ∀ (i j : Fin (σ.length + 1)),
      commDerived ((T, (A₀, B₀)), σ) (commReach ((T, (A₀, B₀)), σ)) (qc, (i.val, j.val)) = true →
      (qc, (i.val, j.val)) ∈ commReach ((T, (A₀, B₀)), σ) := by
    intro q qc hq i j hder
    rw [← commReach_fixed, commStep, List.mem_filter]
    exact ⟨mem_commUniverse_of_encode hq i j, hder⟩
  induction ρ with
  | leaf q =>
    intro qc hq w i j hw heval
    refine hmem_of_der hq i j ?_
    simp only [commDerived, Bool.or_eq_true]
    left; right
    simp only [commBase, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
    rcases hw with ⟨ax, ann, hpT, hax, rfl⟩ | ⟨rfl, htaut⟩
    · right
      refine ⟨(ax, ann), hpT, ?_, (orderStepAnn_eq_true_iff σ ann i j).mpr heval⟩
      cases q with
      | subConcept x y =>
        cases y with
        | none => cases hax
        | some c =>
          simp only [CommState.toNormAxiom?_subConcept_some, Option.some.injEq] at hax; subst hax
          simp only [KRun.root_leaf, encodeCommState, Option.some.injEq] at hq; rw [← hq]
          simp
      | subExists x r =>
        simp only [CommState.toNormAxiom?_subExists, Option.some.injEq] at hax; subst hax
        simp only [KRun.root_leaf, encodeCommState, Option.some.injEq] at hq; rw [← hq]
        simp
      | roleSub r s =>
        simp only [CommState.toNormAxiom?_roleSub, Option.some.injEq] at hax; subst hax
        simp only [KRun.root_leaf, encodeCommState, Option.some.injEq] at hq; rw [← hq]
        simp
      | ranSub r a =>
        simp only [CommState.toNormAxiom?_ranSub, Option.some.injEq] at hax; subst hax
        simp only [KRun.root_leaf, encodeCommState, Option.some.injEq] at hq; rw [← hq]
        simp
      | _ => cases hq
    · left
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at heval
      subst heval
      cases q with
      | subConcept x y =>
        have hxy : x = y := htaut; subst hxy
        simp only [KRun.root_leaf, encodeCommState, Option.some.injEq] at hq; rw [← hq]; simp
      | roleSub r s =>
        have hrs : r = s := htaut; subst hrs
        simp only [KRun.root_leaf, encodeCommState, Option.some.injEq] at hq; rw [← hq]; simp
      | subExists _ _ => cases htaut
      | ranSub _ _ => cases htaut
      | _ => cases hq
  | node q ch ih =>
    intro qc hq w i j hw heval
    simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw
    rcases hw with ⟨u, ⟨rfl, hrule⟩, v, hv, rfl⟩
    rw [List.nil_append] at heval
    rw [mem_finProd_language] at hv
    rcases hv with ⟨ws, hws, rfl⟩
    have hflat : ((List.finRange 5).map ws).flatten =
        ws 0 ++ ws 1 ++ ws 2 ++ ws 3 ++ ws 4 := by
      have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
      rw [hfr]; simp [List.append_assoc]
    rw [hflat] at heval
    refine hmem_of_der hq i j ?_
    simp only [commDerived, Bool.or_eq_true]
    right
    have hopt_mem : ∀ X : Option (conceptsOf T A₀ B₀),
        optSubToConcept X ∈ optConceptsList T A₀ B₀ := fun X => by
      cases X with
      | none => simp
      | some A =>
        exact some_mem_optConceptsList_of_mem ((mem_conceptsList_iff T A₀ B₀ A.val).mpr A.property)
    generalize hcs : (fun m => (ch m).root) = cs at hrule
    cases hrule with
    | r1 r₁ r₂ r₃ =>
      have h0 : (ch 0).root = .roleSub r₁ r₂ := congrFun hcs 0
      have h1 : (ch 1).root = .roleSub r₂ r₃ := congrFun hcs 1
      have h2 := elhrWTA_runWeight_box (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [h2, h3, h4, List.append_nil, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j (ws 0) (ws 1)).mp heval with ⟨m, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m j (hws 1) hm2
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, commRuleOther, beq_self_eq_true,
        List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_range]
      exact ⟨r₂.val, (mem_rolesList_iff T r₂.val).mpr r₂.property, m.val, m.isLt, hm1', hm2'⟩
    | r2 r s a =>
      have h0 : (ch 0).root = .roleSub r s := congrFun hcs 0
      have h1 : (ch 1).root = .ranSub s a := congrFun hcs 1
      have h2 := elhrWTA_runWeight_box (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [h2, h3, h4, List.append_nil, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j (ws 0) (ws 1)).mp heval with ⟨m, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m j (hws 1) hm2
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, commRuleOther, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_range]
      exact Or.inl ⟨s.val, (mem_rolesList_iff T s.val).mpr s.property, m.val, m.isLt, hm1', hm2'⟩
    | r3 a r s =>
      have h0 : (ch 0).root = .subExists a r := congrFun hcs 0
      have h1 : (ch 1).root = .roleSub r s := congrFun hcs 1
      have h2 := elhrWTA_runWeight_box (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [h2, h3, h4, List.append_nil, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j (ws 0) (ws 1)).mp heval with ⟨m, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m j (hws 1) hm2
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, commRuleOther, beq_self_eq_true,
        Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_range]
      exact Or.inl ⟨r.val, (mem_rolesList_iff T r.val).mpr r.property, m.val, m.isLt, hm1', hm2'⟩
    | r4 a b c =>
      have h0 : (ch 0).root = .subConcept a b := congrFun hcs 0
      have h1 : (ch 1).root = .subConcept b c := congrFun hcs 1
      have h2 := elhrWTA_runWeight_box (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [h2, h3, h4, List.append_nil, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j (ws 0) (ws 1)).mp heval with ⟨m, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m j (hws 1) hm2
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [beq_self_eq_true, ↓reduceIte, commRuleSubC, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨optSubToConcept b, hopt_mem b, m.val, m.isLt, hm1', hm2'⟩))))
    | r5 a b r =>
      have h0 : (ch 0).root = .subConcept a b := congrFun hcs 0
      have h1 : (ch 1).root = .subExists b r := congrFun hcs 1
      have h2 := elhrWTA_runWeight_box (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [h2, h3, h4, List.append_nil, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j (ws 0) (ws 1)).mp heval with ⟨m, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m j (hws 1) hm2
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, commRuleOther, beq_self_eq_true,
        Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_range]
      exact Or.inr ⟨optSubToConcept b, hopt_mem b, m.val, m.isLt, hm1', hm2'⟩
    | r6 a b₁ b₂ c =>
      have h0 : (ch 0).root = .subConcept a b₁ := congrFun hcs 0
      have h1 : (ch 1).root = .subConcept a b₂ := congrFun hcs 1
      obtain ⟨ann, hpT, hw2⟩ := elhrWTA_runWeight_andSub (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [hw2, h3, h4, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j (ws 0 ++ ws 1) ann.toWord).mp heval with
        ⟨m₂, hm12, hm3⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₂ (ws 0) (ws 1)).mp hm12 with ⟨m₁, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m₁ (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m₁ m₂ (hws 1) hm2
      have hm3' := (orderStepAnn_eq_true_iff σ ann m₂ j).mpr hm3
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [beq_self_eq_true, ↓reduceIte, commRuleSubC, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(_, ann), hpT, ⟨rfl, rfl⟩, m₁.val, m₁.isLt, m₂.val, m₂.isLt, ⟨hm1', hm2'⟩, hm3'⟩))))
    | r7 r b₁ b₂ c₁ c₂ c =>
      have h0 : (ch 0).root = .ranSub r b₁ := congrFun hcs 0
      have h1 : (ch 1).root = .ranSub r b₂ := congrFun hcs 1
      have h2 : (ch 2).root = .subConcept (some b₁) c₁ := congrFun hcs 2
      have h3 : (ch 3).root = .subConcept (some b₂) c₂ := congrFun hcs 3
      obtain ⟨ann, hpT, hw4⟩ := elhrWTA_runWeight_andSub (ch 4) (congrFun hcs 4) (hws 4)
      rw [hw4] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j _ ann.toWord).mp heval with ⟨m₄, hm1234, hm5⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₄ _ (ws 3)).mp hm1234 with ⟨m₃, hm123, hm4⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₃ _ (ws 2)).mp hm123 with ⟨m₂, hm12, hm3⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₂ (ws 0) (ws 1)).mp hm12 with ⟨m₁, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m₁ (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m₁ m₂ (hws 1) hm2
      have hm3' := ih 2 (by rw [h2]; rfl) m₂ m₃ (hws 2) hm3
      have hm4' := ih 3 (by rw [h3]; rfl) m₃ m₄ (hws 3) hm4
      have hm5' := (orderStepAnn_eq_true_iff σ ann m₄ j).mpr hm5
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, commRuleOther, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inr ⟨(_, ann), hpT, ⟨rfl, rfl⟩,
        b₁.val, (mem_conceptsList_iff T A₀ B₀ b₁.val).mpr b₁.property,
        b₂.val, (mem_conceptsList_iff T A₀ B₀ b₂.val).mpr b₂.property,
        m₁.val, m₁.isLt, m₂.val, m₂.isLt, m₃.val, m₃.isLt, m₄.val, m₄.isLt,
        ⟨⟨⟨hm1', hm2'⟩, hm3'⟩, hm4'⟩, hm5'⟩
    | r8l a b c =>
      obtain ⟨ann, hpT, hw0⟩ := elhrWTA_runWeight_andSub (ch 0) (congrFun hcs 0) (hws 0)
      have h1 : (ch 1).root = .subConcept none b := congrFun hcs 1
      have h2 := elhrWTA_runWeight_box (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [hw0, h2, h3, h4, List.append_nil, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j ann.toWord (ws 1)).mp heval with ⟨m, hm1, hm2⟩
      have hm1' := (orderStepAnn_eq_true_iff σ ann i m).mpr hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m j (hws 1) hm2
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [beq_self_eq_true, ↓reduceIte, commRuleSubC, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(_, ann), hpT, ⟨⟨rfl, rfl⟩, rfl⟩, m.val, m.isLt, hm1', hm2'⟩)))
    | r8r _ a b c =>
      obtain ⟨ann, hpT, hw0⟩ := elhrWTA_runWeight_andSub (ch 0) (congrFun hcs 0) (hws 0)
      have h1 : (ch 1).root = .subConcept none b := congrFun hcs 1
      have h2 := elhrWTA_runWeight_box (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [hw0, h2, h3, h4, List.append_nil, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j ann.toWord (ws 1)).mp heval with ⟨m, hm1, hm2⟩
      have hm1' := (orderStepAnn_eq_true_iff σ ann i m).mpr hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m j (hws 1) hm2
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [beq_self_eq_true, ↓reduceIte, commRuleSubC, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inl (Or.inl (Or.inr
        ⟨(_, ann), hpT, ⟨⟨rfl, rfl⟩, rfl⟩, m.val, m.isLt, hm1', hm2'⟩))
    | r9 a s r b c d =>
      have h0 : (ch 0).root = .subExists a s := congrFun hcs 0
      have h1 : (ch 1).root = .ranSub s b := congrFun hcs 1
      have h2 : (ch 2).root = .subConcept (some b) c := congrFun hcs 2
      have h3 : (ch 3).root = .roleSub s r := congrFun hcs 3
      obtain ⟨ann, hpT, hw4⟩ := elhrWTA_runWeight_existsSub (ch 4) (congrFun hcs 4) (hws 4)
      rw [hw4] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j _ ann.toWord).mp heval with ⟨m₄, hm1234, hm5⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₄ _ (ws 3)).mp hm1234 with ⟨m₃, hm123, hm4⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₃ _ (ws 2)).mp hm123 with ⟨m₂, hm12, hm3⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₂ (ws 0) (ws 1)).mp hm12 with ⟨m₁, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m₁ (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m₁ m₂ (hws 1) hm2
      have hm3' := ih 2 (by rw [h2]; rfl) m₂ m₃ (hws 2) hm3
      have hm4' := ih 3 (by rw [h3]; rfl) m₃ m₄ (hws 3) hm4
      have hm5' := (orderStepAnn_eq_true_iff σ ann m₄ j).mpr hm5
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [beq_self_eq_true, ↓reduceIte, commRuleSubC, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inl (Or.inr ⟨(_, ann), hpT, ⟨rfl, rfl⟩,
        s.val, (mem_rolesList_iff T s.val).mpr s.property,
        b.val, (mem_conceptsList_iff T A₀ B₀ b.val).mpr b.property,
        m₁.val, m₁.isLt, m₂.val, m₂.isLt, m₃.val, m₃.isLt, m₄.val, m₄.isLt,
        ⟨⟨⟨hm1', hm2'⟩, hm3'⟩, hm4'⟩, hm5'⟩)
    | r10 a b r c =>
      have h0 : (ch 0).root = .subExists a r := congrFun hcs 0
      have h1 : (ch 1).root = .subConcept none b := congrFun hcs 1
      obtain ⟨ann, hpT, hw2⟩ := elhrWTA_runWeight_existsSub (ch 2) (congrFun hcs 2) (hws 2)
      have h3 := elhrWTA_runWeight_box (ch 3) (congrFun hcs 3) (hws 3)
      have h4 := elhrWTA_runWeight_box (ch 4) (congrFun hcs 4) (hws 4)
      rw [hw2, h3, h4, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j (ws 0 ++ ws 1) ann.toWord).mp heval with
        ⟨m₂, hm12, hm3⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₂ (ws 0) (ws 1)).mp hm12 with ⟨m₁, hm1, hm2⟩
      have hm1' := ih 0 (by rw [h0]; rfl) i m₁ (hws 0) hm1
      have hm2' := ih 1 (by rw [h1]; rfl) m₁ m₂ (hws 1) hm2
      have hm3' := (orderStepAnn_eq_true_iff σ ann m₂ j).mpr hm3
      simp only [KRun.root_node, encodeCommState, Option.some.injEq] at hq; rw [← hq]
      simp only [beq_self_eq_true, ↓reduceIte, commRuleSubC, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inr ⟨(_, ann), hpT, ⟨rfl, rfl⟩, m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        ⟨hm1', hm2'⟩, hm3'⟩

/-- Soundness and completeness of `commCheck`. -/
theorem commCheck_eq_true_iff (q : NormProvQuery) (σ : List ℕ) :
    commCheck (q, σ) = true ↔
      σ.Nodup ∧ (∀ x, x ∈ σ ↔ x ∈ q.2.2) ∧
        ∃ w ∈ (elhrWTA q.1 q.2.1.1 q.2.1.2).stateWeight (commInitState q.1 q.2.1.1 q.2.1.2),
          firstOcc w = σ := by
  have hnodup_iff : (σ.all fun x => σ.count x == 1) = true ↔ σ.Nodup := by
    rw [List.all_eq_true, List.nodup_iff_count_le_one]
    constructor
    · intro h x
      by_cases hx : x ∈ σ
      · exact Nat.le_of_eq (beq_iff_eq.mp (h x hx))
      · rw [List.count_eq_zero.mpr hx]; exact Nat.zero_le 1
    · intro h x hx
      have h1 : 1 ≤ σ.count x := List.count_pos_iff.mpr hx
      have h2 := h x
      exact beq_iff_eq.mpr (by omega)
  simp only [commCheck, Bool.and_eq_true, hnodup_iff, List.all_eq_true, List.contains_iff_mem,
    and_assoc]
  constructor
  · rintro ⟨hnd, hsub1, hsub2, hmem⟩
    refine ⟨hnd, fun x => ⟨hsub1 x, hsub2 x⟩, ?_⟩
    have hv := commReachFrom_sound q.1 q.2.1.1 q.2.1.2 σ _ hmem
    obtain ⟨w, hw, heval⟩ := commItemValid_unique (q := commInitState q.1 q.2.1.1 q.2.1.2)
      rfl ⟨0, Nat.zero_lt_succ _⟩ ⟨σ.length, Nat.lt_succ_self _⟩ hv
    have hacc : w ∈ (orderNFA σ).accepts := by
      rw [NFA.mem_accepts]; exact ⟨⟨σ.length, Nat.lt_succ_self _⟩, rfl, heval⟩
    exact ⟨w, hw, (mem_orderNFA_accepts_iff hnd w).mp hacc⟩
  · rintro ⟨hnd, heqv, w, hw, hfo⟩
    refine ⟨hnd, fun x hx => (heqv x).mp hx, fun x hx => (heqv x).mpr hx, ?_⟩
    obtain ⟨ρ, hroot, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
    have hacc : w ∈ (orderNFA σ).accepts := (mem_orderNFA_accepts_iff hnd w).mpr hfo
    rw [NFA.mem_accepts] at hacc
    rcases hacc with ⟨f, hf, heval⟩
    have hf' : f = ⟨σ.length, Nat.lt_succ_self _⟩ := hf
    subst hf'
    exact commReach_complete q.1 q.2.1.1 q.2.1.2 σ ρ (by rw [hroot]; rfl)
      ⟨0, Nat.zero_lt_succ _⟩ ⟨σ.length, Nat.lt_succ_self _⟩ hrun heval

/-! ### Multi-Tape Turing-Machine Polynomial-Time Certificate and Theorem 4 -/

@[fun_prop]
private theorem computableInPolyTime_commStates :
    ComputableInPolyTime commStates encCommDPPar (encList encCommStateCode) := by
  unfold commStates
  have h0 : ComputableInPolyTime
      (fun par : CommDPPar =>
        (optConceptsList par.1.1 par.1.2.1 par.1.2.2).flatMap fun x =>
          (optConceptsList par.1.1 par.1.2.1 par.1.2.2).map fun y => ((0, x), y))
      encCommDPPar (encList encCommStateCode) := by fun_prop
  have h1 : ComputableInPolyTime
      (fun par : CommDPPar =>
        (optConceptsList par.1.1 par.1.2.1 par.1.2.2).flatMap fun x =>
          (rolesList par.1.1).map fun r => ((1, x), some r))
      encCommDPPar (encList encCommStateCode) := by fun_prop
  have h2 : ComputableInPolyTime
      (fun par : CommDPPar =>
        (rolesList par.1.1).flatMap fun r =>
          (rolesList par.1.1).map fun s => ((2, some r), some s))
      encCommDPPar (encList encCommStateCode) := by fun_prop
  have h3 : ComputableInPolyTime
      (fun par : CommDPPar =>
        (rolesList par.1.1).flatMap fun r =>
          (conceptsList par.1.1 par.1.2.1 par.1.2.2).map fun a => ((3, some r), some a))
      encCommDPPar (encList encCommStateCode) := by fun_prop
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' h0 h1) h2) h3

@[fun_prop]
private theorem computableInPolyTime_commUniverse :
    ComputableInPolyTime commUniverse encCommDPPar (encList encCommDPItem) := by
  unfold commUniverse
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_commBase :
    ComputableInPolyTime (fun p : CommDPPar × CommDPItem => commBase p.1 p.2)
      (encPair encCommDPPar encCommDPItem) encBool := by
  unfold commBase
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_commRuleSubC :
    ComputableInPolyTime
      (fun p : (CommDPPar × List CommDPItem) × ((OptConcept × OptConcept) × (ℕ × ℕ)) =>
        commRuleSubC p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encCommDPPar (encList encCommDPItem))
        (encPair (encPair (encOption encNat) (encOption encNat)) (encPair encUnary encUnary)))
      encBool := by
  unfold commRuleSubC
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_commRuleOther :
    ComputableInPolyTime
      (fun p : (CommDPPar × List CommDPItem) × ((ℕ × (OptConcept × OptConcept)) × (ℕ × ℕ)) =>
        commRuleOther p.1.1 p.1.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encCommDPPar (encList encCommDPItem))
        (encPair (encPair encUnary (encPair (encOption encNat) (encOption encNat)))
          (encPair encUnary encUnary)))
      encBool := by
  unfold commRuleOther
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_commStep :
    ComputableInPolyTime (fun p : CommDPPar × List CommDPItem => commStep p.1 p.2)
      (encPair encCommDPPar (encList encCommDPItem)) (encList encCommDPItem) := by
  have hder : ComputableInPolyTime
      (fun p : (CommDPPar × List CommDPItem) × CommDPItem => commDerived p.1.1 p.1.2 p.2)
      (encPair (encPair encCommDPPar (encList encCommDPItem)) encCommDPItem) encBool := by
    unfold commDerived
    have h1 : ComputableInPolyTime
        (fun p : (CommDPPar × List CommDPItem) × CommDPItem =>
          commRuleSubC p.1.1 p.1.2 p.2.1.1.2 p.2.1.2 p.2.2.1 p.2.2.2)
        (encPair (encPair encCommDPPar (encList encCommDPItem)) encCommDPItem) encBool :=
      computableInPolyTime_comp_apply
        (g := fun p : (CommDPPar × List CommDPItem) × CommDPItem =>
          (p.1, ((p.2.1.1.2, p.2.1.2), p.2.2)))
        computableInPolyTime_commRuleSubC (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun p : (CommDPPar × List CommDPItem) × CommDPItem =>
          commRuleOther p.1.1 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2.1 p.2.2.2)
        (encPair (encPair encCommDPPar (encList encCommDPItem)) encCommDPItem) encBool :=
      computableInPolyTime_comp_apply
        (g := fun p : (CommDPPar × List CommDPItem) × CommDPItem =>
          (p.1, ((p.2.1.1.1, (p.2.1.1.2, p.2.1.2)), p.2.2)))
        computableInPolyTime_commRuleOther (by fun_prop)
    fun_prop
  unfold commStep
  exact ComputableInPolyTime.filterWithInput
    (computableInPolyTime_commUniverse.comp (ComputableInPolyTime.fst _ _)) hder

@[fun_prop]
private theorem computableInPolyTime_commReach :
    ComputableInPolyTime commReach encCommDPPar (encList encCommDPItem) := by
  exact ComputableInPolyTime.iterateWith
    ComputableInPolyTime.id'
    (by fun_prop)
    (ComputableInPolyTime.const [])
    computableInPolyTime_commStep
    computableInPolyTime_commUniverse.polyBounded_length
    (fun par i _ => length_encList_sublist encCommDPItem (commReachFrom_sublist par i))

/-- Native multi-tape Turing-machine polynomial-time certificate for `commCheck`. -/
@[fun_prop]
theorem computableInPolyTime_commCheck :
    ComputableInPolyTime commCheck (encPair encNormProvQuery (encList encNat)) encBool := by
  unfold commCheck
  have hreach : ComputableInPolyTime
      (fun p : NormProvQuery × List ℕ => commReach ((p.1.1, p.1.2.1), p.2))
      (encPair encNormProvQuery (encList encNat)) (encList encCommDPItem) :=
    computableInPolyTime_comp_apply
      (g := fun p : NormProvQuery × List ℕ => ((p.1.1, p.1.2.1), p.2))
      computableInPolyTime_commReach (by fun_prop)
  fun_prop

private theorem length_encList_nodup_subset_le {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
      (encList enc l₁).length ≤ (encList enc l₂).length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    rcases List.append_of_mem ha with ⟨u, v, rfl⟩
    have ht : ∀ x ∈ t, x ∈ u ++ v := fun x hx => by
      have hm := hsub x (List.mem_cons_of_mem a hx)
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with hu | rfl | hv
      · exact Or.inl hu
      · exact absurd hx hnd.1
      · exact Or.inr hv
    have ih := length_encList_nodup_subset_le enc hnd.2 ht
    have hsplit : (encList enc (u ++ a :: v)).length =
        (encList enc (u ++ v)).length + (2 * (enc a).length + 1) := by
      simp only [encList_append, encList_cons, List.length_append, length_frame]
      omega
    simp only [encList_cons, List.length_append, length_frame, hsplit]
    omega

/-- **Theorem 4 (normalized form, `main.tex:1159-1161`)**: Deciding commutative Trio provenance
`T ⊨ (A₀ ⊑ B₀, m)` on normalized $\mathcal{ELH}^r$ TBoxes belongs to `Cslib.Complexity.NP`. -/
theorem thm_commProvenanceNorm_mem_NP :
    CommProvenanceNorm ∈ NP encNormProvQuery := by
  refine mem_NP_of_check (p := Polynomial.X) (Decoder.list Decoder.nat)
    computableInPolyTime_commCheck (fun q σ hcheck => ?_) (fun q hq => ?_)
  · obtain ⟨hnd, heqv, w, hw, hfo⟩ := (commCheck_eq_true_iff q σ).mp hcheck
    obtain ⟨ρ, hroot, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
    have hrep : trioRep w = trioRep q.2.2 := by
      ext x
      rw [mem_trioRep, mem_trioRep, ← mem_firstOcc, hfo, heqv]
    exact (thm_aut_prov q.1 q.2.1.1 q.2.1.2 (trioRep q.2.2)).mp ⟨ρ, hroot, w, hrun, hrep⟩
  · obtain ⟨ρ, hroot, w, hrun, hrep⟩ :=
      (thm_aut_prov q.1 q.2.1.1 q.2.1.2 (trioRep q.2.2)).mpr hq
    let σ := firstOcc w
    have hnd : σ.Nodup := nodup_firstOcc w
    have heqv : ∀ x, x ∈ σ ↔ x ∈ q.2.2 := fun x => by
      have hmem : x ∈ trioRep w ↔ x ∈ trioRep q.2.2 := by rw [hrep]
      simpa [σ, mem_firstOcc] using hmem
    refine ⟨σ, (commCheck_eq_true_iff q σ).mpr
      ⟨hnd, heqv, w, (WTA.mem_stateWeight_iff _).mpr ⟨ρ, hroot, hrun⟩, rfl⟩, ?_⟩
    have h1 := length_encList_nodup_subset_le encNat hnd (fun x hx => (heqv x).mp hx)
    have h2 := length_encList_le_encNormProvQuery q
    simp only [Polynomial.eval_X]
    omega

/-- **Theorem 4 (`main.tex:1159-1161`)**: Deciding commutative Trio provenance
$\mathcal{T} \models (A_0 \sqsubseteq B_0, m)$ on arbitrary annotated $\mathcal{ELH}^r$ TBoxes
belongs to `Cslib.Complexity.NP`. -/
theorem thm_commProvenance_mem_NP :
    CommProvenance ∈ NP encProvQuery :=
  polyTimeReducible_commProvenance.mem_NP thm_commProvenanceNorm_mem_NP

end Papers.arxiv_2108_12774
