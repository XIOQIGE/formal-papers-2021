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
public import Papers.arxiv_2108_12774.NonCommutative
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Theorem 5: Non-Commutative Left-Absorbing $\mathcal{ELH}^r$ Provenance Is in `P`

This module proves **Theorem 5** (`main.tex:1195-1197`) of `arXiv:2108.12774`: deciding whether
$\mathcal{T} \models_{\mathrm{LA}} (A_0 \sqsubseteq B_0, m)$ in the non-commutative left-absorbing
provenance semiring belongs to `Cslib.Complexity.P`, for normalized TBoxes
(`thm_laProvenanceNorm_mem_P`), arbitrary annotated $\mathcal{ELH}^r$ TBoxes with raw monomial
lists (`thm_laProvenance_mem_P`), and canonical `LeftAbsorbMonomial` inputs
(`thm_laProvenanceMon_mem_P`).

Because multiplication is non-commutative and left-absorbing, every monomial $m$ has a unique
duplicate-free ordering $\sigma = \mathrm{firstOcc}(m)$, eliminating the nondeterministic guess of
Theorem 4. Computing $\sigma$ in polynomial time (`firstOccList`) and running a polynomial-time
monotonic fixpoint dynamic program (`laReach`) for the product of the 4-tag WTA `elhrWTALA T A₀ B₀`
with the $(|\sigma| + 1)$-state ordering NFA `orderNFA σ` decides membership in `P`.

## Main definitions

* `firstOccList`: polynomial-time executable duplicate-free first-occurrence ordering.
* `laReach`: polynomial-time least-fixpoint reachability table for `elhrWTALA × orderNFA`.
* `laDecide`: polynomial-time decider for `LAProvenanceNorm`.

## Main results

* `laDecide_eq_true_iff`: exact soundness and completeness of `laDecide`.
* `computableInPolyTime_laDecide`: native multi-tape Turing-machine polynomial-time certificate.
* `thm_laProvenanceNorm_mem_P`: `LAProvenanceNorm ∈ Cslib.Complexity.P encNormProvQuery`.
* `thm_laProvenance_mem_P`: **Theorem 5**: `LAProvenance ∈ Cslib.Complexity.P encProvQuery`.
* `thm_laProvenanceMon_mem_P`: **Theorem 5** (canonical monomial form):
  `LAProvenanceMon ∈ Cslib.Complexity.P encProvQueryLA`.
-/

public section

namespace Papers.arxiv_2108_12774

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial-Time First-Occurrence Ordering -/

/-- Executable left-fold computation of `firstOcc`. -/
@[expose] def firstOccList (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

theorem firstOccList_eq_firstOcc (l : List ℕ) : firstOccList l = firstOcc l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys x ih =>
    simp only [firstOccList, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]
    by_cases hx : x ∈ firstOcc ys
    · have hc : (firstOcc ys).contains x = true := List.contains_iff_mem.mpr hx
      rw [hc]
      simp only [↓reduceIte]
      rw [← firstOcc_append_firstOcc_left]
      have heq := firstOcc_append_eq_left_of_subset (u := firstOcc ys) (v := [x]) fun a ha => by
        rw [List.mem_singleton] at ha; subst ha; exact hx
      rw [firstOcc_eq_self_of_nodup (nodup_firstOcc ys)] at heq
      exact heq.symm
    · have hc : (firstOcc ys).contains x = false := by
        cases h : (firstOcc ys).contains x
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hx
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← firstOcc_append_firstOcc_left]
      have hnd : (firstOcc ys ++ [x]).Nodup := by
        rw [List.nodup_append]
        refine ⟨nodup_firstOcc ys, List.nodup_singleton x, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        exact fun heq => hx (heq ▸ ha)
      exact (firstOcc_eq_self_of_nodup hnd).symm

private theorem length_encList_nodup_subset_le_la {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
      (encList enc l₁).length ≤ (encList enc l₂).length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    rcases List.append_of_mem (hsub a List.mem_cons_self) with ⟨u, v, rfl⟩
    have ht : ∀ x ∈ t, x ∈ u ++ v := fun x hx => by
      have hm := hsub x (List.mem_cons_of_mem a hx)
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with hu | rfl | hv
      · exact Or.inl hu
      · exact absurd hx hnd.1
      · exact Or.inr hv
    have ih := length_encList_nodup_subset_le_la enc hnd.2 ht
    have hsplit : (encList enc (u ++ a :: v)).length =
        (encList enc (u ++ v)).length + (2 * (enc a).length + 1) := by
      simp only [encList_append, encList_cons, List.length_append, length_frame]; omega
    simp only [encList_cons, List.length_append, length_frame, hsplit]; omega

@[fun_prop]
theorem computableInPolyTime_firstOccList :
    ComputableInPolyTime firstOccList (encList encNat) (encList encNat) := by
  unfold firstOccList
  apply ComputableInPolyTime.foldl'
    (encA := encNat) (encB := encList encNat) (encL := encList encNat)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])
    (by fun_prop)
    (B := fun l => (encList encNat l).length)
    PolyBounded.self
  intro l i _
  have hEq : (l.take i).foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) [] =
      firstOcc (l.take i) := firstOccList_eq_firstOcc (l.take i)
  rw [hEq]
  exact length_encList_nodup_subset_le_la encNat (nodup_firstOcc _) fun x hx =>
    List.mem_of_mem_take ((mem_firstOcc _ _).mp hx)

/-! ### Tag4 and Bool Numerical Encodings -/

/-- Unary numerical code for `Tag4` (`z0 = 0, pure = 1, lead = 2, mid = 3`). -/
@[expose] def tag4ToNat : Tag4 → ℕ
  | .z0 => 0 | .pure => 1 | .lead => 2 | .mid => 3

/-- Inverse decoding `ℕ → Tag4`. -/
@[expose] def natToTag4 : ℕ → Tag4
  | 0 => .z0 | 1 => .pure | 2 => .lead | _ => .mid

private theorem tag4ToNat_natToTag4 {n : ℕ} (hn : n ∈ ([0, 1, 2, 3] : List ℕ)) :
    tag4ToNat (natToTag4 n) = n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> rfl

/-- Executable multiplication on `Tag4` codes `0..3`. -/
@[expose] def tag4MulNat (a b : ℕ) : ℕ :=
  if a == 0 then b else if b == 0 then a else if a == 1 then (if b == 1 then 1 else 3) else a

private theorem tag4MulNat_eq (a b : Tag4) :
    tag4MulNat (tag4ToNat a) (tag4ToNat b) = tag4ToNat (Tag4.mul a b) := by
  cases a <;> cases b <;> rfl

/-- Unary numerical code for `Bool` (`false = 0, true = 1`). -/
@[expose] def boolToNat (b : Bool) : ℕ := if b then 1 else 0

private theorem boolToNat_eq_iff (b₁ b₂ : Bool) : boolToNat b₁ = boolToNat b₂ ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolToNat]

/-- Numerical code for `eTag b` (`true ↦ 0 (.z0), false ↦ 1 (.pure)`). -/
@[expose] def eTagNat (b : Bool) : ℕ := if b then 0 else 1

private theorem eTagNat_eq (b : Bool) : eTagNat b = tag4ToNat (eTag b) := by cases b <;> rfl

/-- Numerical code for `annTag ann` (`none ↦ 0, some _ ↦ 1`). -/
@[expose] def annTagNat (ann : Annotation) : ℕ := eTagNat (!ann.isSome)

private theorem annTagNat_eq (ann : Annotation) : annTagNat ann = tag4ToNat (annTag ann) := by
  cases ann <;> rfl

private theorem not_isSome_eq_isNone (ann : Annotation) : (!ann.isSome) = ann.isNone := by
  cases ann <;> rfl

@[fun_prop]
private theorem computableInPolyTime_tag4MulNat {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => tag4MulNat (a x) (b x)) encIn encUnary := by
  unfold tag4MulNat; fun_prop

@[fun_prop]
private theorem computableInPolyTime_boolToNat {γ : Type} {encIn : γ ↪ List Bool} {b : γ → Bool}
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => boolToNat (b x)) encIn encUnary := by unfold boolToNat; fun_prop

@[fun_prop]
private theorem computableInPolyTime_eTagNat {γ : Type} {encIn : γ ↪ List Bool} {b : γ → Bool}
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => eTagNat (b x)) encIn encUnary := by unfold eTagNat; fun_prop

@[fun_prop]
private theorem computableInPolyTime_annTagNat {γ : Type} {encIn : γ ↪ List Bool}
    {ann : γ → Annotation} (hann : ComputableInPolyTime ann encIn encAnnotation) :
    ComputableInPolyTime (fun x => annTagNat (ann x)) encIn encUnary := by
  unfold annTagNat; fun_prop

/-! ### Dynamic-Programming Item Encoding for `elhrWTALA × orderNFA` -/

/-- Parameter tuple `((T, (A₀, B₀)), σ)` for the left-absorbing WTA × `orderNFA` product DP. -/
abbrev LADPPar := (NormTBox × (ℕ × ℕ)) × List ℕ

/-- Binary encoding of `LADPPar`. -/
abbrev encLADPPar : LADPPar ↪ List Bool :=
  encPair (encPair encNormTBox (encPair encNat encNat)) (encList encNat)

/-- Flat state code `(((tag, aux), x), y)` for internal `LAState`s (`tag ∈ {0,1,2,3,4}`). -/
abbrev LAStateCode := ((ℕ × ℕ) × OptConcept) × OptConcept

/-- Binary encoding of `LAStateCode` (tag and aux in unary; names in binary). -/
abbrev encLAStateCode : LAStateCode ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encOption encNat)) (encOption encNat)

/-- Flat item `(stateCode, (i, j))` representing an internal `LAState` paired with an `orderNFA σ`
transition `(i, j)`. -/
abbrev LADPItem := LAStateCode × (ℕ × ℕ)

/-- Binary encoding of `LADPItem`. -/
abbrev encLADPItem : LADPItem ↪ List Bool :=
  encPair encLAStateCode (encPair encUnary encUnary)

/-- Constructor for a flat left-absorbing DP item `((((tag, aux), x), y), (i, j))`. -/
@[expose] def mkLAItem (tag aux : ℕ) (x y : OptConcept) (i j : ℕ) : LADPItem :=
  ((((tag, aux), x), y), (i, j))

@[fun_prop]
private theorem computableInPolyTime_mkLAItem {γ : Type} {encIn : γ ↪ List Bool}
    (tag : ℕ) {aux : γ → ℕ} {x y : γ → OptConcept} {i j : γ → ℕ}
    (haux : ComputableInPolyTime aux encIn encUnary)
    (hx : ComputableInPolyTime x encIn (encOption encNat))
    (hy : ComputableInPolyTime y encIn (encOption encNat))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => mkLAItem tag (aux a) (x a) (y a) (i a) (j a))
      encIn encLADPItem := by
  unfold mkLAItem; fun_prop

/-! ### Finite Universe, Base Reachability, and 14-Rule Closure -/

/-- Polynomial-size universe list of all internal `(LAState, i, j)` product items. -/
@[expose] def laUniverse (par : LADPPar) : List LADPItem :=
  let T := par.1.1; let A₀ := par.1.2.1; let B₀ := par.1.2.2; let σ := par.2
  let opts := optConceptsList T A₀ B₀; let rs := rolesList T
  let idx := List.range (σ.length + 1)
  let tags4 : List ℕ := [0, 1, 2, 3]; let tags2 : List ℕ := [0, 1]
  let states : List LAStateCode :=
    (tags4.flatMap fun t => opts.map fun y => (((0, t), none), y)) ++
    (tags4.flatMap fun t => rs.map fun r => (((1, t), none), some r)) ++
    (tags2.flatMap fun e => rs.flatMap fun s => opts.map fun y => (((2, e), some s), y)) ++
    (tags2.flatMap fun e => rs.flatMap fun s => rs.map fun r => (((3, e), some s), some r)) ++
    (tags2.flatMap fun e => rs.flatMap fun s => rs.map fun r => (((4, e), some s), some r))
  states.flatMap fun q => idx.flatMap fun i => idx.map fun j => (q, (i, j))

/-- Base exit-weight reachability for an internal `LAState` item in `elhrWTALA × orderNFA`. -/
@[expose] def laBase (par : LADPPar) (item : LADPItem) : Bool :=
  let A₀ := par.1.2.1
  let tag := item.1.1.1.1; let aux := item.1.1.1.2; let x := item.1.1.2; let y := item.1.2
  (item.2.1 == item.2.2) &&
    ((tag == 0 && aux == 0 && x == none && y == none) ||
     (tag == 0 && aux == 2 && x == none && y == some A₀) ||
     (tag == 4 && aux == 1 && x == y))

/-- One-step closure for `subAt0` and `andAt0` (`tag = 0`). -/
@[expose] def laRuleAt0CSubAnd (par : LADPPar) (S : List LADPItem)
    (tg : ℕ) (y : OptConcept) (i j : ℕ) : Bool :=
  let T := par.1.1; let σ := par.2; let idx := List.range (σ.length + 1)
  let tags4 : List ℕ := [0, 1, 2, 3]
  let rSub := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 0 && some c.2.2 == y &&
      tags4.any fun t => tag4MulNat t (annTagNat p.2) == tg &&
        idx.any fun m => S.contains (mkLAItem 0 t none c.1.2 i m) && orderStepAnn σ p.2 m j
  let rAnd := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 1 && some c.2.2 == y &&
      tags4.any fun t₁ => tags4.any fun t₂ =>
        tag4MulNat (tag4MulNat t₁ t₂) (annTagNat p.2) == tg &&
          idx.any fun m₁ => idx.any fun m₂ =>
            S.contains (mkLAItem 0 t₁ none c.1.2 i m₁) &&
            S.contains (mkLAItem 0 t₂ none c.2.1 m₁ m₂) && orderStepAnn σ p.2 m₂ j
  rSub || rAnd

/-- One-step closure for `exAt0Ran` and `exAt0Top` (`tag = 0`). -/
@[expose] def laRuleAt0CEx (par : LADPPar) (S : List LADPItem)
    (tg : ℕ) (y : OptConcept) (i j : ℕ) : Bool :=
  let T := par.1.1; let σ := par.2; let rs := rolesList T
  let idx := List.range (σ.length + 1)
  let tags4 : List ℕ := [0, 1, 2, 3]; let tags2 : List ℕ := [0, 1]
  T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 2 && some c.2.2 == y &&
      tags4.any fun t₁ => tags2.any fun e₂ => tags2.any fun e₃ =>
        tag4MulNat t₁ (eTagNat ((e₂ == 1) && (e₃ == 1) && !p.2.isSome)) == tg &&
          rs.any fun s => idx.any fun m₁ => idx.any fun m₂ => idx.any fun m₃ =>
            S.contains (mkLAItem 1 t₁ none (some s) i m₁) &&
            S.contains (mkLAItem 4 e₂ (some s) c.1.2 m₁ m₂) &&
            (S.contains (mkLAItem 2 e₃ (some s) c.2.1 m₂ m₃) ||
             S.contains (mkLAItem 0 (eTagNat (e₃ == 1)) none c.2.1 m₂ m₃)) &&
            orderStepAnn σ p.2 m₃ j

/-- One-step closure for `subRan`, `ranStep`, `andRanRan`, `andRanTop`, `andTopRan` (`tag = 2`). -/
@[expose] def laRuleRanCSubAnd (par : LADPPar) (S : List LADPItem)
    (e : ℕ) (x y : OptConcept) (i j : ℕ) : Bool :=
  let T := par.1.1; let σ := par.2; let idx := List.range (σ.length + 1)
  let tags2 : List ℕ := [0, 1]
  let rSub := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 0 && some c.2.2 == y &&
      tags2.any fun e₁ => boolToNat ((e₁ == 1) && !p.2.isSome) == e &&
        idx.any fun m => S.contains (mkLAItem 2 e₁ x c.1.2 i m) && orderStepAnn σ p.2 m j
  let rRan := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 5 && some c.2.2 == y &&
      tags2.any fun e₁ => boolToNat ((e₁ == 1) && !p.2.isSome) == e &&
        idx.any fun m => S.contains (mkLAItem 4 e₁ x c.1.2 i m) && orderStepAnn σ p.2 m j
  let rAnd := T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 1 && some c.2.2 == y &&
      tags2.any fun e₁ => tags2.any fun e₂ =>
        boolToNat ((e₁ == 1) && (e₂ == 1) && !p.2.isSome) == e &&
          idx.any fun m₁ => idx.any fun m₂ =>
            ((S.contains (mkLAItem 2 e₁ x c.1.2 i m₁) &&
              S.contains (mkLAItem 2 e₂ x c.2.1 m₁ m₂)) ||
             (S.contains (mkLAItem 2 e₁ x c.1.2 i m₁) &&
              S.contains (mkLAItem 0 (eTagNat (e₂ == 1)) none c.2.1 m₁ m₂)) ||
             (S.contains (mkLAItem 0 (eTagNat (e₁ == 1)) none c.1.2 i m₁) &&
              S.contains (mkLAItem 2 e₂ x c.2.1 m₁ m₂))) &&
            orderStepAnn σ p.2 m₂ j
  rSub || rRan || rAnd

/-- One-step closure for `exRanRan` and `exRanTop` (`tag = 2`). -/
@[expose] def laRuleRanCEx (par : LADPPar) (S : List LADPItem)
    (e : ℕ) (x y : OptConcept) (i j : ℕ) : Bool :=
  let T := par.1.1; let σ := par.2; let rs := rolesList T
  let idx := List.range (σ.length + 1); let tags2 : List ℕ := [0, 1]
  T.any fun p =>
    let c := p.1.toCode
    c.1.1 == 2 && some c.2.2 == y &&
      tags2.any fun e₁ => tags2.any fun e₂ => tags2.any fun e₃ =>
        boolToNat ((e₁ == 1) && (e₂ == 1) && (e₃ == 1) && !p.2.isSome) == e &&
          rs.any fun s => idx.any fun m₁ => idx.any fun m₂ => idx.any fun m₃ =>
            S.contains (mkLAItem 3 e₁ x (some s) i m₁) &&
            S.contains (mkLAItem 4 e₂ (some s) c.1.2 m₁ m₂) &&
            (S.contains (mkLAItem 2 e₃ (some s) c.2.1 m₂ m₃) ||
             S.contains (mkLAItem 0 (eTagNat (e₃ == 1)) none c.2.1 m₂ m₃)) &&
            orderStepAnn σ p.2 m₃ j

/-- One-step closure for `subExAt0` (`tag = 1`), `subExRan` (`tag = 3`), and `roleStep`
(`tag = 4`). -/
@[expose] def laRuleOther (par : LADPPar) (S : List LADPItem)
    (tag aux : ℕ) (x y : OptConcept) (i j : ℕ) : Bool :=
  let T := par.1.1; let σ := par.2; let idx := List.range (σ.length + 1)
  let tags4 : List ℕ := [0, 1, 2, 3]; let tags2 : List ℕ := [0, 1]
  if tag == 1 then
    T.any fun p =>
      let c := p.1.toCode
      c.1.1 == 3 && some c.2.2 == y &&
        tags4.any fun t => tag4MulNat t (annTagNat p.2) == aux &&
          idx.any fun m => S.contains (mkLAItem 0 t none c.1.2 i m) && orderStepAnn σ p.2 m j
  else if tag == 3 then
    T.any fun p =>
      let c := p.1.toCode
      c.1.1 == 3 && some c.2.2 == y &&
        tags2.any fun e₁ => boolToNat ((e₁ == 1) && !p.2.isSome) == aux &&
          idx.any fun m => S.contains (mkLAItem 2 e₁ x c.1.2 i m) && orderStepAnn σ p.2 m j
  else
    T.any fun p =>
      let c := p.1.toCode
      c.1.1 == 4 && some c.2.2 == y &&
        tags2.any fun e₁ => boolToNat ((e₁ == 1) && !p.2.isSome) == aux &&
          idx.any fun m => S.contains (mkLAItem 4 e₁ x c.1.2 i m) && orderStepAnn σ p.2 m j

/-- Combined one-step derivation predicate on `LADPItem`. -/
@[expose] def laDerived (par : LADPPar) (S : List LADPItem) (item : LADPItem) : Bool :=
  let tag := item.1.1.1.1; let aux := item.1.1.1.2; let x := item.1.1.2; let y := item.1.2
  let i := item.2.1; let j := item.2.2
  S.contains item || laBase par item ||
    if tag == 0 then laRuleAt0CSubAnd par S aux y i j || laRuleAt0CEx par S aux y i j
    else if tag == 2 then laRuleRanCSubAnd par S aux x y i j || laRuleRanCEx par S aux x y i j
    else laRuleOther par S tag aux x y i j

/-- One monotonic fixpoint pass filtering `laUniverse par`. -/
@[expose] def laStep (par : LADPPar) (S : List LADPItem) : List LADPItem :=
  (laUniverse par).filter fun item => laDerived par S item

/-- Iterated reachability list after `n` passes. -/
@[expose] def laReachFrom (par : LADPPar) (n : ℕ) : List LADPItem :=
  (laStep par)^[n] []

/-- Least fixpoint of `laStep par`. -/
@[expose] def laReach (par : LADPPar) : List LADPItem :=
  laReachFrom par ((laUniverse par).length + 1)

/-- Polynomial-time decider for `LAProvenanceNorm`: computes the canonical ordering
`σ = firstOccList q.2.2` and checks whether `(at0C .lead (some B₀), (0, σ.length))` is reached. -/
@[expose] def laDecide (q : NormProvQuery) : Bool :=
  let σ := firstOccList q.2.2
  (laReach ((q.1, q.2.1), σ)).contains (mkLAItem 0 2 none (some q.2.1.2) 0 σ.length)

/-! ### Fixpoint Stabilization of `laReach` -/

private theorem laReachFrom_sublist (par : LADPPar) (n : ℕ) :
    List.Sublist (laReachFrom par n) (laUniverse par) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ k =>
    simp only [laReachFrom, Function.iterate_succ_apply', laStep]
    exact List.filter_sublist

private theorem laReachFrom_subset_succ (par : LADPPar) (n : ℕ) :
    laReachFrom par n ⊆ laReachFrom par (n + 1) := by
  intro item hmem
  rw [laReachFrom, Function.iterate_succ_apply', laStep, List.mem_filter]
  refine ⟨(laReachFrom_sublist par n).subset hmem, ?_⟩
  simp only [laDerived, Bool.or_eq_true, List.contains_iff_mem]
  exact Or.inl (Or.inl hmem)

private theorem laDerived_congr (par : LADPPar) {S₁ S₂ : List LADPItem}
    (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) (item : LADPItem) :
    laDerived par S₁ item = laDerived par S₂ item := by
  have hc : ∀ x, S₁.contains x = S₂.contains x := fun x => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h x
  simp only [laDerived, laRuleAt0CSubAnd, laRuleAt0CEx, laRuleRanCSubAnd, laRuleRanCEx,
    laRuleOther, hc]

private theorem laStep_congr (par : LADPPar) {S₁ S₂ : List LADPItem}
    (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : laStep par S₁ = laStep par S₂ :=
  List.filter_congr fun item _ => laDerived_congr par h item

private theorem laReach_fixed (par : LADPPar) :
    laStep par (laReach par) = laReach par := by
  let s (n : ℕ) := (laReachFrom par n).toFinset
  have hincl (n : ℕ) : s n ⊆ s (n + 1) := fun x hx =>
    List.mem_toFinset.mpr (laReachFrom_subset_succ par n (List.mem_toFinset.mp hx))
  have hmono : Monotone fun n => (s n).card :=
    monotone_nat_of_le_succ fun n => Finset.card_le_card (hincl n)
  have hbound (n : ℕ) : (s n).card ≤ (laUniverse par).length := by
    have hsub : s n ⊆ (laUniverse par).toFinset := fun x hx =>
      List.mem_toFinset.mpr ((laReachFrom_sublist par n).subset (List.mem_toFinset.mp hx))
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  have hnext (n : ℕ) (heq : (s n).card = (s (n + 1)).card) :
      laReachFrom par (n + 1) = laReachFrom par (n + 2) := by
    have hs : s n = s (n + 1) := Finset.eq_of_subset_of_card_le (hincl n) heq.ge
    have hm : ∀ x, x ∈ laReachFrom par n ↔ x ∈ laReachFrom par (n + 1) := fun x => by
      simpa only [s, List.mem_toFinset] using Finset.ext_iff.mp hs x
    simpa only [laReachFrom, Function.iterate_succ_apply'] using laStep_congr par hm
  have hstab (n : ℕ) (heq : (s n).card = (s (n + 1)).card) :
      (s (n + 1)).card = (s (n + 2)).card := by simp only [s, hnext n heq]
  have hc := Nat.stabilises_of_monotone hmono hbound hstab
    (n := (laUniverse par).length + 1) (by omega)
  simpa only [laReach, laReachFrom, Function.iterate_succ_apply'] using
    (hnext (laUniverse par).length hc.symm).symm

/-! ### Semantics: Exact Equivalence of `laReach` with `elhrWTALA × orderNFA` -/

/-- Encode an internal `LAState` into its flat `LAStateCode` representation. -/
private def encodeLAState {T : NormTBox} {A₀ B₀ : ℕ} :
    LAState T A₀ B₀ → Option LAStateCode
  | .at0C t X => some (((0, tag4ToNat t), none), optSubToConcept X)
  | .at0R t r => some (((1, tag4ToNat t), none), some r.val)
  | .ranC e s X => some (((2, boolToNat e), some s.val), optSubToConcept X)
  | .ranR e s r => some (((3, boolToNat e), some s.val), some r.val)
  | .roleSub e s r => some (((4, boolToNat e), some s.val), some r.val)
  | _ => none

private theorem tag4ToNat_mem (t : Tag4) : tag4ToNat t ∈ ([0, 1, 2, 3] : List ℕ) := by
  cases t <;> simp [tag4ToNat]

private theorem boolToNat_mem (b : Bool) : boolToNat b ∈ ([0, 1] : List ℕ) := by
  cases b <;> simp [boolToNat]

private theorem mem_laUniverse_of_encode {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ}
    {q : LAState T A₀ B₀} {qc : LAStateCode}
    (hq : encodeLAState q = some qc) (i j : Fin (σ.length + 1)) :
    (qc, (i.val, j.val)) ∈ laUniverse ((T, (A₀, B₀)), σ) := by
  have hmem_opt : ∀ X : Option (conceptsOf T A₀ B₀),
      optSubToConcept X ∈ optConceptsList T A₀ B₀
    | none => by simp
    | some A =>
      some_mem_optConceptsList_of_mem ((mem_conceptsList_iff T A₀ B₀ A.val).mpr A.property)
  simp only [laUniverse, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_range]
  refine ⟨qc, ?_, i.val, i.isLt, j.val, j.isLt, rfl⟩
  cases q with
  | box | ax _ => cases hq
  | at0C t X =>
    injection hq with hq'; subst hq'
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨tag4ToNat t, tag4ToNat_mem t, _, hmem_opt X, rfl⟩)))
  | at0R t r =>
    injection hq with hq'; subst hq'
    exact Or.inl (Or.inl (Or.inl (Or.inr
      ⟨tag4ToNat t, tag4ToNat_mem t, r.val, (mem_rolesList_iff T r.val).mpr r.property, rfl⟩)))
  | ranC e s X =>
    injection hq with hq'; subst hq'
    exact Or.inl (Or.inl (Or.inr ⟨boolToNat e, boolToNat_mem e, s.val,
      (mem_rolesList_iff T s.val).mpr s.property, _, hmem_opt X, rfl⟩))
  | ranR e s r =>
    injection hq with hq'; subst hq'
    exact Or.inl (Or.inr ⟨boolToNat e, boolToNat_mem e, s.val,
      (mem_rolesList_iff T s.val).mpr s.property, r.val, (mem_rolesList_iff T r.val).mpr r.property,
      rfl⟩)
  | roleSub e s r =>
    injection hq with hq'; subst hq'
    exact Or.inr ⟨boolToNat e, boolToNat_mem e, s.val,
      (mem_rolesList_iff T s.val).mpr s.property, r.val, (mem_rolesList_iff T r.val).mpr r.property,
      rfl⟩

/-- Semantic meaning of an item `(qc, (i, j))` in `elhrWTALA × orderNFA`. -/
private def LAItemValid (T : NormTBox) (A₀ B₀ : ℕ) (σ : List ℕ) (item : LADPItem) : Prop :=
  ∃ (q : LAState T A₀ B₀) (i j : Fin (σ.length + 1)),
    encodeLAState q = some item.1 ∧ item.2 = (i.val, j.val) ∧
    ∃ w ∈ (elhrWTALA T A₀ B₀).stateWeight q, j ∈ (orderNFA σ).evalFrom {i} w

private theorem tag4ToNat_injective : Function.Injective tag4ToNat := by
  intro a b h; cases a <;> cases b <;> simp_all [tag4ToNat]

private theorem optSubToConcept_injective_la {C : Finset ℕ} :
    Function.Injective (optSubToConcept (C := C))
  | none, none, _ => rfl
  | none, some _, h => by cases h
  | some _, none, h => by cases h
  | some _, some _, h => congrArg some (Subtype.ext (Option.some.inj h))

private theorem laItemValid_unique {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ}
    {q : LAState T A₀ B₀} {qc : LAStateCode}
    (hq : encodeLAState q = some qc) (i j : Fin (σ.length + 1))
    (hv : LAItemValid T A₀ B₀ σ (qc, (i.val, j.val))) :
    ∃ w ∈ (elhrWTALA T A₀ B₀).stateWeight q, j ∈ (orderNFA σ).evalFrom {i} w := by
  rcases hv with ⟨q', i', j', hq', hij', w, hw, heval⟩
  have hi : i' = i := Fin.ext (Prod.mk.inj hij').1.symm
  have hj : j' = j := Fin.ext (Prod.mk.inj hij').2.symm
  subst hi; subst hj
  have hqq' : q' = q := by
    have h : encodeLAState q' = encodeLAState q := hq'.trans hq.symm
    cases q <;> cases q' <;> dsimp only [encodeLAState] at h hq hq' <;> try first
      | contradiction
      | (have ht := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).1).1).1
         exact absurd ht (by decide))
    · have hp := Option.some.inj h
      exact congrArg₂ _ (tag4ToNat_injective (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).1).1).2)
        (optSubToConcept_injective_la (Prod.mk.inj hp).2)
    · have hp := Option.some.inj h
      exact congrArg₂ _ (tag4ToNat_injective (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).1).1).2)
        (Subtype.ext (Option.some.inj (Prod.mk.inj hp).2))
    · have hp := Option.some.inj h
      exact congr (congrArg₂ _
          ((boolToNat_eq_iff _ _).mp (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).1).1).2)
          (Subtype.ext (Option.some.inj (Prod.mk.inj (Prod.mk.inj hp).1).2)))
        (optSubToConcept_injective_la (Prod.mk.inj hp).2)
    · have hp := Option.some.inj h
      exact congr (congrArg₂ _
          ((boolToNat_eq_iff _ _).mp (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).1).1).2)
          (Subtype.ext (Option.some.inj (Prod.mk.inj (Prod.mk.inj hp).1).2)))
        (Subtype.ext (Option.some.inj (Prod.mk.inj hp).2))
    · have hp := Option.some.inj h
      exact congr (congrArg₂ _
          ((boolToNat_eq_iff _ _).mp (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).1).1).2)
          (Subtype.ext (Option.some.inj (Prod.mk.inj (Prod.mk.inj hp).1).2)))
        (Subtype.ext (Option.some.inj (Prod.mk.inj hp).2))
  subst hqq'
  exact ⟨w, hw, heval⟩

private theorem elhrWTALA_stateWeight_exit {T : NormTBox} {A₀ B₀ : ℕ}
    {q : LAState T A₀ B₀} {w : List ℕ} (hw : w ∈ (elhrWTALA T A₀ B₀).exit q) :
    w ∈ (elhrWTALA T A₀ B₀).stateWeight q :=
  (WTA.mem_stateWeight_iff _).mpr ⟨.leaf q, rfl, hw⟩

private theorem elhrWTALA_stateWeight_rule {T : NormTBox} {A₀ B₀ : ℕ}
    {q : LAState T A₀ B₀} {cs : Fin 4 → LAState T A₀ B₀}
    (hrule : LARule T A₀ B₀ q cs) {ws : Fin 4 → List ℕ}
    (hws : ∀ k : Fin 4, ws k ∈ (elhrWTALA T A₀ B₀).stateWeight (cs k)) :
    ws 0 ++ ws 1 ++ ws 2 ++ ws 3 ∈ (elhrWTALA T A₀ B₀).stateWeight q := by
  choose ρs hroots hrun using fun k => (WTA.mem_stateWeight_iff _).mp (hws k)
  refine (WTA.mem_stateWeight_iff _).mpr ⟨.node q ρs, rfl, ?_⟩
  simp only [WTA.runWeight_node]
  have htr : ([] : List ℕ) ∈ (elhrWTALA T A₀ B₀).trans q (fun k => (ρs k).root) := by
    have hfn : (fun k => (ρs k).root) = cs := funext hroots
    rw [hfn]; exact ⟨rfl, hrule⟩
  have hmul := Language.append_mem_mul htr (mem_finProd_language.mpr ⟨ws, hrun, rfl⟩)
  have hflat : ((List.finRange 4).map ws).flatten = ws 0 ++ ws 1 ++ ws 2 ++ ws 3 := by
    have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
    rw [hfr]; simp [List.append_assoc]
  simpa [hflat] using hmul

private theorem laValid_rule1 {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ}
    {q q₀ : LAState T A₀ B₀} {qc : LAStateCode} (hq : encodeLAState q = some qc)
    {idx : Fin T.length} {i m j : Fin (σ.length + 1)}
    (hrule : LARule T A₀ B₀ q ![q₀, .ax idx, .box, .box]) {w₀ : List ℕ}
    (hw₀ : w₀ ∈ (elhrWTALA T A₀ B₀).stateWeight q₀) (he₁ : m ∈ (orderNFA σ).evalFrom {i} w₀)
    (he₂ : j ∈ (orderNFA σ).evalFrom {m} T[idx].2.toWord) :
    LAItemValid T A₀ B₀ σ (qc, (i.val, j.val)) := by
  have hw := elhrWTALA_stateWeight_rule hrule (ws := ![w₀, T[idx].2.toWord, [], []]) fun k => by
    fin_cases k <;> first | exact hw₀ | exact elhrWTALA_stateWeight_exit rfl
  exact ⟨q, i, j, hq, rfl, w₀ ++ T[idx].2.toWord, by simpa using hw,
    (orderNFA_evalFrom_append_iff σ i j _ _).mpr ⟨m, he₁, he₂⟩⟩

private theorem laValid_rule2 {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ}
    {q q₀ q₁ : LAState T A₀ B₀} {qc : LAStateCode} (hq : encodeLAState q = some qc)
    {idx : Fin T.length} {i m₁ m₂ j : Fin (σ.length + 1)}
    (hrule : LARule T A₀ B₀ q ![q₀, q₁, .ax idx, .box]) {w₀ w₁ : List ℕ}
    (hw₀ : w₀ ∈ (elhrWTALA T A₀ B₀).stateWeight q₀)
    (hw₁ : w₁ ∈ (elhrWTALA T A₀ B₀).stateWeight q₁) (he₁ : m₁ ∈ (orderNFA σ).evalFrom {i} w₀)
    (he₂ : m₂ ∈ (orderNFA σ).evalFrom {m₁} w₁)
    (he₃ : j ∈ (orderNFA σ).evalFrom {m₂} T[idx].2.toWord) :
    LAItemValid T A₀ B₀ σ (qc, (i.val, j.val)) := by
  have hw := elhrWTALA_stateWeight_rule hrule (ws := ![w₀, w₁, T[idx].2.toWord, []]) fun k => by
    fin_cases k <;> first | exact hw₀ | exact hw₁ | exact elhrWTALA_stateWeight_exit rfl
  exact ⟨q, i, j, hq, rfl, w₀ ++ w₁ ++ T[idx].2.toWord, by simpa using hw,
    (orderNFA_evalFrom_append_iff σ i j _ _).mpr ⟨m₂,
      (orderNFA_evalFrom_append_iff σ i m₂ _ _).mpr ⟨m₁, he₁, he₂⟩, he₃⟩⟩

private theorem laValid_rule3 {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ}
    {q q₀ q₁ q₂ : LAState T A₀ B₀} {qc : LAStateCode} (hq : encodeLAState q = some qc)
    {idx : Fin T.length} {i m₁ m₂ m₃ j : Fin (σ.length + 1)}
    (hrule : LARule T A₀ B₀ q ![q₀, q₁, q₂, .ax idx]) {w₀ w₁ w₂ : List ℕ}
    (hw₀ : w₀ ∈ (elhrWTALA T A₀ B₀).stateWeight q₀)
    (hw₁ : w₁ ∈ (elhrWTALA T A₀ B₀).stateWeight q₁)
    (hw₂ : w₂ ∈ (elhrWTALA T A₀ B₀).stateWeight q₂) (he₁ : m₁ ∈ (orderNFA σ).evalFrom {i} w₀)
    (he₂ : m₂ ∈ (orderNFA σ).evalFrom {m₁} w₁) (he₃ : m₃ ∈ (orderNFA σ).evalFrom {m₂} w₂)
    (he₄ : j ∈ (orderNFA σ).evalFrom {m₃} T[idx].2.toWord) :
    LAItemValid T A₀ B₀ σ (qc, (i.val, j.val)) := by
  have hw := elhrWTALA_stateWeight_rule hrule (ws := ![w₀, w₁, w₂, T[idx].2.toWord]) fun k => by
    fin_cases k <;> first | exact hw₀ | exact hw₁ | exact hw₂ | exact elhrWTALA_stateWeight_exit rfl
  exact ⟨q, i, j, hq, rfl, w₀ ++ w₁ ++ w₂ ++ T[idx].2.toWord, by simpa using hw,
    (orderNFA_evalFrom_append_iff σ i j _ _).mpr ⟨m₃,
      (orderNFA_evalFrom_append_iff σ i m₃ _ _).mpr ⟨m₂,
        (orderNFA_evalFrom_append_iff σ i m₂ _ _).mpr ⟨m₁, he₁, he₂⟩, he₃⟩, he₄⟩⟩

private theorem laUniverse_decode {T : NormTBox} {A₀ B₀ : ℕ} {σ : List ℕ} {item : LADPItem}
    (hmem : item ∈ laUniverse ((T, (A₀, B₀)), σ)) :
    ∃ (q : LAState T A₀ B₀) (i j : Fin (σ.length + 1)),
      encodeLAState q = some item.1 ∧ item.2 = (i.val, j.val) := by
  simp only [laUniverse, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_range] at hmem
  rcases hmem with ⟨qc, hqc, i, hi, j, hj, rfl⟩
  have hbool : ∀ e ∈ ([0, 1] : List ℕ), boolToNat (decide (e = 1)) = e := fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl
  rcases hqc with (((⟨t, ht, y, hy, rfl⟩ | ⟨t, ht, r, hr, rfl⟩) | ⟨e, he, s, hs, y, hy, rfl⟩) |
      ⟨e, he, s, hs, r, hr, rfl⟩) | ⟨e, he, s, hs, r, hr, rfl⟩
  · exact ⟨.at0C (natToTag4 t) (liftOptConcept y ((mem_optConceptsList_iff T A₀ B₀ y).mp hy)),
      ⟨i, hi⟩, ⟨j, hj⟩, by simp [encodeLAState, tag4ToNat_natToTag4 ht,
        optSubToConcept_liftOptConcept], rfl⟩
  · exact ⟨.at0R (natToTag4 t) ⟨r, (mem_rolesList_iff T r).mp hr⟩, ⟨i, hi⟩, ⟨j, hj⟩,
      by simp [encodeLAState, tag4ToNat_natToTag4 ht], rfl⟩
  · exact ⟨.ranC (decide (e = 1)) ⟨s, (mem_rolesList_iff T s).mp hs⟩
        (liftOptConcept y ((mem_optConceptsList_iff T A₀ B₀ y).mp hy)), ⟨i, hi⟩, ⟨j, hj⟩,
      by simp [encodeLAState, hbool e he, optSubToConcept_liftOptConcept], rfl⟩
  · exact ⟨.ranR (decide (e = 1)) ⟨s, (mem_rolesList_iff T s).mp hs⟩
      ⟨r, (mem_rolesList_iff T r).mp hr⟩, ⟨i, hi⟩, ⟨j, hj⟩,
      by simp [encodeLAState, hbool e he], rfl⟩
  · exact ⟨.roleSub (decide (e = 1)) ⟨s, (mem_rolesList_iff T s).mp hs⟩
      ⟨r, (mem_rolesList_iff T r).mp hr⟩, ⟨i, hi⟩, ⟨j, hj⟩,
      by simp [encodeLAState, hbool e he], rfl⟩

private theorem mem_fin_getElem {α : Type*} {l : List α} {a : α} (h : a ∈ l) :
    ∃ idx : Fin l.length, l[idx] = a := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp h; exact ⟨⟨k, hk⟩, heq⟩

private theorem getElem_fin_mem {α : Type*} {l : List α} (i : Fin l.length) : l[i] ∈ l := by simp

private theorem optConceptNames_code12_subset {ax : NormAxiom}
    (h : ax.toCode.1.1 = 0 ∨ ax.toCode.1.1 = 1 ∨ ax.toCode.1.1 = 3) :
    optConceptNames ax.toCode.1.2 ⊆ normAxiomConcepts ax := by
  cases ax with
  | subConcept _ _ => exact Finset.subset_union_left
  | andSub _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
  | subExists _ _ => exact Finset.Subset.rfl
  | _ => simp at h

private theorem optConceptNames_code21_subset {ax : NormAxiom}
    (h : ax.toCode.1.1 = 1 ∨ ax.toCode.1.1 = 2) :
    optConceptNames ax.toCode.2.1 ⊆ normAxiomConcepts ax := by
  cases ax with
  | andSub _ _ _ => exact Finset.subset_union_right.trans Finset.subset_union_left
  | existsSub _ _ _ => exact Finset.subset_union_left
  | _ => simp at h

private theorem normAxiom_of_code_0 {ax : NormAxiom} (h : ax.toCode.1.1 = 0) :
    ax = .subConcept ax.toCode.1.2 ax.toCode.2.2 := by cases ax <;> simp at h ⊢

private theorem normAxiom_of_code_1 {ax : NormAxiom} (h : ax.toCode.1.1 = 1) :
    ax = .andSub ax.toCode.1.2 ax.toCode.2.1 ax.toCode.2.2 := by cases ax <;> simp at h ⊢

private theorem normAxiom_of_code_2 {ax : NormAxiom} (h : ax.toCode.1.1 = 2) :
    ∃ r, ax.toCode.1.2 = some r ∧ ax = .existsSub r ax.toCode.2.1 ax.toCode.2.2 := by
  cases ax <;> simp at h ⊢

private theorem normAxiom_of_code_3 {ax : NormAxiom} (h : ax.toCode.1.1 = 3) :
    ax = .subExists ax.toCode.1.2 ax.toCode.2.2 := by cases ax <;> simp at h ⊢

private theorem normAxiom_of_code_4 {ax : NormAxiom} (h : ax.toCode.1.1 = 4) :
    ∃ r, ax.toCode.1.2 = some r ∧ ax = .roleSub r ax.toCode.2.2 := by cases ax <;> simp at h ⊢

private theorem normAxiom_of_code_5 {ax : NormAxiom} (h : ax.toCode.1.1 = 5) :
    ∃ r, ax.toCode.1.2 = some r ∧ ax = .ranSub r ax.toCode.2.2 := by cases ax <;> simp at h ⊢

private theorem laReachFrom_sound (T : NormTBox) (A₀ B₀ : ℕ) (σ : List ℕ) :
    ∀ (n : ℕ) {item : LADPItem}, item ∈ laReachFrom ((T, (A₀, B₀)), σ) n →
      LAItemValid T A₀ B₀ σ item
  | 0, _, h => by cases h
  | n + 1, item, h => by
    rw [laReachFrom, Function.iterate_succ_apply', laStep, List.mem_filter] at h
    rcases h with ⟨huniv, hder⟩
    obtain ⟨q, i, j, hq_enc, hij⟩ := laUniverse_decode huniv
    have ih : ∀ it ∈ laReachFrom ((T, (A₀, B₀)), σ) n, LAItemValid T A₀ B₀ σ it :=
      fun _ hm => laReachFrom_sound T A₀ B₀ σ n hm
    have hbool_dec : ∀ e ∈ ([0, 1] : List ℕ), boolToNat (e == 1) = e := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl
    simp only [laDerived, Bool.or_eq_true, List.contains_iff_mem] at hder
    rcases hder with (hold | hbase) | hrule
    · exact ih item hold
    · -- Base exit weights (`laBase`)
      rcases item with ⟨qc, ⟨iv, jv⟩⟩
      rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      simp only [laBase, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbase
      have hij' : i = j := Fin.ext hbase.1; subst hij'
      cases q with
      | box | ax _ => cases hq_enc
      | at0C tg X =>
        injection hq_enc with hq'; subst hq'; simp only at hbase
        rcases hbase.2 with (⟨⟨⟨_, haux⟩, _⟩, hy⟩ | ⟨⟨⟨_, haux⟩, _⟩, hy⟩) | ⟨⟨htag, _⟩, _⟩
        · have htg : tg = .z0 := tag4ToNat_injective haux
          have hX : X = none := optSubToConcept_injective_la hy
          subst htg; subst hX
          exact ⟨.at0C .z0 none, i, i, rfl, rfl, [], elhrWTALA_stateWeight_exit rfl, by simp⟩
        · have htg : tg = .lead := tag4ToNat_injective haux; subst htg
          cases X with
          | none => cases hy
          | some A =>
            injection hy with hy'
            exact ⟨.at0C .lead (some A), i, i, rfl, rfl, [],
              elhrWTALA_stateWeight_exit (by simp [hy']; rfl), by simp⟩
        · exact absurd htag (by decide)
      | roleSub e s r =>
        injection hq_enc with hq'; subst hq'; simp only at hbase
        rcases hbase.2 with (⟨⟨⟨htag, _⟩, _⟩, _⟩ | ⟨⟨⟨htag, _⟩, _⟩, _⟩) | ⟨⟨_, haux⟩, hxy⟩
        · exact absurd htag (by decide)
        · exact absurd htag (by decide)
        · have he : e = true := (boolToNat_eq_iff e true).mp haux
          have hsr : s = r := Subtype.ext (Option.some.inj hxy)
          subst he; subst hsr
          exact ⟨.roleSub true s s, i, i, rfl, rfl, [],
            elhrWTALA_stateWeight_exit (by simp; rfl), by simp⟩
      | at0R _ _ | ranC _ _ _ | ranR _ _ _ =>
        injection hq_enc with hq'; subst hq'; simp only at hbase
        rcases hbase.2 with (⟨⟨⟨htag, _⟩, _⟩, _⟩ | ⟨⟨⟨htag, _⟩, _⟩, _⟩) | ⟨⟨htag, _⟩, _⟩ <;>
          exact absurd htag (by decide)
    · -- Inductive rules (`LARule`)
      rcases item with ⟨qc, ⟨iv, jv⟩⟩
      rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      let lift12 (idx : Fin T.length)
          (hc : T[idx].1.toCode.1.1 = 0 ∨ T[idx].1.toCode.1.1 = 1 ∨ T[idx].1.toCode.1.1 = 3) :
          Option (conceptsOf T A₀ B₀) :=
        liftOptConcept _ ((optConceptNames_code12_subset hc).trans
          (normAxiomConcepts_subset_conceptsOf (getElem_fin_mem idx)))
      let lift21 (idx : Fin T.length)
          (hc : T[idx].1.toCode.1.1 = 1 ∨ T[idx].1.toCode.1.1 = 2) :
          Option (conceptsOf T A₀ B₀) :=
        liftOptConcept _ ((optConceptNames_code21_subset hc).trans
          (normAxiomConcepts_subset_conceptsOf (getElem_fin_mem idx)))
      cases q with
      | box | ax _ => cases hq_enc
      | at0C tg X =>
        simp only [encodeLAState, Option.some.injEq] at hq_enc; subst hq_enc
        simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true] at hrule
        rcases hrule with hsuband | hex
        · simp only [laRuleAt0CSubAnd, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
            beq_iff_eq, List.contains_iff_mem, List.mem_range] at hsuband
          rcases hsuband with ⟨p, hpT, ⟨hc0, hcy⟩, t, ht_mem, htmul, m, hm, h1, h2⟩ |
              ⟨p, hpT, ⟨hc1, hcy⟩, t₁, ht₁, t₂, ht₂, htmul, m₁, hm₁, m₂, hm₂, ⟨h1, h2⟩, h3⟩
          · obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT; have hax := normAxiom_of_code_0 hc0
            cases X with
            | none => simp at hcy
            | some c =>
              simp only [optSubToConcept_some, Option.some.injEq] at hcy
              let X' := lift12 idx (Or.inl hc0)
              have htg : Tag4.mul (natToTag4 t) (annTag T[idx].2) = tg := tag4ToNat_injective
                (by rw [← tag4MulNat_eq, tag4ToNat_natToTag4 ht_mem, ← annTagNat_eq]; exact htmul)
              obtain ⟨w₁, hw₁, he₁⟩ := laItemValid_unique (q := .at0C (natToTag4 t) X')
                (by simp only [encodeLAState, tag4ToNat_natToTag4 ht_mem, X', lift12,
                  optSubToConcept_liftOptConcept]) i ⟨m, hm⟩ (ih _ h1)
              exact laValid_rule1 (q := .at0C tg (some c)) rfl
                (htg ▸ LARule.subAt0 idx (natToTag4 t) X' c
                  (by rw [hax, optSubToConcept_liftOptConcept, hcy]))
                hw₁ he₁ ((orderStepAnn_eq_true_iff σ T[idx].2 ⟨m, hm⟩ j).mp h2)
          · obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT; have hax := normAxiom_of_code_1 hc1
            cases X with
            | none => simp at hcy
            | some c =>
              simp only [optSubToConcept_some, Option.some.injEq] at hcy
              let X₁' := lift12 idx (Or.inr (Or.inl hc1))
              let X₂' := lift21 idx (Or.inl hc1)
              have htg : Tag4.mul (Tag4.mul (natToTag4 t₁) (natToTag4 t₂)) (annTag T[idx].2) =
                  tg := tag4ToNat_injective (by
                rw [← tag4MulNat_eq, ← tag4MulNat_eq, tag4ToNat_natToTag4 ht₁,
                  tag4ToNat_natToTag4 ht₂, ← annTagNat_eq]; exact htmul)
              obtain ⟨w₁, hw₁, he₁⟩ := laItemValid_unique (q := .at0C (natToTag4 t₁) X₁')
                (by simp only [encodeLAState, tag4ToNat_natToTag4 ht₁, X₁', lift12,
                  optSubToConcept_liftOptConcept]) i ⟨m₁, hm₁⟩ (ih _ h1)
              obtain ⟨w₂, hw₂, he₂⟩ := laItemValid_unique (q := .at0C (natToTag4 t₂) X₂')
                (by simp only [encodeLAState, tag4ToNat_natToTag4 ht₂, X₂', lift21,
                  optSubToConcept_liftOptConcept]) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
              exact laValid_rule2 (q := .at0C tg (some c)) rfl
                (htg ▸ LARule.andAt0 idx (natToTag4 t₁) (natToTag4 t₂) X₁' X₂' c (by
                  rw [hax, optSubToConcept_liftOptConcept, optSubToConcept_liftOptConcept, hcy]))
                hw₁ hw₂ he₁ he₂ ((orderStepAnn_eq_true_iff σ T[idx].2 ⟨m₂, hm₂⟩ j).mp h3)
        · simp only [laRuleAt0CEx, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
            beq_iff_eq, List.contains_iff_mem, List.mem_range] at hex
          rcases hex with ⟨p, hpT, ⟨hc2, hcy⟩, t₁, ht₁, e₂, he₂, e₃, he₃, htmul,
            s, hs, m₁, hm₁, m₂, hm₂, m₃, hm₃, ⟨⟨h1, h2⟩, h3⟩, h4⟩
          obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT
          obtain ⟨r, hr_code, hax⟩ := normAxiom_of_code_2 hc2
          cases X with
          | none => simp at hcy
          | some d =>
            simp only [optSubToConcept_some, Option.some.injEq] at hcy
            let sR : rolesOf T := ⟨s, (mem_rolesList_iff T s).mp hs⟩
            let rR : rolesOf T := ⟨r, normAxiomRoles_subset_rolesOf (getElem_fin_mem idx)
              (by rw [hax]; simp)⟩
            let X' := lift21 idx (Or.inr hc2)
            have htg : Tag4.mul (natToTag4 t₁)
                (eTag ((e₂ == 1) && (e₃ == 1) && T[idx].2.isNone)) = tg := tag4ToNat_injective (by
              rw [← tag4MulNat_eq, tag4ToNat_natToTag4 ht₁, ← eTagNat_eq, ← not_isSome_eq_isNone]
              exact htmul)
            obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .at0R (natToTag4 t₁) sR)
              (by simp only [encodeLAState, tag4ToNat_natToTag4 ht₁, sR]) i ⟨m₁, hm₁⟩ (ih _ h1)
            obtain ⟨w₂, hw₂, hev₂⟩ := laItemValid_unique (q := .roleSub (e₂ == 1) sR rR)
              (by simp only [encodeLAState, hbool_dec e₂ he₂, sR, rR, hr_code])
              ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
            have hev₄ := (orderStepAnn_eq_true_iff σ T[idx].2 ⟨m₃, hm₃⟩ j).mp h4
            have hax' : T[idx].1 = .existsSub rR.val (optSubToConcept X') d.val := by
              rw [hax, optSubToConcept_liftOptConcept, hcy]
            rcases h3 with h3ran | h3top
            · obtain ⟨w₃, hw₃, hev₃⟩ := laItemValid_unique (q := .ranC (e₃ == 1) sR X')
                (by simp only [encodeLAState, hbool_dec e₃ he₃, sR, X', lift21,
                  optSubToConcept_liftOptConcept]) ⟨m₂, hm₂⟩ ⟨m₃, hm₃⟩ (ih _ h3ran)
              exact laValid_rule3 (q := .at0C tg (some d)) rfl
                (htg ▸ LARule.exAt0Ran idx (natToTag4 t₁) (e₂ == 1) (e₃ == 1) sR rR X' d hax')
                hw₁ hw₂ hw₃ hev₁ hev₂ hev₃ hev₄
            · obtain ⟨w₃, hw₃, hev₃⟩ := laItemValid_unique (q := .at0C (eTag (e₃ == 1)) X')
                (by simp only [encodeLAState, ← eTagNat_eq, X', lift21,
                  optSubToConcept_liftOptConcept]) ⟨m₂, hm₂⟩ ⟨m₃, hm₃⟩ (ih _ h3top)
              exact laValid_rule3 (q := .at0C tg (some d)) rfl
                (htg ▸ LARule.exAt0Top idx (natToTag4 t₁) (e₂ == 1) (e₃ == 1) sR rR X' d hax')
                hw₁ hw₂ hw₃ hev₁ hev₂ hev₃ hev₄
      | at0R tg r =>
        simp only [encodeLAState, Option.some.injEq] at hq_enc; subst hq_enc
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, laRuleOther, beq_self_eq_true,
          List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
          List.mem_range] at hrule
        rcases hrule with ⟨p, hpT, ⟨hc3, hcy⟩, t, ht_mem, htmul, m, hm, h1, h2⟩
        obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT; have hax := normAxiom_of_code_3 hc3
        injection hcy with hcy'
        let X' := lift12 idx (Or.inr (Or.inr hc3))
        have htg : Tag4.mul (natToTag4 t) (annTag T[idx].2) = tg := tag4ToNat_injective
          (by rw [← tag4MulNat_eq, tag4ToNat_natToTag4 ht_mem, ← annTagNat_eq]; exact htmul)
        obtain ⟨w₁, hw₁, he₁⟩ := laItemValid_unique (q := .at0C (natToTag4 t) X')
          (by simp only [encodeLAState, tag4ToNat_natToTag4 ht_mem, X', lift12,
            optSubToConcept_liftOptConcept]) i ⟨m, hm⟩ (ih _ h1)
        exact laValid_rule1 (q := .at0R tg r) rfl
          (htg ▸ LARule.subExAt0 idx (natToTag4 t) X' r
            (by rw [hax, optSubToConcept_liftOptConcept, hcy']))
          hw₁ he₁ ((orderStepAnn_eq_true_iff σ T[idx].2 ⟨m, hm⟩ j).mp h2)
      | ranC e s₀ X =>
        simp only [encodeLAState, Option.some.injEq] at hq_enc; subst hq_enc
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Bool.or_eq_true] at hrule
        rcases hrule with hsuband | hex
        · simp only [laRuleRanCSubAnd, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
            beq_iff_eq, List.contains_iff_mem, List.mem_range] at hsuband
          rcases hsuband with (⟨p, hpT, ⟨hc0, hcy⟩, e₁, he₁, hemul, m, hm, h1, h2⟩ |
              ⟨p, hpT, ⟨hc5, hcy⟩, e₁, he₁, hemul, m, hm, h1, h2⟩) |
              ⟨p, hpT, ⟨hc1, hcy⟩, e₁, he₁, e₂, he₂, hemul, m₁, hm₁, m₂, hm₂, hmid, h3⟩
          · obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT; have hax := normAxiom_of_code_0 hc0
            cases X with
            | none => simp at hcy
            | some c =>
              simp only [optSubToConcept_some, Option.some.injEq] at hcy
              let X' := lift12 idx (Or.inl hc0)
              have he_eq : ((e₁ == 1) && T[idx].2.isNone) = e :=
                (boolToNat_eq_iff _ _).mp (by rw [← not_isSome_eq_isNone]; exact hemul)
              obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .ranC (e₁ == 1) s₀ X')
                (by simp only [encodeLAState, hbool_dec e₁ he₁, X', lift12,
                  optSubToConcept_liftOptConcept]) i ⟨m, hm⟩ (ih _ h1)
              exact laValid_rule1 (q := .ranC e s₀ (some c)) rfl
                (he_eq ▸ LARule.subRan idx (e₁ == 1) s₀ X' c
                  (by rw [hax, optSubToConcept_liftOptConcept, hcy]))
                hw₁ hev₁ ((orderStepAnn_eq_true_iff σ T[idx].2 ⟨m, hm⟩ j).mp h2)
          · obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT
            obtain ⟨r, hr_code, hax⟩ := normAxiom_of_code_5 hc5
            cases X with
            | none => simp at hcy
            | some a =>
              simp only [optSubToConcept_some, Option.some.injEq] at hcy
              let rR : rolesOf T := ⟨r, normAxiomRoles_subset_rolesOf (getElem_fin_mem idx)
                (by rw [hax]; simp)⟩
              have he_eq : ((e₁ == 1) && T[idx].2.isNone) = e :=
                (boolToNat_eq_iff _ _).mp (by rw [← not_isSome_eq_isNone]; exact hemul)
              obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .roleSub (e₁ == 1) s₀ rR)
                (by simp only [encodeLAState, hbool_dec e₁ he₁, rR, hr_code]) i ⟨m, hm⟩ (ih _ h1)
              exact laValid_rule1 (q := .ranC e s₀ (some a)) rfl
                (he_eq ▸ LARule.ranStep idx (e₁ == 1) s₀ rR a (by rw [hax, hcy]))
                hw₁ hev₁ ((orderStepAnn_eq_true_iff σ T[idx].2 ⟨m, hm⟩ j).mp h2)
          · obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT; have hax := normAxiom_of_code_1 hc1
            cases X with
            | none => simp at hcy
            | some c =>
              simp only [optSubToConcept_some, Option.some.injEq] at hcy
              let X₁' := lift12 idx (Or.inr (Or.inl hc1))
              let X₂' := lift21 idx (Or.inl hc1)
              have he_eq : ((e₁ == 1) && (e₂ == 1) && T[idx].2.isNone) = e :=
                (boolToNat_eq_iff _ _).mp (by rw [← not_isSome_eq_isNone]; exact hemul)
              have hev₃ := (orderStepAnn_eq_true_iff σ T[idx].2 ⟨m₂, hm₂⟩ j).mp h3
              have hax' : T[idx].1 = .andSub (optSubToConcept X₁') (optSubToConcept X₂') c.val := by
                rw [hax, optSubToConcept_liftOptConcept, optSubToConcept_liftOptConcept, hcy]
              rcases hmid with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
              · obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .ranC (e₁ == 1) s₀ X₁')
                  (by simp only [encodeLAState, hbool_dec e₁ he₁, X₁', lift12,
                    optSubToConcept_liftOptConcept]) i ⟨m₁, hm₁⟩ (ih _ h1)
                obtain ⟨w₂, hw₂, hev₂⟩ := laItemValid_unique (q := .ranC (e₂ == 1) s₀ X₂')
                  (by simp only [encodeLAState, hbool_dec e₂ he₂, X₂', lift21,
                    optSubToConcept_liftOptConcept]) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
                exact laValid_rule2 (q := .ranC e s₀ (some c)) rfl
                  (he_eq ▸ LARule.andRanRan idx (e₁ == 1) (e₂ == 1) s₀ X₁' X₂' c hax')
                  hw₁ hw₂ hev₁ hev₂ hev₃
              · obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .ranC (e₁ == 1) s₀ X₁')
                  (by simp only [encodeLAState, hbool_dec e₁ he₁, X₁', lift12,
                    optSubToConcept_liftOptConcept]) i ⟨m₁, hm₁⟩ (ih _ h1)
                obtain ⟨w₂, hw₂, hev₂⟩ := laItemValid_unique (q := .at0C (eTag (e₂ == 1)) X₂')
                  (by simp only [encodeLAState, ← eTagNat_eq, X₂', lift21,
                    optSubToConcept_liftOptConcept]) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
                exact laValid_rule2 (q := .ranC e s₀ (some c)) rfl
                  (he_eq ▸ LARule.andRanTop idx (e₁ == 1) (e₂ == 1) s₀ X₁' X₂' c hax')
                  hw₁ hw₂ hev₁ hev₂ hev₃
              · obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .at0C (eTag (e₁ == 1)) X₁')
                  (by simp only [encodeLAState, ← eTagNat_eq, X₁', lift12,
                    optSubToConcept_liftOptConcept]) i ⟨m₁, hm₁⟩ (ih _ h1)
                obtain ⟨w₂, hw₂, hev₂⟩ := laItemValid_unique (q := .ranC (e₂ == 1) s₀ X₂')
                  (by simp only [encodeLAState, hbool_dec e₂ he₂, X₂', lift21,
                    optSubToConcept_liftOptConcept]) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
                exact laValid_rule2 (q := .ranC e s₀ (some c)) rfl
                  (he_eq ▸ LARule.andTopRan idx (e₁ == 1) (e₂ == 1) s₀ X₁' X₂' c hax')
                  hw₁ hw₂ hev₁ hev₂ hev₃
        · simp only [laRuleRanCEx, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
            beq_iff_eq, List.contains_iff_mem, List.mem_range] at hex
          rcases hex with ⟨p, hpT, ⟨hc2, hcy⟩, e₁, he₁, e₂, he₂, e₃, he₃, hemul,
            s, hs, m₁, hm₁, m₂, hm₂, m₃, hm₃, ⟨⟨h1, h2⟩, h3⟩, h4⟩
          obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT
          obtain ⟨r, hr_code, hax⟩ := normAxiom_of_code_2 hc2
          cases X with
          | none => simp at hcy
          | some d =>
            simp only [optSubToConcept_some, Option.some.injEq] at hcy
            let sR : rolesOf T := ⟨s, (mem_rolesList_iff T s).mp hs⟩
            let rR : rolesOf T := ⟨r, normAxiomRoles_subset_rolesOf (getElem_fin_mem idx)
              (by rw [hax]; simp)⟩
            let X' := lift21 idx (Or.inr hc2)
            have he_eq : ((e₁ == 1) && (e₂ == 1) && (e₃ == 1) && T[idx].2.isNone) = e :=
              (boolToNat_eq_iff _ _).mp (by rw [← not_isSome_eq_isNone]; exact hemul)
            obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .ranR (e₁ == 1) s₀ sR)
              (by simp only [encodeLAState, hbool_dec e₁ he₁, sR]) i ⟨m₁, hm₁⟩ (ih _ h1)
            obtain ⟨w₂, hw₂, hev₂⟩ := laItemValid_unique (q := .roleSub (e₂ == 1) sR rR)
              (by simp only [encodeLAState, hbool_dec e₂ he₂, sR, rR, hr_code])
              ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ (ih _ h2)
            have hev₄ := (orderStepAnn_eq_true_iff σ T[idx].2 ⟨m₃, hm₃⟩ j).mp h4
            have hax' : T[idx].1 = .existsSub rR.val (optSubToConcept X') d.val := by
              rw [hax, optSubToConcept_liftOptConcept, hcy]
            rcases h3 with h3ran | h3top
            · obtain ⟨w₃, hw₃, hev₃⟩ := laItemValid_unique (q := .ranC (e₃ == 1) sR X')
                (by simp only [encodeLAState, hbool_dec e₃ he₃, sR, X', lift21,
                  optSubToConcept_liftOptConcept]) ⟨m₂, hm₂⟩ ⟨m₃, hm₃⟩ (ih _ h3ran)
              exact laValid_rule3 (q := .ranC e s₀ (some d)) rfl
                (he_eq ▸ LARule.exRanRan idx (e₁ == 1) (e₂ == 1) (e₃ == 1) s₀ sR rR X' d hax')
                hw₁ hw₂ hw₃ hev₁ hev₂ hev₃ hev₄
            · obtain ⟨w₃, hw₃, hev₃⟩ := laItemValid_unique (q := .at0C (eTag (e₃ == 1)) X')
                (by simp only [encodeLAState, ← eTagNat_eq, X', lift21,
                  optSubToConcept_liftOptConcept]) ⟨m₂, hm₂⟩ ⟨m₃, hm₃⟩ (ih _ h3top)
              exact laValid_rule3 (q := .ranC e s₀ (some d)) rfl
                (he_eq ▸ LARule.exRanTop idx (e₁ == 1) (e₂ == 1) (e₃ == 1) s₀ sR rR X' d hax')
                hw₁ hw₂ hw₃ hev₁ hev₂ hev₃ hev₄
      | ranR e s₀ r =>
        simp only [encodeLAState, Option.some.injEq] at hq_enc; subst hq_enc
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, laRuleOther, beq_self_eq_true,
          List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
          List.mem_range] at hrule
        rcases hrule with ⟨p, hpT, ⟨hc3, hcy⟩, e₁, he₁, hemul, m, hm, h1, h2⟩
        obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT; have hax := normAxiom_of_code_3 hc3
        injection hcy with hcy'
        let X' := lift12 idx (Or.inr (Or.inr hc3))
        have he_eq : ((e₁ == 1) && T[idx].2.isNone) = e :=
          (boolToNat_eq_iff _ _).mp (by rw [← not_isSome_eq_isNone]; exact hemul)
        obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .ranC (e₁ == 1) s₀ X')
          (by simp only [encodeLAState, hbool_dec e₁ he₁, X', lift12,
            optSubToConcept_liftOptConcept]) i ⟨m, hm⟩ (ih _ h1)
        exact laValid_rule1 (q := .ranR e s₀ r) rfl
          (he_eq ▸ LARule.subExRan idx (e₁ == 1) s₀ X' r
            (by rw [hax, optSubToConcept_liftOptConcept, hcy']))
          hw₁ hev₁ ((orderStepAnn_eq_true_iff σ T[idx].2 ⟨m, hm⟩ j).mp h2)
      | roleSub e s r₂ =>
        simp only [encodeLAState, Option.some.injEq] at hq_enc; subst hq_enc
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, laRuleOther,
          List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
          List.mem_range] at hrule
        rcases hrule with ⟨p, hpT, ⟨hc4, hcy⟩, e₁, he₁, hemul, m, hm, h1, h2⟩
        obtain ⟨idx, rfl⟩ := mem_fin_getElem hpT
        obtain ⟨r₁, hr_code, hax⟩ := normAxiom_of_code_4 hc4
        injection hcy with hcy'
        let r₁R : rolesOf T := ⟨r₁, normAxiomRoles_subset_rolesOf (getElem_fin_mem idx)
          (by rw [hax]; simp)⟩
        have he_eq : ((e₁ == 1) && T[idx].2.isNone) = e :=
          (boolToNat_eq_iff _ _).mp (by rw [← not_isSome_eq_isNone]; exact hemul)
        obtain ⟨w₁, hw₁, hev₁⟩ := laItemValid_unique (q := .roleSub (e₁ == 1) s r₁R)
          (by simp only [encodeLAState, hbool_dec e₁ he₁, r₁R, hr_code]) i ⟨m, hm⟩ (ih _ h1)
        exact laValid_rule1 (q := .roleSub e s r₂) rfl
          (he_eq ▸ LARule.roleStep idx (e₁ == 1) s r₁R r₂ (by rw [hax, hcy']))
          hw₁ hev₁ ((orderStepAnn_eq_true_iff σ T[idx].2 ⟨m, hm⟩ j).mp h2)

private theorem elhrWTALA_runWeight_box {T : NormTBox} {A₀ B₀ : ℕ}
    (ρ : KRun (LAState T A₀ B₀) 4) (hr : ρ.root = .box) {w : List ℕ}
    (hw : w ∈ (elhrWTALA T A₀ B₀).runWeight ρ) : w = [] := by
  cases ρ with
  | leaf q => subst hr; exact hw
  | node q ch =>
    subst hr; simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw; rcases hw with ⟨_, ⟨_, hrule⟩, _⟩; cases hrule

private theorem elhrWTALA_runWeight_ax {T : NormTBox} {A₀ B₀ : ℕ} {idx : Fin T.length}
    (ρ : KRun (LAState T A₀ B₀) 4) (hr : ρ.root = .ax idx) {w : List ℕ}
    (hw : w ∈ (elhrWTALA T A₀ B₀).runWeight ρ) : w = T[idx].2.toWord := by
  cases ρ with
  | leaf q => subst hr; exact hw
  | node q ch =>
    subst hr; simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw; rcases hw with ⟨_, ⟨_, hrule⟩, _⟩; cases hrule

private theorem laReach_complete (T : NormTBox) (A₀ B₀ : ℕ) (σ : List ℕ)
    (ρ : KRun (LAState T A₀ B₀) 4) :
    ∀ {qc : LAStateCode}, encodeLAState ρ.root = some qc →
      ∀ {w : List ℕ} (i j : Fin (σ.length + 1)),
        w ∈ (elhrWTALA T A₀ B₀).runWeight ρ →
        j ∈ (orderNFA σ).evalFrom {i} w →
        (qc, (i.val, j.val)) ∈ laReach ((T, (A₀, B₀)), σ) := by
  have hmem_of_der : ∀ {q : LAState T A₀ B₀} {qc : LAStateCode},
      encodeLAState q = some qc → ∀ (i j : Fin (σ.length + 1)),
      laDerived ((T, (A₀, B₀)), σ) (laReach ((T, (A₀, B₀)), σ)) (qc, (i.val, j.val)) = true →
      (qc, (i.val, j.val)) ∈ laReach ((T, (A₀, B₀)), σ) := by
    intro q qc hq i j hder
    rw [← laReach_fixed ((T, (A₀, B₀)), σ), laStep, List.mem_filter]
    exact ⟨mem_laUniverse_of_encode hq i j, hder⟩
  have hbool_eq1 : ∀ b : Bool, (boolToNat b == 1) = b := fun b => by cases b <;> rfl
  induction ρ with
  | leaf q =>
    intro qc hq w i j hw heval
    refine hmem_of_der hq i j ?_
    simp only [laDerived, Bool.or_eq_true]; left; right
    cases q with
    | box | ax _ => cases hq
    | at0C tg X =>
      cases tg with
      | pure | mid => exact False.elim hw
      | z0 =>
        cases X with
        | some _ => exact False.elim hw
        | none =>
          have hwn : w = [] := hw; subst hwn
          simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at heval; subst heval
          injection hq with hq'; subst hq'; simp [laBase, tag4ToNat]
      | lead =>
        cases X with
        | none => exact False.elim hw
        | some A =>
          simp only [WTA.runWeight_leaf, elhrWTALA_exit_at0C_lead] at hw
          split_ifs at hw with hA
          · have hwn : w = [] := hw; subst hwn
            simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at heval; subst heval
            injection hq with hq'; subst hq'; simp [laBase, tag4ToNat, hA]
          · exact False.elim hw
    | roleSub e s r =>
      cases e with
      | false => exact False.elim hw
      | true =>
        simp only [WTA.runWeight_leaf, elhrWTALA_exit_roleSub_true] at hw
        split_ifs at hw with hsr
        · subst hsr; have hwn : w = [] := hw; subst hwn
          simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at heval; subst heval
          injection hq with hq'; subst hq'; simp [laBase, boolToNat]
        · exact False.elim hw
    | _ => exact False.elim hw
  | node q ch ih =>
    intro qc hq w i j hw heval
    simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw; rcases hw with ⟨u, ⟨rfl, hrule⟩, v, hv, rfl⟩
    rw [List.nil_append] at heval; rw [mem_finProd_language] at hv; rcases hv with ⟨ws, hws, rfl⟩
    have hflat : ((List.finRange 4).map ws).flatten = ws 0 ++ ws 1 ++ ws 2 ++ ws 3 := by
      change (List.map ws [0, 1, 2, 3]).flatten = _; simp [List.append_assoc]
    rw [hflat] at heval
    have hstep1 : ∀ {idx : Fin T.length} {q₀ : LAState T A₀ B₀} {qc₀ : LAStateCode},
        (fun m => (ch m).root) = ![q₀, .ax idx, .box, .box] → encodeLAState q₀ = some qc₀ →
        ∃ m : Fin (σ.length + 1), (qc₀, (i.val, m.val)) ∈ laReach ((T, (A₀, B₀)), σ) ∧
          orderStepAnn σ T[idx].2 m.val j.val = true := fun {idx} _ _ hfn hqc₀ => by
      have h1 := elhrWTALA_runWeight_ax (ch 1) (congrFun hfn 1) (hws 1)
      have h2 := elhrWTALA_runWeight_box (ch 2) (congrFun hfn 2) (hws 2)
      have h3 := elhrWTALA_runWeight_box (ch 3) (congrFun hfn 3) (hws 3)
      rw [h1, h2, h3, List.append_nil, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j (ws 0) T[idx].2.toWord).mp heval with ⟨m, hm1, hm2⟩
      exact ⟨m, ih 0 (by rw [congrFun hfn 0]; exact hqc₀) i m (hws 0) hm1,
        (orderStepAnn_eq_true_iff σ T[idx].2 m j).mpr hm2⟩
    have hstep2 : ∀ {idx : Fin T.length} {q₀ q₁ : LAState T A₀ B₀} {qc₀ qc₁ : LAStateCode},
        (fun m => (ch m).root) = ![q₀, q₁, .ax idx, .box] →
        encodeLAState q₀ = some qc₀ → encodeLAState q₁ = some qc₁ →
        ∃ m₁ m₂ : Fin (σ.length + 1),
          (qc₀, (i.val, m₁.val)) ∈ laReach ((T, (A₀, B₀)), σ) ∧
          (qc₁, (m₁.val, m₂.val)) ∈ laReach ((T, (A₀, B₀)), σ) ∧
          orderStepAnn σ T[idx].2 m₂.val j.val = true := fun {idx} _ _ _ _ hfn hqc₀ hqc₁ => by
      have h2 := elhrWTALA_runWeight_ax (ch 2) (congrFun hfn 2) (hws 2)
      have h3 := elhrWTALA_runWeight_box (ch 3) (congrFun hfn 3) (hws 3)
      rw [h2, h3, List.append_nil] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j _ T[idx].2.toWord).mp heval with ⟨m₂, hm12, hm3⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₂ (ws 0) (ws 1)).mp hm12 with ⟨m₁, hm1, hm2⟩
      exact ⟨m₁, m₂, ih 0 (by rw [congrFun hfn 0]; exact hqc₀) i m₁ (hws 0) hm1,
        ih 1 (by rw [congrFun hfn 1]; exact hqc₁) m₁ m₂ (hws 1) hm2,
        (orderStepAnn_eq_true_iff σ T[idx].2 m₂ j).mpr hm3⟩
    have hstep3 : ∀ {idx : Fin T.length} {q₀ q₁ q₂ : LAState T A₀ B₀} {qc₀ qc₁ qc₂ : LAStateCode},
        (fun m => (ch m).root) = ![q₀, q₁, q₂, .ax idx] → encodeLAState q₀ = some qc₀ →
        encodeLAState q₁ = some qc₁ → encodeLAState q₂ = some qc₂ →
        ∃ m₁ m₂ m₃ : Fin (σ.length + 1),
          (qc₀, (i.val, m₁.val)) ∈ laReach ((T, (A₀, B₀)), σ) ∧
          (qc₁, (m₁.val, m₂.val)) ∈ laReach ((T, (A₀, B₀)), σ) ∧
          (qc₂, (m₂.val, m₃.val)) ∈ laReach ((T, (A₀, B₀)), σ) ∧
          orderStepAnn σ T[idx].2 m₃.val j.val = true :=
        fun {idx} _ _ _ _ _ _ hfn hqc₀ hqc₁ hqc₂ => by
      rw [elhrWTALA_runWeight_ax (ch 3) (congrFun hfn 3) (hws 3)] at heval
      rcases (orderNFA_evalFrom_append_iff σ i j _ T[idx].2.toWord).mp heval with ⟨m₃, hm123, hm4⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₃ _ (ws 2)).mp hm123 with ⟨m₂, hm12, hm3⟩
      rcases (orderNFA_evalFrom_append_iff σ i m₂ (ws 0) (ws 1)).mp hm12 with ⟨m₁, hm1, hm2⟩
      exact ⟨m₁, m₂, m₃, ih 0 (by rw [congrFun hfn 0]; exact hqc₀) i m₁ (hws 0) hm1,
        ih 1 (by rw [congrFun hfn 1]; exact hqc₁) m₁ m₂ (hws 1) hm2,
        ih 2 (by rw [congrFun hfn 2]; exact hqc₂) m₂ m₃ (hws 2) hm3,
        (orderStepAnn_eq_true_iff σ T[idx].2 m₃ j).mpr hm4⟩
    refine hmem_of_der hq i j ?_
    simp only [laDerived, Bool.or_eq_true]; right
    generalize hcs : (fun m => (ch m).root) = cs at hrule
    cases hrule with
    | subAt0 idx t X c hax =>
      obtain ⟨m, hm1, hm2⟩ := hstep1 hcs rfl
      injection hq with hq'; subst hq'
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, laRuleAt0CSubAnd, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inl (Or.inl ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        tag4ToNat t, tag4ToNat_mem t, by rw [annTagNat_eq, tag4MulNat_eq],
        m.val, m.isLt, by rw [hax]; simpa [mkLAItem] using hm1, hm2⟩)
    | subRan idx e s X c hax =>
      obtain ⟨m, hm1, hm2⟩ := hstep1 hcs rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
        laRuleRanCSubAnd, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_range]
      exact Or.inl (Or.inl (Or.inl ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e, boolToNat_mem e, by rw [hbool_eq1, not_isSome_eq_isNone],
        m.val, m.isLt, by rw [hax]; simpa [mkLAItem] using hm1, hm2⟩))
    | andAt0 idx t₁ t₂ X₁ X₂ c hax =>
      obtain ⟨m₁, m₂, hm1, hm2, hm3⟩ := hstep2 hcs rfl rfl
      injection hq with hq'; subst hq'
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, laRuleAt0CSubAnd, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inl (Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        tag4ToNat t₁, tag4ToNat_mem t₁, tag4ToNat t₂, tag4ToNat_mem t₂,
        by rw [annTagNat_eq, tag4MulNat_eq, tag4MulNat_eq], m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        ⟨by rw [hax]; simpa [mkLAItem] using hm1,
          by rw [hax]; simpa [mkLAItem] using hm2⟩, hm3⟩)
    | andRanRan idx e₁ e₂ s X₁ X₂ c hax =>
      obtain ⟨m₁, m₂, hm1, hm2, hm3⟩ := hstep2 hcs rfl rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
        laRuleRanCSubAnd, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_range]
      exact Or.inl (Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e₁, boolToNat_mem e₁, boolToNat e₂, boolToNat_mem e₂,
        by rw [hbool_eq1, hbool_eq1, not_isSome_eq_isNone], m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        Or.inl (Or.inl ⟨by rw [hax]; simpa [mkLAItem] using hm1,
          by rw [hax]; simpa [mkLAItem] using hm2⟩), hm3⟩)
    | andRanTop idx e₁ e₂ s X₁ X₂ c hax =>
      obtain ⟨m₁, m₂, hm1, hm2, hm3⟩ := hstep2 hcs rfl rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
        laRuleRanCSubAnd, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_range]
      exact Or.inl (Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e₁, boolToNat_mem e₁, boolToNat e₂, boolToNat_mem e₂,
        by rw [hbool_eq1, hbool_eq1, not_isSome_eq_isNone], m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        Or.inl (Or.inr ⟨by rw [hax]; simpa [mkLAItem] using hm1,
          by rw [hax]; simpa [mkLAItem, hbool_eq1, eTagNat_eq] using hm2⟩), hm3⟩)
    | andTopRan idx e₁ e₂ s X₁ X₂ c hax =>
      obtain ⟨m₁, m₂, hm1, hm2, hm3⟩ := hstep2 hcs rfl rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
        laRuleRanCSubAnd, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_range]
      exact Or.inl (Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e₁, boolToNat_mem e₁, boolToNat e₂, boolToNat_mem e₂,
        by rw [hbool_eq1, hbool_eq1, not_isSome_eq_isNone], m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        Or.inr ⟨by rw [hax]; simpa [mkLAItem, hbool_eq1, eTagNat_eq] using hm1,
          by rw [hax]; simpa [mkLAItem] using hm2⟩, hm3⟩)
    | exAt0Ran idx t₁ e₂ e₃ s r X d hax =>
      obtain ⟨m₁, m₂, m₃, hm1, hm2, hm3, hm4⟩ := hstep3 hcs rfl rfl rfl
      injection hq with hq'; subst hq'
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, laRuleAt0CEx, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        tag4ToNat t₁, tag4ToNat_mem t₁, boolToNat e₂, boolToNat_mem e₂,
        boolToNat e₃, boolToNat_mem e₃,
        by rw [hbool_eq1, hbool_eq1, not_isSome_eq_isNone, eTagNat_eq, tag4MulNat_eq],
        s.val, (mem_rolesList_iff T s.val).mpr s.property, m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        m₃.val, m₃.isLt, ⟨⟨by simpa [mkLAItem] using hm1,
          by rw [hax]; simpa [mkLAItem] using hm2⟩,
          Or.inl (by rw [hax]; simpa [mkLAItem] using hm3)⟩, hm4⟩
    | exAt0Top idx t₁ e₂ e₃ s r X d hax =>
      obtain ⟨m₁, m₂, m₃, hm1, hm2, hm3, hm4⟩ := hstep3 hcs rfl rfl rfl
      injection hq with hq'; subst hq'
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, laRuleAt0CEx, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        tag4ToNat t₁, tag4ToNat_mem t₁, boolToNat e₂, boolToNat_mem e₂,
        boolToNat e₃, boolToNat_mem e₃,
        by rw [hbool_eq1, hbool_eq1, not_isSome_eq_isNone, eTagNat_eq, tag4MulNat_eq],
        s.val, (mem_rolesList_iff T s.val).mpr s.property, m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        m₃.val, m₃.isLt, ⟨⟨by simpa [mkLAItem] using hm1,
          by rw [hax]; simpa [mkLAItem] using hm2⟩,
          Or.inr (by rw [hax]; simpa [mkLAItem, hbool_eq1, eTagNat_eq] using hm3)⟩, hm4⟩
    | exRanRan idx e₁ e₂ e₃ s₀ s r X d hax =>
      obtain ⟨m₁, m₂, m₃, hm1, hm2, hm3, hm4⟩ := hstep3 hcs rfl rfl rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
        laRuleRanCEx, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_range]
      exact Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e₁, boolToNat_mem e₁, boolToNat e₂, boolToNat_mem e₂,
        boolToNat e₃, boolToNat_mem e₃,
        by rw [hbool_eq1, hbool_eq1, hbool_eq1, not_isSome_eq_isNone],
        s.val, (mem_rolesList_iff T s.val).mpr s.property, m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        m₃.val, m₃.isLt, ⟨⟨by simpa [mkLAItem] using hm1,
          by rw [hax]; simpa [mkLAItem] using hm2⟩,
          Or.inl (by rw [hax]; simpa [mkLAItem] using hm3)⟩, hm4⟩
    | exRanTop idx e₁ e₂ e₃ s₀ s r X d hax =>
      obtain ⟨m₁, m₂, m₃, hm1, hm2, hm3, hm4⟩ := hstep3 hcs rfl rfl rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
        laRuleRanCEx, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_range]
      exact Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e₁, boolToNat_mem e₁, boolToNat e₂, boolToNat_mem e₂,
        boolToNat e₃, boolToNat_mem e₃,
        by rw [hbool_eq1, hbool_eq1, hbool_eq1, not_isSome_eq_isNone],
        s.val, (mem_rolesList_iff T s.val).mpr s.property, m₁.val, m₁.isLt, m₂.val, m₂.isLt,
        m₃.val, m₃.isLt, ⟨⟨by simpa [mkLAItem] using hm1,
          by rw [hax]; simpa [mkLAItem] using hm2⟩,
          Or.inr (by rw [hax]; simpa [mkLAItem, hbool_eq1, eTagNat_eq] using hm3)⟩, hm4⟩
    | subExAt0 idx t X r hax =>
      obtain ⟨m, hm1, hm2⟩ := hstep1 hcs rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, laRuleOther, beq_self_eq_true,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        tag4ToNat t, tag4ToNat_mem t, by rw [annTagNat_eq, tag4MulNat_eq],
        m.val, m.isLt, by rw [hax]; simpa [mkLAItem] using hm1, hm2⟩
    | subExRan idx e s₀ X r hax =>
      obtain ⟨m, hm1, hm2⟩ := hstep1 hcs rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, laRuleOther, beq_self_eq_true,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e, boolToNat_mem e, by rw [hbool_eq1, not_isSome_eq_isNone],
        m.val, m.isLt, by rw [hax]; simpa [mkLAItem] using hm1, hm2⟩
    | roleStep idx e s r₁ r₂ hax =>
      obtain ⟨m, hm1, hm2⟩ := hstep1 hcs rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, laRuleOther,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_range]
      exact ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e, boolToNat_mem e, by rw [hbool_eq1, not_isSome_eq_isNone],
        m.val, m.isLt, by rw [hax]; simpa [mkLAItem] using hm1, hm2⟩
    | ranStep idx e s r a hax =>
      obtain ⟨m, hm1, hm2⟩ := hstep1 hcs rfl
      injection hq with hq'; subst hq'
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true,
        laRuleRanCSubAnd, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨T[idx], getElem_fin_mem idx, by rw [hax]; simp,
        boolToNat e, boolToNat_mem e, by rw [hbool_eq1, not_isSome_eq_isNone],
        m.val, m.isLt, by rw [hax]; simpa [mkLAItem] using hm1, hm2⟩))

/-- Exact soundness and completeness of `laDecide` for `LAProvenanceNorm`. -/
theorem laDecide_eq_true_iff (q : NormProvQuery) :
    laDecide q = true ↔ q ∈ LAProvenanceNorm := by
  set σ := firstOccList q.2.2
  have hσ_eq : σ = firstOcc q.2.2 := firstOccList_eq_firstOcc q.2.2
  have hnd : σ.Nodup := hσ_eq ▸ nodup_firstOcc q.2.2
  simp only [laDecide, List.contains_iff_mem]
  constructor
  · intro hmem
    have hv := laReachFrom_sound q.1 q.2.1.1 q.2.1.2 σ _ hmem
    obtain ⟨w, hw, heval⟩ := laItemValid_unique (q := laInitState q.1 q.2.1.1 q.2.1.2)
      rfl ⟨0, Nat.zero_lt_succ _⟩ ⟨σ.length, Nat.lt_succ_self _⟩ hv
    have hacc : w ∈ (orderNFA σ).accepts := by
      rw [NFA.mem_accepts]; exact ⟨⟨σ.length, Nat.lt_succ_self _⟩, rfl, heval⟩
    have hfo : firstOcc w = σ := (mem_orderNFA_accepts_iff hnd w).mp hacc
    have hrep : leftAbsorbRep w = leftAbsorbRep q.2.2 := by
      apply LeftAbsorbMonomial.ext; exact hfo.trans hσ_eq
    obtain ⟨ρ, hroot, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
    exact (thm_aut_prov_LA q.1 q.2.1.1 q.2.1.2 (leftAbsorbRep q.2.2)).mp ⟨ρ, hroot, w, hrun, hrep⟩
  · intro hq
    obtain ⟨ρ, hroot, w, hrun, hrep⟩ :=
      (thm_aut_prov_LA q.1 q.2.1.1 q.2.1.2 (leftAbsorbRep q.2.2)).mpr hq
    have hfo : firstOcc w = σ := by
      have hw_eq : (leftAbsorbRep w).word = (leftAbsorbRep q.2.2).word :=
        congrArg LeftAbsorbMonomial.word hrep
      exact hw_eq.trans hσ_eq.symm
    have hacc : w ∈ (orderNFA σ).accepts := (mem_orderNFA_accepts_iff hnd w).mpr hfo
    rw [NFA.mem_accepts] at hacc
    rcases hacc with ⟨f, hf, heval⟩
    have hf' : f = ⟨σ.length, Nat.lt_succ_self _⟩ := hf
    subst hf'
    exact laReach_complete q.1 q.2.1.1 q.2.1.2 σ ρ (by rw [hroot]; rfl)
      ⟨0, Nat.zero_lt_succ _⟩ ⟨σ.length, Nat.lt_succ_self _⟩ hrun heval

/-! ### Multi-Tape Turing-Machine Polynomial-Time Certificate and Theorem 5 -/

private theorem length_encList_sublist_la {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → (encList enc l₁).length ≤ (encList enc l₂).length
  | _, _, .slnil => le_rfl
  | _, _, .cons _ h => by
    have := length_encList_sublist_la enc h; simp only [encList_cons, List.length_append]; omega
  | _, _, .cons_cons _ h => by
    have := length_encList_sublist_la enc h; simp only [encList_cons, List.length_append]; omega

@[fun_prop]
private theorem computableInPolyTime_laUniverse :
    ComputableInPolyTime laUniverse encLADPPar (encList encLADPItem) := by
  unfold laUniverse; fun_prop

@[fun_prop]
private theorem computableInPolyTime_laBase :
    ComputableInPolyTime (fun p : LADPPar × LADPItem => laBase p.1 p.2)
      (encPair encLADPPar encLADPItem) encBool := by unfold laBase; fun_prop

@[fun_prop]
private theorem computableInPolyTime_laRuleAt0CSubAnd :
    ComputableInPolyTime
      (fun p : (LADPPar × List LADPItem) × ((ℕ × OptConcept) × (ℕ × ℕ)) =>
        laRuleAt0CSubAnd p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encLADPPar (encList encLADPItem))
        (encPair (encPair encUnary (encOption encNat)) (encPair encUnary encUnary))) encBool := by
  unfold laRuleAt0CSubAnd; fun_prop

@[fun_prop]
private theorem computableInPolyTime_laRuleAt0CEx :
    ComputableInPolyTime
      (fun p : (LADPPar × List LADPItem) × ((ℕ × OptConcept) × (ℕ × ℕ)) =>
        laRuleAt0CEx p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encLADPPar (encList encLADPItem))
        (encPair (encPair encUnary (encOption encNat)) (encPair encUnary encUnary))) encBool := by
  unfold laRuleAt0CEx; fun_prop

@[fun_prop]
private theorem computableInPolyTime_laRuleRanCSubAnd :
    ComputableInPolyTime
      (fun p : (LADPPar × List LADPItem) × (((ℕ × OptConcept) × OptConcept) × (ℕ × ℕ)) =>
        laRuleRanCSubAnd p.1.1 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encLADPPar (encList encLADPItem))
        (encPair (encPair (encPair encUnary (encOption encNat)) (encOption encNat))
          (encPair encUnary encUnary))) encBool := by unfold laRuleRanCSubAnd; fun_prop

@[fun_prop]
private theorem computableInPolyTime_laRuleRanCEx :
    ComputableInPolyTime
      (fun p : (LADPPar × List LADPItem) × (((ℕ × OptConcept) × OptConcept) × (ℕ × ℕ)) =>
        laRuleRanCEx p.1.1 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encLADPPar (encList encLADPItem))
        (encPair (encPair (encPair encUnary (encOption encNat)) (encOption encNat))
          (encPair encUnary encUnary))) encBool := by unfold laRuleRanCEx; fun_prop

@[fun_prop]
private theorem computableInPolyTime_laRuleOther :
    ComputableInPolyTime
      (fun p : (LADPPar × List LADPItem) × LADPItem =>
        laRuleOther p.1.1 p.1.2 p.2.1.1.1.1 p.2.1.1.1.2 p.2.1.1.2 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encLADPPar (encList encLADPItem)) encLADPItem) encBool := by
  unfold laRuleOther; fun_prop

@[fun_prop]
private theorem computableInPolyTime_laStep :
    ComputableInPolyTime (fun p : LADPPar × List LADPItem => laStep p.1 p.2)
      (encPair encLADPPar (encList encLADPItem)) (encList encLADPItem) := by
  let encIn := encPair (encPair encLADPPar (encList encLADPItem)) encLADPItem
  have hder : ComputableInPolyTime
      (fun p : (LADPPar × List LADPItem) × LADPItem => laDerived p.1.1 p.1.2 p.2)
      encIn encBool := by
    unfold laDerived
    have hcont : ComputableInPolyTime
        (fun p : (LADPPar × List LADPItem) × LADPItem => p.1.2.contains p.2) encIn encBool := by
      dsimp only [encIn]; fun_prop
    have hbase : ComputableInPolyTime
        (fun p : (LADPPar × List LADPItem) × LADPItem => laBase p.1.1 p.2) encIn encBool :=
      computableInPolyTime_comp_apply
        (g := fun p : (LADPPar × List LADPItem) × LADPItem => (p.1.1, p.2))
        computableInPolyTime_laBase (by dsimp only [encIn]; fun_prop)
    have htag0 : ComputableInPolyTime
        (fun p : (LADPPar × List LADPItem) × LADPItem => p.2.1.1.1.1 == 0) encIn encBool := by
      dsimp only [encIn]; fun_prop
    have htag2 : ComputableInPolyTime
        (fun p : (LADPPar × List LADPItem) × LADPItem => p.2.1.1.1.1 == 2) encIn encBool := by
      dsimp only [encIn]; fun_prop
    have h1 := computableInPolyTime_comp_apply (encIn := encIn)
      (g := fun p : (LADPPar × List LADPItem) × LADPItem =>
        (p.1, ((p.2.1.1.1.2, p.2.1.2), p.2.2))) computableInPolyTime_laRuleAt0CSubAnd
      (by dsimp only [encIn]; fun_prop)
    have h2 := computableInPolyTime_comp_apply (encIn := encIn)
      (g := fun p : (LADPPar × List LADPItem) × LADPItem =>
        (p.1, ((p.2.1.1.1.2, p.2.1.2), p.2.2))) computableInPolyTime_laRuleAt0CEx
      (by dsimp only [encIn]; fun_prop)
    have h3 := computableInPolyTime_comp_apply (encIn := encIn)
      (g := fun p : (LADPPar × List LADPItem) × LADPItem =>
        (p.1, (((p.2.1.1.1.2, p.2.1.1.2), p.2.1.2), p.2.2)))
      computableInPolyTime_laRuleRanCSubAnd (by dsimp only [encIn]; fun_prop)
    have h4 := computableInPolyTime_comp_apply (encIn := encIn)
      (g := fun p : (LADPPar × List LADPItem) × LADPItem =>
        (p.1, (((p.2.1.1.1.2, p.2.1.1.2), p.2.1.2), p.2.2)))
      computableInPolyTime_laRuleRanCEx (by dsimp only [encIn]; fun_prop)
    exact (hcont.bool_or' hbase).bool_or'
      (htag0.ite' (h1.bool_or' h2) (htag2.ite' (h3.bool_or' h4) computableInPolyTime_laRuleOther))
  unfold laStep
  exact ComputableInPolyTime.filterWithInput
    (computableInPolyTime_laUniverse.comp (ComputableInPolyTime.fst _ _)) hder

@[fun_prop]
private theorem computableInPolyTime_laReach :
    ComputableInPolyTime laReach encLADPPar (encList encLADPItem) :=
  ComputableInPolyTime.iterateWith ComputableInPolyTime.id' (by fun_prop)
    (ComputableInPolyTime.const []) computableInPolyTime_laStep
    computableInPolyTime_laUniverse.polyBounded_length
    (fun par i _ => length_encList_sublist_la encLADPItem (laReachFrom_sublist par i))

/-- Native multi-tape Turing-machine polynomial-time certificate for `laDecide`. -/
@[fun_prop]
theorem computableInPolyTime_laDecide :
    ComputableInPolyTime laDecide encNormProvQuery encBool := by
  unfold laDecide
  have hσ : ComputableInPolyTime (fun q : NormProvQuery => firstOccList q.2.2)
      encNormProvQuery (encList encNat) :=
    computableInPolyTime_comp_apply (g := fun q : NormProvQuery => q.2.2)
      computableInPolyTime_firstOccList (by fun_prop)
  have hreach : ComputableInPolyTime
      (fun q : NormProvQuery => laReach ((q.1, q.2.1), firstOccList q.2.2))
      encNormProvQuery (encList encLADPItem) :=
    computableInPolyTime_comp_apply
      (g := fun q : NormProvQuery => ((q.1, q.2.1), firstOccList q.2.2))
      computableInPolyTime_laReach
      (((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).prod hσ)
  fun_prop

/-- **Theorem 5 (normalized form, `main.tex:1195-1197`)**: Deciding non-commutative left-absorbing
provenance `T ⊨_LA (A₀ ⊑ B₀, [m]_LA)` on normalized $\mathcal{ELH}^r$ TBoxes belongs to
`Cslib.Complexity.P`. -/
theorem thm_laProvenanceNorm_mem_P :
    LAProvenanceNorm ∈ P encNormProvQuery :=
  mem_P.mpr ⟨laDecide, computableInPolyTime_laDecide, fun q => (laDecide_eq_true_iff q).symm⟩

/-- **Theorem 5 (`main.tex:1195-1197`)**: Deciding non-commutative left-absorbing provenance
$\mathcal{T} \models_{\mathrm{LA}} (A_0 \sqsubseteq B_0, [m]_{\mathrm{LA}})$ on arbitrary
annotated $\mathcal{ELH}^r$ TBoxes belongs to `Cslib.Complexity.P`. -/
theorem thm_laProvenance_mem_P :
    LAProvenance ∈ P encProvQuery :=
  polyTimeReducible_laProvenance.mem_P thm_laProvenanceNorm_mem_P

/-- **Theorem 5 (canonical `LeftAbsorbMonomial` form)**: Deciding non-commutative left-absorbing
provenance on canonical duplicate-free `LeftAbsorbMonomial` inputs belongs to
`Cslib.Complexity.P`. -/
theorem thm_laProvenanceMon_mem_P :
    LAProvenanceMon ∈ P encProvQueryLA :=
  polyTimeReducible_laProvenanceMon.mem_P thm_laProvenance_mem_P

end Papers.arxiv_2108_12774
