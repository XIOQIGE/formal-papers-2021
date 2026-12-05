module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin Stratulat, "E-Cyclist: Implementation
   of an Efficient Validation of FOLID Cyclic Induction Reasoning", arXiv:2109.03235,
   https://arxiv.org/abs/2109.03235, DOI: https://doi.org/10.4204/EPTCS.342.11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03235.Normalize
public import Mathlib.ModelTheory.Semantics

import Mathlib.Tactic.Linarith

/-!
# $\mathrm{FOL}_{\mathrm{ID}}$ Syntax, Inductive Semantics, and Cyclic Proof Soundness

This module formalizes First-Order Logic with Inductive Definitions ($\mathrm{FOL}_{\mathrm{ID}}$)
over `FirstOrder.Language` (`Mathlib.ModelTheory.Semantics`), its least-fixed-point / finite
derivation-height semantics, the sequent calculus rules used by Cyclist and E-Cyclist
(`Id`, `R.Unf`, `L.Unf`, `Weaken`, `Subst`, `Backl`; `arXiv:2109.03235`, `main.tex:93-118`,
`main.tex:388-438`), Brotherston–Simpson infinite-descent soundness of cyclic proofs, and the
end-to-end E-Cyclist semantic soundness theorem combining local `rb`-path validation with
infinite descent.

## Main definitions

* `Papers.arxiv_2109_03235.FOAtom`, `Papers.arxiv_2109_03235.IndexedAtom`,
  `Papers.arxiv_2109_03235.FOLIDSequent`: first-order inductive atoms, Cyclist-style indexed
  inductive antecedent atoms (`main.tex:216`), and sequents $\Gamma \vdash \Delta$.
* `Papers.arxiv_2109_03235.ProductionClause` and `Papers.arxiv_2109_03235.InductiveSystem`:
  inductive predicate definitions via Horn production clauses (`main.tex:388-414`).
* `Papers.arxiv_2109_03235.HoldsAt`, `Papers.arxiv_2109_03235.Holds`,
  `Papers.arxiv_2109_03235.HoldsAtom`, `Papers.arxiv_2109_03235.minHeight`: finite derivation
  height semantics and least-fixed-point truth in an arbitrary `L`-structure `M`.
* `Papers.arxiv_2109_03235.FOLIDPreProof` and `Papers.arxiv_2109_03235.NodeLocallySound`:
  $\mathrm{FOL}_{\mathrm{ID}}$ cyclic pre-proofs and height-respecting local rule soundness.

## Main results

* `Papers.arxiv_2109_03235.nodeLocallySound_of_id`,
  `Papers.arxiv_2109_03235.nodeLocallySound_of_rUnf_axiom`,
  `Papers.arxiv_2109_03235.nodeLocallySound_of_rUnf_unary`,
  `Papers.arxiv_2109_03235.nodeLocallySound_of_weaken`,
  `Papers.arxiv_2109_03235.nodeLocallySound_of_subst`,
  `Papers.arxiv_2109_03235.nodeLocallySound_of_lUnf`: local counterexample- and
  height-descent soundness of every $\mathrm{FOL}_{\mathrm{ID}}$ inference rule in
  `main.tex:421-438`.
* `Papers.arxiv_2109_03235.folid_cyclic_proof_sound`: Brotherston–Simpson infinite-descent
  soundness (`main.tex:107-118`).
* `Papers.arxiv_2109_03235.folid_ecyclist_sound` and
  `Papers.arxiv_2109_03235.folid_ecyclist_normalize_sound`: end-to-end semantic soundness of
  E-Cyclist validation (`main.tex:133-139`, `main.tex:474-495`, `main.tex:530-533`).
-/

public section

namespace Papers.arxiv_2109_03235

open FirstOrder

/-! ### $\mathrm{FOL}_{\mathrm{ID}}$ Atoms, Sequents, and Inductive Systems -/

/-- A first-order inductive atom `p(t₁, ..., tₖ)` over a `FirstOrder.Language` `L`. -/
structure FOAtom (L : Language) (Pred : Type*) (arity : Pred → ℕ) (Var : Type*) where
  /-- The inductive predicate symbol. -/
  pred : Pred
  /-- The argument tuple of first-order terms. -/
  args : Fin (arity pred) → L.Term Var

namespace FOAtom

variable {L : Language} {Pred : Type*} {arity : Pred → ℕ} {Var : Type*}

/-- Apply a first-order term substitution `θ` to an atom. -/
@[expose]
def subst (θ : Var → L.Term Var) (a : FOAtom L Pred arity Var) : FOAtom L Pred arity Var :=
  ⟨a.pred, fun i ↦ (a.args i).subst θ⟩

/-- Projection equation for the predicate of `FOAtom.subst`. -/
@[simp]
theorem subst_pred (θ : Var → L.Term Var) (a : FOAtom L Pred arity Var) :
    (a.subst θ).pred = a.pred :=
  rfl

/-- Projection equation for the arguments of `FOAtom.subst`. -/
@[simp]
theorem subst_args (θ : Var → L.Term Var) (a : FOAtom L Pred arity Var)
    (i : Fin (arity a.pred)) :
    (a.subst θ).args i = (a.args i).subst θ :=
  rfl

/-- Substitution into a constructed atom `⟨p, args⟩`. -/
theorem subst_mk (θ : Var → L.Term Var) (p : Pred) (args : Fin (arity p) → L.Term Var) :
    FOAtom.subst θ ⟨p, args⟩ = ⟨p, fun i ↦ (args i).subst θ⟩ :=
  rfl

end FOAtom

/-- An indexed inductive antecedent atom (IAA), matching Cyclist's indexing of antecedent atoms
(`main.tex:216`, `main.tex:518-528`). -/
@[ext]
structure IndexedAtom (L : Language) (Pred : Type*) (arity : Pred → ℕ) (Var : Type*) where
  /-- Trace index tag assigned to the antecedent atom. -/
  idx : ℕ
  /-- The underlying first-order inductive atom. -/
  atom : FOAtom L Pred arity Var

/-- A $\mathrm{FOL}_{\mathrm{ID}}$ sequent $\Gamma \vdash \Delta$ whose antecedent consists of
indexed inductive atoms and whose consequent consists of inductive atoms. -/
structure FOLIDSequent (L : Language) (Pred : Type*) (arity : Pred → ℕ) (Var : Type*) where
  /-- Antecedent inductive atoms (IAAs). -/
  lhs : List (IndexedAtom L Pred arity Var)
  /-- Consequent atoms. -/
  rhs : List (FOAtom L Pred arity Var)

/-- An inductive production clause `body ⇒ head` (`main.tex:388-414`). -/
structure ProductionClause (L : Language) (Pred : Type*) (arity : Pred → ℕ) (Var : Type*) where
  /-- Premise atoms of the inductive rule. -/
  body : List (FOAtom L Pred arity Var)
  /-- Conclusion atom of the inductive rule. -/
  head : FOAtom L Pred arity Var

/-- A finite system of inductive predicate definitions. -/
structure InductiveSystem (L : Language) (Pred : Type*) (arity : Pred → ℕ) (Var : Type*) where
  /-- The defining production clauses. -/
  clauses : List (ProductionClause L Pred arity Var)

/-! ### Least-Fixed-Point Derivation-Height Semantics -/

section Semantics

variable {L : Language} {Pred : Type*} {arity : Pred → ℕ} {Var : Type*}

/-- `HoldsAt S M h p args` holds when `p(args)` is derivable in `S` over the `L`-structure `M`
in at most `h` inductive steps. -/
inductive HoldsAt (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M] :
    ℕ → (p : Pred) → (Fin (arity p) → M) → Prop
  | intro {h : ℕ} (c : ProductionClause L Pred arity Var) (hc : c ∈ S.clauses) (η : Var → M) :
      (∀ b ∈ c.body, HoldsAt S M h b.pred (fun i ↦ (b.args i).realize η)) →
      HoldsAt S M (h + 1) c.head.pred (fun i ↦ (c.head.args i).realize η)

/-- No atom is derivable at height `0`. -/
@[simp]
theorem not_holdsAt_zero (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (p : Pred) (args : Fin (arity p) → M) :
    ¬ HoldsAt S M 0 p args := by
  intro h
  cases h

/-- Monotonicity of `HoldsAt` in the derivation height bound. -/
theorem HoldsAt.mono {S : InductiveSystem L Pred arity Var} {M : Type*} [L.Structure M]
    {h h' : ℕ} {p : Pred} {args : Fin (arity p) → M}
    (hhold : HoldsAt S M h p args) (hle : h ≤ h') :
    HoldsAt S M h' p args := by
  induction hhold generalizing h' with
  | @intro h₀ c hc η hbody ih =>
    cases h' with
    | zero => omega
    | succ k =>
      exact HoldsAt.intro c hc η (fun b hb ↦ ih b hb (by omega))

/-- Standard least-fixed-point interpretation of an inductive predicate `p` in `M`. -/
def Holds (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (p : Pred) (args : Fin (arity p) → M) : Prop :=
  ∃ h, HoldsAt S M h p args

/-- Characterization of `Holds` in terms of `HoldsAt`. -/
theorem holds_iff (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (p : Pred) (args : Fin (arity p) → M) :
    Holds S M p args ↔ ∃ h, HoldsAt S M h p args :=
  Iff.rfl

/-- Satisfaction of a first-order atom `a` under valuation `ρ : Var → M`. -/
def HoldsAtom (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (ρ : Var → M) (a : FOAtom L Pred arity Var) : Prop :=
  Holds S M a.pred (fun i ↦ (a.args i).realize ρ)

/-- Characterization of `HoldsAtom` in terms of `Holds`. -/
theorem holdsAtom_iff (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (ρ : Var → M) (a : FOAtom L Pred arity Var) :
    HoldsAtom S M ρ a ↔ Holds S M a.pred (fun i ↦ (a.args i).realize ρ) :=
  Iff.rfl

/-- Satisfaction of a substituted atom `a.subst θ` under `ρ` coincides with satisfaction of `a`
under the composed valuation `v ↦ (θ v).realize ρ`. -/
theorem holdsAtom_subst_iff (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (ρ : Var → M) (θ : Var → L.Term Var) (a : FOAtom L Pred arity Var) :
    HoldsAtom S M ρ (a.subst θ) ↔ HoldsAtom S M (fun v ↦ (θ v).realize ρ) a := by
  unfold HoldsAtom
  simp only [FOAtom.subst_pred, FOAtom.subst_args, Language.Term.realize_subst]

/-- The least derivation height of a true atom `a` under valuation `ρ`. -/
noncomputable def minHeight (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (ρ : Var → M) (a : FOAtom L Pred arity Var) (ha : HoldsAtom S M ρ a) : ℕ :=
  @Nat.find (fun h ↦ HoldsAt S M h a.pred (fun i ↦ (a.args i).realize ρ))
    (Classical.decPred _) ha

/-- `minHeight` realizes `HoldsAt` at that exact height. -/
theorem holdsAt_minHeight {S : InductiveSystem L Pred arity Var} {M : Type*} [L.Structure M]
    {ρ : Var → M} {a : FOAtom L Pred arity Var} (ha : HoldsAtom S M ρ a) :
    HoldsAt S M (minHeight S M ρ a ha) a.pred (fun i ↦ (a.args i).realize ρ) :=
  @Nat.find_spec (fun h ↦ HoldsAt S M h a.pred (fun i ↦ (a.args i).realize ρ))
    (Classical.decPred _) ha

/-- Any derivation height `h` for `a` bounds `minHeight` from above. -/
theorem minHeight_le_of_holdsAt {S : InductiveSystem L Pred arity Var} {M : Type*} [L.Structure M]
    {ρ : Var → M} {a : FOAtom L Pred arity Var} {h : ℕ}
    (hh : HoldsAt S M h a.pred (fun i ↦ (a.args i).realize ρ))
    (ha : HoldsAtom S M ρ a) :
    minHeight S M ρ a ha ≤ h :=
  @Nat.find_min' (fun h ↦ HoldsAt S M h a.pred (fun i ↦ (a.args i).realize ρ))
    (Classical.decPred _) ha h hh

/-- `minHeight` is invariant under replacing `(a, ρ)` by another `(b, ρ')` with the same
predicate and equal realized argument tuple. -/
theorem minHeight_eq_of_realize_eq {S : InductiveSystem L Pred arity Var} {M : Type*}
    [L.Structure M] {ρ ρ' : Var → M} {a b : FOAtom L Pred arity Var}
    (hp : a.pred = b.pred)
    (hargs : ∀ i : Fin (arity a.pred),
      (a.args i).realize ρ = (b.args (hp ▸ i)).realize ρ')
    (ha : HoldsAtom S M ρ a) (hb : HoldsAtom S M ρ' b) :
    minHeight S M ρ a ha = minHeight S M ρ' b hb := by
  rcases a with ⟨pa, argsA⟩
  rcases b with ⟨pb, argsB⟩
  dsimp only at hp
  subst hp
  have hfun : (fun i ↦ (argsA i).realize ρ) = (fun i ↦ (argsB i).realize ρ') :=
    funext hargs
  have h1 : minHeight S M ρ ⟨pa, argsA⟩ ha ≤ minHeight S M ρ' ⟨pa, argsB⟩ hb := by
    apply minHeight_le_of_holdsAt _ ha
    rw [hfun]
    exact holdsAt_minHeight hb
  have h2 : minHeight S M ρ' ⟨pa, argsB⟩ hb ≤ minHeight S M ρ ⟨pa, argsA⟩ ha := by
    apply minHeight_le_of_holdsAt _ hb
    rw [← hfun]
    exact holdsAt_minHeight ha
  exact le_antisymm h1 h2

/-- `minHeight` is invariant under equal atoms under the same valuation. -/
theorem minHeight_eq_of_eq {S : InductiveSystem L Pred arity Var} {M : Type*} [L.Structure M]
    {ρ : Var → M} {a b : FOAtom L Pred arity Var} (hab : a = b)
    (ha : HoldsAtom S M ρ a) (hb : HoldsAtom S M ρ b) :
    minHeight S M ρ a ha = minHeight S M ρ b hb := by
  subst hab
  exact minHeight_eq_of_realize_eq rfl (fun _ ↦ rfl) ha hb

/-- Inversion lemma for `HoldsAt`: any derivable atom at height `h` arises at height `hPrev + 1`
from a production clause `c ∈ S.clauses` whose body holds at height `hPrev`. -/
theorem holdsAt_inv {S : InductiveSystem L Pred arity Var} {M : Type*} [L.Structure M]
    {h : ℕ} {p : Pred} {args : Fin (arity p) → M} (hh : HoldsAt S M h p args) :
    ∃ (hPrev : ℕ) (c : ProductionClause L Pred arity Var) (_ : c ∈ S.clauses)
      (η : Var → M) (hpred : c.head.pred = p),
      h = hPrev + 1 ∧
      (∀ i : Fin (arity c.head.pred), (c.head.args i).realize η = args (hpred ▸ i)) ∧
      ∀ b ∈ c.body, HoldsAt S M hPrev b.pred (fun i ↦ (b.args i).realize η) := by
  cases hh with
  | @intro hPrev c hc η hbody =>
    exact ⟨hPrev, c, hc, η, rfl, rfl, fun _ ↦ rfl, hbody⟩

/-- `minHeight` of `a.subst θ` under `ρ` equals `minHeight` of `a` under `v ↦ (θ v).realize ρ`. -/
theorem minHeight_subst {S : InductiveSystem L Pred arity Var} {M : Type*} [L.Structure M]
    (ρ : Var → M) (θ : Var → L.Term Var) (a : FOAtom L Pred arity Var)
    (ha : HoldsAtom S M ρ (a.subst θ))
    (ha' : HoldsAtom S M (fun v ↦ (θ v).realize ρ) a) :
    minHeight S M ρ (a.subst θ) ha = minHeight S M (fun v ↦ (θ v).realize ρ) a ha' := by
  apply minHeight_eq_of_realize_eq (a := a.subst θ) (b := a) rfl
  intro i
  exact Language.Term.realize_subst

/-- Semantic validity of a $\mathrm{FOL}_{\mathrm{ID}}$ sequent in an `L`-structure `M`. -/
def SequentValid (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (seq : FOLIDSequent L Pred arity Var) : Prop :=
  ∀ ρ : Var → M, (∀ a ∈ seq.lhs, HoldsAtom S M ρ a.atom) → ∃ c ∈ seq.rhs, HoldsAtom S M ρ c

/-- Characterization of `SequentValid`. -/
theorem sequentValid_iff (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (seq : FOLIDSequent L Pred arity Var) :
    SequentValid S M seq ↔
      ∀ ρ : Var → M, (∀ a ∈ seq.lhs, HoldsAtom S M ρ a.atom) →
        ∃ c ∈ seq.rhs, HoldsAtom S M ρ c :=
  Iff.rfl

/-- A counterexample valuation falsifying a sequent in `M`. -/
def IsCounterexample (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (seq : FOLIDSequent L Pred arity Var) (ρ : Var → M) : Prop :=
  (∀ a ∈ seq.lhs, HoldsAtom S M ρ a.atom) ∧ ∀ c ∈ seq.rhs, ¬ HoldsAtom S M ρ c

/-- Characterization of `IsCounterexample`. -/
theorem isCounterexample_iff (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (seq : FOLIDSequent L Pred arity Var) (ρ : Var → M) :
    IsCounterexample S M seq ρ ↔
      (∀ a ∈ seq.lhs, HoldsAtom S M ρ a.atom) ∧ ∀ c ∈ seq.rhs, ¬ HoldsAtom S M ρ c :=
  Iff.rfl

/-- A sequent is valid iff it has no counterexample valuation. -/
theorem sequentValid_iff_not_exists_counterexample (S : InductiveSystem L Pred arity Var)
    (M : Type*) [L.Structure M] (seq : FOLIDSequent L Pred arity Var) :
    SequentValid S M seq ↔ ¬ ∃ ρ, IsCounterexample S M seq ρ := by
  unfold SequentValid IsCounterexample
  constructor
  · rintro hval ⟨ρ, hlhs, hrhs⟩
    obtain ⟨c, hc, hchold⟩ := hval ρ hlhs
    exact hrhs c hc hchold
  · intro hno ρ hlhs
    by_contra hnone
    push Not at hnone
    exact hno ⟨ρ, hlhs, hnone⟩

end Semantics

/-! ### $\mathrm{FOL}_{\mathrm{ID}}$ Cyclic Pre-Proofs and Local Rule Soundness -/

/-- A $\mathrm{FOL}_{\mathrm{ID}}$ cyclic pre-proof over an inductive system `S`: a
`CyclicPreProof` whose nodes are labelled by $\mathrm{FOL}_{\mathrm{ID}}$ sequents `sequent v`
with matching IAA lists and equal bud-companion sequents. -/
structure FOLIDPreProof {L : Language} {Pred : Type*} {arity : Pred → ℕ} {Var : Type*}
    (S : InductiveSystem L Pred arity Var) (V : Type*) where
  /-- The underlying cyclic pre-proof digraph and trace structure. -/
  preProof : CyclicPreProof V (IndexedAtom L Pred arity Var)
  /-- The sequent labelling each derivation node. -/
  sequent : V → FOLIDSequent L Pred arity Var
  /-- The node's IAAs are precisely the antecedent atoms of its sequent. -/
  iaas_eq : ∀ v, preProof.iaas v = (sequent v).lhs
  /-- Every bud and its companion carry the same sequent (`main.tex:97-98`). -/
  companion_sequent : ∀ b c, preProof.companion b = some c → sequent b = sequent c

section LocalSoundness

variable {L : Language} {Pred : Type*} {arity : Pred → ℕ} {Var : Type*}
  {S : InductiveSystem L Pred arity Var} {V : Type*}

/-- Local counterexample- and height-descent soundness of a derivation step at node `u` in an
`L`-structure `M`: every counterexample `ρ` to `P.sequent u` lifts to a counterexample `ρ'` to
some premise `v ∈ P.preProof.children u` such that `minHeight` never increases along `stepTrace`
and strictly decreases along `stepProg`. -/
def NodeLocallySound (S : InductiveSystem L Pred arity Var) (M : Type*) [L.Structure M]
    (P : FOLIDPreProof S V) (u : V) : Prop :=
  ∀ ρ : Var → M, IsCounterexample S M (P.sequent u) ρ →
    ∃ v ∈ P.preProof.children u, ∃ ρ' : Var → M,
      IsCounterexample S M (P.sequent v) ρ' ∧
      (∀ a b, P.preProof.stepTrace u v a b →
        ∀ (ha : HoldsAtom S M ρ a.atom) (hb : HoldsAtom S M ρ' b.atom),
          minHeight S M ρ' b.atom hb ≤ minHeight S M ρ a.atom ha) ∧
      (∀ a b, P.preProof.stepProg u v a b →
        ∀ (ha : HoldsAtom S M ρ a.atom) (hb : HoldsAtom S M ρ' b.atom),
          minHeight S M ρ' b.atom hb < minHeight S M ρ a.atom ha)

/-- A $\mathrm{FOL}_{\mathrm{ID}}$ cyclic pre-proof is locally sound in `M` when every non-bud
node satisfies `NodeLocallySound`. -/
def FOLIDPreProof.IsLocallySound (P : FOLIDPreProof S V) (M : Type*) [L.Structure M] : Prop :=
  ∀ u, P.preProof.companion u = none → NodeLocallySound S M P u

/-- Characterization of `FOLIDPreProof.IsLocallySound`. -/
theorem FOLIDPreProof.isLocallySound_iff (P : FOLIDPreProof S V) (M : Type*) [L.Structure M] :
    P.IsLocallySound M ↔ ∀ u, P.preProof.companion u = none → NodeLocallySound S M P u :=
  Iff.rfl

/-- Local soundness of the **(Id)** rule (`main.tex:433`): if some antecedent atom also occurs
in the consequent, no counterexample exists. -/
theorem nodeLocallySound_of_id {M : Type*} [L.Structure M] (P : FOLIDPreProof S V) (u : V)
    (hid : ∃ a ∈ (P.sequent u).lhs, a.atom ∈ (P.sequent u).rhs) :
    NodeLocallySound S M P u := by
  intro ρ ⟨hlhs, hrhs⟩
  obtain ⟨a, ha_lhs, ha_rhs⟩ := hid
  exact False.elim (hrhs a.atom ha_rhs (hlhs a ha_lhs))

/-- Local soundness of a 0-premise **(R.Unf)** axiom step (`main.tex:429-431`): if a consequent
atom matches a bodyless clause `c ∈ S.clauses` under substitution `θ`, no counterexample exists.
-/
theorem nodeLocallySound_of_rUnf_axiom {M : Type*} [L.Structure M] (P : FOLIDPreProof S V) (u : V)
    (c : ProductionClause L Pred arity Var) (hc : c ∈ S.clauses) (hbody : c.body = [])
    (θ : Var → L.Term Var) (hrhs : c.head.subst θ ∈ (P.sequent u).rhs) :
    NodeLocallySound S M P u := by
  intro ρ ⟨_, hno⟩
  apply False.elim (hno (c.head.subst θ) hrhs _)
  rw [holdsAtom_subst_iff]
  exact ⟨1, HoldsAt.intro c hc (fun v ↦ (θ v).realize ρ) (by simp [hbody])⟩

/-- Local soundness of a unary **(R.Unf)** step (`main.tex:429-431`) for a 1-body clause
`[b₀] ⇒ head`, optionally combined with weakening/reindexing on the antecedent. -/
theorem nodeLocallySound_of_rUnf_unary {M : Type*} [L.Structure M] (P : FOLIDPreProof S V)
    (u v : V) (hv : v ∈ P.preProof.children u)
    (c : ProductionClause L Pred arity Var) (hc : c ∈ S.clauses)
    (b₀ : FOAtom L Pred arity Var) (hbody : c.body = [b₀])
    (θ : Var → L.Term Var)
    (hhead : c.head.subst θ ∈ (P.sequent u).rhs)
    (hlhs : ∀ a ∈ (P.sequent v).lhs, ∃ a' ∈ (P.sequent u).lhs, a'.atom = a.atom)
    (hrhs : ∀ d ∈ (P.sequent v).rhs, d = b₀.subst θ ∨ d ∈ (P.sequent u).rhs)
    (htr : ∀ a b, P.preProof.stepTrace u v a b → a.atom = b.atom)
    (hpr : ∀ a b, ¬ P.preProof.stepProg u v a b) :
    NodeLocallySound S M P u := by
  intro ρ ⟨hu_lhs, hu_rhs⟩
  refine ⟨v, hv, ρ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨a', ha', heq⟩ := hlhs a ha
    rw [← heq]
    exact hu_lhs a' ha'
  · intro d hd
    rcases hrhs d hd with rfl | hd'
    · intro hhold
      apply hu_rhs (c.head.subst θ) hhead
      rw [holdsAtom_subst_iff] at hhold ⊢
      obtain ⟨h, hh⟩ := hhold
      refine ⟨h + 1, HoldsAt.intro c hc (fun w ↦ (θ w).realize ρ) ?_⟩
      intro b hb
      rw [hbody, List.mem_singleton] at hb
      subst hb
      exact hh
    · exact hu_rhs d hd'
  · intro a b hab ha hb
    exact le_of_eq (minHeight_eq_of_eq (htr a b hab).symm hb ha)
  · intro a b hab
    exact False.elim (hpr a b hab)

/-- Local soundness of the **(Weaken)** rule (`main.tex:434`). -/
theorem nodeLocallySound_of_weaken {M : Type*} [L.Structure M] (P : FOLIDPreProof S V)
    (u v : V) (hv : v ∈ P.preProof.children u)
    (hlhs : ∀ a ∈ (P.sequent v).lhs, ∃ a' ∈ (P.sequent u).lhs, a'.atom = a.atom)
    (hrhs : ∀ d ∈ (P.sequent v).rhs, d ∈ (P.sequent u).rhs)
    (htr : ∀ a b, P.preProof.stepTrace u v a b → a.atom = b.atom)
    (hpr : ∀ a b, ¬ P.preProof.stepProg u v a b) :
    NodeLocallySound S M P u := by
  intro ρ ⟨hu_lhs, hu_rhs⟩
  refine ⟨v, hv, ρ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨a', ha', heq⟩ := hlhs a ha
    rw [← heq]
    exact hu_lhs a' ha'
  · intro d hd
    exact hu_rhs d (hrhs d hd)
  · intro a b hab ha hb
    exact le_of_eq (minHeight_eq_of_eq (htr a b hab).symm hb ha)
  · intro a b hab
    exact False.elim (hpr a b hab)

/-- Local soundness of the **(Subst)** rule (`main.tex:434-436`): the conclusion `sequent u` is
obtained from premise `sequent v` by applying term substitution `θ`. -/
theorem nodeLocallySound_of_subst {M : Type*} [L.Structure M] (P : FOLIDPreProof S V)
    (u v : V) (hv : v ∈ P.preProof.children u) (θ : Var → L.Term Var)
    (hlhs : ∀ a ∈ (P.sequent v).lhs, ∃ a' ∈ (P.sequent u).lhs, a'.atom = a.atom.subst θ)
    (hrhs : ∀ d ∈ (P.sequent v).rhs, d.subst θ ∈ (P.sequent u).rhs)
    (htr : ∀ a b, P.preProof.stepTrace u v a b → a.atom = b.atom.subst θ)
    (hpr : ∀ a b, ¬ P.preProof.stepProg u v a b) :
    NodeLocallySound S M P u := by
  intro ρ ⟨hu_lhs, hu_rhs⟩
  let ρ' : Var → M := fun w ↦ (θ w).realize ρ
  refine ⟨v, hv, ρ', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨a', ha', heq⟩ := hlhs a ha
    have hsat := hu_lhs a' ha'
    rw [heq, holdsAtom_subst_iff] at hsat
    exact hsat
  · intro d hd hhold
    exact hu_rhs (d.subst θ) (hrhs d hd) ((holdsAtom_subst_iff S M ρ θ d).mpr hhold)
  · intro a b hab ha hb
    have heq := htr a b hab
    have h1 : minHeight S M ρ a.atom ha = minHeight S M ρ (b.atom.subst θ) (heq ▸ ha) :=
      minHeight_eq_of_eq heq ha _
    rw [h1, minHeight_subst ρ θ b.atom (heq ▸ ha) hb]
  · intro a b hab
    exact False.elim (hpr a b hab)

/-- Local soundness of Left Unfolding **(L.Unf)** (`main.tex:421-428`) on an antecedent atom
`a₀ ∈ (P.sequent u).lhs` (with optional retention of `a₀[σ]` corresponding to contraction + L.Unf).
When every production clause `c ∈ S.clauses` matching `a₀.atom` is covered by a premise `v` with
substitutions `σSeq` (for the sequent) and `σCls` (for the clause body), every non-progressing
trace preserves `minHeight` and every progressing trace from `a₀` to a clause-body atom strictly
decreases `minHeight`. -/
theorem nodeLocallySound_of_lUnf {M : Type*} [L.Structure M] (P : FOLIDPreProof S V)
    (u : V) (a₀ : IndexedAtom L Pred arity Var) (ha₀ : a₀ ∈ (P.sequent u).lhs)
    (hcover : ∀ (c : ProductionClause L Pred arity Var) (_ : c ∈ S.clauses) (ρ η : Var → M),
      IsCounterexample S M (P.sequent u) ρ →
      (hpred : c.head.pred = a₀.atom.pred) →
      (∀ i : Fin (arity c.head.pred),
        (c.head.args i).realize η = (a₀.atom.args (hpred ▸ i)).realize ρ) →
      ∃ v ∈ P.preProof.children u,
        ∃ (σSeq σCls : Var → L.Term Var) (ρ' : Var → M),
          (∀ a ∈ (P.sequent u).lhs, ∀ i,
            ((a.atom.subst σSeq).args i).realize ρ' = (a.atom.args i).realize ρ) ∧
          (∀ d ∈ (P.sequent u).rhs, ∀ i,
            ((d.subst σSeq).args i).realize ρ' = (d.args i).realize ρ) ∧
          (∀ b ∈ c.body, ∀ i,
            ((b.subst σCls).args i).realize ρ' = (b.args i).realize η) ∧
          (∀ a ∈ (P.sequent v).lhs,
            (∃ a' ∈ (P.sequent u).lhs, a.atom = a'.atom.subst σSeq) ∨
            (∃ b ∈ c.body, a.atom = b.subst σCls)) ∧
          (∀ d ∈ (P.sequent v).rhs, ∃ d' ∈ (P.sequent u).rhs, d = d'.subst σSeq) ∧
          (∀ a b, P.preProof.stepTrace u v a b →
            b.atom = a.atom.subst σSeq ∨
            (a = a₀ ∧ ∃ d ∈ c.body, b.atom = d.subst σCls)) ∧
          (∀ a b, P.preProof.stepProg u v a b →
            a = a₀ ∧ ∃ d ∈ c.body, b.atom = d.subst σCls)) :
    NodeLocallySound S M P u := by
  intro ρ hce
  have ha₀_hold : HoldsAtom S M ρ a₀.atom := hce.1 a₀ ha₀
  obtain ⟨hPrev, c, hc, η, hpred, hh, hmatch, hbody⟩ := holdsAt_inv (holdsAt_minHeight ha₀_hold)
  obtain ⟨v, hv, σSeq, σCls, ρ', hEqLhs, hEqRhs, hEqBody, hvLhs, hvRhs, hvTr, hvPr⟩ :=
    hcover c hc ρ η hce hpred hmatch
  have hbody_at : ∀ b ∈ c.body,
      HoldsAt S M hPrev (b.subst σCls).pred (fun i ↦ ((b.subst σCls).args i).realize ρ') := by
    intro b hb
    have h1 := hbody b hb
    have hfun : (fun i ↦ ((b.subst σCls).args i).realize ρ') = (fun i ↦ (b.args i).realize η) :=
      funext (hEqBody b hb)
    rw [hfun]
    exact h1
  refine ⟨v, hv, ρ', ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Every antecedent atom of `v` holds under `ρ'`.
    intro a ha
    rcases hvLhs a ha with ⟨a', ha', heq⟩ | ⟨b, hb, heq⟩
    · rw [heq]
      have hsat := hce.1 a' ha'
      have hfun : (fun i ↦ ((a'.atom.subst σSeq).args i).realize ρ') =
          (fun i ↦ (a'.atom.args i).realize ρ) := funext (hEqLhs a' ha')
      unfold HoldsAtom at hsat ⊢
      rw [hfun]
      exact hsat
    · rw [heq]
      exact ⟨hPrev, hbody_at b hb⟩
  · -- No consequent atom of `v` holds under `ρ'`.
    intro d hd hhold
    obtain ⟨d', hd', rfl⟩ := hvRhs d hd
    apply hce.2 d' hd'
    have hfun : (fun i ↦ ((d'.subst σSeq).args i).realize ρ') =
        (fun i ↦ (d'.args i).realize ρ) := funext (hEqRhs d' hd')
    unfold HoldsAtom at hhold ⊢
    rw [hfun] at hhold
    exact hhold
  · -- `minHeight` does not increase along `stepTrace u v`.
    intro a b hab ha hb
    rcases hvTr a b hab with heq | ⟨rfl, d, hd, heq⟩
    · have ha_mem : a ∈ (P.sequent u).lhs := by
        rw [← P.iaas_eq u]
        exact (P.preProof.stepTrace_mem u v a b hab).1
      have h1 : minHeight S M ρ' b.atom hb =
          minHeight S M ρ' (a.atom.subst σSeq) (heq ▸ hb) :=
        minHeight_eq_of_eq heq hb _
      rw [h1]
      exact le_of_eq (minHeight_eq_of_realize_eq (a := a.atom.subst σSeq) (b := a.atom)
        rfl (hEqLhs a ha_mem) (heq ▸ hb) ha)
    · have hle : minHeight S M ρ' b.atom hb ≤ hPrev := by
        have hbat : HoldsAt S M hPrev b.atom.pred (fun i ↦ (b.atom.args i).realize ρ') := by
          rw [heq]; exact hbody_at d hd
        exact minHeight_le_of_holdsAt hbat hb
      have ha_eq : minHeight S M ρ a.atom ha = hPrev + 1 := by
        simp [hh]
      omega
  · -- `minHeight` strictly decreases along `stepProg u v`.
    intro a b hab ha hb
    obtain ⟨rfl, d, hd, heq⟩ := hvPr a b hab
    have hle : minHeight S M ρ' b.atom hb ≤ hPrev := by
      have hbat : HoldsAt S M hPrev b.atom.pred (fun i ↦ (b.atom.args i).realize ρ') := by
        rw [heq]; exact hbody_at d hd
      exact minHeight_le_of_holdsAt hbat hb
    have ha_eq : minHeight S M ρ a.atom ha = hPrev + 1 := by
      simp [hh]
    omega

end LocalSoundness

/-! ### Brotherston–Simpson Soundness and E-Cyclist End-to-End Soundness -/

section Soundness

variable {L : Language} {Pred : Type*} {arity : Pred → ℕ} {Var : Type*}
  {S : InductiveSystem L Pred arity Var} {V : Type*}

/-- No sequence `h : ℕ → ℕ` can be non-increasing at every step while strictly decreasing
infinitely often. -/
private theorem not_infinitely_decreasing_nat (h : ℕ → ℕ)
    (hmono : ∀ n, h (n + 1) ≤ h n) (hstrict : ∀ N, ∃ n ≥ N, h (n + 1) < h n) : False := by
  have aux : ∀ m, ∀ f : ℕ → ℕ, f 0 = m →
      (∀ n, f (n + 1) ≤ f n) → (∀ N, ∃ n ≥ N, f (n + 1) < f n) → False := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih f hf0 hfmono hfstrict
    obtain ⟨n, -, hn⟩ := hfstrict 0
    have hle : f n ≤ f 0 := by
      clear hn
      induction n with
      | zero => exact le_refl _
      | succ k ihk => exact le_trans (hfmono k) ihk
    have hlt : f (n + 1) < m := by omega
    exact ih (f (n + 1)) hlt (fun k ↦ f (n + 1 + k)) rfl
      (fun k ↦ by simpa [Nat.add_assoc] using hfmono (n + 1 + k))
      (fun N ↦ by
        obtain ⟨j, hj, hjs⟩ := hfstrict (n + 1 + N)
        refine ⟨j - (n + 1), by omega, ?_⟩
        have heq1 : n + 1 + (j - (n + 1)) = j := by omega
        have heq2 : n + 1 + (j - (n + 1) + 1) = j + 1 := by omega
        rw [heq1, heq2]
        exact hjs)
  exact aux (h 0) h rfl hmono hstrict

/-- **Brotherston–Simpson Cyclic Proof Soundness Theorem** (`main.tex:107-118`):
If a $\mathrm{FOL}_{\mathrm{ID}}$ cyclic pre-proof `P` is locally sound in an `L`-structure `M`
and satisfies the global trace condition, then its root sequent is semantically valid in `M`. -/
theorem folid_cyclic_proof_sound {M : Type*} [L.Structure M] (P : FOLIDPreProof S V)
    (hlocal : P.IsLocallySound M)
    (hgtc : P.preProof.SatisfiesGlobalTraceCondition) :
    SequentValid S M (P.sequent P.preProof.root) := by
  classical
  rw [sequentValid_iff_not_exists_counterexample]
  rintro ⟨ρ₀, hce₀⟩
  -- Build an infinite counterexample path `st : ℕ → { p : V × (Var → M) // IsCounterexample ... }`.
  have hstep : ∀ (u : V) (ρ : Var → M), IsCounterexample S M (P.sequent u) ρ →
      ∃ (v : V) (ρ' : Var → M),
        Cslib.Algorithms.Lean.DFS.Edge P.preProof.adj u v ∧
        IsCounterexample S M (P.sequent v) ρ' ∧
        (∀ a b, P.preProof.edgeTrace u v a b →
          ∀ (ha : HoldsAtom S M ρ a.atom) (hb : HoldsAtom S M ρ' b.atom),
            minHeight S M ρ' b.atom hb ≤ minHeight S M ρ a.atom ha) ∧
        (∀ a b, P.preProof.edgeProg u v a b →
          ∀ (ha : HoldsAtom S M ρ a.atom) (hb : HoldsAtom S M ρ' b.atom),
            minHeight S M ρ' b.atom hb < minHeight S M ρ a.atom ha) := by
    intro u ρ hce
    cases hc : P.preProof.companion u with
    | some c =>
      have hseq : P.sequent u = P.sequent c := P.companion_sequent u c hc
      refine ⟨c, ρ, P.preProof.edge_of_companion_some hc, hseq ▸ hce, ?_, ?_⟩
      · intro a b hab ha hb
        rw [P.preProof.edgeTrace_of_companion_some_iff hc] at hab
        obtain ⟨_, _, rfl⟩ := hab
        exact le_of_eq (minHeight_eq_of_realize_eq rfl (fun _ ↦ rfl) hb ha)
      · intro a b hab
        rw [P.preProof.edgeProg_iff] at hab
        rw [hc] at hab
        cases hab.1
    | none =>
      obtain ⟨v, hv, ρ', hce', hle, hlt⟩ := hlocal u hc ρ hce
      refine ⟨v, ρ', P.preProof.edge_of_mem_children hv, hce', ?_, ?_⟩
      · intro a b hab ha hb
        rw [P.preProof.edgeTrace_of_companion_none_iff hc] at hab
        exact hle a b hab.2 ha hb
      · intro a b hab ha hb
        rw [P.preProof.edgeProg_iff] at hab
        exact hlt a b hab.2.2 ha hb
  let nextSt : { p : V × (Var → M) // IsCounterexample S M (P.sequent p.1) p.2 } →
      { p : V × (Var → M) // IsCounterexample S M (P.sequent p.1) p.2 } :=
    fun ⟨⟨u, ρ⟩, hce⟩ ↦
      let h := hstep u ρ hce
      let v := Classical.choose h
      let ρ' := Classical.choose (Classical.choose_spec h)
      ⟨⟨v, ρ'⟩, (Classical.choose_spec (Classical.choose_spec h)).2.1⟩
  let st : ℕ → { p : V × (Var → M) // IsCounterexample S M (P.sequent p.1) p.2 } :=
    Nat.rec ⟨⟨P.preProof.root, ρ₀⟩, hce₀⟩ (fun _ s ↦ nextSt s)
  let π : ℕ → V := fun n ↦ (st n).1.1
  let val : ℕ → Var → M := fun n ↦ (st n).1.2
  have hst_step : ∀ n,
      Cslib.Algorithms.Lean.DFS.Edge P.preProof.adj (π n) (π (n + 1)) ∧
      (∀ a b, P.preProof.edgeTrace (π n) (π (n + 1)) a b →
        ∀ (ha : HoldsAtom S M (val n) a.atom) (hb : HoldsAtom S M (val (n + 1)) b.atom),
          minHeight S M (val (n + 1)) b.atom hb ≤ minHeight S M (val n) a.atom ha) ∧
      (∀ a b, P.preProof.edgeProg (π n) (π (n + 1)) a b →
        ∀ (ha : HoldsAtom S M (val n) a.atom) (hb : HoldsAtom S M (val (n + 1)) b.atom),
          minHeight S M (val (n + 1)) b.atom hb < minHeight S M (val n) a.atom ha) := by
    intro n
    have hsucc : st (n + 1) = nextSt (st n) := rfl
    rcases hsn : st n with ⟨⟨un, ρn⟩, hcen⟩
    have hπn : π n = un := by simp [π, hsn]
    have hvn : val n = ρn := by simp [val, hsn]
    have hspec := Classical.choose_spec (Classical.choose_spec (hstep un ρn hcen))
    have hπn1 : π (n + 1) = Classical.choose (hstep un ρn hcen) := by
      simp [π, hsucc, hsn, nextSt]
    have hvn1 : val (n + 1) = Classical.choose (Classical.choose_spec (hstep un ρn hcen)) := by
      simp [val, hsucc, hsn, nextSt]
    rw [hπn, hvn, hπn1, hvn1]
    exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩
  have hπ_inf : P.preProof.IsInfinitePath π :=
    (P.preProof.isInfinitePath_iff π).mpr (fun n ↦ (hst_step n).1)
  obtain ⟨k₀, τ, hinf⟩ := (P.preProof.satisfiesGlobalTraceCondition_iff).mp hgtc π hπ_inf
  rw [P.preProof.isInfinitelyProgressing_iff, P.preProof.isTraceFrom_iff] at hinf
  obtain ⟨⟨hτ_mem, hτ_tr⟩, hτ_prog⟩ := hinf
  have hτ_hold : ∀ n, HoldsAtom S M (val (k₀ + n)) (τ n).atom := fun n ↦
    (st (k₀ + n)).2.1 (τ n) (P.iaas_eq (π (k₀ + n)) ▸ hτ_mem n)
  let h : ℕ → ℕ := fun n ↦ minHeight S M (val (k₀ + n)) (τ n).atom (hτ_hold n)
  apply not_infinitely_decreasing_nat h
  · intro n
    exact (hst_step (k₀ + n)).2.1 (τ n) (τ (n + 1)) (hτ_tr n) (hτ_hold n) (hτ_hold (n + 1))
  · intro N
    obtain ⟨n, hnN, hn_prog⟩ := hτ_prog N
    exact ⟨n, hnN,
      (hst_step (k₀ + n)).2.2 (τ n) (τ (n + 1)) hn_prog (hτ_hold n) (hτ_hold (n + 1))⟩

/-- **End-to-End E-Cyclist Soundness Theorem** (`main.tex:133-139`, `main.tex:474-495`,
`main.tex:530-533`):
If a finite $\mathrm{FOL}_{\mathrm{ID}}$ cyclic pre-proof `P` is locally sound in `M` and admits
a root measure `μ` validating every non-singleton-SCC `rb`-path of `P.preProof`, then:
1. `P.preProof` satisfies the global trace condition (is a cyclic proof), and
2. `P`'s root sequent is semantically valid in `M`. -/
theorem folid_ecyclist_sound [Finite V] {M : Type*} [L.Structure M] (P : FOLIDPreProof S V)
    (hlocal : P.IsLocallySound M)
    (μ : V → Multiset (IndexedAtom L Pred arity Var))
    (hvalid : ∀ p : RBPath P.preProof, p.InNonSingletonSCC → p.IsValid μ) :
    P.preProof.SatisfiesGlobalTraceCondition ∧ SequentValid S M (P.sequent P.preProof.root) := by
  have hgtc := P.preProof.globalTraceCondition_of_valid_scc_rbPaths μ hvalid
  exact ⟨hgtc, folid_cyclic_proof_sound P hlocal hgtc⟩

/-- **End-to-End E-Cyclist Soundness via Normalization** (`main.tex:127-139`):
Same as `folid_ecyclist_sound`, validating the normalized tree-set digraph `P.preProof.normalize`.
-/
theorem folid_ecyclist_normalize_sound [Finite V] {M : Type*} [L.Structure M]
    (P : FOLIDPreProof S V) (hlocal : P.IsLocallySound M)
    (μ : P.preProof.NormVertex → Multiset (IndexedAtom L Pred arity Var))
    (hvalid : ∀ p : RBPath P.preProof.normalize, p.InNonSingletonSCC → p.IsValid μ) :
    P.preProof.SatisfiesGlobalTraceCondition ∧ SequentValid S M (P.sequent P.preProof.root) := by
  have hgtc := P.preProof.globalTraceCondition_of_normalize_valid μ hvalid
  exact ⟨hgtc, folid_cyclic_proof_sound P hlocal hgtc⟩

end Soundness

end Papers.arxiv_2109_03235
