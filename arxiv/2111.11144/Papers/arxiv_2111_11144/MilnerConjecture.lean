module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan van Hulst, "A Complete Axiom System
   for 1-Free Kleene Star Expressions under Bisimilarity: An Elementary Proof",
   arXiv:2111.11144, https://arxiv.org/abs/2111.11144. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2111_11144.Completeness
public import Papers.arxiv_2111_11144.Defs
public import Papers.arxiv_2111_11144.Normalization
public import Papers.arxiv_2111_11144.Summation

import Papers.arxiv_2111_11144.Soundness

/-!
# Milner's Unary Star Conjecture, Concrete Examples, and Non-Vacuity

This module formalizes:
1. Section 8 (`con:milner`) of Allan van Hulst, *A Complete Axiom System for 1-Free Kleene Star
   Expressions under Bisimilarity: An Elementary Proof* (`arXiv:2111.11144`): Milner's language
   with `1` and unary Kleene star `*`, its operational semantics and `Cslib.LTS` bisimilarity,
   the two-condition congruence predicate `MilnerCongr`, the verified right-cancellation theorem
   `milnerCongr_right_cancel` (Section 8, lines 868–876), the recursive normal-form predicate
   `MilnerNfMult`, and the open conjecture `milnerNormalizationConjecture` (`con:milner`) stated
   strictly as a `Prop` definition (never an axiom).
2. Concrete paper examples (Section 2, lines 157–159; Section 5, lines 398–415) and
   non-degenerate joint-hypothesis non-vacuity witnesses on `Fin 3`.

## Main definitions

- `MilnerTerm`: process terms with `0`, `1`, `a ∈ A`, `+`, `·`, and unary Kleene star `*`.
- `MilnerTerm.Terminates`: immediate termination predicate `t ↓`.
- `MilnerStep`: action transition relation `t -(a)-> t'` on `MilnerTerm A`.
- `milnerLTS`, `MilnerBisim`: canonical `Cslib.LTS` and homogeneous bisimilarity for `MilnerTerm`.
- `MilnerCongr`, `MilnerNfMult`, `milnerStarDepth`: Section 8 congruence, normal-form, and depth
  predicates for Milner's theory.
- `milnerNormalizationConjecture` (`con:milner`): Section 8 open conjecture as a `Prop`.

## Main results

- `milnerCongr_right_cancel`: proof of the Section 8 claim that `MilnerCongr` implies right
  cancellation `t · r ↔_b u · r → t ↔_b u` on `PlusStep` reducts.
- Paper example theorems (`example_star_denest`, `example_a_plus_aa_star`,
  `example_non_bisim_distributivity`, `example_nf_ab_plus_a`, `example_non_nf_a_astar_a`,
  `example_fokkink_grabmayer`) and joint-hypothesis non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2111_11144

universe u

/-! ### Section 8: Milner's Theory with `1` and Unary Kleene Star -/

/-- Milner's process terms with deadlock `0`, empty process `1`, atomic actions `a ∈ A`,
choice `+`, sequential composition `·`, and unary Kleene star `p*` (Section 8). -/
inductive MilnerTerm (A : Type u) : Type u where
  /-- Deadlock process `0`. -/
  | zero : MilnerTerm A
  /-- Empty (immediately terminating) process `1`. -/
  | one : MilnerTerm A
  /-- Atomic action `a ∈ A`. -/
  | act (a : A) : MilnerTerm A
  /-- Non-deterministic choice `p + q`. -/
  | plus (p q : MilnerTerm A) : MilnerTerm A
  /-- Sequential composition `p · q`. -/
  | mult (p q : MilnerTerm A) : MilnerTerm A
  /-- Unary Kleene star `p*`. -/
  | star (p : MilnerTerm A) : MilnerTerm A
  deriving DecidableEq

/-- Immediate termination predicate `t ↓` for Milner's process terms (Section 8). -/
@[expose] def MilnerTerm.Terminates {A : Type u} : MilnerTerm A → Prop
  | .zero => False
  | .one => True
  | .act _ => False
  | .plus p q => p.Terminates ∨ q.Terminates
  | .mult p q => p.Terminates ∧ q.Terminates
  | .star _ => True

/-- Operational semantics transition relation `t -(a)-> t'` for Milner's process terms
with `1` and unary Kleene star (Section 8). -/
inductive MilnerStep {A : Type u} : MilnerTerm A → A → MilnerTerm A → Prop where
  /-- Atomic action `a -(a)-> 1`. -/
  | act (a : A) : MilnerStep (.act a) a .one
  /-- Left branch of `+`. -/
  | plus_left {p q p' : MilnerTerm A} {a : A} :
      MilnerStep p a p' → MilnerStep (.plus p q) a p'
  /-- Right branch of `+`. -/
  | plus_right {p q q' : MilnerTerm A} {a : A} :
      MilnerStep q a q' → MilnerStep (.plus p q) a q'
  /-- Left step of sequential composition `p · q -(a)-> p' · q`. -/
  | mult_left {p q p' : MilnerTerm A} {a : A} :
      MilnerStep p a p' → MilnerStep (.mult p q) a (.mult p' q)
  /-- Right step of sequential composition when `p ↓`: `p · q -(a)-> q'`. -/
  | mult_right {p q q' : MilnerTerm A} {a : A} :
      p.Terminates → MilnerStep q a q' → MilnerStep (.mult p q) a q'
  /-- Unfolding step of unary Kleene star: `p -(a)-> p'` implies `p* -(a)-> p' · p*`. -/
  | star {p p' : MilnerTerm A} {a : A} :
      MilnerStep p a p' → MilnerStep (.star p) a (.mult p' (.star p))

/-- Canonical `Cslib.LTS` for Milner's process terms: `some a` encodes `MilnerStep`, while
`none` encodes a self-loop on immediately terminating terms (`t ↓`). -/
def milnerLTS (A : Type u) : Cslib.LTS (MilnerTerm A) (Option A) where
  Tr t l t' :=
    match l with
    | some a => MilnerStep t a t'
    | none => t.Terminates ∧ t' = t

/-- Bisimilarity on `MilnerTerm A`, defined via `Cslib.LTS.HomBisimilarity (milnerLTS A)`. -/
def MilnerBisim {A : Type u} (p q : MilnerTerm A) : Prop :=
  Cslib.LTS.HomBisimilarity (milnerLTS A) p q

/-- One-step unlabeled reduction on `MilnerTerm A`. -/
@[expose] def MilnerTermStep {A : Type u} (p q : MilnerTerm A) : Prop :=
  ∃ a : A, MilnerStep p a q

/-- One-or-more step reduction `p ⟶+ t` on `MilnerTerm A`. -/
abbrev MilnerPlusStep {A : Type u} : MilnerTerm A → MilnerTerm A → Prop :=
  Relation.TransGen MilnerTermStep

/-- Two-condition congruence predicate for Milner's theory (Section 8, lines 870–876). -/
def MilnerCongr {A : Type u} (p r : MilnerTerm A) : Prop :=
  ∀ t : MilnerTerm A, MilnerPlusStep p t →
    (MilnerBisim (.mult t r) (.mult (.plus t .one) r) → t.Terminates) ∧
    (t.Terminates → ∀ (a : A) (t' : MilnerTerm A), MilnerStep t a t' →
      ∀ w : MilnerTerm A, MilnerStep r a w → ¬ MilnerBisim (.mult t' r) w)

/-- Recursive normal-form predicate `nfmult` for Milner's theory with `1` and unary star
(Section 8, line 879). -/
@[expose] def MilnerNfMult {A : Type u} : MilnerTerm A → MilnerTerm A → Prop
  | .zero, _ => True
  | .one, _ => True
  | .act _, _ => True
  | .plus p₁ p₂, q => MilnerNfMult p₁ q ∧ MilnerNfMult p₂ q
  | .mult p₁ p₂, q => MilnerNfMult p₁ (.mult p₂ q) ∧ MilnerNfMult p₂ q
  | .star p₁, q => MilnerNfMult p₁ (.mult (.star p₁) q) ∧ MilnerCongr p₁ (.mult (.star p₁) q)

/-- Star-nesting depth `d(p)` for Milner's terms with unary Kleene star. -/
@[expose] def milnerStarDepth {A : Type u} : MilnerTerm A → ℕ
  | .zero => 0
  | .one => 0
  | .act _ => 0
  | .plus p₁ p₂ => max (milnerStarDepth p₁) (milnerStarDepth p₂)
  | .mult p₁ p₂ => max (milnerStarDepth p₁) (milnerStarDepth p₂)
  | .star p₁ => 1 + milnerStarDepth p₁

/-- Conjecture 1 (`con:milner`, Section 8): for every Milner process term `p`, there exists a
bisimilar term `q` satisfying `nfmult(q, 1)` and `d(q) ≤ d(p)`. -/
def milnerNormalizationConjecture (A : Type u) : Prop :=
  ∀ p : MilnerTerm A, ∃ q : MilnerTerm A,
    MilnerBisim p q ∧ MilnerNfMult q .one ∧ milnerStarDepth q ≤ milnerStarDepth p

section MilnerCongruenceProof

variable {A : Type u}

/-- Exact characterization of `MilnerBisim` as existence of a termination-preserving
bisimulation. -/
theorem milnerBisim_iff {p q : MilnerTerm A} :
    MilnerBisim p q ↔
      ∃ R : MilnerTerm A → MilnerTerm A → Prop, R p q ∧
        ∀ x y, R x y →
          (x.Terminates ↔ y.Terminates) ∧
          (∀ a x', MilnerStep x a x' → ∃ y', MilnerStep y a y' ∧ R x' y') ∧
          (∀ a y', MilnerStep y a y' → ∃ x', MilnerStep x a x' ∧ R x' y') := by
  constructor
  · rintro ⟨R, hRpq, hR⟩
    refine ⟨R, hRpq, fun x y hxy => ?_⟩
    refine ⟨?_, fun a => (hR hxy (some a)).1, fun a => (hR hxy (some a)).2⟩
    constructor
    · intro hx
      obtain ⟨y', ⟨hy, _⟩, _⟩ := (hR hxy none).1 x ⟨hx, rfl⟩
      exact hy
    · intro hy
      obtain ⟨x', ⟨hx, _⟩, _⟩ := (hR hxy none).2 y ⟨hy, rfl⟩
      exact hx
  · rintro ⟨R, hRpq, hR⟩
    refine ⟨R, hRpq, fun {x y} hxy l => ?_⟩
    obtain ⟨hterm, hfwd, hbwd⟩ := hR x y hxy
    cases l with
    | none =>
      exact ⟨fun x' ⟨hx, hx'⟩ => ⟨y, ⟨hterm.mp hx, rfl⟩, hx'.symm ▸ hxy⟩,
        fun y' ⟨hy, hy'⟩ => ⟨x, ⟨hterm.mpr hy, rfl⟩, hy'.symm ▸ hxy⟩⟩
    | some a => exact ⟨hfwd a, hbwd a⟩

/-- Verification of the Section 8 congruence claim (lines 868–876): if `MilnerCongr p r`, then
for all `p ⟶+ t` and `p ⟶+ u`, `t · r ↔_b u · r` implies `t ↔_b u`. -/
theorem milnerCongr_right_cancel {p r t u : MilnerTerm A}
    (hc : MilnerCongr p r)
    (ht : MilnerPlusStep p t) (hu : MilnerPlusStep p u)
    (hbis : MilnerBisim (.mult t r) (.mult u r)) :
    MilnerBisim t u := by
  have hterm_of : ∀ x y : MilnerTerm A, MilnerPlusStep p y →
      MilnerBisim (.mult x r) (.mult y r) → x.Terminates → y.Terminates := by
    intro x y hy hxy hx
    apply (hc y hy).1
    rw [milnerBisim_iff]
    let S : MilnerTerm A → MilnerTerm A → Prop := fun w z ↦
      (w = .mult y r ∧ z = .mult (.plus y .one) r) ∨ MilnerBisim w z
    refine ⟨S, .inl ⟨rfl, rfl⟩, fun w z hwz => ?_⟩
    rcases hwz with ⟨rfl, rfl⟩ | hbz
    · have hterm_xy : (MilnerTerm.mult x r).Terminates ↔ (MilnerTerm.mult y r).Terminates := by
        obtain ⟨R, hRxy, hR⟩ := milnerBisim_iff.mp hxy
        exact (hR _ _ hRxy).1
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hyr; exact ⟨.inl hyr.1, hyr.2⟩
        · intro hy1r; exact hterm_xy.mp ⟨hx, hy1r.2⟩
      · intro a w' hw'
        cases hw' with
        | mult_left hy' =>
          exact ⟨_, .mult_left (.plus_left hy'), .inr (Cslib.LTS.HomBisimilarity.refl _)⟩
        | mult_right _ hr' =>
          exact ⟨_, .mult_right (.inr trivial) hr', .inr (Cslib.LTS.HomBisimilarity.refl _)⟩
      · intro a z' hz'
        cases hz' with
        | mult_left hy1 =>
          cases hy1 with
          | plus_left hy' => exact ⟨_, .mult_left hy', .inr (Cslib.LTS.HomBisimilarity.refl _)⟩
          | plus_right h1 => cases h1
        | mult_right _ hr' =>
          obtain ⟨R, hRxy, hR⟩ := milnerBisim_iff.mp hxy
          obtain ⟨w', hw', hRw'⟩ := (hR _ _ hRxy).2.1 a z' (.mult_right hx hr')
          exact ⟨w', hw', .inr (Cslib.LTS.Bisimilarity.symm (milnerBisim_iff.mpr ⟨R, hRw', hR⟩))⟩
    · obtain ⟨R, hRwz, hR⟩ := milnerBisim_iff.mp hbz
      refine ⟨(hR _ _ hRwz).1, ?_, ?_⟩
      · intro a w' hw'
        obtain ⟨z', hz', hRz'⟩ := (hR _ _ hRwz).2.1 a w' hw'
        exact ⟨z', hz', .inr (milnerBisim_iff.mpr ⟨R, hRz', hR⟩)⟩
      · intro a z' hz'
        obtain ⟨w', hw', hRw'⟩ := (hR _ _ hRwz).2.2 a z' hz'
        exact ⟨w', hw', .inr (milnerBisim_iff.mpr ⟨R, hRw', hR⟩)⟩
  rw [milnerBisim_iff]
  let R : MilnerTerm A → MilnerTerm A → Prop := fun x y ↦
    MilnerPlusStep p x ∧ MilnerPlusStep p y ∧ MilnerBisim (.mult x r) (.mult y r)
  refine ⟨R, ⟨ht, hu, hbis⟩, fun x y ⟨hx, hy, hxy⟩ => ?_⟩
  have hterm : x.Terminates ↔ y.Terminates :=
    ⟨hterm_of x y hy hxy, hterm_of y x hx (Cslib.LTS.Bisimilarity.symm hxy)⟩
  refine ⟨hterm, ?_, ?_⟩
  · intro a x' hx'
    obtain ⟨B, hBxy, hB⟩ := milnerBisim_iff.mp hxy
    obtain ⟨w, hw, hBw⟩ := (hB _ _ hBxy).2.1 a (.mult x' r) (.mult_left hx')
    have hbw : MilnerBisim (.mult x' r) w := milnerBisim_iff.mpr ⟨B, hBw, hB⟩
    cases hw with
    | mult_left hy' =>
      exact ⟨_, hy', .tail hx ⟨a, hx'⟩, .tail hy ⟨a, hy'⟩, hbw⟩
    | mult_right hyt hr' =>
      exact ((hc x hx).2 (hterm.mpr hyt) a x' hx' w hr' hbw).elim
  · intro a y' hy'
    obtain ⟨B, hBxy, hB⟩ := milnerBisim_iff.mp hxy
    obtain ⟨w, hw, hBw⟩ := (hB _ _ hBxy).2.2 a (.mult y' r) (.mult_left hy')
    have hbw : MilnerBisim (.mult y' r) w :=
      Cslib.LTS.Bisimilarity.symm (milnerBisim_iff.mpr ⟨B, hBw, hB⟩)
    cases hw with
    | mult_left hx' =>
      exact ⟨_, hx', .tail hx ⟨a, hx'⟩, .tail hy ⟨a, hy'⟩, Cslib.LTS.Bisimilarity.symm hbw⟩
    | mult_right hxt hr' =>
      exact ((hc y hy).2 (hterm.mp hxt) a y' hy' w hr' hbw).elim

end MilnerCongruenceProof

/-! ### Concrete Paper Examples & Intended-Domain Non-Vacuity Witnesses -/

section ExamplesAndWitnesses

variable {A : Type u}

/-- Section 2 remark (line 157): for actions `a, b, c` with `a ≠ c` and `b ≠ c`,
`(a * b) * c` and `(a + b) * c` are NOT bisimilar (hence not axiomatically equal), because
`(a * b) * c` transitions under `a` to `(a * b) · ((a * b) * c)` which cannot immediately
perform `c`, whereas `(a + b) * c` transitions under `a` uniquely to itself and can immediately
perform `c`. The denesting identity holds when the exit term is `0` (`ax_star_star_zero`). -/
theorem example_star_denest_counterexample {a b c : A} (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Bisim (.emb (.star (.star (.act a) (.act b)) (.act c)))
      (.emb (.star (.plus (.act a) (.act b)) (.act c))) ∧
    ¬ Ax (.star (.star (.act a) (.act b)) (.act c))
      (.star (.plus (.act a) (.act b)) (.act c)) := by
  have hnb : ¬ Bisim (.emb (.star (.star (.act a) (.act b)) (.act c)))
      (.emb (.star (.plus (.act a) (.act b)) (.act c))) := by
    intro hbis
    have hstepL : Step (.emb (.star (.star (.act a) (.act b)) (.act c))) a
        (.emb (.mult (.star (.act a) (.act b)) (.star (.star (.act a) (.act b)) (.act c)))) :=
      .star_left (.star_term (.act a))
    obtain ⟨v, hv, hbv⟩ := hbis.follow_fst hstepL
    have hv_eq : v = .emb (.star (.plus (.act a) (.act b)) (.act c)) := by
      cases hv with
      | star_left h =>
        cases h with
        | plus_left h' => cases h'
        | plus_right h' => cases h'
      | star_term _ => rfl
      | star_right h => cases h; exact (hac rfl).elim
    subst hv_eq
    have hstepR : Step (.emb (.star (.plus (.act a) (.act b)) (.act c))) c .term :=
      .star_right (.act c)
    obtain ⟨u, hu, _⟩ := hbv.follow_snd hstepR
    cases hu with
    | mult_left h =>
      cases h with
      | star_left h' => cases h'
      | star_term h' => cases h'; exact hac rfl
      | star_right h' => cases h'
    | mult_term h =>
      cases h with
      | star_right h' => cases h'; exact hbc rfl
  exact ⟨hnb, fun hax => hnb (soundness hax)⟩

/-- Valid denesting identity `(a * b) * 0 ↔_b (a + b) * 0` and `(a * b) * 0 = (a + b) * 0`
(the exit-`0` counterpart of line 157). -/
theorem example_star_denest_zero (a b : A) :
    Bisim (.emb (.star (.star (.act a) (.act b)) .zero))
      (.emb (.star (.plus (.act a) (.act b)) .zero)) ∧
    Ax (.star (.star (.act a) (.act b)) .zero)
      (.star (.plus (.act a) (.act b)) .zero) :=
  ⟨soundness (ax_star_star_zero (.act a) (.act b)), ax_star_star_zero (.act a) (.act b)⟩

/-- Section 2 example (line 158): `(a + a · a) * 0 ↔_b a * 0` and `(a + a · a) * 0 = a * 0`. -/
theorem example_a_plus_aa_star (a : A) :
    Bisim (.emb (.star (.plus (.act a) (.mult (.act a) (.act a))) .zero))
      (.emb (.star (.act a) .zero)) ∧
    Ax (.star (.plus (.act a) (.mult (.act a) (.act a))) .zero)
      (.star (.act a) .zero) := by
  let P : Term A := .star (.plus (.act a) (.mult (.act a) (.act a))) .zero
  let Q : Term A := .star (.act a) .zero
  have hbis : Bisim (.emb P) (.emb Q) := by
    let R : Value A → Value A → Prop := fun x y ↦
      (x = .emb P ∧ y = .emb Q) ∨ (x = .emb (.mult (.act a) P) ∧ y = .emb Q)
    refine Bisim.of_rel (R := R) (.inl ⟨rfl, rfl⟩) (IsBisimulation.mk ?_)
    intro x y hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp, ?_, ?_⟩
      · intro b x' hx'
        dsimp only [P] at hx'
        cases hx' with
        | star_left h =>
          cases h with
          | plus_left h' => cases h'
          | plus_right h' =>
            cases h' with
            | mult_left h'' => cases h''
            | mult_term h'' =>
              cases h''
              exact ⟨.emb Q, .star_term (.act a), .inr ⟨rfl, rfl⟩⟩
        | star_term h =>
          cases h with
          | plus_left h' =>
            cases h'
            exact ⟨.emb Q, .star_term (.act a), .inl ⟨rfl, rfl⟩⟩
          | plus_right h' => cases h'
        | star_right h => cases h
      · intro b y' hy'
        dsimp only [Q] at hy'
        cases hy' with
        | star_left h => cases h
        | star_term h =>
          cases h
          exact ⟨.emb P, .star_term (.plus_left (.act a)), .inl ⟨rfl, rfl⟩⟩
        | star_right h => cases h
    · refine ⟨by simp, ?_, ?_⟩
      · intro b x' hx'
        cases hx' with
        | mult_left h => cases h
        | mult_term h =>
          cases h
          exact ⟨.emb Q, .star_term (.act a), .inl ⟨rfl, rfl⟩⟩
      · intro b y' hy'
        dsimp only [Q] at hy'
        cases hy' with
        | star_left h => cases h
        | star_term h =>
          cases h
          exact ⟨.emb P, .mult_term (.act a), .inl ⟨rfl, rfl⟩⟩
        | star_right h => cases h
  exact ⟨hbis, completeness hbis⟩

/-- Section 2 example (line 159): for `b ≠ c`, `a · b + a · c` and `a · (b + c)` are neither
bisimilar nor axiomatically equal. -/
theorem example_non_bisim_distributivity (a : A) {b c : A} (hbc : b ≠ c) :
    ¬ Bisim (.emb (.plus (.mult (.act a) (.act b)) (.mult (.act a) (.act c))))
      (.emb (.mult (.act a) (.plus (.act b) (.act c)))) ∧
    ¬ Ax (.plus (.mult (.act a) (.act b)) (.mult (.act a) (.act c)))
      (.mult (.act a) (.plus (.act b) (.act c))) := by
  have hnb : ¬ Bisim (.emb (.plus (.mult (.act a) (.act b)) (.mult (.act a) (.act c))))
      (.emb (.mult (.act a) (.plus (.act b) (.act c)))) := by
    intro hbis
    obtain ⟨u, hu, hbu⟩ := hbis.follow_snd (.mult_term (.act a))
    cases hu with
    | plus_left h =>
      cases h with
      | mult_left h' => cases h'
      | mult_term h' =>
        cases h'
        obtain ⟨u', hu', _⟩ := hbu.follow_snd (.plus_right (.act c))
        cases hu'
        exact hbc rfl
    | plus_right h =>
      cases h with
      | mult_left h' => cases h'
      | mult_term h' =>
        cases h'
        obtain ⟨u', hu', _⟩ := hbu.follow_snd (.plus_left (.act b))
        cases hu'
        exact hbc rfl
  exact ⟨hnb, fun hax => hnb (soundness hax)⟩

/-- Section 5 example (line 398): for `a ≠ b`, `(a · b + a) * 0` is in normal form. -/
theorem example_nf_ab_plus_a {a b : A} (hab : a ≠ b) :
    Nf (.star (.plus (.mult (.act a) (.act b)) (.act a)) .zero) := by
  refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial, Congr.mk ?_⟩
  intro t ht hbis
  rcases plusStep_plus_iff.mp ht with ht₁ | ht₂
  · rcases plusStep_act_mult_iff.mp ht₁ with rfl | hbt
    · obtain ⟨v, hv, _⟩ := hbis.follow_fst (.mult_term (.act b))
      cases hv with
      | star_left h =>
        cases h with
        | plus_left h' =>
          cases h' with
          | mult_left h'' => cases h''
          | mult_term h'' => cases h''; exact hab rfl
        | plus_right h' => cases h'
      | star_term h =>
        cases h with
        | plus_left h' => cases h'
        | plus_right h' => cases h'; exact hab rfl
      | star_right h => cases h
    · exact not_plusStep_act hbt
  · exact not_plusStep_act ht₂

/-- Section 5 example (lines 401–404): `(a · (a * a)) * 0` is not in normal form, while
`(a + a) * 0` is bisimilar to it and in normal form. -/
theorem example_non_nf_a_astar_a (a : A) :
    ¬ Nf (.star (.mult (.act a) (.star (.act a) (.act a))) .zero) ∧
    Bisim (.emb (.star (.mult (.act a) (.star (.act a) (.act a))) .zero))
      (.emb (.star (.plus (.act a) (.act a)) .zero)) ∧
    Nf (.star (.plus (.act a) (.act a)) .zero) := by
  let P : Term A := .star (.mult (.act a) (.star (.act a) (.act a))) .zero
  let Q : Term A := .star (.plus (.act a) (.act a)) .zero
  have hbis_PQ : Bisim (.emb P) (.emb Q) := by
    let R : Value A → Value A → Prop := fun x y ↦
      (x = .emb P ∧ y = .emb Q) ∨ (x = .emb (.mult (.star (.act a) (.act a)) P) ∧ y = .emb Q)
    refine Bisim.of_rel (R := R) (.inl ⟨rfl, rfl⟩) (IsBisimulation.mk ?_)
    intro x y hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp, ?_, ?_⟩
      · intro b x' hx'
        dsimp only [P] at hx'
        cases hx' with
        | star_left h =>
          cases h with
          | mult_left h' => cases h'
          | mult_term h' =>
            cases h'
            exact ⟨.emb Q, .star_term (.plus_left (.act a)), .inr ⟨rfl, rfl⟩⟩
        | star_term h => cases h
        | star_right h => cases h
      · intro b y' hy'
        dsimp only [Q] at hy'
        cases hy' with
        | star_left h =>
          cases h with
          | plus_left h' => cases h'
          | plus_right h' => cases h'
        | star_term h =>
          cases h with
          | plus_left h' =>
            cases h'
            exact ⟨.emb (.mult (.star (.act a) (.act a)) P),
              .star_left (.mult_term (.act a)), .inr ⟨rfl, rfl⟩⟩
          | plus_right h' =>
            cases h'
            exact ⟨.emb (.mult (.star (.act a) (.act a)) P),
              .star_left (.mult_term (.act a)), .inr ⟨rfl, rfl⟩⟩
        | star_right h => cases h
    · refine ⟨by simp, ?_, ?_⟩
      · intro b x' hx'
        cases hx' with
        | mult_left h =>
          cases h with
          | star_left h' => cases h'
          | star_term h' =>
            cases h'
            exact ⟨.emb Q, .star_term (.plus_left (.act a)), .inr ⟨rfl, rfl⟩⟩
          | star_right h' => cases h'
        | mult_term h =>
          cases h with
          | star_right h' =>
            cases h'
            exact ⟨.emb Q, .star_term (.plus_left (.act a)), .inl ⟨rfl, rfl⟩⟩
      · intro b y' hy'
        dsimp only [Q] at hy'
        cases hy' with
        | star_left h =>
          cases h with
          | plus_left h' => cases h'
          | plus_right h' => cases h'
        | star_term h =>
          cases h with
          | plus_left h' =>
            cases h'
            exact ⟨.emb P, .mult_term (.star_right (.act a)), .inl ⟨rfl, rfl⟩⟩
          | plus_right h' =>
            cases h'
            exact ⟨.emb P, .mult_term (.star_right (.act a)), .inl ⟨rfl, rfl⟩⟩
        | star_right h => cases h
  have hnot_nf : ¬ Nf P := by
    intro hnf
    have hstep : PlusStep (.mult (.act a) (.star (.act a) (.act a))) (.star (.act a) (.act a)) :=
      .single ⟨a, .mult_term (.act a)⟩
    have hloop : Bisim (.emb (.mult (.star (.act a) (.act a)) P)) (.emb P) := by
      obtain ⟨v, hv, hbv⟩ := hbis_PQ.follow_fst (.star_left (.mult_term (.act a)))
      have hvq : v = .emb Q := by
        dsimp only [Q] at hv
        cases hv with
        | star_left h'' =>
          cases h'' with
          | plus_left h''' => cases h'''
          | plus_right h''' => cases h'''
        | star_term _ => rfl
        | star_right h'' => cases h''
      exact (hvq ▸ hbv).trans hbis_PQ.symm
    exact hnf.2.2.not_bisim hstep hloop
  have hnf_Q : Nf Q :=
    ⟨⟨trivial, trivial⟩, trivial, congr_plus (congr_act a Q) (congr_act a Q)⟩
  exact ⟨hnot_nf, hbis_PQ, hnf_Q⟩

/-- Section 5 Fokkink–Grabmayer example (lines 406–415): for pairwise distinct actions `a, b, c`,
with `p = a · (b · a + a)` and `q = a · (p * c)`, the term `q * 0` is not in normal form, while
`a · ((p + c · a) * 0)` is bisimilar to `q * 0` and in normal form. -/
theorem example_fokkink_grabmayer {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let p : Term A := .mult (.act a) (.plus (.mult (.act b) (.act a)) (.act a))
    let q : Term A := .mult (.act a) (.star p (.act c))
    let r : Term A := .mult (.act a) (.star (.plus p (.mult (.act c) (.act a))) .zero)
    ¬ Nf (.star q .zero) ∧ Bisim (.emb (.star q .zero)) (.emb r) ∧ Nf r := by
  intro p q r
  have hnot_nf : ¬ Nf (.star q .zero) := by
    intro hnf
    have hq_step1 : Step (.emb q) a (.emb (.star p (.act c))) := .mult_term (.act a)
    have hp_step1 : Step (.emb p) a (.emb (.plus (.mult (.act b) (.act a)) (.act a))) :=
      .mult_term (.act a)
    have hq_step2 : Step (.emb (.star p (.act c))) a
        (.emb (.mult (.plus (.mult (.act b) (.act a)) (.act a)) (.star p (.act c)))) :=
      .star_left hp_step1
    have hq_step3 :
        Step (.emb (.mult (.plus (.mult (.act b) (.act a)) (.act a)) (.star p (.act c))))
          b (.emb q) :=
      .mult_left (.plus_left (.mult_term (.act b)))
    have hq_plus : PlusStep q q :=
      .tail (.tail (.single ⟨a, hq_step1⟩) ⟨a, hq_step2⟩) ⟨b, hq_step3⟩
    have hloop : Bisim (.emb (.mult q (.star q .zero))) (.emb (.star q .zero)) :=
      (bisim_B6 _).symm.trans (bisim_BKS1 q .zero)
    exact hnf.2.2.not_bisim hq_plus hloop
  have hbis : Bisim (.emb (.star q .zero)) (.emb r) := by
    let X : Term A := .star q .zero
    let Y : Term A := .mult (.star p (.act c)) X
    let W : Term A := .star (.plus p (.mult (.act c) (.act a))) .zero
    have hX_aY : Bisim (.emb X) (.emb (.mult (.act a) Y)) :=
      (bisim_BKS1 q .zero).symm.trans ((bisim_B6 _).trans (bisim_B5 (.act a) (.star p (.act c)) X))
    have hYW : Bisim (.emb Y) (.emb W) := by
      apply rsp_sound
      have h1 : Bisim (.emb Y) (.emb (.plus (.mult p Y) (.mult (.act c) X))) :=
        soundness (ax_star_mult_unfold p (.act c) X)
      have h2 : Bisim (.emb (.plus (.mult p Y) (.mult (.act c) X)))
          (.emb (.plus (.mult p Y) (.mult (.act c) (.mult (.act a) Y)))) :=
        bisim_plus (.refl _) (bisim_mult (.refl _) hX_aY)
      have h3 : Bisim (.emb (.plus (.mult p Y) (.mult (.act c) (.mult (.act a) Y))))
          (.emb (.plus (.mult (.plus p (.mult (.act c) (.act a))) Y) .zero)) :=
        (bisim_plus (.refl _) (bisim_B5 (.act c) (.act a) Y).symm).trans <|
          (bisim_B4 p (.mult (.act c) (.act a)) Y).symm.trans (bisim_B6 _).symm
      exact h1.trans (h2.trans h3)
    exact hX_aY.trans (bisim_mult (.refl _) hYW)
  have hnf_r : Nf r := by
    let W : Term A := .star (.plus p (.mult (.act c) (.act a))) .zero
    have hstep_W_c : Step (.emb W) c (.emb (.mult (.act a) W)) :=
      .star_left (.plus_right (.mult_term (.act c)))
    have hnot_W_b : ∀ v, ¬ Step (.emb W) b v := by
      intro v hv
      dsimp only [W, p] at hv
      cases hv with
      | star_left h =>
        cases h with
        | plus_left h' =>
          cases h' with
          | mult_left h'' => cases h''
          | mult_term h'' => cases h''; exact hab rfl
        | plus_right h' =>
          cases h' with
          | mult_left h'' => cases h''
          | mult_term h'' => cases h''; exact hbc rfl
      | star_term h =>
        cases h with
        | plus_left h' => cases h'
        | plus_right h' => cases h'
      | star_right h => cases h
    refine ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, ⟨trivial, trivial⟩⟩, trivial, ?_⟩⟩
    apply Congr.mk
    intro t ht htb
    have h_a_impossible : ¬ Bisim (.emb (.mult (.act a) W)) (.emb W) := by
      intro hba
      obtain ⟨u, hu, _⟩ := hba.follow_snd hstep_W_c
      cases hu with
      | mult_left h => cases h
      | mult_term h => cases h; exact hac rfl
    rcases plusStep_plus_iff.mp ht with hp_t | hca_t
    · rcases plusStep_act_mult_iff.mp hp_t with rfl | hba_t
      · obtain ⟨v, hv, _⟩ := htb.follow_fst (.mult_left (.plus_left (.mult_term (.act b))))
        exact hnot_W_b v hv
      · rcases plusStep_plus_iff.mp hba_t with h1 | h2
        · rcases plusStep_act_mult_iff.mp h1 with rfl | ha_t
          · exact h_a_impossible htb
          · exact not_plusStep_act ha_t
        · exact not_plusStep_act h2
    · rcases plusStep_act_mult_iff.mp hca_t with rfl | ha_t
      · exact h_a_impossible htb
      · exact not_plusStep_act ha_t
  exact ⟨hnot_nf, hbis, hnf_r⟩

/-- Non-degenerate intended-domain joint-hypothesis non-vacuity witness on `Fin 3` for the main
normalization and completeness theorems (`congr_mult`, `core`, `complete`, `towards_split`,
and `completeness`) on depth-1 star terms. -/
theorem non_vacuity_witness_fin3 :
    let a : Fin 3 := 0
    let b : Fin 3 := 1
    let p : Term (Fin 3) := .plus (.mult (.act a) (.act b)) (.act a)
    let st : Term (Fin 3) := .star p .zero
    Nf st ∧
    Congr p st ∧
    NfMult (.mult (.act a) p) st ∧
    Tail p {(a, .emb (.act b)), (a, .term)} ∧
    Next (sigma (∅ : Finset (Fin 3 × Value (Fin 3)))) ∧
    Next (.zero : Term (Fin 3)) ∧
    DepthIH (Fin 3) (starDepth st) := by
  intro a b p st
  have hab : a ≠ b := by decide
  have hnf_st : Nf st := example_nf_ab_plus_a hab
  refine ⟨hnf_st, hnf_st.2.2, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, ?_, ?_, next_zero, ?_⟩
  · refine Tail.mk p .refl fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact .plus_left (.mult_term (.act a))
    · exact .plus_right (.act a)
  · rw [sigma_empty]
    exact next_zero
  · exact DepthIH.mk fun _ _ _ hxy => completeness hxy

end ExamplesAndWitnesses

end Papers.arxiv_2111_11144

end

