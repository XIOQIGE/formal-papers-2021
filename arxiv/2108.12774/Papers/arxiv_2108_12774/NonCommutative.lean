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

public import Papers.arxiv_2108_12774.WeightedAutomaton
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Non-Commutative Left-Absorbing $\mathcal{ELH}^r$ Provenance (Section 5)

This module formalizes Section 5 (`main.tex:1163-1197`) of `arXiv:2108.12774`: provenance in
$\mathcal{ELH}^r$ over the free non-commutative left-absorbing idempotent monoid
`LeftAbsorbMonomial` (`[uvu] = [uv] ≠ [vu]`).

We construct a sound and complete 4-ary weighted tree automaton `elhrWTALA` of size $O(|T|^2)$
using the 4-element tag monoid `Tag4` (tracking the position of the root seed `k₀` modulo
left-absorption) and the exact homomorphisms `tagZ`, `stripZ`, and `isOneMon`. Combined with the
general left-absorbing pumping theorem `WTA.wtIter_leftAbsorbEquiv_stateWeight` and layered ARA
construction `WTA.toARA`, this yields an exact polynomial-size ARA characterization
`thm_ARAcorrect_LA` for `NormEntailsLA`, laying the foundation for Theorem 5 (`P`) in
`Complexity.lean`.

## Main definitions

* `Tag4`, `Tag4.mul`, `tagZ`, `stripZ`, `isOneMon`: exact monoid homomorphisms capturing the
  position of a fresh root marker `z` in `LeftAbsorbMonomial`.
* `LAState`, `LARule`, `elhrWTALA`: 4-ary weighted tree automaton of size $O(|T|^2)$ for
  non-commutative left-absorbing $\mathcal{ELH}^r$ provenance.
* `laFixpointBound`, `elhrARALA`: polynomial-size layered ARA representing all left-absorbing
  provenance monomials for `A₀ ⊑ B₀`.

## Main results

* `thm_aut_prov_LA`: soundness and completeness of `elhrWTALA` for `NormEntailsLA`.
* `thm_ARAcorrect_LA`, `elhrARALA_size_poly`: exact ARA characterization and polynomial size
  bound for non-commutative left-absorbing $\mathcal{ELH}^r$ provenance.
-/

public section

namespace Papers.arxiv_2108_12774

/-! ### The 4-Tag Monoid and Exact Homomorphisms on `LeftAbsorbMonomial` -/

/-- Four-element monoid tracking where a fresh root marker `z` appears in a left-absorbing
monomial `m`: empty (`z0`), non-empty `z`-free (`pure`), starts with `z` (`lead`), or contains
`z` after a non-empty `z`-free prefix (`mid`). -/
inductive Tag4 where
  | z0 : Tag4
  | pure : Tag4
  | lead : Tag4
  | mid : Tag4
  deriving DecidableEq, Repr

/-- Exact multiplication table on `Tag4` induced by `LeftAbsorbMonomial` multiplication. -/
@[expose] def Tag4.mul : Tag4 → Tag4 → Tag4
  | .z0, b => b
  | a, .z0 => a
  | .pure, .pure => .pure
  | .pure, .lead => .mid
  | .pure, .mid => .mid
  | .lead, _ => .lead
  | .mid, _ => .mid

/-- Convert an `isOne : Bool` flag (`true` = empty monomial `1`, `false` = non-empty `z`-free)
to `Tag4`. -/
@[expose] def eTag : Bool → Tag4
  | true => .z0
  | false => .pure

/-- Tag of an axiom annotation (`none ↦ .z0`, `some _ ↦ .pure`). -/
@[expose] def annTag (a : Annotation) : Tag4 := eTag a.isNone

/-- Equivalence `Tag4 ≃ Fin 4` giving `Fintype Tag4`. -/
def tag4Equiv : Tag4 ≃ Fin 4 where
  toFun
    | .z0 => 0
    | .pure => 1
    | .lead => 2
    | .mid => 3
  invFun i :=
    match i.val with
    | 0 => .z0
    | 1 => .pure
    | 2 => .lead
    | _ => .mid
  left_inv tg := by cases tg <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Tag4 := Fintype.ofEquiv (Fin 4) tag4Equiv.symm

theorem card_tag4 : Fintype.card Tag4 = 4 := by
  rw [Fintype.card_congr tag4Equiv, Fintype.card_fin]

/-- Exact empty-monomial indicator `isOneMon m = true ↔ m = 1`. -/
@[expose] def isOneMon (m : LeftAbsorbMonomial) : Bool := m.word.isEmpty

theorem isOneMon_eq_true_iff (m : LeftAbsorbMonomial) : isOneMon m = true ↔ m = 1 := by
  cases m with
  | mk w hnd =>
    cases w with
    | nil => simp [isOneMon, LeftAbsorbMonomial.ext_iff]
    | cons a t => simp [isOneMon, LeftAbsorbMonomial.ext_iff]

theorem isOneMon_mul (m₁ m₂ : LeftAbsorbMonomial) :
    isOneMon (m₁ * m₂) = (isOneMon m₁ && isOneMon m₂) := by
  by_cases h1 : m₁ = 1
  · subst h1; simp [isOneMon]
  · have hf1 : isOneMon m₁ = false := by
      cases h : isOneMon m₁
      · rfl
      · exact absurd ((isOneMon_eq_true_iff m₁).mp h) h1
    have hne : m₁ * m₂ ≠ 1 := by
      intro heq
      cases hm : m₁.word with
      | nil => exact h1 (LeftAbsorbMonomial.ext hm)
      | cons a t =>
        have ha : a ∈ (m₁ * m₂).word := by
          simp only [LeftAbsorbMonomial.mul_word, mem_firstOcc, hm]
          exact List.mem_append_left _ List.mem_cons_self
        rw [heq] at ha
        cases ha
    have hf12 : isOneMon (m₁ * m₂) = false := by
      cases h : isOneMon (m₁ * m₂)
      · rfl
      · exact absurd ((isOneMon_eq_true_iff _).mp h) hne
    rw [hf1, hf12]; rfl

theorem isOneMon_ann (a : Annotation) : isOneMon a.toLA = a.isNone := by
  cases a <;> rfl

/-- Delete all occurrences of marker `z` from a `LeftAbsorbMonomial`. -/
@[expose] def stripZ (z : ℕ) (m : LeftAbsorbMonomial) : LeftAbsorbMonomial :=
  ⟨m.word.filter (fun x => decide (x ≠ z)), m.nodup.filter _⟩

theorem stripZ_one (z : ℕ) : stripZ z 1 = 1 := rfl

theorem stripZ_var_self (z : ℕ) : stripZ z (LeftAbsorbMonomial.var z) = 1 := by
  apply LeftAbsorbMonomial.ext; simp [stripZ]

theorem stripZ_eq_self_of_not_mem {z : ℕ} {m : LeftAbsorbMonomial} (hz : z ∉ m.word) :
    stripZ z m = m := by
  apply LeftAbsorbMonomial.ext
  simp only [stripZ]
  rw [List.filter_eq_self]
  intro a ha
  simp [ne_of_mem_of_not_mem ha hz]

theorem stripZ_mul (z : ℕ) (m₁ m₂ : LeftAbsorbMonomial) :
    stripZ z (m₁ * m₂) = stripZ z m₁ * stripZ z m₂ := by
  apply LeftAbsorbMonomial.ext
  simp only [stripZ, LeftAbsorbMonomial.mul_word]
  rw [← firstOcc_filter_eq, List.filter_append]

/-- Classify a `LeftAbsorbMonomial` into `Tag4` with respect to marker `z`. -/
@[expose] def tagZ (z : ℕ) (m : LeftAbsorbMonomial) : Tag4 :=
  match m.word with
  | [] => .z0
  | a :: t =>
      if a = z then .lead
      else if z ∈ t then .mid
      else .pure

theorem tagZ_one (z : ℕ) : tagZ z 1 = .z0 := rfl

theorem tagZ_var_self (z : ℕ) : tagZ z (LeftAbsorbMonomial.var z) = .lead := by
  simp [tagZ]

theorem tagZ_of_not_mem {z : ℕ} {m : LeftAbsorbMonomial} (hz : z ∉ m.word) :
    tagZ z m = eTag (isOneMon m) := by
  cases hm : m.word with
  | nil => simp [tagZ, isOneMon, eTag, hm]
  | cons a t =>
    have haz : a ≠ z := fun h => hz (by rw [hm, h]; exact List.mem_cons_self)
    have hzt : z ∉ t := fun h => hz (by rw [hm]; exact List.mem_cons_of_mem a h)
    simp [tagZ, isOneMon, eTag, hm, haz, hzt]

theorem tagZ_mul (z : ℕ) (m₁ m₂ : LeftAbsorbMonomial) :
    tagZ z (m₁ * m₂) = Tag4.mul (tagZ z m₁) (tagZ z m₂) := by
  cases hm₁ : m₁.word with
  | nil =>
    have h1 : m₁ = 1 := LeftAbsorbMonomial.ext hm₁
    subst h1
    simp [tagZ, Tag4.mul]
  | cons a t₁ =>
    cases hm₂ : m₂.word with
    | nil =>
      have h2 : m₂ = 1 := LeftAbsorbMonomial.ext hm₂
      subst h2
      simp only [mul_one, tagZ, hm₁]
      split_ifs <;> rfl
    | cons b t₂ =>
      have hhead : (m₁ * m₂).word = a :: firstOccAux [a] (t₁ ++ b :: t₂) := by
        simp [LeftAbsorbMonomial.mul_word, hm₁, hm₂, firstOcc_cons]
      have hmem_tail : ∀ x, x ∈ firstOccAux [a] (t₁ ++ b :: t₂) ↔
          (x ∈ t₁ ∨ x = b ∨ x ∈ t₂) ∧ x ≠ a := by
        intro x
        have h := mem_firstOcc ((a :: t₁) ++ (b :: t₂)) x
        rw [show firstOcc ((a :: t₁) ++ (b :: t₂)) = a :: firstOccAux [a] (t₁ ++ b :: t₂) by
          simp [firstOcc_cons]] at h
        have hnd : (a :: firstOccAux [a] (t₁ ++ b :: t₂)).Nodup := by
          simpa [firstOcc_cons] using nodup_firstOcc ((a :: t₁) ++ (b :: t₂))
        rw [List.nodup_cons] at hnd
        constructor
        · intro hx
          have hne : x ≠ a := fun hxa => hnd.1 (hxa ▸ hx)
          have hin := h.mp (List.mem_cons_of_mem a hx)
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hin
          rcases hin with rfl | ht1 | rfl | ht2
          · exact (hne rfl).elim
          · exact ⟨Or.inl ht1, hne⟩
          · exact ⟨Or.inr (Or.inl rfl), hne⟩
          · exact ⟨Or.inr (Or.inr ht2), hne⟩
        · rintro ⟨hin, hne⟩
          have hin' : x ∈ (a :: t₁) ++ (b :: t₂) := by
            simp only [List.cons_append, List.mem_cons, List.mem_append]
            rcases hin with ht1 | rfl | ht2
            · exact Or.inr (Or.inl ht1)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr ht2))
          rcases List.mem_cons.mp (h.mpr hin') with rfl | htail
          · exact (hne rfl).elim
          · exact htail
      simp only [tagZ, hhead, hm₁, hm₂]
      by_cases haz : a = z
      · simp only [haz, ↓reduceIte]; split_ifs <;> rfl
      · by_cases hzt1 : z ∈ t₁
        · have hz_in : z ∈ firstOccAux [a] (t₁ ++ b :: t₂) :=
            (hmem_tail z).mpr ⟨Or.inl hzt1, Ne.symm haz⟩
          simp only [haz, hzt1, hz_in, ↓reduceIte]; split_ifs <;> rfl
        · by_cases hbz : b = z
          · rw [hbz] at hhead hmem_tail ⊢
            have hz_in : z ∈ firstOccAux [a] (t₁ ++ z :: t₂) :=
              (hmem_tail z).mpr ⟨Or.inr (Or.inl rfl), Ne.symm haz⟩
            simp [haz, hzt1, hz_in, Tag4.mul]
          · by_cases hzt2 : z ∈ t₂
            · have hz_in : z ∈ firstOccAux [a] (t₁ ++ b :: t₂) :=
                (hmem_tail z).mpr ⟨Or.inr (Or.inr hzt2), Ne.symm haz⟩
              simp [haz, hzt1, hbz, hzt2, hz_in, Tag4.mul]
            · have hz_out : z ∉ firstOccAux [a] (t₁ ++ b :: t₂) := by
                intro hz_in
                rcases ((hmem_tail z).mp hz_in).1 with h | h | h
                · exact hzt1 h
                · exact hbz h.symm
                · exact hzt2 h
              simp [haz, hzt1, hbz, hzt2, hz_out, Tag4.mul]

/-! ### The 4-Tag State Space and 4-Ary WTA for Left-Absorbing $\mathcal{ELH}^r$ -/

/-- Finite state space of the 4-ary non-commutative left-absorbing WTA `elhrWTALA` for a
normalized TBox `T` and query `(A₀, B₀)`. Its cardinality is $O(|T|^2)$. -/
inductive LAState (T : NormTBox) (A₀ B₀ : ℕ) where
  | box : LAState T A₀ B₀
  | ax (i : Fin T.length) : LAState T A₀ B₀
  | at0C (t : Tag4) (X : Option (conceptsOf T A₀ B₀)) : LAState T A₀ B₀
  | at0R (t : Tag4) (r : rolesOf T) : LAState T A₀ B₀
  | ranC (e : Bool) (s : rolesOf T) (X : Option (conceptsOf T A₀ B₀)) : LAState T A₀ B₀
  | ranR (e : Bool) (s : rolesOf T) (r : rolesOf T) : LAState T A₀ B₀
  | roleSub (e : Bool) (s : rolesOf T) (r : rolesOf T) : LAState T A₀ B₀
  deriving DecidableEq

/-- Sum-of-products encoding of `LAState T A₀ B₀` yielding `Fintype` and quadratic cardinality. -/
abbrev LAStateRepr (T : NormTBox) (A₀ B₀ : ℕ) :=
  Unit ⊕
  Fin T.length ⊕
  (Tag4 × Option (conceptsOf T A₀ B₀)) ⊕
  (Tag4 × rolesOf T) ⊕
  (Bool × rolesOf T × Option (conceptsOf T A₀ B₀)) ⊕
  (Bool × rolesOf T × rolesOf T) ⊕
  (Bool × rolesOf T × rolesOf T)

/-- Equivalence `LAState T A₀ B₀ ≃ LAStateRepr T A₀ B₀`. -/
def laStateEquiv (T : NormTBox) (A₀ B₀ : ℕ) : LAState T A₀ B₀ ≃ LAStateRepr T A₀ B₀ where
  toFun
    | .box => Sum.inl ()
    | .ax i => Sum.inr (Sum.inl i)
    | .at0C t X => Sum.inr (Sum.inr (Sum.inl (t, X)))
    | .at0R t r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, r))))
    | .ranC e s X => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, s, X)))))
    | .ranR e s r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, s, r))))))
    | .roleSub e s r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, s, r))))))
  invFun
    | Sum.inl () => .box
    | Sum.inr (Sum.inl i) => .ax i
    | Sum.inr (Sum.inr (Sum.inl (t, X))) => .at0C t X
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, r)))) => .at0R t r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, s, X))))) => .ranC e s X
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, s, r)))))) => .ranR e s r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, s, r)))))) => .roleSub e s r
  left_inv q := by cases q <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

instance {T : NormTBox} {A₀ B₀ : ℕ} : Fintype (LAState T A₀ B₀) :=
  Fintype.ofEquiv (LAStateRepr T A₀ B₀) (laStateEquiv T A₀ B₀).symm

/-- Exact cardinality of `LAState T A₀ B₀`. -/
theorem card_laState (T : NormTBox) (A₀ B₀ : ℕ) :
    Fintype.card (LAState T A₀ B₀) =
      1 + T.length + 4 * ((conceptsOf T A₀ B₀).card + 1) + 4 * (rolesOf T).card +
        2 * ((rolesOf T).card * ((conceptsOf T A₀ B₀).card + 1)) +
        2 * ((rolesOf T).card * (rolesOf T).card) +
        2 * ((rolesOf T).card * (rolesOf T).card) := by
  rw [Fintype.card_congr (laStateEquiv T A₀ B₀)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_coe,
    Fintype.card_unique, Fintype.card_fin, Fintype.card_bool, card_tag4]
  omega

/-- Explicit quadratic upper bound on `|LAState T A₀ B₀|` in `T.length`. -/
theorem card_laState_le (T : NormTBox) (A₀ B₀ : ℕ) :
    Fintype.card (LAState T A₀ B₀) ≤ 30 * (T.length + 1) ^ 2 := by
  rw [card_laState]
  have hC := card_conceptsOf_le T A₀ B₀
  have hR := card_rolesOf_le T
  set c := (conceptsOf T A₀ B₀).card
  set r := (rolesOf T).card
  set n := T.length
  nlinarith

/-- Transition rules of the 4-ary non-commutative left-absorbing WTA `elhrWTALA`. -/
inductive LARule (T : NormTBox) (A₀ B₀ : ℕ) :
    LAState T A₀ B₀ → (Fin 4 → LAState T A₀ B₀) → Prop where
  | subAt0 (i : Fin T.length) (t : Tag4) (X : Option (conceptsOf T A₀ B₀))
      (c : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .subConcept (optSubToConcept X) c.val) :
      LARule T A₀ B₀ (.at0C (Tag4.mul t (annTag T[i].2)) (some c))
        ![.at0C t X, .ax i, .box, .box]
  | subRan (i : Fin T.length) (e : Bool) (s : rolesOf T) (X : Option (conceptsOf T A₀ B₀))
      (c : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .subConcept (optSubToConcept X) c.val) :
      LARule T A₀ B₀ (.ranC (e && T[i].2.isNone) s (some c))
        ![.ranC e s X, .ax i, .box, .box]
  | andAt0 (i : Fin T.length) (t₁ t₂ : Tag4) (X₁ X₂ : Option (conceptsOf T A₀ B₀))
      (c : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .andSub (optSubToConcept X₁) (optSubToConcept X₂) c.val) :
      LARule T A₀ B₀ (.at0C (Tag4.mul (Tag4.mul t₁ t₂) (annTag T[i].2)) (some c))
        ![.at0C t₁ X₁, .at0C t₂ X₂, .ax i, .box]
  | andRanRan (i : Fin T.length) (e₁ e₂ : Bool) (s : rolesOf T)
      (X₁ X₂ : Option (conceptsOf T A₀ B₀)) (c : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .andSub (optSubToConcept X₁) (optSubToConcept X₂) c.val) :
      LARule T A₀ B₀ (.ranC (e₁ && e₂ && T[i].2.isNone) s (some c))
        ![.ranC e₁ s X₁, .ranC e₂ s X₂, .ax i, .box]
  | andRanTop (i : Fin T.length) (e₁ e₂ : Bool) (s : rolesOf T)
      (X₁ X₂ : Option (conceptsOf T A₀ B₀)) (c : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .andSub (optSubToConcept X₁) (optSubToConcept X₂) c.val) :
      LARule T A₀ B₀ (.ranC (e₁ && e₂ && T[i].2.isNone) s (some c))
        ![.ranC e₁ s X₁, .at0C (eTag e₂) X₂, .ax i, .box]
  | andTopRan (i : Fin T.length) (e₁ e₂ : Bool) (s : rolesOf T)
      (X₁ X₂ : Option (conceptsOf T A₀ B₀)) (c : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .andSub (optSubToConcept X₁) (optSubToConcept X₂) c.val) :
      LARule T A₀ B₀ (.ranC (e₁ && e₂ && T[i].2.isNone) s (some c))
        ![.at0C (eTag e₁) X₁, .ranC e₂ s X₂, .ax i, .box]
  | exAt0Ran (i : Fin T.length) (t₁ : Tag4) (e₂ e₃ : Bool) (s r : rolesOf T)
      (X : Option (conceptsOf T A₀ B₀)) (d : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .existsSub r.val (optSubToConcept X) d.val) :
      LARule T A₀ B₀ (.at0C (Tag4.mul t₁ (eTag (e₂ && e₃ && T[i].2.isNone))) (some d))
        ![.at0R t₁ s, .roleSub e₂ s r, .ranC e₃ s X, .ax i]
  | exAt0Top (i : Fin T.length) (t₁ : Tag4) (e₂ e₃ : Bool) (s r : rolesOf T)
      (X : Option (conceptsOf T A₀ B₀)) (d : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .existsSub r.val (optSubToConcept X) d.val) :
      LARule T A₀ B₀ (.at0C (Tag4.mul t₁ (eTag (e₂ && e₃ && T[i].2.isNone))) (some d))
        ![.at0R t₁ s, .roleSub e₂ s r, .at0C (eTag e₃) X, .ax i]
  | exRanRan (i : Fin T.length) (e₁ e₂ e₃ : Bool) (s₀ s r : rolesOf T)
      (X : Option (conceptsOf T A₀ B₀)) (d : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .existsSub r.val (optSubToConcept X) d.val) :
      LARule T A₀ B₀ (.ranC (e₁ && e₂ && e₃ && T[i].2.isNone) s₀ (some d))
        ![.ranR e₁ s₀ s, .roleSub e₂ s r, .ranC e₃ s X, .ax i]
  | exRanTop (i : Fin T.length) (e₁ e₂ e₃ : Bool) (s₀ s r : rolesOf T)
      (X : Option (conceptsOf T A₀ B₀)) (d : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .existsSub r.val (optSubToConcept X) d.val) :
      LARule T A₀ B₀ (.ranC (e₁ && e₂ && e₃ && T[i].2.isNone) s₀ (some d))
        ![.ranR e₁ s₀ s, .roleSub e₂ s r, .at0C (eTag e₃) X, .ax i]
  | subExAt0 (i : Fin T.length) (t : Tag4) (X : Option (conceptsOf T A₀ B₀)) (r : rolesOf T)
      (hax : T[i].1 = .subExists (optSubToConcept X) r.val) :
      LARule T A₀ B₀ (.at0R (Tag4.mul t (annTag T[i].2)) r)
        ![.at0C t X, .ax i, .box, .box]
  | subExRan (i : Fin T.length) (e : Bool) (s₀ : rolesOf T) (X : Option (conceptsOf T A₀ B₀))
      (r : rolesOf T)
      (hax : T[i].1 = .subExists (optSubToConcept X) r.val) :
      LARule T A₀ B₀ (.ranR (e && T[i].2.isNone) s₀ r)
        ![.ranC e s₀ X, .ax i, .box, .box]
  | roleStep (i : Fin T.length) (e : Bool) (s r₁ r₂ : rolesOf T)
      (hax : T[i].1 = .roleSub r₁.val r₂.val) :
      LARule T A₀ B₀ (.roleSub (e && T[i].2.isNone) s r₂)
        ![.roleSub e s r₁, .ax i, .box, .box]
  | ranStep (i : Fin T.length) (e : Bool) (s r : rolesOf T) (a : conceptsOf T A₀ B₀)
      (hax : T[i].1 = .ranSub r.val a.val) :
      LARule T A₀ B₀ (.ranC (e && T[i].2.isNone) s (some a))
        ![.roleSub e s r, .ax i, .box, .box]

/-- Initial query state `at0C .lead (some B₀)` of `elhrWTALA T A₀ B₀`. -/
@[expose] def laInitState (T : NormTBox) (A₀ B₀ : ℕ) : LAState T A₀ B₀ :=
  .at0C .lead (some ⟨B₀, mem_conceptsOf_right T A₀ B₀⟩)

/-- Exit weight language of `elhrWTALA T A₀ B₀`. -/
@[expose] def laExit (T : NormTBox) (A₀ B₀ : ℕ) (q : LAState T A₀ B₀) : Language ℕ :=
  match q with
  | .box => {[]}
  | .ax i => {T[i].2.toWord}
  | .at0C .z0 none => {[]}
  | .at0C .lead (some A) => if A.val = A₀ then {[]} else 0
  | .roleSub true r s => if r = s then {[]} else 0
  | _ => 0

/-- The 4-ary weighted tree automaton `elhrWTALA T A₀ B₀` characterizing non-commutative
left-absorbing $\mathcal{ELH}^r$ provenance. -/
@[expose] def elhrWTALA (T : NormTBox) (A₀ B₀ : ℕ) :
    WTA (LAState T A₀ B₀) (Language ℕ) 4 where
  trans q cs := { w | w = [] ∧ LARule T A₀ B₀ q cs }
  initial := {laInitState T A₀ B₀}
  exit := laExit T A₀ B₀

@[simp] theorem elhrWTALA_exit_at0C_lead (T : NormTBox) (A₀ B₀ : ℕ) (A : conceptsOf T A₀ B₀) :
    (elhrWTALA T A₀ B₀).exit (.at0C .lead (some A)) = if A.val = A₀ then {[]} else 0 := rfl

@[simp] theorem elhrWTALA_exit_roleSub_true (T : NormTBox) (A₀ B₀ : ℕ) (r s : rolesOf T) :
    (elhrWTALA T A₀ B₀).exit (.roleSub true r s) = if r = s then {[]} else 0 := rfl

theorem elhrWTALA_trans_eps (T : NormTBox) (A₀ B₀ : ℕ)
    (q : LAState T A₀ B₀) (cs : Fin 4 → LAState T A₀ B₀) (w : List ℕ)
    (hw : w ∈ (elhrWTALA T A₀ B₀).trans q cs) : w = [] :=
  hw.1

theorem elhrWTALA_exit_len (T : NormTBox) (A₀ B₀ : ℕ)
    (q : LAState T A₀ B₀) (w : List ℕ)
    (hw : w ∈ (elhrWTALA T A₀ B₀).exit q) : w.length ≤ 1 := by
  cases q with
  | box => have h : w = [] := hw; simp [h]
  | ax i =>
    have h : w = T[i].2.toWord := hw
    rw [h]; cases T[i].2 <;> simp
  | at0C tg X =>
    cases tg <;> cases X <;> simp only [elhrWTALA, laExit] at hw
    · have h : w = [] := hw; simp [h]
    all_goals first
      | exact False.elim hw
      | (split_ifs at hw; (have h : w = [] := hw; simp [h]); exact False.elim hw)
  | roleSub e r s =>
    cases e <;> simp only [elhrWTALA, laExit] at hw
    · exact False.elim hw
    · split_ifs at hw
      · have h : w = [] := hw; simp [h]
      · exact False.elim hw
  | _ => exact False.elim hw

theorem elhrWTALA_exit_vars (T : NormTBox) (A₀ B₀ : ℕ)
    (q : LAState T A₀ B₀) (w : List ℕ)
    (hw : w ∈ (elhrWTALA T A₀ B₀).exit q) (a : ℕ) (ha : a ∈ w) :
    a ∈ varsOf T := by
  cases q with
  | box => have h : w = [] := hw; subst h; cases ha
  | ax i =>
    have h : w = T[i].2.toWord := hw
    rw [h] at ha
    have hmem : T[i] ∈ T := List.getElem_mem i.isLt
    rcases hpair : T[i] with ⟨ax, ann⟩
    rw [hpair] at ha hmem
    cases ann with
    | none => simp at ha
    | some v =>
      simp only [Annotation.toWord_some, List.mem_singleton] at ha
      subst ha
      exact annotationVars_subset_varsOf hmem (by simp)
  | at0C tg X =>
    cases tg <;> cases X <;> simp only [elhrWTALA, laExit] at hw
    · have h : w = [] := hw; subst h; cases ha
    all_goals first
      | exact False.elim hw
      | (split_ifs at hw; (have h : w = [] := hw; subst h; cases ha); exact False.elim hw)
  | roleSub e r s =>
    cases e <;> simp only [elhrWTALA, laExit] at hw
    · exact False.elim hw
    · split_ifs at hw
      · have h : w = [] := hw; subst h; cases ha
      · exact False.elim hw
  | _ => exact False.elim hw

/-! ### Soundness of `elhrWTALA` -/

/-- Generic 4-tag soundness predicate for a domain-monomial property `P` relative to seed
`(d₀, k₀)`. -/
def Tag4.SoundProp (I : AnnotatedInterp LeftAbsorbMonomial) (d₀ : I.dom)
    (k₀ : LeftAbsorbMonomial) (P : I.dom → LeftAbsorbMonomial → Prop)
    (tg : Tag4) (w : LeftAbsorbMonomial) : Prop :=
  match tg with
  | .z0 => w = 1 ∧ ∀ d : I.dom, P d 1
  | .pure => ∀ d : I.dom, P d w
  | .lead => P d₀ (k₀ * w)
  | .mid => ∃ m : LeftAbsorbMonomial, P d₀ m ∧ ∀ r : LeftAbsorbMonomial, (k₀ * r) * m = k₀ * r * w

/-- Universal compositional soundness lemma for `Tag4.mul`: combining two `Tag4.SoundProp`
witnesses via any multiplication-compatible rule `hcomb` preserves `Tag4.SoundProp` at
`Tag4.mul tg₁ tg₂` with weight `w₁ * w₂`. -/
private theorem tag4_sound_combine {I : AnnotatedInterp LeftAbsorbMonomial} {d₀ : I.dom}
    {k₀ : LeftAbsorbMonomial} {P₁ P₂ Q : I.dom → LeftAbsorbMonomial → Prop}
    (hcomb : ∀ d m₁ m₂, P₁ d m₁ → P₂ d m₂ → Q d (m₁ * m₂))
    {tg₁ tg₂ : Tag4} {w₁ w₂ : LeftAbsorbMonomial}
    (h1 : Tag4.SoundProp I d₀ k₀ P₁ tg₁ w₁) (h2 : Tag4.SoundProp I d₀ k₀ P₂ tg₂ w₂) :
    Tag4.SoundProp I d₀ k₀ Q (Tag4.mul tg₁ tg₂) (w₁ * w₂) := by
  have toMid : ∀ {P : I.dom → LeftAbsorbMonomial → Prop} {tg : Tag4} {w : LeftAbsorbMonomial},
      Tag4.SoundProp I d₀ k₀ P tg w →
      ∃ m, P d₀ m ∧ ∀ r, (k₀ * r) * m = k₀ * r * w := by
    intro P tg w h
    cases tg with
    | z0 => exact ⟨1, h.2 d₀, fun r => by rw [h.1]⟩
    | pure => exact ⟨w, h d₀, fun _ => rfl⟩
    | lead =>
      refine ⟨k₀ * w, h, fun r => ?_⟩
      simpa [one_mul, mul_assoc] using LeftAbsorbMonomial.absorb_middle k₀ r 1 w
    | mid => exact h
  cases tg₁ with
  | z0 =>
    rcases h1 with ⟨rfl, hg1⟩
    rw [one_mul]
    cases tg₂ with
    | z0 => exact ⟨h2.1, fun d => by simpa using hcomb d 1 1 (hg1 d) (h2.2 d)⟩
    | pure => exact fun d => by simpa using hcomb d 1 w₂ (hg1 d) (h2 d)
    | lead =>
      simp only [Tag4.mul, Tag4.SoundProp]
      simpa using hcomb d₀ 1 (k₀ * w₂) (hg1 d₀) h2
    | mid =>
      rcases h2 with ⟨m₂, hm₂, habs₂⟩
      exact ⟨1 * m₂, hcomb d₀ 1 m₂ (hg1 d₀) hm₂, fun r => by rw [one_mul]; exact habs₂ r⟩
  | pure =>
    cases tg₂ with
    | z0 =>
      rcases h2 with ⟨rfl, hg2⟩
      rw [mul_one]
      exact fun d => by simpa using hcomb d w₁ 1 (h1 d) (hg2 d)
    | pure => exact fun d => hcomb d w₁ w₂ (h1 d) (h2 d)
    | lead =>
      refine ⟨w₁ * (k₀ * w₂), hcomb d₀ w₁ (k₀ * w₂) (h1 d₀) h2, fun r => ?_⟩
      simpa [mul_assoc] using LeftAbsorbMonomial.absorb_middle k₀ r w₁ w₂
    | mid =>
      rcases h2 with ⟨m₂, hm₂, habs₂⟩
      refine ⟨w₁ * m₂, hcomb d₀ w₁ m₂ (h1 d₀) hm₂, fun r => ?_⟩
      rw [← mul_assoc, mul_assoc k₀ r w₁, habs₂ (r * w₁), mul_assoc, mul_assoc, ← mul_assoc k₀ r]
  | lead =>
    obtain ⟨m₂, hm₂, habs₂⟩ := toMid h2
    have hq := hcomb d₀ (k₀ * w₁) m₂ h1 hm₂
    rw [habs₂ w₁, mul_assoc] at hq
    cases tg₂ <;> exact hq
  | mid =>
    rcases h1 with ⟨m₁, hm₁, habs₁⟩
    obtain ⟨m₂, hm₂, habs₂⟩ := toMid h2
    have hres : ∃ m, Q d₀ m ∧ ∀ r, (k₀ * r) * m = k₀ * r * (w₁ * w₂) := by
      refine ⟨m₁ * m₂, hcomb d₀ m₁ m₂ hm₁ hm₂, fun r => ?_⟩
      rw [← mul_assoc, habs₁ r, mul_assoc k₀ r w₁, habs₂ (r * w₁), mul_assoc, mul_assoc,
        ← mul_assoc k₀ r]
    cases tg₂ <;> exact hres

/-- Helper building a `Tag4.SoundProp` witness for a constant `z`-free multiplier `v` with flag
`e : Bool` (`e = true → v = 1`). -/
private theorem tag4_sound_const {I : AnnotatedInterp LeftAbsorbMonomial} {d₀ : I.dom}
    {k₀ : LeftAbsorbMonomial} {e : Bool} {v : LeftAbsorbMonomial} (he : e = true → v = 1) :
    Tag4.SoundProp I d₀ k₀ (fun _ m => m = v) (eTag e) v := by
  cases e with
  | true => exact ⟨he rfl, fun _ => (he rfl).symm⟩
  | false => exact fun _ => rfl

/-- Semantic soundness invariant for each state `q` of `elhrWTALA T A₀ B₀` in a left-absorbing
model `I` of `T`, relative to an arbitrary seed `(d₀, k₀) ∈ A₀^I`. -/
def LAState.Sound {T : NormTBox} {A₀ B₀ : ℕ} (I : AnnotatedInterp LeftAbsorbMonomial)
    (d₀ : I.dom) (k₀ : LeftAbsorbMonomial) (q : LAState T A₀ B₀) (w : LeftAbsorbMonomial) : Prop :=
  match q with
  | .box => w = 1
  | .ax i => w = T[i].2.toLA
  | .at0C tg X => Tag4.SoundProp I d₀ k₀
      (fun d m => I.evalConcept (optSubToConcept X).toExpr d (I.interpMon m)) tg w
  | .at0R tg r => Tag4.SoundProp I d₀ k₀
      (fun d m => ∃ e : I.dom, I.role r.val d e (I.interpMon m)) tg w
  | .ranC e s X => (e = true → w = 1) ∧
      ∀ x y : I.dom, ∀ k : LeftAbsorbMonomial, I.role s.val x y (I.interpMon k) →
        ∃ m : LeftAbsorbMonomial,
          I.evalConcept (optSubToConcept X).toExpr y (I.interpMon m) ∧
          ∀ r' : LeftAbsorbMonomial, (k * r') * m = k * r' * w
  | .ranR e s r => (e = true → w = 1) ∧
      ∀ x y : I.dom, ∀ k : LeftAbsorbMonomial, I.role s.val x y (I.interpMon k) →
        ∃ z : I.dom, ∃ m : LeftAbsorbMonomial,
          I.role r.val y z (I.interpMon m) ∧
          ∀ r' : LeftAbsorbMonomial, (k * r') * m = k * r' * w
  | .roleSub e s r => (e = true → w = 1) ∧ I.Satisfies (.ri s.val r.val) w

/-- Helper: every `at0C (eTag e) X : w` invariant gives a global witness at every `d` plus
`e = true → w = 1`. -/
private theorem at0C_eTag_sound {T : NormTBox} {A₀ B₀ : ℕ}
    {I : AnnotatedInterp LeftAbsorbMonomial} {d₀ : I.dom} {k₀ : LeftAbsorbMonomial}
    {e : Bool} {X : Option (conceptsOf T A₀ B₀)} {w : LeftAbsorbMonomial}
    (h : LAState.Sound I d₀ k₀ (.at0C (eTag e) X) w) :
    (e = true → w = 1) ∧
      ∀ d : I.dom, I.evalConcept (optSubToConcept X).toExpr d (I.interpMon w) := by
  cases e with
  | true => exact ⟨fun _ => h.1, fun d => by rw [h.1]; exact h.2 d⟩
  | false => exact ⟨(fun hf => nomatch hf), h⟩

private theorem laState_sound_exit {T : NormTBox} {A₀ B₀ : ℕ}
    {I : AnnotatedInterp LeftAbsorbMonomial} {d₀ : I.dom} {k₀ : LeftAbsorbMonomial}
    (hseed : I.concept A₀ d₀ (I.interpMon k₀))
    {q : LAState T A₀ B₀} {w : List ℕ}
    (hw : w ∈ (elhrWTALA T A₀ B₀).exit q) :
    LAState.Sound I d₀ k₀ q (leftAbsorbRep w) := by
  cases q with
  | box =>
    have h : w = [] := hw; subst h; rfl
  | ax i =>
    have h : w = T[i].2.toWord := hw; subst h; rfl
  | at0C tg X =>
    cases tg with
    | z0 =>
      cases X with
      | none =>
        have h : w = [] := hw; subst h
        exact ⟨rfl, fun d => (I.evalConcept_top _ _).mpr rfl⟩
      | some _ => exact False.elim hw
    | pure => exact False.elim hw
    | lead =>
      cases X with
      | none => exact False.elim hw
      | some A =>
        simp only [elhrWTALA, laExit] at hw
        split_ifs at hw with hA
        · have h : w = [] := hw; subst h
          simp only [LAState.Sound, Tag4.SoundProp, optSubToConcept_some, OptConcept.toExpr_some,
            hA, leftAbsorbRep_nil, mul_one]
          exact (I.evalConcept_name _ _ _).mpr hseed
        · exact False.elim hw
    | mid => exact False.elim hw
  | at0R _ _ => exact False.elim hw
  | ranC _ _ _ => exact False.elim hw
  | ranR _ _ _ => exact False.elim hw
  | roleSub e r s =>
    cases e with
    | false => exact False.elim hw
    | true =>
      simp only [elhrWTALA, laExit] at hw
      split_ifs at hw with hrs
      · have h : w = [] := hw; subst h; subst hrs
        refine ⟨fun _ => rfl, ?_⟩
        rw [I.satisfies_ri_iff]
        intro d e n hde
        simpa using hde
      · exact False.elim hw

private theorem laState_sound_rule {T : NormTBox} {A₀ B₀ : ℕ}
    {I : AnnotatedInterp LeftAbsorbMonomial} (hI : I.Models Annotation.toLA T.toTBox)
    {d₀ : I.dom} {k₀ : LeftAbsorbMonomial}
    {q : LAState T A₀ B₀} {cs : Fin 4 → LAState T A₀ B₀}
    (hrule : LARule T A₀ B₀ q cs) {ms : Fin 4 → LeftAbsorbMonomial}
    (hch : ∀ i : Fin 4, LAState.Sound I d₀ k₀ (cs i) (ms i)) :
    LAState.Sound I d₀ k₀ q (ms 0 * (ms 1 * (ms 2 * ms 3))) := by
  rw [I.models_iff] at hI
  have hbox : ∀ i, cs i = .box → ms i = 1 := fun i hi => by
    have := hch i; rw [hi] at this; exact this
  have haxSat : ∀ (i : Fin T.length), I.Satisfies T[i].1.toAxiom T[i].2.toLA := fun i =>
    hI (T[i].1.toAxiom, T[i].2) (List.mem_map.mpr ⟨T[i], List.getElem_mem i.isLt, rfl⟩)
  have hann1 : ∀ (a : Annotation), a.isNone = true → a.toLA = 1 := fun a h => by
    cases a <;> simp at h ⊢
  cases hrule with
  | subAt0 i tg X c hax =>
    have h0 := hch 0; dsimp only [Matrix.cons_val_zero, LAState.Sound] at h0
    have h1 : ms 1 = T[i].2.toLA := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h1, h2, h3, mul_one, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_subConcept, I.satisfies_gci_iff] at hsat
    dsimp only [LAState.Sound]
    exact tag4_sound_combine
      (fun d m₁ m₂ hm₁ hm₂ => by
        subst hm₂
        exact (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (hsat d m₁ hm₁)))
      h0 (tag4_sound_const (hann1 T[i].2))
  | subRan i e s X c hax =>
    have h0 := hch 0; have h1 : ms 1 = T[i].2.toLA := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h1, h2, h3, mul_one, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_subConcept, I.satisfies_gci_iff] at hsat
    refine ⟨fun he => ?_, fun x y k hxy => ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0.1 he.1, hann1 T[i].2 he.2, mul_one]
    · obtain ⟨m, hm, habs⟩ := h0.2 x y k hxy
      refine ⟨m * T[i].2.toLA,
        (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (hsat y m hm)), fun r => ?_⟩
      rw [← mul_assoc, habs r, mul_assoc, mul_assoc]
  | andAt0 i tg₁ tg₂ X₁ X₂ c hax =>
    have h0 := hch 0; have h1 := hch 1
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, LAState.Sound] at h0 h1
    have h2 : ms 2 = T[i].2.toLA := hch 2; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h2, h3, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_andSub, I.satisfies_gci_iff] at hsat
    have h01 := tag4_sound_combine
      (Q := fun d m => I.evalConcept ((optSubToConcept X₁).toExpr.and (optSubToConcept X₂).toExpr)
        d (I.interpMon m))
      (fun d m₁ m₂ hm₁ hm₂ =>
        (I.evalConcept_and_iff _ _ _ _).mpr ⟨m₁, m₂, rfl, hm₁, hm₂⟩) h0 h1
    dsimp only [LAState.Sound]
    have h012 := tag4_sound_combine
      (Q := fun d m => I.evalConcept (.name c.val) d (I.interpMon m))
      (fun d m₁ m₂ hm₁ hm₂ => by
        subst hm₂
        exact (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (hsat d m₁ hm₁)))
      h01 (tag4_sound_const (hann1 T[i].2))
    rw [mul_assoc] at h012
    exact h012
  | andRanRan i e₁ e₂ s X₁ X₂ c hax =>
    have h0 := hch 0; have h1 := hch 1
    have h2 : ms 2 = T[i].2.toLA := hch 2; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h2, h3, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_andSub, I.satisfies_gci_iff] at hsat
    refine ⟨fun he => ?_, fun x y k hxy => ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0.1 he.1.1, h1.1 he.1.2, hann1 T[i].2 he.2, mul_one, mul_one]
    · obtain ⟨m₁, hm₁, habs₁⟩ := h0.2 x y k hxy
      obtain ⟨m₂, hm₂, habs₂⟩ := h1.2 x y k hxy
      refine ⟨m₁ * m₂ * T[i].2.toLA,
        (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp
          (hsat y (m₁ * m₂) ((I.evalConcept_and_iff _ _ _ _).mpr ⟨m₁, m₂, rfl, hm₁, hm₂⟩))),
        fun r => ?_⟩
      rw [← mul_assoc, ← mul_assoc, habs₁ r, mul_assoc k r (ms 0), habs₂ (r * ms 0),
        mul_assoc, mul_assoc, mul_assoc, ← mul_assoc k r]
  | andRanTop i e₁ e₂ s X₁ X₂ c hax =>
    have h0 := hch 0; have ⟨h1e, h1g⟩ := at0C_eTag_sound (hch 1)
    have h2 : ms 2 = T[i].2.toLA := hch 2; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h2, h3, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_andSub, I.satisfies_gci_iff] at hsat
    refine ⟨fun he => ?_, fun x y k hxy => ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0.1 he.1.1, h1e he.1.2, hann1 T[i].2 he.2, mul_one, mul_one]
    · obtain ⟨m₁, hm₁, habs₁⟩ := h0.2 x y k hxy
      refine ⟨m₁ * ms 1 * T[i].2.toLA,
        (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp
          (hsat y (m₁ * ms 1) ((I.evalConcept_and_iff _ _ _ _).mpr ⟨m₁, ms 1, rfl, hm₁, h1g y⟩))),
        fun r => ?_⟩
      rw [← mul_assoc, ← mul_assoc, habs₁ r, mul_assoc, mul_assoc, mul_assoc]
  | andTopRan i e₁ e₂ s X₁ X₂ c hax =>
    have ⟨h0e, h0g⟩ := at0C_eTag_sound (hch 0); have h1 := hch 1
    have h2 : ms 2 = T[i].2.toLA := hch 2; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h2, h3, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_andSub, I.satisfies_gci_iff] at hsat
    refine ⟨fun he => ?_, fun x y k hxy => ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0e he.1.1, h1.1 he.1.2, hann1 T[i].2 he.2, mul_one, mul_one]
    · obtain ⟨m₂, hm₂, habs₂⟩ := h1.2 x y k hxy
      refine ⟨ms 0 * m₂ * T[i].2.toLA,
        (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp
          (hsat y (ms 0 * m₂) ((I.evalConcept_and_iff _ _ _ _).mpr ⟨ms 0, m₂, rfl, h0g y, hm₂⟩))),
        fun r => ?_⟩
      rw [← mul_assoc, ← mul_assoc, mul_assoc k r (ms 0), habs₂ (r * ms 0),
        mul_assoc, mul_assoc, mul_assoc, ← mul_assoc k r]
  | exAt0Ran i tg₁ e₂ e₃ s r X d hax =>
    have h0 := hch 0; dsimp only [Matrix.cons_val_zero, LAState.Sound] at h0
    have h1 := hch 1; have h2 := hch 2
    have h3 : ms 3 = T[i].2.toLA := hch 3; rw [h3]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_existsSub, I.satisfies_gci_iff] at hsat
    have hR := (I.satisfies_ri_iff _ _ _).mp h1.2
    have htail1 : (e₂ && e₃ && T[i].2.isNone) = true → ms 1 * (ms 2 * T[i].2.toLA) = 1 := by
      intro he; simp only [Bool.and_eq_true] at he
      rw [h1.1 he.1.1, h2.1 he.1.2, hann1 T[i].2 he.2, mul_one, mul_one]
    dsimp only [LAState.Sound]
    exact tag4_sound_combine
      (fun x k m₂ hxk hm₂ => by
        subst hm₂
        rcases hxk with ⟨y, hxy⟩
        have hxyR := hR x y k hxy
        obtain ⟨mf, hmf, habsf⟩ := h2.2 x y k hxy
        have hEx : I.evalConcept (.existsRole r.val (optSubToConcept X).toExpr) x
            (I.interpMon ((k * ms 1) * mf)) :=
          (I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨y, k * ms 1, mf, rfl, hxyR, hmf⟩
        have hD := (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (hsat x _ hEx))
        rwa [habsf (ms 1), mul_assoc, mul_assoc] at hD)
      h0 (tag4_sound_const htail1)
  | exAt0Top i tg₁ e₂ e₃ s r X d hax =>
    have h0 := hch 0; dsimp only [Matrix.cons_val_zero, LAState.Sound] at h0
    have h1 := hch 1; have ⟨h2e, h2g⟩ := at0C_eTag_sound (hch 2)
    have h3 : ms 3 = T[i].2.toLA := hch 3; rw [h3]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_existsSub, I.satisfies_gci_iff] at hsat
    have hR := (I.satisfies_ri_iff _ _ _).mp h1.2
    have htail1 : (e₂ && e₃ && T[i].2.isNone) = true → ms 1 * (ms 2 * T[i].2.toLA) = 1 := by
      intro he; simp only [Bool.and_eq_true] at he
      rw [h1.1 he.1.1, h2e he.1.2, hann1 T[i].2 he.2, mul_one, mul_one]
    dsimp only [LAState.Sound]
    exact tag4_sound_combine
      (fun x k m₂ hxk hm₂ => by
        subst hm₂
        rcases hxk with ⟨y, hxy⟩
        have hxyR := hR x y k hxy
        have hEx : I.evalConcept (.existsRole r.val (optSubToConcept X).toExpr) x
            (I.interpMon ((k * ms 1) * ms 2)) :=
          (I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨y, k * ms 1, ms 2, rfl, hxyR, h2g y⟩
        have hD := (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (hsat x _ hEx))
        rwa [mul_assoc, mul_assoc] at hD)
      h0 (tag4_sound_const htail1)
  | exRanRan i e₁ e₂ e₃ s₀ s r X d hax =>
    have h0 := hch 0; have h1 := hch 1; have h2 := hch 2
    have h3 : ms 3 = T[i].2.toLA := hch 3; rw [h3]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_existsSub, I.satisfies_gci_iff] at hsat
    have hR := (I.satisfies_ri_iff _ _ _).mp h1.2
    refine ⟨fun he => ?_, fun x y k hxy => ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0.1 he.1.1.1, h1.1 he.1.1.2, h2.1 he.1.2, hann1 T[i].2 he.2, mul_one, mul_one, mul_one]
    · obtain ⟨z, m₁, hyz, habs₁⟩ := h0.2 x y k hxy
      have hyzR := hR y z m₁ hyz
      obtain ⟨m₂, hm₂, habs₂⟩ := h2.2 y z m₁ hyz
      have hEx : I.evalConcept (.existsRole r.val (optSubToConcept X).toExpr) y
          (I.interpMon ((m₁ * ms 1) * m₂)) :=
        (I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨z, m₁ * ms 1, m₂, rfl, hyzR, hm₂⟩
      have hD := (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (hsat y _ hEx))
      rw [habs₂ (ms 1)] at hD
      refine ⟨m₁ * ms 1 * ms 2 * T[i].2.toLA, hD, fun r' => ?_⟩
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, habs₁ r', mul_assoc, mul_assoc, mul_assoc,
        mul_assoc]
  | exRanTop i e₁ e₂ e₃ s₀ s r X d hax =>
    have h0 := hch 0; have h1 := hch 1; have ⟨h2e, h2g⟩ := at0C_eTag_sound (hch 2)
    have h3 : ms 3 = T[i].2.toLA := hch 3; rw [h3]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_existsSub, I.satisfies_gci_iff] at hsat
    have hR := (I.satisfies_ri_iff _ _ _).mp h1.2
    refine ⟨fun he => ?_, fun x y k hxy => ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0.1 he.1.1.1, h1.1 he.1.1.2, h2e he.1.2, hann1 T[i].2 he.2, mul_one, mul_one, mul_one]
    · obtain ⟨z, m₁, hyz, habs₁⟩ := h0.2 x y k hxy
      have hyzR := hR y z m₁ hyz
      have hEx : I.evalConcept (.existsRole r.val (optSubToConcept X).toExpr) y
          (I.interpMon ((m₁ * ms 1) * ms 2)) :=
        (I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨z, m₁ * ms 1, ms 2, rfl, hyzR, h2g z⟩
      have hD := (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (hsat y _ hEx))
      refine ⟨m₁ * ms 1 * ms 2 * T[i].2.toLA, hD, fun r' => ?_⟩
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, habs₁ r', mul_assoc, mul_assoc, mul_assoc,
        mul_assoc]
  | subExAt0 i tg X r hax =>
    have h0 := hch 0; dsimp only [Matrix.cons_val_zero, LAState.Sound] at h0
    have h1 : ms 1 = T[i].2.toLA := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h1, h2, h3, mul_one, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_subExists, I.satisfies_gci_iff] at hsat
    dsimp only [LAState.Sound]
    exact tag4_sound_combine
      (fun d m₁ m₂ hm₁ hm₂ => by
        subst hm₂
        exact (I.evalRhs_existsSome_iff _ _ _).mp (hsat d m₁ hm₁))
      h0 (tag4_sound_const (hann1 T[i].2))
  | subExRan i e s₀ X r hax =>
    have h0 := hch 0; have h1 : ms 1 = T[i].2.toLA := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h1, h2, h3, mul_one, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_subExists, I.satisfies_gci_iff] at hsat
    refine ⟨fun he => ?_, fun x y k hxy => ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0.1 he.1, hann1 T[i].2 he.2, mul_one]
    · obtain ⟨m, hm, habs⟩ := h0.2 x y k hxy
      rcases (I.evalRhs_existsSome_iff _ _ _).mp (hsat y m hm) with ⟨z, hyz⟩
      refine ⟨z, m * T[i].2.toLA, hyz, fun r' => ?_⟩
      rw [← mul_assoc, habs r', mul_assoc, mul_assoc]
  | roleStep i e s r₁ r₂ hax =>
    have h0 := hch 0; have h1 : ms 1 = T[i].2.toLA := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h1, h2, h3, mul_one, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_roleSub, I.satisfies_ri_iff] at hsat
    have h0' := (I.satisfies_ri_iff _ _ _).mp h0.2
    refine ⟨fun he => ?_, ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0.1 he.1, hann1 T[i].2 he.2, mul_one]
    · rw [I.satisfies_ri_iff]
      intro d e' n hde
      rw [← mul_assoc]
      exact hsat d e' (n * ms 0) (h0' d e' n hde)
  | ranStep i e s r a hax =>
    have h0 := hch 0; have h1 : ms 1 = T[i].2.toLA := hch 1
    have h2 : ms 2 = 1 := hbox 2 rfl; have h3 : ms 3 = 1 := hbox 3 rfl
    rw [h1, h2, h3, mul_one, mul_one]
    have hsat := haxSat i
    rw [hax, NormAxiom.toAxiom_ranSub, I.satisfies_rr_iff] at hsat
    have h0' := (I.satisfies_ri_iff _ _ _).mp h0.2
    refine ⟨fun he => ?_, fun x y k hxy => ?_⟩
    · simp only [Bool.and_eq_true] at he
      rw [h0.1 he.1, hann1 T[i].2 he.2, mul_one]
    · have hxyR := h0' x y k hxy
      have hyA := hsat y (k * ms 0) ((I.evalRan_iff _ _ _).mpr ⟨x, hxyR⟩)
      refine ⟨k * ms 0 * T[i].2.toLA, (I.evalConcept_name _ _ _).mpr hyA, fun r' => ?_⟩
      simpa [one_mul, mul_assoc] using
        LeftAbsorbMonomial.absorb_middle k r' 1 (ms 0 * T[i].2.toLA)

/-- Soundness of every run of `elhrWTALA T A₀ B₀` in any left-absorbing model `I` of `T`. -/
theorem elhrWTALA_run_sound {T : NormTBox} {A₀ B₀ : ℕ}
    {I : AnnotatedInterp LeftAbsorbMonomial} (hI : I.Models Annotation.toLA T.toTBox)
    {d₀ : I.dom} {k₀ : LeftAbsorbMonomial} (hseed : I.concept A₀ d₀ (I.interpMon k₀))
    (ρ : KRun (LAState T A₀ B₀) 4) {w : List ℕ}
    (hw : w ∈ (elhrWTALA T A₀ B₀).runWeight ρ) :
    LAState.Sound I d₀ k₀ ρ.root (leftAbsorbRep w) := by
  induction ρ generalizing w with
  | leaf q => exact laState_sound_exit hseed hw
  | node q ch ih =>
    simp only [WTA.runWeight_node] at hw
    rw [Language.mem_mul] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    rcases hu with ⟨rfl, hrule⟩
    rw [List.nil_append]
    rw [mem_finProd_language] at hv
    rcases hv with ⟨ws, hws, rfl⟩
    have hrep : leftAbsorbRep (((List.finRange 4).map ws).flatten) =
        leftAbsorbRep (ws 0) * (leftAbsorbRep (ws 1) *
          (leftAbsorbRep (ws 2) * leftAbsorbRep (ws 3))) := by
      have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
      rw [hfr]
      simp [leftAbsorbRep_append]
    rw [hrep]
    exact laState_sound_rule hI hrule (fun i => ih i (hws i))

/-! ### Completeness of `elhrWTALA` via the 4-Tag Canonical Model -/

/-- Derivability relation `LADerives T A₀ B₀ q m`: there exists `w ∈ stateWeight q` with
`leftAbsorbRep w = m`. -/
def LADerives (T : NormTBox) (A₀ B₀ : ℕ) (q : LAState T A₀ B₀) (m : LeftAbsorbMonomial) : Prop :=
  ∃ w ∈ (elhrWTALA T A₀ B₀).stateWeight q, leftAbsorbRep w = m

private theorem laDerives_exit {T : NormTBox} {A₀ B₀ : ℕ}
    {q : LAState T A₀ B₀} {w : List ℕ} (hw : w ∈ (elhrWTALA T A₀ B₀).exit q) :
    LADerives T A₀ B₀ q (leftAbsorbRep w) :=
  ⟨w, (WTA.mem_stateWeight_iff _).mpr ⟨.leaf q, rfl, hw⟩, rfl⟩

private theorem laDerives_box {T : NormTBox} {A₀ B₀ : ℕ} :
    LADerives T A₀ B₀ .box 1 :=
  laDerives_exit (w := []) rfl

private theorem laDerives_ax {T : NormTBox} {A₀ B₀ : ℕ} (i : Fin T.length) :
    LADerives T A₀ B₀ (.ax i) T[i].2.toLA :=
  laDerives_exit (w := T[i].2.toWord) rfl

private theorem laDerives_rule {T : NormTBox} {A₀ B₀ : ℕ}
    {q : LAState T A₀ B₀} {cs : Fin 4 → LAState T A₀ B₀}
    (hrule : LARule T A₀ B₀ q cs) {ms : Fin 4 → LeftAbsorbMonomial}
    (hch : ∀ i : Fin 4, LADerives T A₀ B₀ (cs i) (ms i)) :
    LADerives T A₀ B₀ q (ms 0 * (ms 1 * (ms 2 * ms 3))) := by
  choose ws hws hrep using hch
  choose ρs hroots hrun using fun i => (WTA.mem_stateWeight_iff _).mp (hws i)
  refine ⟨((List.finRange 4).map ws).flatten,
    (WTA.mem_stateWeight_iff _).mpr ⟨.node q ρs, rfl, ?_⟩, ?_⟩
  · simp only [WTA.runWeight_node]
    have htr : ([] : List ℕ) ∈ (elhrWTALA T A₀ B₀).trans q (fun i => (ρs i).root) := by
      have hfn : (fun i => (ρs i).root) = cs := funext hroots
      rw [hfn]
      exact ⟨rfl, hrule⟩
    have hmul := Language.append_mem_mul htr (mem_finProd_language.mpr ⟨ws, hrun, rfl⟩)
    simpa using hmul
  · have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
    rw [hfr]
    simp [leftAbsorbRep_append, hrep]

private theorem laDerives_rule2 {T : NormTBox} {A₀ B₀ : ℕ}
    {q q₁ q₂ : LAState T A₀ B₀} {m₁ m₂ : LeftAbsorbMonomial}
    (hrule : LARule T A₀ B₀ q ![q₁, q₂, .box, .box])
    (h1 : LADerives T A₀ B₀ q₁ m₁) (h2 : LADerives T A₀ B₀ q₂ m₂) :
    LADerives T A₀ B₀ q (m₁ * m₂) := by
  have hb := laDerives_box (T := T) (A₀ := A₀) (B₀ := B₀)
  have h := laDerives_rule hrule (ms := ![m₁, m₂, 1, 1]) (fun i => by fin_cases i <;> assumption)
  simpa [mul_one] using h

private theorem laDerives_rule3 {T : NormTBox} {A₀ B₀ : ℕ}
    {q q₁ q₂ q₃ : LAState T A₀ B₀} {m₁ m₂ m₃ : LeftAbsorbMonomial}
    (hrule : LARule T A₀ B₀ q ![q₁, q₂, q₃, .box])
    (h1 : LADerives T A₀ B₀ q₁ m₁) (h2 : LADerives T A₀ B₀ q₂ m₂)
    (h3 : LADerives T A₀ B₀ q₃ m₃) :
    LADerives T A₀ B₀ q (m₁ * m₂ * m₃) := by
  have hb := laDerives_box (T := T) (A₀ := A₀) (B₀ := B₀)
  have h := laDerives_rule hrule (ms := ![m₁, m₂, m₃, 1]) (fun i => by fin_cases i <;> assumption)
  simpa [mul_one, mul_assoc] using h

private theorem laDerives_vars_subset {T : NormTBox} {A₀ B₀ : ℕ}
    {q : LAState T A₀ B₀} {m : LeftAbsorbMonomial}
    (hd : LADerives T A₀ B₀ q m) : ∀ a ∈ m.word, a ∈ varsOf T := by
  rcases hd with ⟨w, hw, rfl⟩
  obtain ⟨ρ, _, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
  have hrun_vars : ∀ (ρ : KRun (LAState T A₀ B₀) 4) (u : List ℕ),
      u ∈ (elhrWTALA T A₀ B₀).runWeight ρ → ∀ a ∈ u, a ∈ varsOf T := by
    intro ρ
    induction ρ with
    | leaf q₀ => intro u hu a ha; exact elhrWTALA_exit_vars T A₀ B₀ q₀ u hu a ha
    | node q₀ ch ih =>
      intro u hu a ha
      simp only [WTA.runWeight_node] at hu
      rw [Language.mem_mul] at hu
      rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [hu₁.1, List.nil_append] at ha
      rw [mem_finProd_language] at hu₂
      rcases hu₂ with ⟨ws, hws, rfl⟩
      rw [List.mem_flatten] at ha
      rcases ha with ⟨wi, hwi, hawi⟩
      rcases List.mem_map.mp hwi with ⟨i, _, rfl⟩
      exact ih i (ws i) (hws i) a hawi
  intro a ha
  rw [leftAbsorbRep_word, mem_firstOcc] at ha
  exact hrun_vars ρ w hrun a ha

/-- 4-tag canonical model witnessing completeness of `elhrWTALA T A₀ B₀`. -/
private def laCanonicalInterp (T : NormTBox) (A₀ B₀ z : ℕ) :
    AnnotatedInterp.{0, 0, 0} LeftAbsorbMonomial where
  dom := Option (rolesOf T × LeftAbsorbMonomial)
  nonempty_dom := ⟨none⟩
  monDom := LeftAbsorbMonomial
  interpMon := id
  interpMon_inj := Function.injective_id
  concept A d μ :=
    if hA : A ∈ conceptsOf T A₀ B₀ then
      match d with
      | none => LADerives T A₀ B₀ (.at0C (tagZ z μ) (some ⟨A, hA⟩)) (stripZ z μ)
      | some (S, k) =>
          (∃ w : LeftAbsorbMonomial, (∀ r, (k * r) * μ = k * r * w) ∧
            LADerives T A₀ B₀ (.ranC (isOneMon w) S (some ⟨A, hA⟩)) w) ∨
          (z ∉ μ.word ∧ LADerives T A₀ B₀ (.at0C (eTag (isOneMon μ)) (some ⟨A, hA⟩)) μ)
    else False
  role R d e μ :=
    if hR : R ∈ rolesOf T then
      match d, e with
      | none, some (S, k) =>
          ∃ w₂ : LeftAbsorbMonomial, μ = k * w₂ ∧
            LADerives T A₀ B₀ (.roleSub (isOneMon w₂) S ⟨R, hR⟩) w₂ ∧
            LADerives T A₀ B₀ (.at0R (tagZ z k) S) (stripZ z k)
      | some (S₀, k₀), some (S, k) =>
          ∃ w₂ : LeftAbsorbMonomial, μ = k * w₂ ∧
            LADerives T A₀ B₀ (.roleSub (isOneMon w₂) S ⟨R, hR⟩) w₂ ∧
            ((∃ w₁ : LeftAbsorbMonomial, (∀ r, (k₀ * r) * k = k₀ * r * w₁) ∧
              LADerives T A₀ B₀ (.ranR (isOneMon w₁) S₀ S) w₁) ∨
             (z ∉ k.word ∧ LADerives T A₀ B₀ (.at0R (eTag (isOneMon k)) S) k))
      | _, none => False
    else False

private theorem laCanonical_eval_root {T : NormTBox} {A₀ B₀ z : ℕ}
    (X : Option (conceptsOf T A₀ B₀)) (μ : LeftAbsorbMonomial)
    (h : (laCanonicalInterp T A₀ B₀ z).evalConcept (optSubToConcept X).toExpr none μ) :
    LADerives T A₀ B₀ (.at0C (tagZ z μ) X) (stripZ z μ) := by
  cases X with
  | none =>
    have h1 : μ = 1 := (AnnotatedInterp.evalConcept_top _ _ _).mp h
    subst h1; exact laDerives_exit (w := []) rfl
  | some A =>
    have hA := (AnnotatedInterp.evalConcept_name _ _ _ _).mp h
    dsimp only [laCanonicalInterp, id_eq] at hA; rwa [dite_eq_left A.property] at hA

private theorem laCanonical_eval_node {T : NormTBox} {A₀ B₀ z : ℕ}
    (S : rolesOf T) (k : LeftAbsorbMonomial) (X : Option (conceptsOf T A₀ B₀))
    (μ : LeftAbsorbMonomial)
    (h : (laCanonicalInterp T A₀ B₀ z).evalConcept (optSubToConcept X).toExpr (some (S, k)) μ) :
    (∃ w : LeftAbsorbMonomial, (∀ r, (k * r) * μ = k * r * w) ∧
      LADerives T A₀ B₀ (.ranC (isOneMon w) S X) w) ∨
    (z ∉ μ.word ∧ LADerives T A₀ B₀ (.at0C (eTag (isOneMon μ)) X) μ) := by
  cases X with
  | none =>
    have h1 : μ = 1 := (AnnotatedInterp.evalConcept_top _ _ _).mp h
    subst h1; exact Or.inr ⟨by simp, laDerives_exit (w := []) rfl⟩
  | some A =>
    have hA := (AnnotatedInterp.evalConcept_name _ _ _ _).mp h
    dsimp only [laCanonicalInterp, id_eq] at hA; rwa [dite_eq_left A.property] at hA

private theorem not_mem_mul_word {z : ℕ} {m₁ m₂ : LeftAbsorbMonomial}
    (h1 : z ∉ m₁.word) (h2 : z ∉ m₂.word) : z ∉ (m₁ * m₂).word := by
  simp only [LeftAbsorbMonomial.mul_word, mem_firstOcc, List.mem_append, not_or]; exact ⟨h1, h2⟩

private theorem laCanonicalInterp_models (T : NormTBox) (A₀ B₀ z : ℕ) (hz : z ∉ varsOf T) :
    (laCanonicalInterp T A₀ B₀ z).Models Annotation.toLA T.toTBox := by
  let I := laCanonicalInterp T A₀ B₀ z
  rw [I.models_iff]
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hmem, rfl⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
  let i : Fin T.length := ⟨idx, hidx⟩
  have hmem_i : T[i] ∈ T := List.getElem_mem i.isLt
  have hCsub := normAxiomConcepts_subset_conceptsOf (A₀ := A₀) (B₀ := B₀) hmem_i
  have hRsub := normAxiomRoles_subset_rolesOf hmem_i
  set v := T[i].2.toLA
  have hzv : z ∉ v.word := fun h =>
    hz (laDerives_vars_subset (laDerives_ax (A₀ := A₀) (B₀ := B₀) i) z h)
  have htv : tagZ z v = annTag T[i].2 := by rw [tagZ_of_not_mem hzv, isOneMon_ann]; rfl
  have hsv : stripZ z v = v := stripZ_eq_self_of_not_mem hzv
  have hax_i : LADerives T A₀ B₀ (.ax i) v := laDerives_ax i
  change I.Satisfies T[i].1.toAxiom v
  cases hax : T[i].1 with
  | subConcept lhs rhs =>
    have hXsub : optConceptNames lhs ⊆ conceptsOf T A₀ B₀ :=
      Finset.subset_union_left.trans (hax ▸ hCsub)
    have hrhs : rhs ∈ conceptsOf T A₀ B₀ := (hax ▸ hCsub) (Finset.mem_union_right _ (by simp))
    let X := liftOptConcept lhs hXsub; let c : conceptsOf T A₀ B₀ := ⟨rhs, hrhs⟩
    have hXeq := optSubToConcept_liftOptConcept lhs hXsub
    have hax' : T[i].1 = .subConcept (optSubToConcept X) c.val := by rw [hax, hXeq]
    rw [NormAxiom.toAxiom_subConcept, I.satisfies_gci_iff]
    intro d n hd; rw [← hXeq] at hd; rw [I.evalRhs_name]
    cases d with
    | none =>
      dsimp only [I, laCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
      rw [tagZ_mul, htv, stripZ_mul, hsv]
      exact laDerives_rule2 (LARule.subAt0 i (tagZ z n) X c hax')
        (laCanonical_eval_root X n hd) hax_i
    | some p =>
      rcases p with ⟨S₀, k₀⟩; dsimp only [I, laCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
      rcases laCanonical_eval_node S₀ k₀ X n hd with ⟨w, habs, hw⟩ | ⟨hzn, hw⟩
      · left
        refine ⟨w * v, fun r => by rw [← mul_assoc, habs r, mul_assoc, mul_assoc], ?_⟩
        rw [isOneMon_mul, isOneMon_ann]
        exact laDerives_rule2 (LARule.subRan i (isOneMon w) S₀ X c hax') hw hax_i
      · right; have hznv := not_mem_mul_word hzn hzv
        refine ⟨hznv, ?_⟩
        rw [← tagZ_of_not_mem hznv, tagZ_mul, tagZ_of_not_mem hzn, htv]
        exact laDerives_rule2 (LARule.subAt0 i (eTag (isOneMon n)) X c hax') hw hax_i
  | andSub lhs₁ lhs₂ rhs =>
    have hX1sub : optConceptNames lhs₁ ⊆ conceptsOf T A₀ B₀ :=
      (Finset.subset_union_left.trans Finset.subset_union_left).trans (hax ▸ hCsub)
    have hX2sub : optConceptNames lhs₂ ⊆ conceptsOf T A₀ B₀ :=
      (Finset.subset_union_right.trans Finset.subset_union_left).trans (hax ▸ hCsub)
    have hrhs : rhs ∈ conceptsOf T A₀ B₀ := (hax ▸ hCsub) (Finset.mem_union_right _ (by simp))
    let X₁ := liftOptConcept lhs₁ hX1sub; let X₂ := liftOptConcept lhs₂ hX2sub
    let c : conceptsOf T A₀ B₀ := ⟨rhs, hrhs⟩
    have hX1eq := optSubToConcept_liftOptConcept lhs₁ hX1sub
    have hX2eq := optSubToConcept_liftOptConcept lhs₂ hX2sub
    have hax' : T[i].1 = .andSub (optSubToConcept X₁) (optSubToConcept X₂) c.val := by
      rw [hax, hX1eq, hX2eq]
    rw [NormAxiom.toAxiom_andSub, I.satisfies_gci_iff]
    intro d n hd
    rcases (I.evalConcept_and_iff _ _ _ _).mp hd with ⟨m₁, m₂, hmul, hm₁, hm₂⟩
    have hn : n = m₁ * m₂ := hmul; subst hn
    rw [← hX1eq] at hm₁; rw [← hX2eq] at hm₂; rw [I.evalRhs_name]
    cases d with
    | none =>
      dsimp only [I, laCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
      rw [tagZ_mul, tagZ_mul, htv, stripZ_mul, stripZ_mul, hsv]
      exact laDerives_rule3 (LARule.andAt0 i (tagZ z m₁) (tagZ z m₂) X₁ X₂ c hax')
        (laCanonical_eval_root X₁ m₁ hm₁) (laCanonical_eval_root X₂ m₂ hm₂) hax_i
    | some p =>
      rcases p with ⟨S₀, k₀⟩; dsimp only [I, laCanonicalInterp, id_eq]; rw [dite_eq_left hrhs]
      rcases laCanonical_eval_node S₀ k₀ X₁ m₁ hm₁ with ⟨w₁, habs₁, hw₁⟩ | ⟨hz1, hw₁⟩
      · rcases laCanonical_eval_node S₀ k₀ X₂ m₂ hm₂ with ⟨w₂, habs₂, hw₂⟩ | ⟨hz2, hw₂⟩
        · left
          refine ⟨w₁ * w₂ * v, fun r => ?_, ?_⟩
          · rw [← mul_assoc, ← mul_assoc, habs₁ r, mul_assoc k₀ r w₁, habs₂ (r * w₁)]
            simp only [mul_assoc]
          · rw [isOneMon_mul, isOneMon_mul, isOneMon_ann]
            exact laDerives_rule3
              (LARule.andRanRan i (isOneMon w₁) (isOneMon w₂) S₀ X₁ X₂ c hax') hw₁ hw₂ hax_i
        · left
          refine ⟨w₁ * m₂ * v, fun r => by
            rw [← mul_assoc, ← mul_assoc, habs₁ r]; simp only [mul_assoc], ?_⟩
          rw [isOneMon_mul, isOneMon_mul, isOneMon_ann]
          exact laDerives_rule3
            (LARule.andRanTop i (isOneMon w₁) (isOneMon m₂) S₀ X₁ X₂ c hax') hw₁ hw₂ hax_i
      · rcases laCanonical_eval_node S₀ k₀ X₂ m₂ hm₂ with ⟨w₂, habs₂, hw₂⟩ | ⟨hz2, hw₂⟩
        · left
          refine ⟨m₁ * w₂ * v, fun r => ?_, ?_⟩
          · rw [← mul_assoc, ← mul_assoc, mul_assoc k₀ r m₁, habs₂ (r * m₁)]
            simp only [mul_assoc]
          · rw [isOneMon_mul, isOneMon_mul, isOneMon_ann]
            exact laDerives_rule3
              (LARule.andTopRan i (isOneMon m₁) (isOneMon w₂) S₀ X₁ X₂ c hax') hw₁ hw₂ hax_i
        · right; have hz12v := not_mem_mul_word (not_mem_mul_word hz1 hz2) hzv
          refine ⟨hz12v, ?_⟩
          rw [← tagZ_of_not_mem hz12v, tagZ_mul, tagZ_mul, tagZ_of_not_mem hz1,
            tagZ_of_not_mem hz2, htv]
          exact laDerives_rule3
            (LARule.andAt0 i (eTag (isOneMon m₁)) (eTag (isOneMon m₂)) X₁ X₂ c hax') hw₁ hw₂ hax_i
  | existsSub role filler rhs =>
    have hrR : role ∈ rolesOf T := (hax ▸ hRsub) (by simp)
    have hfsub : optConceptNames filler ⊆ conceptsOf T A₀ B₀ :=
      Finset.subset_union_left.trans (hax ▸ hCsub)
    have hrhs : rhs ∈ conceptsOf T A₀ B₀ := (hax ▸ hCsub) (Finset.mem_union_right _ (by simp))
    let rR : rolesOf T := ⟨role, hrR⟩; let X := liftOptConcept filler hfsub
    let c : conceptsOf T A₀ B₀ := ⟨rhs, hrhs⟩
    have hXeq := optSubToConcept_liftOptConcept filler hfsub
    have hax' : T[i].1 = .existsSub rR.val (optSubToConcept X) c.val := by rw [hax, hXeq]
    rw [NormAxiom.toAxiom_existsSub, I.satisfies_gci_iff]
    intro d n hd
    rcases (I.evalConcept_existsRole_iff _ _ _ _).mp hd with ⟨e, m₁, m₂, hmul, hedge, hfil⟩
    have hn : n = m₁ * m₂ := hmul; subst hn; rw [← hXeq] at hfil; rw [I.evalRhs_name]
    cases e with
    | none =>
      dsimp only [I, laCanonicalInterp, id_eq] at hedge; rw [dite_eq_left hrR] at hedge
      cases d <;> exact hedge.elim
    | some q =>
      rcases q with ⟨S, k⟩
      cases d with
      | none =>
        dsimp only [I, laCanonicalInterp, id_eq] at hedge ⊢
        rw [dite_eq_left hrR] at hedge; rw [dite_eq_left hrhs]
        rcases hedge with ⟨w₂, rfl, hSR, hkS⟩
        have hzw2 : z ∉ w₂.word := fun h => hz (laDerives_vars_subset hSR z h)
        rcases laCanonical_eval_node S k X m₂ hfil with ⟨w₃, habs₃, hw₃⟩ | ⟨hzm2, hw₃⟩
        · have hzw3 : z ∉ w₃.word := fun h => hz (laDerives_vars_subset hw₃ z h)
          have hrew : k * w₂ * m₂ * v = k * (w₂ * (w₃ * v)) := by
            rw [habs₃ w₂, mul_assoc, mul_assoc]
          have hz_tail := not_mem_mul_word hzw2 (not_mem_mul_word hzw3 hzv)
          rw [hrew, tagZ_mul, tagZ_of_not_mem hz_tail, stripZ_mul,
            stripZ_eq_self_of_not_mem hz_tail, isOneMon_mul, isOneMon_mul, isOneMon_ann,
            ← Bool.and_assoc]
          exact laDerives_rule
            (LARule.exAt0Ran i (tagZ z k) (isOneMon w₂) (isOneMon w₃) S rR X c hax')
            (ms := ![stripZ z k, w₂, w₃, v]) (fun j => by fin_cases j <;> assumption)
        · have hz_tail := not_mem_mul_word hzw2 (not_mem_mul_word hzm2 hzv)
          rw [show k * w₂ * m₂ * v = k * (w₂ * (m₂ * v)) by simp [mul_assoc],
            tagZ_mul, tagZ_of_not_mem hz_tail, stripZ_mul, stripZ_eq_self_of_not_mem hz_tail,
            isOneMon_mul, isOneMon_mul, isOneMon_ann, ← Bool.and_assoc]
          exact laDerives_rule
            (LARule.exAt0Top i (tagZ z k) (isOneMon w₂) (isOneMon m₂) S rR X c hax')
            (ms := ![stripZ z k, w₂, m₂, v]) (fun j => by fin_cases j <;> assumption)
      | some p =>
        rcases p with ⟨S₀, k₀⟩; dsimp only [I, laCanonicalInterp, id_eq] at hedge ⊢
        rw [dite_eq_left hrR] at hedge; rw [dite_eq_left hrhs]
        rcases hedge with ⟨w₂, rfl, hSR, hSedge⟩
        have hzw2 : z ∉ w₂.word := fun h => hz (laDerives_vars_subset hSR z h)
        rcases laCanonical_eval_node S k X m₂ hfil with ⟨w₃, habs₃, hw₃⟩ | ⟨hzm2, hw₃⟩
        · have hzw3 : z ∉ w₃.word := fun h => hz (laDerives_vars_subset hw₃ z h)
          rcases hSedge with ⟨w₁, habs₁, hw₁⟩ | ⟨hzk, hkS⟩
          · left
            refine ⟨w₁ * (w₂ * (w₃ * v)), fun r' => ?_, ?_⟩
            · rw [habs₃ w₂, ← mul_assoc, ← mul_assoc, ← mul_assoc, habs₁ r', mul_assoc, mul_assoc,
                mul_assoc, mul_assoc]
            · rw [isOneMon_mul, isOneMon_mul, isOneMon_mul, isOneMon_ann, ← Bool.and_assoc,
                ← Bool.and_assoc]
              exact laDerives_rule
                (LARule.exRanRan i (isOneMon w₁) (isOneMon w₂) (isOneMon w₃) S₀ S rR X c hax')
                (ms := ![w₁, w₂, w₃, v]) (fun j => by fin_cases j <;> assumption)
          · right
            have hz_t := not_mem_mul_word hzw2 (not_mem_mul_word hzw3 hzv)
            have hz_res := not_mem_mul_word hzk hz_t
            rw [show k * w₂ * m₂ * v = k * (w₂ * (w₃ * v)) by rw [habs₃ w₂, mul_assoc, mul_assoc]]
            refine ⟨hz_res, ?_⟩
            rw [← tagZ_of_not_mem hz_res, tagZ_mul, tagZ_of_not_mem hzk, tagZ_of_not_mem hz_t,
              isOneMon_mul, isOneMon_mul, isOneMon_ann, ← Bool.and_assoc]
            exact laDerives_rule
              (LARule.exAt0Ran i (eTag (isOneMon k)) (isOneMon w₂) (isOneMon w₃) S rR X c hax')
              (ms := ![k, w₂, w₃, v]) (fun j => by fin_cases j <;> assumption)
        · rcases hSedge with ⟨w₁, habs₁, hw₁⟩ | ⟨hzk, hkS⟩
          · left
            refine ⟨w₁ * (w₂ * (m₂ * v)), fun r' => ?_, ?_⟩
            · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, habs₁ r', mul_assoc, mul_assoc,
                mul_assoc, mul_assoc]
            · rw [isOneMon_mul, isOneMon_mul, isOneMon_mul, isOneMon_ann, ← Bool.and_assoc,
                ← Bool.and_assoc]
              exact laDerives_rule
                (LARule.exRanTop i (isOneMon w₁) (isOneMon w₂) (isOneMon m₂) S₀ S rR X c hax')
                (ms := ![w₁, w₂, m₂, v]) (fun j => by fin_cases j <;> assumption)
          · right
            have hz_t := not_mem_mul_word hzw2 (not_mem_mul_word hzm2 hzv)
            have hz_res := not_mem_mul_word hzk hz_t
            rw [show k * w₂ * m₂ * v = k * (w₂ * (m₂ * v)) by simp [mul_assoc]]
            refine ⟨hz_res, ?_⟩
            rw [← tagZ_of_not_mem hz_res, tagZ_mul, tagZ_of_not_mem hzk, tagZ_of_not_mem hz_t,
              isOneMon_mul, isOneMon_mul, isOneMon_ann, ← Bool.and_assoc]
            exact laDerives_rule
              (LARule.exAt0Top i (eTag (isOneMon k)) (isOneMon w₂) (isOneMon m₂) S rR X c hax')
              (ms := ![k, w₂, m₂, v]) (fun j => by fin_cases j <;> assumption)
  | subExists lhs role =>
    have hXsub : optConceptNames lhs ⊆ conceptsOf T A₀ B₀ := by
      have h := hCsub; rw [hax] at h; exact h
    have hrR : role ∈ rolesOf T := (hax ▸ hRsub) (by simp)
    let X := liftOptConcept lhs hXsub; let rR : rolesOf T := ⟨role, hrR⟩
    have hXeq := optSubToConcept_liftOptConcept lhs hXsub
    have hax' : T[i].1 = .subExists (optSubToConcept X) rR.val := by rw [hax, hXeq]
    rw [NormAxiom.toAxiom_subExists, I.satisfies_gci_iff]
    intro d n hd; rw [← hXeq] at hd; rw [I.evalRhs_existsSome_iff]
    refine ⟨some (rR, n * v), ?_⟩
    have hrefl : LADerives T A₀ B₀ (.roleSub true rR rR) 1 :=
      laDerives_exit (w := []) (by simp [elhrWTALA, laExit]; rfl)
    cases d with
    | none =>
      dsimp only [I, laCanonicalInterp, id_eq]; rw [dite_eq_left hrR]
      refine ⟨1, (mul_one _).symm, hrefl, ?_⟩
      rw [tagZ_mul, htv, stripZ_mul, hsv]
      exact laDerives_rule2 (LARule.subExAt0 i (tagZ z n) X rR hax')
        (laCanonical_eval_root X n hd) hax_i
    | some p =>
      rcases p with ⟨S₀, k₀⟩; dsimp only [I, laCanonicalInterp, id_eq]; rw [dite_eq_left hrR]
      refine ⟨1, (mul_one _).symm, hrefl, ?_⟩
      rcases laCanonical_eval_node S₀ k₀ X n hd with ⟨w, habs, hw⟩ | ⟨hzn, hw⟩
      · left
        refine ⟨w * v, fun r' => by rw [← mul_assoc, habs r', mul_assoc, mul_assoc], ?_⟩
        rw [isOneMon_mul, isOneMon_ann]
        exact laDerives_rule2 (LARule.subExRan i (isOneMon w) S₀ X rR hax') hw hax_i
      · right; have hznv := not_mem_mul_word hzn hzv
        refine ⟨hznv, ?_⟩
        rw [← tagZ_of_not_mem hznv, tagZ_mul, tagZ_of_not_mem hzn, htv]
        exact laDerives_rule2 (LARule.subExAt0 i (eTag (isOneMon n)) X rR hax') hw hax_i
  | roleSub r s =>
    have hrR : r ∈ rolesOf T := (hax ▸ hRsub) (by simp)
    have hsR : s ∈ rolesOf T := (hax ▸ hRsub) (by simp)
    let rR : rolesOf T := ⟨r, hrR⟩; let sR : rolesOf T := ⟨s, hsR⟩
    rw [NormAxiom.toAxiom_roleSub, I.satisfies_ri_iff]
    intro d e n hde
    cases e with
    | none =>
      dsimp only [I, laCanonicalInterp, id_eq] at hde; rw [dite_eq_left hrR] at hde
      cases d <;> exact hde.elim
    | some q =>
      rcases q with ⟨S, k⟩
      cases d with
      | none =>
        dsimp only [I, laCanonicalInterp, id_eq] at hde ⊢
        rw [dite_eq_left hrR] at hde; rw [dite_eq_left hsR]
        rcases hde with ⟨w₂, rfl, hSr, hcond⟩
        refine ⟨w₂ * v, mul_assoc k w₂ v, ?_, hcond⟩
        rw [isOneMon_mul, isOneMon_ann]
        exact laDerives_rule2 (LARule.roleStep i (isOneMon w₂) S rR sR hax) hSr hax_i
      | some p =>
        rcases p with ⟨S₀, k₀⟩; dsimp only [I, laCanonicalInterp, id_eq] at hde ⊢
        rw [dite_eq_left hrR] at hde; rw [dite_eq_left hsR]
        rcases hde with ⟨w₂, rfl, hSr, hcond⟩
        refine ⟨w₂ * v, mul_assoc k w₂ v, ?_, hcond⟩
        rw [isOneMon_mul, isOneMon_ann]
        exact laDerives_rule2 (LARule.roleStep i (isOneMon w₂) S rR sR hax) hSr hax_i
  | ranSub r a =>
    have hrR : r ∈ rolesOf T := (hax ▸ hRsub) (by simp)
    have haC : a ∈ conceptsOf T A₀ B₀ := (hax ▸ hCsub) (by simp)
    let rR : rolesOf T := ⟨r, hrR⟩; let aC : conceptsOf T A₀ B₀ := ⟨a, haC⟩
    rw [NormAxiom.toAxiom_ranSub, I.satisfies_rr_iff]
    intro e n he; rcases (I.evalRan_iff _ _ _).mp he with ⟨d, hde⟩
    cases e with
    | none =>
      dsimp only [I, laCanonicalInterp, id_eq] at hde; rw [dite_eq_left hrR] at hde
      cases d <;> exact hde.elim
    | some q =>
      rcases q with ⟨S, k⟩
      have hSr : ∃ w₂, n = k * w₂ ∧ LADerives T A₀ B₀ (.roleSub (isOneMon w₂) S rR) w₂ := by
        cases d with
        | none =>
          dsimp only [I, laCanonicalInterp, id_eq] at hde; rw [dite_eq_left hrR] at hde
          rcases hde with ⟨w₂, rfl, hSr, _⟩; exact ⟨w₂, rfl, hSr⟩
        | some p =>
          rcases p with ⟨S₀, k₀⟩
          dsimp only [I, laCanonicalInterp, id_eq] at hde; rw [dite_eq_left hrR] at hde
          rcases hde with ⟨w₂, rfl, hSr, _⟩; exact ⟨w₂, rfl, hSr⟩
      rcases hSr with ⟨w₂, rfl, hSr⟩
      dsimp only [I, laCanonicalInterp, id_eq]; rw [dite_eq_left haC]
      left
      refine ⟨w₂ * v, fun r' => by
        simpa [one_mul, mul_assoc] using LeftAbsorbMonomial.absorb_middle k r' 1 (w₂ * v), ?_⟩
      rw [isOneMon_mul, isOneMon_ann]
      exact laDerives_rule2 (LARule.ranStep i (isOneMon w₂) S rR aC hax) hSr hax_i

/-- Completeness of `elhrWTALA T A₀ B₀` for `NormEntailsLA`. -/
theorem elhrWTALA_complete (T : NormTBox) (A₀ B₀ : ℕ) (m : LeftAbsorbMonomial)
    (hent : NormEntailsLA T (.gci (.name A₀) (.name B₀)) m) :
    LADerives T A₀ B₀ (laInitState T A₀ B₀) m := by
  let S : Finset ℕ := varsOf T ∪ m.word.toFinset
  let z : ℕ := S.sup id + 1
  have hz_not_S : z ∉ S := fun hmem => by
    have hle : z ≤ S.sup id := Finset.le_sup (f := id) hmem; omega
  have hz_T : z ∉ varsOf T := fun h => hz_not_S (Finset.mem_union_left _ h)
  have hz_m : z ∉ m.word := fun h =>
    hz_not_S (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have hmod : (laCanonicalInterp T A₀ B₀ z).Models Annotation.toLA T.toTBox :=
    laCanonicalInterp_models T A₀ B₀ z hz_T
  have hsat := ((laCanonicalInterp T A₀ B₀ z).satisfies_gci_iff _ _ _).mp
    ((entailsLA_iff _ _ _).mp ((normEntailsLA_iff _ _ _).mp hent)
      (laCanonicalInterp T A₀ B₀ z) hmod)
  have hA0 : (laCanonicalInterp T A₀ B₀ z).evalConcept (.name A₀) none
      ((laCanonicalInterp T A₀ B₀ z).interpMon (LeftAbsorbMonomial.var z)) := by
    refine (AnnotatedInterp.evalConcept_name (laCanonicalInterp T A₀ B₀ z) A₀ none _).mpr ?_
    dsimp only [laCanonicalInterp, id_eq]
    rw [dite_eq_left (mem_conceptsOf_left T A₀ B₀), tagZ_var_self, stripZ_var_self]
    exact laDerives_exit (w := []) (by simp [elhrWTALA, laExit]; rfl)
  have hB0 := ((laCanonicalInterp T A₀ B₀ z).evalRhs_name _ _ _).mp
    (hsat none (LeftAbsorbMonomial.var z) hA0)
  dsimp only [laCanonicalInterp, id_eq] at hB0
  rw [dite_eq_left (mem_conceptsOf_right T A₀ B₀)] at hB0
  have htag : tagZ z (LeftAbsorbMonomial.var z * m) = .lead := by
    rw [tagZ_mul, tagZ_var_self]; cases tagZ z m <;> rfl
  have hstrip : stripZ z (LeftAbsorbMonomial.var z * m) = m := by
    rw [stripZ_mul, stripZ_var_self, one_mul, stripZ_eq_self_of_not_mem hz_m]
  rwa [htag, hstrip] at hB0

/-! ### Exact Automaton and ARA Characterization for Non-Commutative $\mathcal{ELH}^r$ -/

/-- Exact WTA characterization of non-commutative left-absorbing $\mathcal{ELH}^r$ provenance:
a run of `elhrWTALA T A₀ B₀` derives a word with left-absorbing representative `m` iff
`T ⊨_LA (A₀ ⊑ B₀, m)`. -/
theorem thm_aut_prov_LA (T : NormTBox) (A₀ B₀ : ℕ) (m : LeftAbsorbMonomial) :
    (∃ ρ : KRun (LAState T A₀ B₀) 4,
      ρ.root = laInitState T A₀ B₀ ∧
      ∃ w ∈ (elhrWTALA T A₀ B₀).runWeight ρ, leftAbsorbRep w = m) ↔
    NormEntailsLA T (.gci (.name A₀) (.name B₀)) m := by
  constructor
  · rintro ⟨ρ, hroot, w, hw, rfl⟩
    rw [normEntailsLA_iff, entailsLA_iff]
    intro I hI
    rw [I.satisfies_gci_iff]
    intro d n hdn
    have hseed : I.concept A₀ d (I.interpMon n) := (I.evalConcept_name _ _ _).mp hdn
    have hsound := elhrWTALA_run_sound hI hseed ρ hw
    rw [hroot] at hsound
    exact (I.evalRhs_name _ _ _).mpr ((I.evalConcept_name _ _ _).mp hsound)
  · intro hent
    obtain ⟨w, hw, hrep⟩ := elhrWTALA_complete T A₀ B₀ m hent
    obtain ⟨ρ, hroot, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
    exact ⟨ρ, hroot, w, hrun, hrep⟩

/-- Decidable indicator of internal (transition-head) states of `LAState T A₀ B₀`. -/
@[expose] def isInternalLAState {T : NormTBox} {A₀ B₀ : ℕ} : LAState T A₀ B₀ → Bool
  | .box | .ax _ => false
  | _ => true

/-- Set of internal states of `elhrWTALA T A₀ B₀`. -/
def laInternalStates (T : NormTBox) (A₀ B₀ : ℕ) : Finset (LAState T A₀ B₀) :=
  Finset.univ.filter fun q => isInternalLAState q = true

private theorem laInternalStates_mem {T : NormTBox} {A₀ B₀ : ℕ}
    {q : LAState T A₀ B₀} {cs : Fin 4 → LAState T A₀ B₀}
    (h : [] ∈ (elhrWTALA T A₀ B₀).trans q cs) :
    q ∈ laInternalStates T A₀ B₀ := by
  rw [laInternalStates, Finset.mem_filter]
  cases h.2 <;> exact ⟨Finset.mem_univ _, rfl⟩

/-- Iteration bound `N = |Q_int| * (|varsOf T| + 1)` reaching exact `LeftAbsorbEquiv` fixpoint
($O(|T|^3)$). -/
@[expose] def laFixpointBound (T : NormTBox) (A₀ B₀ : ℕ) : ℕ :=
  (laInternalStates T A₀ B₀).card * ((varsOf T).card + 1)

theorem laFixpointBound_le (T : NormTBox) (A₀ B₀ : ℕ) :
    laFixpointBound T A₀ B₀ ≤ 30 * (T.length + 1) ^ 3 := by
  have hQ : (laInternalStates T A₀ B₀).card ≤ Fintype.card (LAState T A₀ B₀) :=
    Finset.card_le_univ _
  have hcard := card_laState_le T A₀ B₀
  have hV := card_varsOf_le T
  have h1 : (laInternalStates T A₀ B₀).card ≤ 30 * (T.length + 1) ^ 2 := hQ.trans hcard
  have h2 := Nat.mul_le_mul h1 (Nat.add_le_add_right hV 1)
  simpa [laFixpointBound, pow_succ, mul_assoc] using h2

/-- Polynomial-size layered ARA representing all left-absorbing provenance monomials for
`A₀ ⊑ B₀`. -/
@[expose] noncomputable def elhrARALA (T : NormTBox) (A₀ B₀ : ℕ) :
    ARA ℕ (LayerIdx (LAState T A₀ B₀) (laFixpointBound T A₀ B₀)) :=
  (elhrWTALA T A₀ B₀).toARA (laFixpointBound T A₀ B₀) (laInitState T A₀ B₀)

/-- Exact ARA characterization of non-commutative left-absorbing $\mathcal{ELH}^r$ provenance
(Section 5 analogue of Theorem 3). -/
theorem thm_ARAcorrect_LA (T : NormTBox) (A₀ B₀ : ℕ) (m : LeftAbsorbMonomial) :
    NormEntailsLA T (.gci (.name A₀) (.name B₀)) m ↔
      ∃ w ∈ (elhrARALA T A₀ B₀).language, leftAbsorbRep w = m := by
  have hlang : (elhrARALA T A₀ B₀).language =
      (elhrWTALA T A₀ B₀).wtIter (laFixpointBound T A₀ B₀) (laInitState T A₀ B₀) :=
    (elhrWTALA T A₀ B₀).toARA_language
      (elhrWTALA_trans_eps T A₀ B₀)
      (elhrWTALA_exit_len T A₀ B₀)
      (laFixpointBound T A₀ B₀) (laInitState T A₀ B₀)
  have heq := (leftAbsorbEquiv_iff.mp
    ((elhrWTALA T A₀ B₀).wtIter_leftAbsorbEquiv_stateWeight (by omega)
      (laInternalStates T A₀ B₀) (varsOf T)
      (elhrWTALA_trans_eps T A₀ B₀)
      (fun _ _ h => laInternalStates_mem h)
      (elhrWTALA_exit_vars T A₀ B₀)
      (laInitState T A₀ B₀))) m
  rw [hlang, laFixpointBound, heq, ← thm_aut_prov_LA T A₀ B₀ m]
  constructor
  · rintro ⟨ρ, hroot, w, hw, hrep⟩
    exact ⟨w, (WTA.mem_stateWeight_iff _).mpr ⟨ρ, hroot, hw⟩, hrep⟩
  · rintro ⟨w, hw, hrep⟩
    obtain ⟨ρ, hroot, hrun⟩ := (WTA.mem_stateWeight_iff _).mp hw
    exact ⟨ρ, hroot, w, hrun, hrep⟩

/-- Explicit polynomial size bound on `elhrARALA T A₀ B₀` in `T.length`. -/
theorem elhrARALA_size_poly (T : NormTBox) (A₀ B₀ : ℕ) :
    (elhrARALA T A₀ B₀).size ≤
      (30 * (T.length + 1) ^ 3 * (30 * (T.length + 1) ^ 2) + 1) *
      (2 + (30 * (T.length + 1) ^ 2) ^ 4 * 5) := by
  have h1 := (elhrWTALA T A₀ B₀).toARA_size_le (laFixpointBound T A₀ B₀) (laInitState T A₀ B₀)
  have hQ := card_laState_le T A₀ B₀
  have hN := laFixpointBound_le T A₀ B₀
  have hmul1 : laFixpointBound T A₀ B₀ * Fintype.card (LAState T A₀ B₀) + 1 ≤
      30 * (T.length + 1) ^ 3 * (30 * (T.length + 1) ^ 2) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul hN hQ) 1
  have hmul2 : 2 + Fintype.card (LAState T A₀ B₀) ^ 4 * 5 ≤
      2 + (30 * (T.length + 1) ^ 2) ^ 4 * 5 :=
    Nat.add_le_add_left (Nat.mul_le_mul_right 5 (Nat.pow_le_pow_left hQ 4)) 2
  exact h1.trans (Nat.mul_le_mul hmul1 hmul2)

end Papers.arxiv_2108_12774
