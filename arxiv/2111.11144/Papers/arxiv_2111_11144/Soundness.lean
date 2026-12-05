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

public import Papers.arxiv_2111_11144.Defs

/-!
# Soundness of the 1-Free Kleene Star Axiom System

This module proves soundness of the Grabmayer–Fokkink axiom system (`B1`–`B7`, `BKS1`, `BKS2`,
`RSP`) with respect to bisimilarity, corresponding to Section 3 of Allan van Hulst, *A Complete
Axiom System for 1-Free Kleene Star Expressions under Bisimilarity: An Elementary Proof*
(`arXiv:2111.11144`).

## Main results

- `bisim_next` (`lem:bisim_next`): one-step bisimilarity introduction principle for terms.
- `bisim_plus`, `bisim_mult`, `bisim_star`: bisimilarity is a congruence for `+`, `·`, `*`.
- `rsp_sound` (`lem:rsp_sound`): soundness of the recursive specification principle `RSP`.
- `soundness` (`lem:soundness`): axiomatic equality `Ax p q` implies bisimilarity `Bisim p q`.
-/

public section

namespace Papers.arxiv_2111_11144

universe u

section Soundness

variable {A : Type u}

/-- Lemma 1 (`lem:bisim_next`, Section 3): if every transition of `p` is matched by a bisimilar
transition of `q` and vice versa, then `p` and `q` are bisimilar. -/
theorem bisim_next {p q : Term A}
    (hfwd : ∀ a p', Step (.emb p) a p' → ∃ q', Step (.emb q) a q' ∧ Bisim p' q')
    (hbwd : ∀ a q', Step (.emb q) a q' → ∃ p', Step (.emb p) a p' ∧ Bisim p' q') :
    Bisim (.emb p) (.emb q) := by
  refine Bisim.of_rel_up_to (R := fun x y ↦ x = .emb p ∧ y = .emb q) ⟨rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨by simp, ?_, ?_⟩
  · intro a x' hx'
    obtain ⟨y', hy', hbis⟩ := hfwd a x' hx'
    exact ⟨y', hy', .inr hbis⟩
  · intro a y' hy'
    obtain ⟨x', hx', hbis⟩ := hbwd a y' hy'
    exact ⟨x', hx', .inr hbis⟩

/-- Congruence of bisimilarity for non-deterministic choice `+`. -/
theorem bisim_plus {w x y z : Term A}
    (h₁ : Bisim (.emb w) (.emb y)) (h₂ : Bisim (.emb x) (.emb z)) :
    Bisim (.emb (.plus w x)) (.emb (.plus y z)) := by
  apply bisim_next
  · intro a u hu
    cases hu with
    | plus_left hw =>
      obtain ⟨v, hv, hbis⟩ := h₁.follow_fst hw
      exact ⟨v, .plus_left hv, hbis⟩
    | plus_right hx =>
      obtain ⟨v, hv, hbis⟩ := h₂.follow_fst hx
      exact ⟨v, .plus_right hv, hbis⟩
  · intro a v hv
    cases hv with
    | plus_left hy =>
      obtain ⟨u, hu, hbis⟩ := h₁.follow_snd hy
      exact ⟨u, .plus_left hu, hbis⟩
    | plus_right hz =>
      obtain ⟨u, hu, hbis⟩ := h₂.follow_snd hz
      exact ⟨u, .plus_right hu, hbis⟩

/-- Congruence of bisimilarity for sequential composition `·`. -/
theorem bisim_mult {w x y z : Term A}
    (h₁ : Bisim (.emb w) (.emb y)) (h₂ : Bisim (.emb x) (.emb z)) :
    Bisim (.emb (.mult w x)) (.emb (.mult y z)) := by
  let R : Value A → Value A → Prop := fun u v ↦
    ∃ w' y' : Term A, u = .emb (.mult w' x) ∧ v = .emb (.mult y' z) ∧
      Bisim (.emb w') (.emb y')
  refine Bisim.of_rel_up_to (R := R) ⟨w, y, rfl, rfl, h₁⟩ ?_
  rintro _ _ ⟨w', y', rfl, rfl, hwy⟩
  refine ⟨by simp, ?_, ?_⟩
  · intro a u' hu'
    cases hu' with
    | mult_left hw' =>
      obtain ⟨v', hv', hbis⟩ := hwy.follow_fst hw'
      obtain ⟨y'', rfl⟩ := hbis.eq_emb_of_emb_left
      exact ⟨.emb (.mult y'' z), .mult_left hv', .inl ⟨_, y'', rfl, rfl, hbis⟩⟩
    | mult_term hw' =>
      obtain ⟨v', hv', hbis⟩ := hwy.follow_fst hw'
      have hv't : v' = .term := hbis.term_iff.mp rfl
      subst hv't
      exact ⟨.emb z, .mult_term hv', .inr h₂⟩
  · intro a v' hv'
    cases hv' with
    | mult_left hy' =>
      obtain ⟨u', hu', hbis⟩ := hwy.follow_snd hy'
      obtain ⟨w'', rfl⟩ := hbis.eq_emb_of_emb_right
      exact ⟨.emb (.mult w'' x), .mult_left hu', .inl ⟨w'', _, rfl, rfl, hbis⟩⟩
    | mult_term hy' =>
      obtain ⟨u', hu', hbis⟩ := hwy.follow_snd hy'
      have hu't : u' = .term := hbis.term_iff.mpr rfl
      subst hu't
      exact ⟨.emb x, .mult_term hu', .inr h₂⟩

/-- Soundness of `(B1)`: `x + y ↔_b y + x`. -/
theorem bisim_B1 (x y : Term A) : Bisim (.emb (.plus x y)) (.emb (.plus y x)) := by
  apply bisim_next
  · intro a u hu
    cases hu with
    | plus_left h => exact ⟨u, .plus_right h, .refl u⟩
    | plus_right h => exact ⟨u, .plus_left h, .refl u⟩
  · intro a v hv
    cases hv with
    | plus_left h => exact ⟨v, .plus_right h, .refl v⟩
    | plus_right h => exact ⟨v, .plus_left h, .refl v⟩

/-- Soundness of `(B2)`: `(x + y) + z ↔_b x + (y + z)`. -/
theorem bisim_B2 (x y z : Term A) :
    Bisim (.emb (.plus (.plus x y) z)) (.emb (.plus x (.plus y z))) := by
  apply bisim_next
  · intro a u hu
    cases hu with
    | plus_left hxy =>
      cases hxy with
      | plus_left hx => exact ⟨u, .plus_left hx, .refl u⟩
      | plus_right hy => exact ⟨u, .plus_right (.plus_left hy), .refl u⟩
    | plus_right hz => exact ⟨u, .plus_right (.plus_right hz), .refl u⟩
  · intro a v hv
    cases hv with
    | plus_left hx => exact ⟨v, .plus_left (.plus_left hx), .refl v⟩
    | plus_right hyz =>
      cases hyz with
      | plus_left hy => exact ⟨v, .plus_left (.plus_right hy), .refl v⟩
      | plus_right hz => exact ⟨v, .plus_right hz, .refl v⟩

/-- Soundness of `(B3)`: `x + x ↔_b x`. -/
theorem bisim_B3 (x : Term A) : Bisim (.emb (.plus x x)) (.emb x) := by
  apply bisim_next
  · intro a u hu
    cases hu with
    | plus_left h => exact ⟨u, h, .refl u⟩
    | plus_right h => exact ⟨u, h, .refl u⟩
  · intro a v hv
    exact ⟨v, .plus_left hv, .refl v⟩

/-- Soundness of `(B4)`: `(x + y) · z ↔_b x · z + y · z`. -/
theorem bisim_B4 (x y z : Term A) :
    Bisim (.emb (.mult (.plus x y) z)) (.emb (.plus (.mult x z) (.mult y z))) := by
  apply bisim_next
  · intro a u hu
    cases hu with
    | mult_left hxy =>
      cases hxy with
      | plus_left hx => exact ⟨_, .plus_left (.mult_left hx), .refl _⟩
      | plus_right hy => exact ⟨_, .plus_right (.mult_left hy), .refl _⟩
    | mult_term hxy =>
      cases hxy with
      | plus_left hx => exact ⟨_, .plus_left (.mult_term hx), .refl _⟩
      | plus_right hy => exact ⟨_, .plus_right (.mult_term hy), .refl _⟩
  · intro a v hv
    cases hv with
    | plus_left hxz =>
      cases hxz with
      | mult_left hx => exact ⟨_, .mult_left (.plus_left hx), .refl _⟩
      | mult_term hx => exact ⟨_, .mult_term (.plus_left hx), .refl _⟩
    | plus_right hyz =>
      cases hyz with
      | mult_left hy => exact ⟨_, .mult_left (.plus_right hy), .refl _⟩
      | mult_term hy => exact ⟨_, .mult_term (.plus_right hy), .refl _⟩

/-- Soundness of `(B5)`: `(x · y) · z ↔_b x · (y · z)`. -/
theorem bisim_B5 (x y z : Term A) :
    Bisim (.emb (.mult (.mult x y) z)) (.emb (.mult x (.mult y z))) := by
  let R : Value A → Value A → Prop := fun u v ↦
    ∃ x' : Term A, u = .emb (.mult (.mult x' y) z) ∧ v = .emb (.mult x' (.mult y z))
  refine Bisim.of_rel_up_to (R := R) ⟨x, rfl, rfl⟩ ?_
  rintro _ _ ⟨x', rfl, rfl⟩
  refine ⟨by simp, ?_, ?_⟩
  · intro a u' hu'
    cases hu' with
    | mult_left hxy =>
      cases hxy with
      | mult_left hx' =>
        exact ⟨_, .mult_left hx', .inl ⟨_, rfl, rfl⟩⟩
      | mult_term hx' =>
        exact ⟨_, .mult_term hx', .inr (.refl _)⟩
    | mult_term hxy => cases hxy
  · intro a v' hv'
    cases hv' with
    | mult_left hx' =>
      exact ⟨_, .mult_left (.mult_left hx'), .inl ⟨_, rfl, rfl⟩⟩
    | mult_term hx' =>
      exact ⟨_, .mult_left (.mult_term hx'), .inr (.refl _)⟩

/-- Soundness of `(B6)`: `x + 0 ↔_b x`. -/
theorem bisim_B6 (x : Term A) : Bisim (.emb (.plus x .zero)) (.emb x) := by
  apply bisim_next
  · intro a u hu
    cases hu with
    | plus_left h => exact ⟨u, h, .refl u⟩
    | plus_right h => cases h
  · intro a v hv
    exact ⟨v, .plus_left hv, .refl v⟩

/-- Soundness of `(B7)`: `0 · x ↔_b 0`. -/
theorem bisim_B7 (x : Term A) : Bisim (.emb (.mult .zero x)) (.emb .zero) := by
  apply bisim_next
  · intro a u hu
    cases hu with
    | mult_left h => cases h
    | mult_term h => cases h
  · intro a v hv
    cases hv

/-- Soundness of `(BKS1)`: `x · (x * y) + y ↔_b x * y`. -/
theorem bisim_BKS1 (x y : Term A) :
    Bisim (.emb (.plus (.mult x (.star x y)) y)) (.emb (.star x y)) := by
  apply bisim_next
  · intro a u hu
    cases hu with
    | plus_left hxm =>
      cases hxm with
      | mult_left hx => exact ⟨_, .star_left hx, .refl _⟩
      | mult_term hx => exact ⟨_, .star_term hx, .refl _⟩
    | plus_right hy => exact ⟨_, .star_right hy, .refl _⟩
  · intro a v hv
    cases hv with
    | star_left hx => exact ⟨_, .plus_left (.mult_left hx), .refl _⟩
    | star_term hx => exact ⟨_, .plus_left (.mult_term hx), .refl _⟩
    | star_right hy => exact ⟨_, .plus_right hy, .refl _⟩

/-- Lemma 2 (`lem:rsp_sound`, Section 3): if `p ↔_b q · p + r`, then `p ↔_b q * r`. -/
theorem rsp_sound {p q r : Term A}
    (h : Bisim (.emb p) (.emb (.plus (.mult q p) r))) :
    Bisim (.emb p) (.emb (.star q r)) := by
  let R : Value A → Value A → Prop := fun x y ↦
    (∃ p' : Term A, x = .emb p' ∧ y = .emb (.star q r) ∧ Bisim (.emb p') (.emb p)) ∨
    (∃ p' q' : Term A, x = .emb p' ∧ y = .emb (.mult q' (.star q r)) ∧
      Bisim (.emb p') (.emb (.mult q' p)))
  refine Bisim.of_rel_up_to (R := R) (.inl ⟨p, rfl, rfl, .refl _⟩) ?_
  intro x y hxy
  rcases hxy with ⟨p', rfl, rfl, hpp'⟩ | ⟨p', q', rfl, rfl, hpq'⟩
  · have hp' : Bisim (.emb p') (.emb (.plus (.mult q p) r)) := hpp'.trans h
    refine ⟨by simp, ?_, ?_⟩
    · intro a x' hx'
      obtain ⟨w, hw, hbis⟩ := hp'.follow_fst hx'
      cases hw with
      | plus_left hqp =>
        cases hqp with
        | mult_left hq =>
          obtain ⟨p'', rfl⟩ := hbis.eq_emb_of_emb_right
          exact ⟨_, .star_left hq, .inl (.inr ⟨p'', _, rfl, rfl, hbis⟩)⟩
        | mult_term hq =>
          obtain ⟨p'', rfl⟩ := hbis.eq_emb_of_emb_right
          exact ⟨_, .star_term hq, .inl (.inl ⟨p'', rfl, rfl, hbis⟩)⟩
      | plus_right hr =>
        exact ⟨w, .star_right hr, .inr hbis⟩
    · intro a y' hy'
      cases hy' with
      | star_left hq =>
        obtain ⟨x', hx', hbis⟩ := hp'.follow_snd (.plus_left (.mult_left hq))
        obtain ⟨p'', rfl⟩ := hbis.eq_emb_of_emb_right
        exact ⟨.emb p'', hx', .inl (.inr ⟨p'', _, rfl, rfl, hbis⟩)⟩
      | star_term hq =>
        obtain ⟨x', hx', hbis⟩ := hp'.follow_snd (.plus_left (.mult_term hq))
        obtain ⟨p'', rfl⟩ := hbis.eq_emb_of_emb_right
        exact ⟨.emb p'', hx', .inl (.inl ⟨p'', rfl, rfl, hbis⟩)⟩
      | star_right hr =>
        obtain ⟨x', hx', hbis⟩ := hp'.follow_snd (.plus_right hr)
        exact ⟨x', hx', .inr hbis⟩
  · refine ⟨by simp, ?_, ?_⟩
    · intro a x' hx'
      obtain ⟨w, hw, hbis⟩ := hpq'.follow_fst hx'
      cases hw with
      | mult_left hq' =>
        obtain ⟨p'', rfl⟩ := hbis.eq_emb_of_emb_right
        exact ⟨_, .mult_left hq', .inl (.inr ⟨p'', _, rfl, rfl, hbis⟩)⟩
      | mult_term hq' =>
        obtain ⟨p'', rfl⟩ := hbis.eq_emb_of_emb_right
        exact ⟨_, .mult_term hq', .inl (.inl ⟨p'', rfl, rfl, hbis⟩)⟩
    · intro a y' hy'
      cases hy' with
      | mult_left hq' =>
        obtain ⟨x', hx', hbis⟩ := hpq'.follow_snd (.mult_left hq')
        obtain ⟨p'', rfl⟩ := hbis.eq_emb_of_emb_right
        exact ⟨.emb p'', hx', .inl (.inr ⟨p'', _, rfl, rfl, hbis⟩)⟩
      | mult_term hq' =>
        obtain ⟨x', hx', hbis⟩ := hpq'.follow_snd (.mult_term hq')
        obtain ⟨p'', rfl⟩ := hbis.eq_emb_of_emb_right
        exact ⟨.emb p'', hx', .inl (.inl ⟨p'', rfl, rfl, hbis⟩)⟩

/-- Soundness of `(BKS2)`: `(x * y) · z ↔_b x * (y · z)`. -/
theorem bisim_BKS2 (x y z : Term A) :
    Bisim (.emb (.mult (.star x y) z)) (.emb (.star x (.mult y z))) := by
  apply rsp_sound
  have h1 : Bisim (.emb (.mult (.star x y) z))
      (.emb (.mult (.plus (.mult x (.star x y)) y) z)) :=
    bisim_mult (bisim_BKS1 x y).symm (.refl _)
  have h2 : Bisim (.emb (.mult (.plus (.mult x (.star x y)) y) z))
      (.emb (.plus (.mult (.mult x (.star x y)) z) (.mult y z))) :=
    bisim_B4 (.mult x (.star x y)) y z
  have h3 : Bisim (.emb (.plus (.mult (.mult x (.star x y)) z) (.mult y z)))
      (.emb (.plus (.mult x (.mult (.star x y) z)) (.mult y z))) :=
    bisim_plus (bisim_B5 x (.star x y) z) (.refl _)
  exact h1.trans (h2.trans h3)

/-- Congruence of bisimilarity for binary Kleene star `*`. -/
theorem bisim_star {w x y z : Term A}
    (h₁ : Bisim (.emb w) (.emb y)) (h₂ : Bisim (.emb x) (.emb z)) :
    Bisim (.emb (.star w x)) (.emb (.star y z)) := by
  apply rsp_sound
  exact (bisim_BKS1 w x).symm.trans (bisim_plus (bisim_mult h₁ (.refl _)) h₂)

/-- Lemma 3 (`lem:soundness`, Section 3): axiomatic equality `p = q` implies bisimilarity
`p ↔_b q`. -/
theorem soundness {p q : Term A} (h : Ax p q) : Bisim (.emb p) (.emb q) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_plus _ _ ih₁ ih₂ => exact bisim_plus ih₁ ih₂
  | comp_mult _ _ ih₁ ih₂ => exact bisim_mult ih₁ ih₂
  | comp_star _ _ ih₁ ih₂ => exact bisim_star ih₁ ih₂
  | B1 x y => exact bisim_B1 x y
  | B2 x y z => exact bisim_B2 x y z
  | B3 x => exact bisim_B3 x
  | B4 x y z => exact bisim_B4 x y z
  | B5 x y z => exact bisim_B5 x y z
  | B6 x => exact bisim_B6 x
  | B7 x => exact bisim_B7 x
  | BKS1 x y => exact bisim_BKS1 x y
  | BKS2 x y z => exact bisim_BKS2 x y z
  | RSP _ ih => exact rsp_sound ih

/-- Soundness lifted to `Teq`: `Teq u v` implies `Bisim u v`. -/
theorem bisim_of_teq {u v : Value A} (h : Teq u v) : Bisim u v := by
  cases u <;> cases v
  · exact .refl _
  · exact False.elim h
  · exact False.elim h
  · exact soundness h

end Soundness

end Papers.arxiv_2111_11144

end
