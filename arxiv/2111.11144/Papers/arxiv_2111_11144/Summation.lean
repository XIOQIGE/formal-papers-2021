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

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2111_11144.Defs

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Summation Operator and Head Normal Forms

This module formalizes Section 4 of Allan van Hulst, *A Complete Axiom System for 1-Free Kleene
Star Expressions under Bisimilarity: An Elementary Proof* (`arXiv:2111.11144`).

## Main definitions

- `summand`: converts a transition pair `(a, u) ∈ A × V` into `a` (if `u = √`) or `a · p`
  (if `u = emb p`).
- `sigma`: finite summation `σ(N)` over a finite set `N : Finset (A × Value A)`, canonical up to
  axiomatic equality `Ax`.

## Main results

- `step_sigma_iff`: `σ(N) -(a)-> u ↔ (a, u) ∈ N`.
- `summation` (`lem:summation`): every term `p ∈ T` is axiomatically equal to `σ(N)` for the
  finite set `N` of its outgoing transitions.
- `next_ax` (`lem:next`): if the outgoing transitions of `p` and `q` match up to `Teq`, then
  `Ax p q`.
-/

public section

namespace Papers.arxiv_2111_11144

universe u

/-- Convert a transition pair `(a, u) ∈ A × V` into the corresponding summand term:
`act a` when `u = √`, and `act a · p` when `u = emb p` (Section 4). -/
@[expose] def summand {A : Type u} (a : A) : Value A → Term A
  | .term => .act a
  | .emb p => .mult (.act a) p

/-- List-level summation operator realizing `σ(l)` recursively as `0 + ...`. -/
@[expose] def sigmaList {A : Type u} : List (A × Value A) → Term A
  | [] => .zero
  | (a, u) :: l => .plus (sigmaList l) (summand a u)

/-- Finite-set summation operator `σ : Finset (A × Value A) → Term A` (Section 4), defined via
`Finset.toList` and invariant under element ordering up to axiomatic equality `Ax`. -/
noncomputable def sigma {A : Type u} (N : Finset (A × Value A)) : Term A :=
  sigmaList N.toList

section SummationAPI

variable {A : Type u}

/-- Transitions from `summand a u`: the unique transition is `-(a)-> u`. -/
theorem step_summand_iff {a b : A} {u v : Value A} :
    Step (.emb (summand b u)) a v ↔ a = b ∧ v = u := by
  cases u with
  | term => exact step_act_iff
  | emb p =>
    rw [summand, step_mult_iff]
    constructor
    · rintro (⟨p', hp', _⟩ | ⟨hp', rfl⟩)
      · cases hp'
      · cases hp'
        exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .inr ⟨.act a, rfl⟩

/-- `Teq u v` implies axiomatic equality of `summand a u` and `summand a v`. -/
theorem ax_summand_of_teq {a : A} {u v : Value A} (h : Teq u v) :
    Ax (summand a u) (summand a v) := by
  cases u <;> cases v
  · exact Ax.refl (.act a)
  · exact False.elim h
  · exact False.elim h
  · exact ax_mult_right (.act a) h

/-- Right multiplication of a summand: `(summand a u) · q = summand a (multV u q)`. -/
theorem ax_summand_mult (a : A) (u : Value A) (q : Term A) :
    Ax (.mult (summand a u) q) (summand a (multV u q)) := by
  cases u with
  | term => exact Ax.refl (.mult (.act a) q)
  | emb p => exact Ax.B5 (.act a) p q

/-- Transitions from `sigmaList l` correspond exactly to membership in `l`. -/
private theorem step_sigmaList_iff {l : List (A × Value A)} {a : A} {u : Value A} :
    Step (.emb (sigmaList l)) a u ↔ (a, u) ∈ l := by
  induction l with
  | nil => simp [sigmaList]
  | cons hd tl ih =>
    rcases hd with ⟨b, v⟩
    simp only [sigmaList, step_plus_iff, ih, step_summand_iff, List.mem_cons, Prod.mk.injEq]
    tauto

/-- Absorbing a single summand whose transition pair is matched in `l` up to `Teq`. -/
private theorem ax_sigmaList_absorb_elem {l : List (A × Value A)} {a : A} {u : Value A}
    (h : ∃ v, (a, v) ∈ l ∧ Teq u v) :
    Ax (sigmaList l) (.plus (sigmaList l) (summand a u)) := by
  obtain ⟨v, hv, huv⟩ := h
  induction l with
  | nil => simp at hv
  | cons hd tl ih =>
    rcases hd with ⟨b, w⟩
    simp only [List.mem_cons, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩ | htl
    · have h1 : Ax (sigmaList ((a, v) :: tl))
          (.plus (sigmaList ((a, v) :: tl)) (summand a v)) :=
        Ax.symm (ax_plus_absorb_right (sigmaList tl) (summand a v))
      exact h1.trans (ax_plus_right _ (Ax.symm (ax_summand_of_teq huv)))
    · have ih' := ih htl
      have h1 : Ax (.plus (sigmaList tl) (summand b w))
          (.plus (.plus (sigmaList tl) (summand a u)) (summand b w)) :=
        ax_plus_left (summand b w) ih'
      have h2 : Ax (.plus (.plus (sigmaList tl) (summand a u)) (summand b w))
          (.plus (.plus (sigmaList tl) (summand b w)) (summand a u)) :=
        (Ax.B2 _ _ _).trans <|
          (ax_plus_right _ (Ax.B1 _ _)).trans (Ax.symm (Ax.B2 _ _ _))
      exact h1.trans h2

/-- If every element of `l₂` is matched up to `Teq` by some element of `l₁`, then
`sigmaList l₁ = sigmaList l₁ + sigmaList l₂`. -/
private theorem ax_sigmaList_absorb {l₁ l₂ : List (A × Value A)}
    (h : ∀ a u, (a, u) ∈ l₂ → ∃ v, (a, v) ∈ l₁ ∧ Teq u v) :
    Ax (sigmaList l₁) (.plus (sigmaList l₁) (sigmaList l₂)) := by
  induction l₂ with
  | nil => exact Ax.symm (Ax.B6 _)
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩
    have htl : Ax (sigmaList l₁) (.plus (sigmaList l₁) (sigmaList tl)) :=
      ih fun b v hv => h b v (List.mem_cons_of_mem _ hv)
    have hhd : Ax (sigmaList l₁) (.plus (sigmaList l₁) (summand a u)) :=
      ax_sigmaList_absorb_elem (h a u List.mem_cons_self)
    have h1 : Ax (.plus (sigmaList l₁) (sigmaList tl))
        (.plus (.plus (sigmaList l₁) (summand a u)) (sigmaList tl)) :=
      ax_plus_left (sigmaList tl) hhd
    have h2 : Ax (.plus (.plus (sigmaList l₁) (summand a u)) (sigmaList tl))
        (.plus (sigmaList l₁) (.plus (sigmaList tl) (summand a u))) :=
      (Ax.B2 _ _ _).trans (ax_plus_right _ (Ax.B1 _ _))
    exact htl.trans (h1.trans h2)

/-- List concatenation translates to `+` under `sigmaList`. -/
private theorem ax_sigmaList_append (l₁ l₂ : List (A × Value A)) :
    Ax (sigmaList (l₁ ++ l₂)) (.plus (sigmaList l₁) (sigmaList l₂)) := by
  induction l₁ with
  | nil => exact Ax.symm (ax_zero_plus _)
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩
    have h1 : Ax (sigmaList ((a, u) :: tl ++ l₂))
        (.plus (.plus (sigmaList tl) (sigmaList l₂)) (summand a u)) :=
      ax_plus_left (summand a u) ih
    have h2 : Ax (.plus (.plus (sigmaList tl) (sigmaList l₂)) (summand a u))
        (.plus (.plus (sigmaList tl) (summand a u)) (sigmaList l₂)) :=
      (Ax.B2 _ _ _).trans <|
        (ax_plus_right _ (Ax.B1 _ _)).trans (Ax.symm (Ax.B2 _ _ _))
    exact h1.trans h2

/-- Right multiplication distributes into `sigmaList` via `multV`. -/
private theorem ax_sigmaList_mult (l : List (A × Value A)) (q : Term A) :
    Ax (.mult (sigmaList l) q) (sigmaList (l.map fun x ↦ (x.1, multV x.2 q))) := by
  induction l with
  | nil => exact Ax.B7 q
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩
    exact (Ax.B4 _ _ _).trans (Ax.comp_plus ih (ax_summand_mult a u q))

/-- `σ(∅) = 0`. -/
@[simp]
theorem sigma_empty : sigma (∅ : Finset (A × Value A)) = .zero := by
  simp [sigma, sigmaList]

/-- Transitions of `σ(N)` are exactly the pairs in `N`. -/
theorem step_sigma_iff {N : Finset (A × Value A)} {a : A} {u : Value A} :
    Step (.emb (sigma N)) a u ↔ (a, u) ∈ N := by
  rw [sigma, step_sigmaList_iff, Finset.mem_toList]

/-- Transitions of `σ(N) · r` are the `multV`-images of pairs in `N`. -/
theorem step_sigma_mult_iff {N : Finset (A × Value A)} {r : Term A} {a : A} {v : Value A} :
    Step (.emb (.mult (sigma N) r)) a v ↔ ∃ u, (a, u) ∈ N ∧ v = multV u r := by
  rw [step_mult_iff_multV]
  simp only [step_sigma_iff]

/-- If every element of `N` is matched up to `Teq` in `M`, then `σ(M) = σ(M) + σ(N)`. -/
theorem ax_sigma_absorb {M N : Finset (A × Value A)}
    (h : ∀ a u, (a, u) ∈ N → ∃ v, (a, v) ∈ M ∧ Teq u v) :
    Ax (sigma M) (.plus (sigma M) (sigma N)) := by
  apply ax_sigmaList_absorb
  intro a u hu
  rw [Finset.mem_toList] at hu
  obtain ⟨v, hv, huv⟩ := h a u hu
  exact ⟨v, Finset.mem_toList.mpr hv, huv⟩

/-- If `M` and `N` have matching transitions up to `Teq`, then `σ(M) = σ(N)`. -/
theorem ax_sigma_of_teq {M N : Finset (A × Value A)}
    (h₁ : ∀ a u, (a, u) ∈ M → ∃ v, (a, v) ∈ N ∧ Teq u v)
    (h₂ : ∀ a v, (a, v) ∈ N → ∃ u, (a, u) ∈ M ∧ Teq u v) :
    Ax (sigma M) (sigma N) := by
  have hm : Ax (sigma M) (.plus (sigma M) (sigma N)) :=
    ax_sigma_absorb fun a v hv => by
      obtain ⟨u, hu, huv⟩ := h₂ a v hv
      exact ⟨u, hu, huv.symm⟩
  have hn : Ax (sigma N) (.plus (sigma N) (sigma M)) :=
    ax_sigma_absorb h₁
  exact hm.trans ((Ax.B1 _ _).trans (Ax.symm hn))

/-- `σ` respects set union: if `K` has the union of memberships of `M` and `N`, then
`σ(K) = σ(M) + σ(N)`. -/
theorem ax_sigma_union_of_mem_iff {K M N : Finset (A × Value A)}
    (h : ∀ x, x ∈ K ↔ x ∈ M ∨ x ∈ N) :
    Ax (sigma K) (.plus (sigma M) (sigma N)) := by
  have h1 : Ax (sigma K) (sigmaList (M.toList ++ N.toList)) := by
    have hab₁ : Ax (sigmaList K.toList)
        (.plus (sigmaList K.toList) (sigmaList (M.toList ++ N.toList))) := by
      apply ax_sigmaList_absorb
      intro a u hu
      simp only [List.mem_append, Finset.mem_toList] at hu
      exact ⟨u, Finset.mem_toList.mpr ((h (a, u)).mpr hu), Teq.refl u⟩
    have hab₂ : Ax (sigmaList (M.toList ++ N.toList))
        (.plus (sigmaList (M.toList ++ N.toList)) (sigmaList K.toList)) := by
      apply ax_sigmaList_absorb
      intro a u hu
      rw [Finset.mem_toList] at hu
      have hmn := (h (a, u)).mp hu
      exact ⟨u, by simp only [List.mem_append, Finset.mem_toList]; exact hmn, Teq.refl u⟩
    exact hab₁.trans ((Ax.B1 _ _).trans (Ax.symm hab₂))
  exact h1.trans (ax_sigmaList_append M.toList N.toList)

/-- `σ(M ∪ N) = σ(M) + σ(N)` (for decidable equality on `A`). -/
theorem ax_sigma_union [DecidableEq A] (M N : Finset (A × Value A)) :
    Ax (sigma (M ∪ N)) (.plus (sigma M) (sigma N)) :=
  ax_sigma_union_of_mem_iff fun _ => Finset.mem_union

/-- Right multiplication distributes into `σ(N)`:
if `K` is the image of `N` under `(a, u) ↦ (a, multV u q)`, then `σ(N) · q = σ(K)`. -/
theorem ax_sigma_mult_of_mem_iff {N K : Finset (A × Value A)} {q : Term A}
    (h : ∀ a v, (a, v) ∈ K ↔ ∃ u, (a, u) ∈ N ∧ v = multV u q) :
    Ax (.mult (sigma N) q) (sigma K) := by
  have h1 : Ax (.mult (sigma N) q) (sigmaList (N.toList.map fun x ↦ (x.1, multV x.2 q))) :=
    ax_sigmaList_mult N.toList q
  let l := N.toList.map fun x ↦ (x.1, multV x.2 q)
  have hmem : ∀ a v, (a, v) ∈ l ↔ (a, v) ∈ K.toList := by
    intro a v
    rw [Finset.mem_toList, h a v]
    simp only [l, List.mem_map, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a', u, hu, rfl, rfl⟩
      exact ⟨u, Finset.mem_toList.mp hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨a, u, Finset.mem_toList.mpr hu, rfl, rfl⟩
  have hab₁ : Ax (sigmaList l) (.plus (sigmaList l) (sigmaList K.toList)) := by
    apply ax_sigmaList_absorb
    intro a v hv
    exact ⟨v, (hmem a v).mpr hv, Teq.refl v⟩
  have hab₂ : Ax (sigmaList K.toList) (.plus (sigmaList K.toList) (sigmaList l)) := by
    apply ax_sigmaList_absorb
    intro a v hv
    exact ⟨v, (hmem a v).mp hv, Teq.refl v⟩
  exact h1.trans (hab₁.trans ((Ax.B1 _ _).trans (Ax.symm hab₂)))

/-- Lemma 4 (`lem:summation`, Section 4): every process term `p ∈ T` admits a finite set
`N : Finset (A × Value A)` such that `p = σ(N)` and `p -(a)-> u ↔ (a, u) ∈ N`. -/
theorem summation (p : Term A) :
    ∃ N : Finset (A × Value A), Ax p (sigma N) ∧ ∀ a u, Step (.emb p) a u ↔ (a, u) ∈ N := by
  classical
  induction p with
  | zero =>
    refine ⟨∅, ?_, ?_⟩
    · simp only [sigma_empty]
      exact Ax.refl .zero
    · intro a u
      simp
  | act b =>
    refine ⟨{(b, .term)}, ?_, ?_⟩
    · have h1 : Ax (sigma {(b, .term)}) (.plus .zero (.act b)) := by
        have hmem : ∀ a u, (a, u) ∈ ({(b, Value.term)} : Finset (A × Value A)) ↔
            (a, u) ∈ [(b, Value.term)] := by
          intro a u
          simp
        have hab₁ : Ax (sigma {(b, .term)})
            (.plus (sigma {(b, .term)}) (sigmaList [(b, .term)])) := by
          apply ax_sigmaList_absorb
          intro a u hu
          exact ⟨u, Finset.mem_toList.mpr ((hmem a u).mpr hu), Teq.refl u⟩
        have hab₂ : Ax (sigmaList [(b, .term)])
            (.plus (sigmaList [(b, .term)]) (sigma {(b, .term)})) := by
          apply ax_sigmaList_absorb
          intro a u hu
          exact ⟨u, (hmem a u).mp (Finset.mem_toList.mp hu), Teq.refl u⟩
        exact hab₁.trans ((Ax.B1 _ _).trans (Ax.symm hab₂))
      exact (Ax.symm (ax_zero_plus (.act b))).trans (Ax.symm h1)
    · intro a u
      simp [step_act_iff]
  | plus p₁ p₂ ih₁ ih₂ =>
    obtain ⟨N₁, hp₁, hs₁⟩ := ih₁
    obtain ⟨N₂, hp₂, hs₂⟩ := ih₂
    refine ⟨N₁ ∪ N₂, ?_, ?_⟩
    · exact (Ax.comp_plus hp₁ hp₂).trans (Ax.symm (ax_sigma_union N₁ N₂))
    · intro a u
      rw [step_plus_iff, Finset.mem_union, hs₁, hs₂]
  | mult p₁ p₂ ih₁ _ =>
    obtain ⟨N₁, hp₁, hs₁⟩ := ih₁
    let K : Finset (A × Value A) := N₁.image fun x ↦ (x.1, multV x.2 p₂)
    have hK : ∀ a v, (a, v) ∈ K ↔ ∃ u, (a, u) ∈ N₁ ∧ v = multV u p₂ := by
      intro a v
      simp only [K, Finset.mem_image, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a', u, hu, rfl, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨a, u, hu, rfl, rfl⟩
    refine ⟨K, ?_, ?_⟩
    · exact (ax_mult_left p₂ hp₁).trans (ax_sigma_mult_of_mem_iff hK)
    · intro a v
      rw [step_mult_iff_multV, hK]
      simp only [hs₁]
  | star p₁ p₂ ih₁ ih₂ =>
    obtain ⟨N₁, hp₁, hs₁⟩ := ih₁
    obtain ⟨N₂, hp₂, hs₂⟩ := ih₂
    let K₁ : Finset (A × Value A) := N₁.image fun x ↦ (x.1, multV x.2 (.star p₁ p₂))
    have hK₁ : ∀ a v, (a, v) ∈ K₁ ↔ ∃ u, (a, u) ∈ N₁ ∧ v = multV u (.star p₁ p₂) := by
      intro a v
      simp only [K₁, Finset.mem_image, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a', u, hu, rfl, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨a, u, hu, rfl, rfl⟩
    refine ⟨K₁ ∪ N₂, ?_, ?_⟩
    · have h1 : Ax (.star p₁ p₂) (.plus (.mult (sigma N₁) (.star p₁ p₂)) (sigma N₂)) :=
        (Ax.symm (Ax.BKS1 p₁ p₂)).trans (Ax.comp_plus (ax_mult_left (.star p₁ p₂) hp₁) hp₂)
      have h2 : Ax (.plus (.mult (sigma N₁) (.star p₁ p₂)) (sigma N₂))
          (.plus (sigma K₁) (sigma N₂)) :=
        ax_plus_left (sigma N₂) (ax_sigma_mult_of_mem_iff hK₁)
      exact h1.trans (h2.trans (Ax.symm (ax_sigma_union K₁ N₂)))
    · intro a v
      rw [step_star_iff_multV, Finset.mem_union, hK₁, hs₂]
      simp only [hs₁]

/-- Lemma 5 (`lem:next`, Section 4): if every transition of `p` is matched by a `Teq`-related
transition of `q` and vice versa, then `Ax p q`. -/
theorem next_ax {p q : Term A}
    (hfwd : ∀ a p', Step (.emb p) a p' → ∃ q', Step (.emb q) a q' ∧ Teq p' q')
    (hbwd : ∀ a q', Step (.emb q) a q' → ∃ p', Step (.emb p) a p' ∧ Teq p' q') :
    Ax p q := by
  obtain ⟨M, hpM, hsM⟩ := summation p
  obtain ⟨N, hqN, hsN⟩ := summation q
  have hMN : Ax (sigma M) (sigma N) := by
    apply ax_sigma_of_teq
    · intro a u hu
      obtain ⟨v, hv, huv⟩ := hfwd a u ((hsM a u).mpr hu)
      exact ⟨v, (hsN a v).mp hv, huv⟩
    · intro a v hv
      obtain ⟨u, hu, huv⟩ := hbwd a v ((hsN a v).mpr hv)
      exact ⟨u, (hsM a u).mp hu, huv⟩
  exact hpM.trans (hMN.trans (Ax.symm hqN))

end SummationAPI

end Papers.arxiv_2111_11144

end
