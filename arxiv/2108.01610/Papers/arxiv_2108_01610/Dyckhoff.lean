module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovani, Alberto Momigliano,
   "Towards Substructural Property-Based Testing", arXiv:2108.01610,
   https://arxiv.org/abs/2108.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Mathlib.Data.Multiset.Defs
public import Papers.arxiv_2108_01610.FPC
public import Papers.arxiv_2108_01610.Lolli

import Mathlib.Data.Finset.Image
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons

/-!
# Contraction-Free $\mathrm{LJF}_\to$ (Dyckhoff Calculus) and Lolli PBT Motivating Example

This module formalizes the motivating example from Section 1.1
(`main.tex`, lines 316–401, Figure 1) and its FPC-driven PBT
query from Section 2.1 (`main.tex:721–742`) of *Towards Substructural Property-Based Testing*
(`arXiv:2108.01610`).

## Main definitions

- `Papers.arxiv_2108_01610.ImpForm`: implicational propositional formulae (`atom a | imp A B`)
  and their embedding `ImpForm.toPL` into `Cslib.Logic.PL.Proposition`.
- `Papers.arxiv_2108_01610.LJF`: Dyckhoff's contraction-free sequent calculus
  $\mathrm{LJF}_\to$ (Figure 1, `main.tex:322–332`).
- `Papers.arxiv_2108_01610.ImpForm.weight` and `Papers.arxiv_2108_01610.decideLJF`:
  Dyckhoff termination weight and verified decision procedure for `LJF` (`main.tex:370`).
- `Papers.arxiv_2108_01610.DyckhoffAtom`, `Papers.arxiv_2108_01610.pvProgram`,
  `Papers.arxiv_2108_01610.pvbProgram`, `Papers.arxiv_2108_01610.formProgram`: Lolli
  encodings of `pv` (Figure 1, `main.tex:335–341`), the faulty optimization `pvb`
  (`main.tex:380–387`), and the formula generator `form` (`main.tex:724–729`).
- `Papers.arxiv_2108_01610.counterexampleForm`: the intuitionistic tautology
  $A \to ((A \to (A \to B)) \to B)$ (`main.tex:399`).

## Main results

- `Papers.arxiv_2108_01610.ljf_sound_ipl`: soundness of `LJF` into `Cslib`'s intuitionistic
  propositional natural deduction `Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)`.
- `Papers.arxiv_2108_01610.decideLJF_iff` and `Papers.arxiv_2108_01610.instDecidableLJF`:
  decidability of $\mathrm{LJF}_\to$ (`main.tex:370`).
- `Papers.arxiv_2108_01610.pv_adequate` and `Papers.arxiv_2108_01610.pv_adequate_io`: exact
  adequacy of the Lolli encoding `pv` w.r.t. $\mathrm{LJF}_\to$.
- `Papers.arxiv_2108_01610.pv_counterexampleForm`,
  `Papers.arxiv_2108_01610.not_pvb_counterexampleForm`,
  `Papers.arxiv_2108_01610.not_pv_implies_pvb`, and
  `Papers.arxiv_2108_01610.dyckhoff_pbt_refutation`: formal refutation of
  $\forall A \colon \mathit{form}.\ \mathrm{pv}(A) \supset \mathrm{pvb}(A)$ (`main.tex:390–400`)
  and its FPC-certified PBT query (`main.tex:728–732`).
-/

public section

namespace Papers.arxiv_2108_01610

open Cslib.Logic.PL
open Cslib.Logic.PL.NaturalDeduction

universe u

/-- Implicational propositional formulae `F ::= a | F₁ → F₂` (`main.tex:322–342`). -/
inductive ImpForm (Atom : Type u) : Type u where
  /-- Atomic proposition `a`. -/
  | atom (a : Atom)
  /-- Implication `A → B`. -/
  | imp (A B : ImpForm Atom)
  deriving DecidableEq

/-- Canonical embedding of implicational formulae into `Cslib.Logic.PL.Proposition`. -/
def ImpForm.toPL {Atom : Type u} : ImpForm Atom → Proposition Atom
  | .atom a => .atom a
  | .imp A B => .imp A.toPL B.toPL

/-- Dyckhoff's contraction-free sequent calculus `LJF_→` (`Γ ⊢ C`, Figure 1,
`main.tex:322–332`). -/
inductive LJF {Atom : Type u} : Multiset (ImpForm Atom) → ImpForm Atom → Prop where
  /-- Implication right rule `R_→`: `Γ, A ⊢ B` implies `Γ ⊢ A → B`. -/
  | impR {Γ A B} : LJF (A ::ₘ Γ) B → LJF Γ (.imp A B)
  /-- Initial rule `init`: `Γ, A ⊢ A`. -/
  | init {Γ A} : LJF (A ::ₘ Γ) A
  /-- Atomic implication left rule `L^a_→`: `Γ, B, a ⊢ C` implies `Γ, a → B, a ⊢ C`. -/
  | impLA {Γ a B C} :
      LJF (B ::ₘ .atom a ::ₘ Γ) C → LJF (.imp (.atom a) B ::ₘ .atom a ::ₘ Γ) C
  /-- Nested implication left rule `L^i_→`: `Γ, A₂ → B ⊢ A₁ → A₂` and `Γ, B ⊢ C` imply
  `Γ, (A₁ → A₂) → B ⊢ C`. -/
  | impLI {Γ A₁ A₂ B C} :
      LJF (.imp A₂ B ::ₘ Γ) (.imp A₁ A₂) → LJF (B ::ₘ Γ) C →
      LJF (.imp (.imp A₁ A₂) B ::ₘ Γ) C

/-- Translation of a multiset context of implicational formulae into a `Cslib` natural deduction
context `Ctx Atom`. -/
def ctxToPL {Atom : Type u} [DecidableEq Atom] (Γ : Multiset (ImpForm Atom)) : Ctx Atom :=
  (Γ.map ImpForm.toPL).toFinset

private theorem ctxToPL_cons {Atom : Type u} [DecidableEq Atom]
    (A : ImpForm Atom) (Γ : Multiset (ImpForm Atom)) :
    ctxToPL (A ::ₘ Γ) = insert A.toPL (ctxToPL Γ) := by
  ext φ
  simp [ctxToPL]

/-- Soundness of Dyckhoff's `LJF_→` w.r.t. `Cslib`'s intuitionistic propositional natural
deduction (`IPL`). -/
theorem ljf_sound_ipl {Atom : Type u} [DecidableEq Atom]
    {Γ : Multiset (ImpForm Atom)} {C : ImpForm Atom} (h : LJF Γ C) :
    Nonempty (Derivation (IPL Atom) (ctxToPL Γ) C.toPL) := by
  induction h with
  | @impR Γ A B _ ih =>
    rcases ih with ⟨d⟩
    rw [ctxToPL_cons] at d
    exact ⟨Derivation.impI (ctxToPL Γ) d⟩
  | @init Γ A =>
    rw [ctxToPL_cons]
    exact ⟨Derivation.ass (Finset.mem_insert_self A.toPL (ctxToPL Γ))⟩
  | @impLA Γ a B C _ ih =>
    rcases ih with ⟨d⟩
    let Δ := ctxToPL (.imp (.atom a) B ::ₘ .atom a ::ₘ Γ)
    have hImpMem : (ImpForm.imp (.atom a) B).toPL ∈ Δ := by
      simp [Δ, ctxToPL_cons]
    have hAtomMem : (ImpForm.atom a).toPL ∈ Δ := by
      simp [Δ, ctxToPL_cons]
    have dB : Derivation (IPL Atom) Δ B.toPL :=
      Derivation.impE (Derivation.ass hImpMem) (Derivation.ass hAtomMem)
    have hsub : ctxToPL (B ::ₘ .atom a ::ₘ Γ) ⊆ insert B.toPL Δ := by
      intro x hx
      rw [ctxToPL_cons, ctxToPL_cons] at hx
      simp only [Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hxΓ
      · exact Or.inl rfl
      · exact Or.inr hAtomMem
      · exact Or.inr (by simp [Δ, ctxToPL_cons, hxΓ])
    have dW : Derivation (IPL Atom) (insert B.toPL Δ) C.toPL := d.weakenCtx hsub
    have dCut : Derivation (IPL Atom) (Δ ∪ Δ) C.toPL := dB.cut dW
    exact ⟨dCut.weakenCtx (Finset.union_subset (Finset.Subset.refl Δ) (Finset.Subset.refl Δ))⟩
  | @impLI Γ A₁ A₂ B C _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    let Δ := ctxToPL (.imp (.imp A₁ A₂) B ::ₘ Γ)
    have hMaj : (ImpForm.imp (.imp A₁ A₂) B).toPL ∈ Δ := by
      simp [Δ, ctxToPL_cons]
    have dA2B : Derivation (IPL Atom) Δ (ImpForm.imp A₂ B).toPL := by
      refine Derivation.impI Δ ?_
      have hMaj' : (ImpForm.imp (.imp A₁ A₂) B).toPL ∈ insert A₂.toPL Δ :=
        Finset.mem_insert_of_mem hMaj
      have dA1A2 : Derivation (IPL Atom) (insert A₂.toPL Δ) (ImpForm.imp A₁ A₂).toPL :=
        Derivation.impI (insert A₂.toPL Δ)
          (Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_insert_self A₂.toPL Δ)))
      exact Derivation.impE (Derivation.ass hMaj') dA1A2
    have hsub₁ : ctxToPL (.imp A₂ B ::ₘ Γ) ⊆ insert (ImpForm.imp A₂ B).toPL Δ := by
      intro x hx
      rw [ctxToPL_cons] at hx
      simp only [Finset.mem_insert] at hx ⊢
      rcases hx with rfl | hxΓ
      · exact Or.inl rfl
      · exact Or.inr (by simp [Δ, ctxToPL_cons, hxΓ])
    have dA1A2Cut : Derivation (IPL Atom) (Δ ∪ Δ) (ImpForm.imp A₁ A₂).toPL :=
      dA2B.cut (d₁.weakenCtx hsub₁)
    have dA1A2 : Derivation (IPL Atom) Δ (ImpForm.imp A₁ A₂).toPL :=
      dA1A2Cut.weakenCtx (Finset.union_subset (Finset.Subset.refl Δ) (Finset.Subset.refl Δ))
    have dB : Derivation (IPL Atom) Δ B.toPL :=
      Derivation.impE (Derivation.ass hMaj) dA1A2
    have hsub₂ : ctxToPL (B ::ₘ Γ) ⊆ insert B.toPL Δ := by
      intro x hx
      rw [ctxToPL_cons] at hx
      simp only [Finset.mem_insert] at hx ⊢
      rcases hx with rfl | hxΓ
      · exact Or.inl rfl
      · exact Or.inr (by simp [Δ, ctxToPL_cons, hxΓ])
    have dCCut : Derivation (IPL Atom) (Δ ∪ Δ) C.toPL := dB.cut (d₂.weakenCtx hsub₂)
    exact ⟨dCCut.weakenCtx (Finset.union_subset (Finset.Subset.refl Δ) (Finset.Subset.refl Δ))⟩

/-- Termination weight for implicational formulae: `w(a) = 1`, `w(A → B) = 2 * (w(A) + w(B))`.
Every rule of `LJF_→` strictly decreases the total sequent weight `w(Γ) + w(C)`. -/
def ImpForm.weight {Atom : Type u} : ImpForm Atom → ℕ
  | .atom _ => 1
  | .imp A B => 2 * (A.weight + B.weight)

/-- Every implicational formula has strictly positive weight. -/
theorem ImpForm.weight_pos {Atom : Type u} (F : ImpForm Atom) : 0 < F.weight := by
  induction F with
  | atom _ => exact Nat.zero_lt_one
  | imp _ _ ih₁ _ =>
    simp only [weight]
    omega

/-- Total weight of a list context. -/
def ctxWeight {Atom : Type u} : List (ImpForm Atom) → ℕ
  | [] => 0
  | F :: Γ => F.weight + ctxWeight Γ

/-- Total weight of a sequent `Γ ⊢ C`. -/
def seqWeight {Atom : Type u} (Γ : List (ImpForm Atom)) (C : ImpForm Atom) : ℕ :=
  ctxWeight Γ + C.weight

private theorem ctxWeight_erase {Atom : Type u} [DecidableEq Atom]
    {Γ : List (ImpForm Atom)} {F : ImpForm Atom} (h : F ∈ Γ) :
    ctxWeight (Γ.erase F) + F.weight = ctxWeight Γ := by
  induction Γ with
  | nil => simp at h
  | cons G Γ ih =>
    by_cases hGF : G = F
    · subst hGF
      simp [List.erase_cons_head, ctxWeight, Nat.add_comm]
    · have hne : ¬ (G == F) = true := by simp [hGF]
      have hmem : F ∈ Γ := by
        rcases List.mem_cons.mp h with rfl | hm
        · exact absurd rfl hGF
        · exact hm
      rw [List.erase_cons_tail (h := hne)]
      simp only [ctxWeight]
      have := ih hmem
      omega

private theorem ctxWeight_erase_le {Atom : Type u} [DecidableEq Atom]
    (Γ : List (ImpForm Atom)) (F : ImpForm Atom) :
    ctxWeight (Γ.erase F) ≤ ctxWeight Γ := by
  by_cases h : F ∈ Γ
  · have := ctxWeight_erase h
    omega
  · rw [List.erase_of_not_mem h]

private theorem coe_erase_list {α : Type u} [DecidableEq α] (l : List α) (x : α) :
    ((l.erase x : List α) : Multiset α) = (l : Multiset α).erase x :=
  (Multiset.coe_erase l x).symm

/-- Fuel-bounded recursive decision procedure for `LJF` on list contexts (`main.tex:370`). -/
def decideLJFListFuel {Atom : Type u} [DecidableEq Atom] :
    ℕ → List (ImpForm Atom) → ImpForm Atom → Bool
  | 0, _, _ => false
  | fuel + 1, Γ, C =>
    (C ∈ Γ) ||
    (match C with
      | .imp A B => decideLJFListFuel fuel (A :: Γ) B
      | .atom _ => false) ||
    (Γ.any fun F =>
      match F with
      | .atom _ => false
      | .imp (.atom a) B =>
        (ImpForm.atom a ∈ Γ.erase (.imp (.atom a) B)) &&
          decideLJFListFuel fuel
            (B :: .atom a :: (Γ.erase (.imp (.atom a) B)).erase (.atom a)) C
      | .imp (.imp A₁ A₂) B =>
        decideLJFListFuel fuel (.imp A₂ B :: Γ.erase (.imp (.imp A₁ A₂) B)) (.imp A₁ A₂) &&
          decideLJFListFuel fuel (B :: Γ.erase (.imp (.imp A₁ A₂) B)) C)

/-- Decision procedure for `LJF` on list contexts (`main.tex:370`), instantiated at sufficient
fuel `seqWeight Γ C + 1`. -/
def decideLJFList {Atom : Type u} [DecidableEq Atom]
    (Γ : List (ImpForm Atom)) (C : ImpForm Atom) : Bool :=
  decideLJFListFuel (seqWeight Γ C + 1) Γ C

private theorem decideLJFListFuel_eq_true_iff {Atom : Type u} [DecidableEq Atom] :
    ∀ (fuel : ℕ) (Γ : List (ImpForm Atom)) (C : ImpForm Atom),
      seqWeight Γ C < fuel →
      (decideLJFListFuel fuel Γ C = true ↔ LJF (Γ : Multiset (ImpForm Atom)) C)
  | 0, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, Γ, C, hlt => by
    constructor
    · intro hdec
      simp only [decideLJFListFuel, Bool.or_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with (hinit | himpR) | hleft
      · have hmem : C ∈ (Γ : Multiset (ImpForm Atom)) := by simpa using hinit
        rw [← Multiset.cons_erase hmem]
        exact .init
      · cases C with
        | atom _ => simp at himpR
        | imp A B =>
          have hlt' : seqWeight (A :: Γ) B < fuel := by
            simp only [seqWeight, ctxWeight, ImpForm.weight] at hlt ⊢
            have hA := A.weight_pos
            have hB := B.weight_pos
            omega
          exact .impR ((decideLJFListFuel_eq_true_iff fuel (A :: Γ) B hlt').mp himpR)
      · simp only [List.any_eq_true] at hleft
        rcases hleft with ⟨F, hF, hbranch⟩
        cases F with
        | atom _ => simp at hbranch
        | imp X B =>
          cases X with
          | atom a =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
            rcases hbranch with ⟨hA, hsubB⟩
            have h1 := ctxWeight_erase hF
            have h2 := ctxWeight_erase_le (Γ.erase (.imp (.atom a) B)) (.atom a)
            have hlt' :
                seqWeight (B :: .atom a :: (Γ.erase (.imp (.atom a) B)).erase (.atom a)) C <
                  fuel := by
              simp only [seqWeight, ctxWeight, ImpForm.weight] at hlt h1 h2 ⊢
              have hB := B.weight_pos
              omega
            have hsub := (decideLJFListFuel_eq_true_iff fuel _ C hlt').mp hsubB
            have hmem1 : ImpForm.imp (.atom a) B ∈ (Γ : Multiset (ImpForm Atom)) := by
              simpa using hF
            have hmem2 :
                ImpForm.atom a ∈ (Γ : Multiset (ImpForm Atom)).erase (.imp (.atom a) B) := by
              rw [← coe_erase_list]
              simpa using hA
            have hEq :
                (Γ : Multiset (ImpForm Atom)) =
                  .imp (.atom a) B ::ₘ .atom a ::ₘ
                    ((Γ.erase (.imp (.atom a) B)).erase (.atom a) : Multiset (ImpForm Atom)) := by
              rw [coe_erase_list, coe_erase_list, Multiset.cons_erase hmem2,
                Multiset.cons_erase hmem1]
            rw [hEq]
            exact .impLA hsub
          | imp A₁ A₂ =>
            simp only [Bool.and_eq_true] at hbranch
            rcases hbranch with ⟨hb1, hb2⟩
            have h1 := ctxWeight_erase hF
            have hlt1 :
                seqWeight (.imp A₂ B :: Γ.erase (.imp (.imp A₁ A₂) B)) (.imp A₁ A₂) < fuel := by
              simp only [seqWeight, ctxWeight, ImpForm.weight] at hlt h1 ⊢
              have hA1 := A₁.weight_pos
              have hC := C.weight_pos
              omega
            have hlt2 : seqWeight (B :: Γ.erase (.imp (.imp A₁ A₂) B)) C < fuel := by
              simp only [seqWeight, ctxWeight, ImpForm.weight] at hlt h1 ⊢
              have hB := B.weight_pos
              omega
            have hs1 := (decideLJFListFuel_eq_true_iff fuel _ _ hlt1).mp hb1
            have hs2 := (decideLJFListFuel_eq_true_iff fuel _ _ hlt2).mp hb2
            have hmem1 : ImpForm.imp (.imp A₁ A₂) B ∈ (Γ : Multiset (ImpForm Atom)) := by
              simpa using hF
            have hEq :
                (Γ : Multiset (ImpForm Atom)) =
                  .imp (.imp A₁ A₂) B ::ₘ
                    (Γ.erase (.imp (.imp A₁ A₂) B) : Multiset (ImpForm Atom)) := by
              rw [coe_erase_list, Multiset.cons_erase hmem1]
            rw [hEq]
            exact .impLI hs1 hs2
    · intro hljf
      simp only [decideLJFListFuel, Bool.or_eq_true, decide_eq_true_eq]
      generalize hΓm : (Γ : Multiset (ImpForm Atom)) = Γm at hljf
      cases hljf with
      | @impR _ A B hsub =>
        left; right
        have hlt' : seqWeight (A :: Γ) B < fuel := by
          simp only [seqWeight, ctxWeight, ImpForm.weight] at hlt ⊢
          have hA := A.weight_pos
          have hB := B.weight_pos
          omega
        have hsub' : LJF ((A :: Γ : List (ImpForm Atom)) : Multiset (ImpForm Atom)) B := by
          simpa [← hΓm] using hsub
        exact (decideLJFListFuel_eq_true_iff fuel (A :: Γ) B hlt').mpr hsub'
      | @init Γ' _ =>
        left; left
        have hmem : C ∈ (Γ : Multiset (ImpForm Atom)) := by
          rw [hΓm]; exact Multiset.mem_cons_self C Γ'
        simpa using hmem
      | @impLA Γ' a B _ hsub =>
        right
        simp only [List.any_eq_true]
        have hF : ImpForm.imp (.atom a) B ∈ Γ := by
          have hmem : ImpForm.imp (.atom a) B ∈ (Γ : Multiset (ImpForm Atom)) := by
            rw [hΓm]; exact Multiset.mem_cons_self _ _
          simpa using hmem
        have hErase1 :
            (Γ.erase (.imp (.atom a) B) : Multiset (ImpForm Atom)) = .atom a ::ₘ Γ' := by
          rw [coe_erase_list, hΓm, Multiset.erase_cons_head]
        have hA : ImpForm.atom a ∈ Γ.erase (.imp (.atom a) B) := by
          have hmem : ImpForm.atom a ∈ (Γ.erase (.imp (.atom a) B) : Multiset (ImpForm Atom)) := by
            rw [hErase1]; exact Multiset.mem_cons_self _ _
          simpa using hmem
        have hErase2 :
            ((Γ.erase (.imp (.atom a) B)).erase (.atom a) : Multiset (ImpForm Atom)) = Γ' := by
          rw [coe_erase_list, hErase1, Multiset.erase_cons_head]
        refine ⟨.imp (.atom a) B, hF, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have h1 := ctxWeight_erase hF
        have h2 := ctxWeight_erase_le (Γ.erase (.imp (.atom a) B)) (.atom a)
        have hlt' :
            seqWeight (B :: .atom a :: (Γ.erase (.imp (.atom a) B)).erase (.atom a)) C <
              fuel := by
          simp only [seqWeight, ctxWeight, ImpForm.weight] at hlt h1 h2 ⊢
          have hB := B.weight_pos
          omega
        have hsub' :
            LJF ((B :: .atom a :: (Γ.erase (.imp (.atom a) B)).erase (.atom a) :
              List (ImpForm Atom)) : Multiset (ImpForm Atom)) C := by
          simpa [← hErase2] using hsub
        exact ⟨hA, (decideLJFListFuel_eq_true_iff fuel _ C hlt').mpr hsub'⟩
      | @impLI Γ' A₁ A₂ B _ hs1 hs2 =>
        right
        simp only [List.any_eq_true]
        have hF : ImpForm.imp (.imp A₁ A₂) B ∈ Γ := by
          have hmem : ImpForm.imp (.imp A₁ A₂) B ∈ (Γ : Multiset (ImpForm Atom)) := by
            rw [hΓm]; exact Multiset.mem_cons_self _ _
          simpa using hmem
        have hErase1 : (Γ.erase (.imp (.imp A₁ A₂) B) : Multiset (ImpForm Atom)) = Γ' := by
          rw [coe_erase_list, hΓm, Multiset.erase_cons_head]
        refine ⟨.imp (.imp A₁ A₂) B, hF, ?_⟩
        simp only [Bool.and_eq_true]
        have h1 := ctxWeight_erase hF
        have hlt1 :
            seqWeight (.imp A₂ B :: Γ.erase (.imp (.imp A₁ A₂) B)) (.imp A₁ A₂) < fuel := by
          simp only [seqWeight, ctxWeight, ImpForm.weight] at hlt h1 ⊢
          have hA1 := A₁.weight_pos
          have hC := C.weight_pos
          omega
        have hlt2 : seqWeight (B :: Γ.erase (.imp (.imp A₁ A₂) B)) C < fuel := by
          simp only [seqWeight, ctxWeight, ImpForm.weight] at hlt h1 ⊢
          have hB := B.weight_pos
          omega
        have hs1' :
            LJF ((.imp A₂ B :: Γ.erase (.imp (.imp A₁ A₂) B) : List (ImpForm Atom)) :
              Multiset (ImpForm Atom)) (.imp A₁ A₂) := by
          simpa [← hErase1] using hs1
        have hs2' :
            LJF ((B :: Γ.erase (.imp (.imp A₁ A₂) B) : List (ImpForm Atom)) :
              Multiset (ImpForm Atom)) C := by
          simpa [← hErase1] using hs2
        exact ⟨(decideLJFListFuel_eq_true_iff fuel _ _ hlt1).mpr hs1',
          (decideLJFListFuel_eq_true_iff fuel _ _ hlt2).mpr hs2'⟩

/-- Soundness and completeness of `decideLJFList` w.r.t. `LJF` (`main.tex:370`). -/
theorem decideLJFList_eq_true_iff {Atom : Type u} [DecidableEq Atom]
    (Γ : List (ImpForm Atom)) (C : ImpForm Atom) :
    decideLJFList Γ C = true ↔ LJF (Γ : Multiset (ImpForm Atom)) C :=
  decideLJFListFuel_eq_true_iff (seqWeight Γ C + 1) Γ C (Nat.lt_succ_self _)

/-- Computable decision procedure for `LJF` on multiset contexts (`main.tex:370`), lifting
`decideLJFList` to `Multiset (ImpForm Atom)`. -/
def decideLJF {Atom : Type u} [DecidableEq Atom]
    (Γ : Multiset (ImpForm Atom)) (C : ImpForm Atom) : Bool :=
  Quot.liftOn Γ (fun l => decideLJFList l C) (by
    intro l₁ l₂ hperm
    apply Bool.eq_iff_iff.mpr
    have hEq : (l₁ : Multiset (ImpForm Atom)) = (l₂ : Multiset (ImpForm Atom)) :=
      Quot.sound hperm
    rw [decideLJFList_eq_true_iff, decideLJFList_eq_true_iff, hEq])

/-- Soundness and completeness of the multiset decision procedure `decideLJF` (`main.tex:370`). -/
theorem decideLJF_iff {Atom : Type u} [DecidableEq Atom]
    (Γ : Multiset (ImpForm Atom)) (C : ImpForm Atom) :
    decideLJF Γ C = true ↔ LJF Γ C := by
  induction Γ using Quot.inductionOn with
  | h l => exact decideLJFList_eq_true_iff l C

/-- `LJF Γ C` is decidable for any atom type with decidable equality (`main.tex:370`). -/
instance instDecidableLJF {Atom : Type u} [DecidableEq Atom]
    (Γ : Multiset (ImpForm Atom)) (C : ImpForm Atom) : Decidable (LJF Γ C) :=
  decidable_of_iff (decideLJF Γ C = true) (decideLJF_iff Γ C)

/-- Atoms used in the Lolli encodings of `pv`, `pvb`, `pvb_imp`, and `form`
(`main.tex:335–341, 380–387, 724–741`). -/
inductive DyckhoffAtom (Atom : Type u) : Type u where
  /-- Linear hypothesis `hyp(F)` for `pv`. -/
  | hyp (f : ImpForm Atom)
  /-- Provability predicate `pv(F)` (trusted Dyckhoff model). -/
  | pv (f : ImpForm Atom)
  /-- Atomic-formula check `atom(F)`. -/
  | isAtom (f : ImpForm Atom)
  /-- Linear hypothesis `hypb(F)` for `pvb`. -/
  | hypb (f : ImpForm Atom)
  /-- Provability predicate `pvb(F)` (purported optimization). -/
  | pvb (f : ImpForm Atom)
  /-- Auxiliary left-implication predicate `pvb_imp(A, B)`. -/
  | pvbImp (f₁ f₂ : ImpForm Atom)
  /-- Formula syntax generator `form(F)` (`main.tex:724`). -/
  | form (f : ImpForm Atom)
  deriving DecidableEq

/-- Trusted Lolli program `pv` encoding contraction-free `LJF_→` (Figure 1,
`main.tex:335–341`, with the intended parenthesization of `L^i_→` matching the rule at
`main.tex:330`). -/
inductive PvClause {Atom : Type u} : Clause (DyckhoffAtom Atom) → Prop where
  /-- `pv(A → B) ← (hyp(A) ⊸ pv(B))` (`R_→`, `main.tex:335`). -/
  | impR (A B : ImpForm Atom) :
      PvClause ⟨.pv (.imp A B), .lolli (.hyp A) (.atom (.pv B))⟩
  /-- `pv(C) ← hyp(C) ⊗ ⊤` (`init`, `main.tex:336`). -/
  | init (C : ImpForm Atom) :
      PvClause ⟨.pv C, .tensor (.atom (.hyp C)) .top⟩
  /-- `pv(C) ← hyp(A → B) ⊗ atom(A) ⊗ hyp(A) ⊗ (hyp(B) ⊸ hyp(A) ⊸ pv(C))`
  (`L^a_→`, `main.tex:337–338`). -/
  | impLA (A B C : ImpForm Atom) :
      PvClause ⟨.pv C,
        .tensor (.atom (.hyp (.imp A B)))
          (.tensor (.atom (.isAtom A))
            (.tensor (.atom (.hyp A))
              (.lolli (.hyp B) (.lolli (.hyp A) (.atom (.pv C))))))⟩
  /-- `atom(a) ← 1` for atomic formulae `a`. -/
  | isAtom (a : Atom) :
      PvClause ⟨.isAtom (.atom a), .one⟩
  /-- `pv(C) ← hyp((A₁ → A₂) → B) ⊗ ((hyp(A₂ → B) ⊸ pv(A₁ → A₂)) & (hyp(B) ⊸ pv(C)))`
  (`L^i_→`, `main.tex:339–341`). -/
  | impLI (A₁ A₂ B C : ImpForm Atom) :
      PvClause ⟨.pv C,
        .tensor (.atom (.hyp (.imp (.imp A₁ A₂) B)))
          (.with_ (.lolli (.hyp (.imp A₂ B)) (.atom (.pv (.imp A₁ A₂))))
            (.lolli (.hyp B) (.atom (.pv C))))⟩

/-- The grounded Lolli program for `pv` (Figure 1, `main.tex:335–341`). -/
def pvProgram (Atom : Type u) : Program (DyckhoffAtom Atom) :=
  {cl : Clause (DyckhoffAtom Atom) | PvClause cl}

/-- Membership characterization for `pvProgram`. -/
theorem mem_pvProgram {Atom : Type u} {cl : Clause (DyckhoffAtom Atom)} :
    cl ∈ pvProgram Atom ↔ PvClause cl :=
  Iff.rfl

private theorem contextDiff_all_lin {α : Type u} (l : List α) :
    ContextDiff (l.map CtxItem.lin) (l.map fun _ => CtxItem.hole) (l : Multiset α) := by
  induction l with
  | nil => exact .nil
  | cons a xs ih => exact .consume ih

private theorem bangSet_map_lin {α : Type u} (l : List α) :
    bangSet (l.map CtxItem.lin) = ∅ := by
  induction l with
  | nil => exact bangSet_nil
  | cons a xs ih => simpa using ih

private theorem multiset_map_hyp_eq_add_singleton {Atom : Type u}
    {Γ : Multiset (ImpForm Atom)} {Δ : Multiset (DyckhoffAtom Atom)} {F : ImpForm Atom}
    (h : Γ.map DyckhoffAtom.hyp = {.hyp F} + Δ) :
    ∃ Γ' : Multiset (ImpForm Atom), Γ = F ::ₘ Γ' ∧ Δ = Γ'.map DyckhoffAtom.hyp := by
  classical
  have hmem : DyckhoffAtom.hyp F ∈ Γ.map DyckhoffAtom.hyp := by
    rw [h]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
  rcases Multiset.mem_map.mp hmem with ⟨F', hF'Γ, hF'eq⟩
  have hFeq : F' = F := DyckhoffAtom.hyp.inj hF'eq
  rcases hFeq with rfl
  refine ⟨Γ.erase F', (Multiset.cons_erase hF'Γ).symm, ?_⟩
  have h1 : {.hyp F'} + (Γ.erase F').map DyckhoffAtom.hyp = {.hyp F'} + Δ := by
    rw [← h, Multiset.singleton_add, ← Multiset.map_cons, Multiset.cons_erase hF'Γ]
  exact ((Multiset.add_right_inj (s := {.hyp F'})).mp h1).symm

private theorem pv_hyp_diff {Atom : Type u} {n : ℕ} {Δ_I Δ_O : IOContext (DyckhoffAtom Atom)}
    {F : ImpForm Atom} (hB : bangSet Δ_I = ∅)
    (h : FPCProof (heightExperts (pvProgram Atom)) n Δ_I Δ_O (.atom (.hyp F))) :
    ContextDiff Δ_I Δ_O {.hyp F} := by
  rcases fpcProof_sound_uniform (heightExperts_soundFor _) h with ⟨c, hd, hp⟩
  rw [hB] at hp
  cases hp with
  | init => exact hd
  | initBang hm => exact False.elim hm
  | unfold hcl _ => cases hcl

private theorem pv_sound_height {Atom : Type u} :
    ∀ (n : ℕ) {Δ_I Δ_O : IOContext (DyckhoffAtom Atom)} {Γ : Multiset (ImpForm Atom)}
      {C : ImpForm Atom},
      bangSet Δ_I = ∅ → ContextDiff Δ_I Δ_O (Γ.map DyckhoffAtom.hyp) →
      FPCProof (heightExperts (pvProgram Atom)) n Δ_I Δ_O (.atom (.pv C)) → LJF Γ C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Δ_I Δ_O Γ C hB hd h
    cases h with
    | init =>
      rename_i Δ₁ Δ₂ _
      have hd' := ContextDiff.singleton_at Δ₁ Δ₂ (DyckhoffAtom.pv C)
      have hc := hd.unique hd'
      have hmem : DyckhoffAtom.pv C ∈ Γ.map DyckhoffAtom.hyp := by
        rw [hc]; exact Multiset.mem_singleton_self _
      rcases Multiset.mem_map.mp hmem with ⟨_, _, hEq⟩
      simp at hEq
    | initBang hmem =>
      have : DyckhoffAtom.pv C ∈ bangSet Δ_I := mem_bangSet.mpr hmem
      rw [hB] at this
      exact False.elim this
    | unfold hsub he =>
      rcases heightExperts_unfoldE.mp he with ⟨hpos, rfl, hcl⟩
      have hlt : n - 1 < n := Nat.sub_lt hpos Nat.zero_lt_one
      cases hcl with
      | impR A B =>
        have hbody := fpcProof_height_lolli_inv hsub
        have hd' : ContextDiff (CtxItem.lin (.hyp A) :: Δ_I) (CtxItem.hole :: Δ_O)
            ((A ::ₘ Γ).map DyckhoffAtom.hyp) := by
          simpa [Multiset.map_cons] using ContextDiff.consume (a := DyckhoffAtom.hyp A) hd
        have hB' : bangSet (CtxItem.lin (.hyp A) :: Δ_I) = ∅ := by simpa using hB
        exact .impR (ih _ hlt hB' hd' hbody)
      | init _ =>
        rcases fpcProof_height_tensor_inv hsub with ⟨Δ_M, h₁, h₂⟩
        have hd₁ := pv_hyp_diff hB h₁
        rcases fpcProof_sound_uniform (heightExperts_soundFor _) h₂ with ⟨c₂, hd₂, _⟩
        have hc := hd.unique (hd₁.trans hd₂)
        rcases multiset_map_hyp_eq_add_singleton hc with ⟨Γ', rfl, _⟩
        exact .init
      | impLA A B _ =>
        rcases fpcProof_height_tensor_inv hsub with ⟨Δ₁, h₁, hrest₁⟩
        rcases fpcProof_height_tensor_inv hrest₁ with ⟨Δ₂, h₂, hrest₂⟩
        rcases fpcProof_height_tensor_inv hrest₂ with ⟨Δ₃, h₃, h₄⟩
        have hd₁ := pv_hyp_diff hB h₁
        have hB₁ : bangSet Δ₁ = ∅ := by rw [← hd₁.bangSet_eq, hB]
        rcases fpcProof_sound_uniform (heightExperts_soundFor _) h₂ with ⟨c₂, hd₂, hp₂⟩
        have hB₂ : bangSet Δ₂ = ∅ := by rw [← hd₂.bangSet_eq, hB₁]
        have hd₃ := pv_hyp_diff hB₂ h₃
        have hB₃ : bangSet Δ₃ = ∅ := by rw [← hd₃.bangSet_eq, hB₂]
        rcases fpcProof_sound_uniform (heightExperts_soundFor _) h₄ with ⟨c₄, hd₄, _⟩
        have hsum : Γ.map DyckhoffAtom.hyp = {.hyp (.imp A B)} + (c₂ + ({.hyp A} + c₄)) :=
          hd.unique (hd₁.trans (hd₂.trans (hd₃.trans hd₄)))
        rcases multiset_map_hyp_eq_add_singleton hsum with ⟨Γ₁, rfl, hΓ₁⟩
        have hc₂Sub : ∀ x ∈ c₂, ∃ F, x = .hyp F := by
          intro x hx
          have hmem : x ∈ Γ₁.map DyckhoffAtom.hyp := by
            rw [← hΓ₁]; exact Multiset.mem_add.mpr (Or.inl hx)
          rcases Multiset.mem_map.mp hmem with ⟨F, _, hEq⟩
          exact ⟨F, hEq.symm⟩
        have hc₂Zero : c₂ = 0 ∧ ∃ a : Atom, A = .atom a := by
          rw [hB₁] at hp₂
          cases hp₂ with
          | init =>
            rcases hc₂Sub _ (Multiset.mem_singleton_self _) with ⟨F, hF⟩
            simp at hF
          | initBang hm => exact False.elim hm
          | unfold hcl₂ hsub₂ =>
            cases hcl₂ with
            | isAtom a =>
              cases hsub₂
              exact ⟨rfl, a, rfl⟩
        rcases hc₂Zero with ⟨rfl, a, rfl⟩
        simp only [zero_add] at hΓ₁
        rcases multiset_map_hyp_eq_add_singleton hΓ₁.symm with ⟨Γ₂, rfl, rfl⟩
        have hbody := fpcProof_height_lolli_inv (fpcProof_height_lolli_inv h₄)
        have hdBody :
            ContextDiff (CtxItem.lin (.hyp (.atom a)) :: CtxItem.lin (.hyp B) :: Δ₃)
              (CtxItem.hole :: CtxItem.hole :: Δ_O)
              ((B ::ₘ .atom a ::ₘ Γ₂).map DyckhoffAtom.hyp) := by
          have hStep := ContextDiff.consume (a := DyckhoffAtom.hyp (.atom a))
            (ContextDiff.consume (a := DyckhoffAtom.hyp B) hd₄)
          have hSwap :
              DyckhoffAtom.hyp (.atom a) ::ₘ DyckhoffAtom.hyp B ::ₘ Γ₂.map DyckhoffAtom.hyp =
                (B ::ₘ .atom a ::ₘ Γ₂).map DyckhoffAtom.hyp := by
            simp [Multiset.map_cons, Multiset.cons_swap]
          exact hSwap ▸ hStep
        have hBBody :
            bangSet (CtxItem.lin (.hyp (.atom a)) :: CtxItem.lin (.hyp B) :: Δ₃) = ∅ := by
          simpa using hB₃
        exact .impLA (ih _ hlt hBBody hdBody hbody)
      | impLI A₁ A₂ B _ =>
        rcases fpcProof_height_tensor_inv hsub with ⟨Δ₁, h₁, hrest⟩
        rcases fpcProof_height_with_inv hrest with ⟨hw₁, hw₂⟩
        have hd₁ := pv_hyp_diff hB h₁
        have hB₁ : bangSet Δ₁ = ∅ := by rw [← hd₁.bangSet_eq, hB]
        rcases fpcProof_sound_uniform (heightExperts_soundFor _) hw₁ with ⟨c₂, hd₂, _⟩
        have hsum : Γ.map DyckhoffAtom.hyp = {.hyp (.imp (.imp A₁ A₂) B)} + c₂ :=
          hd.unique (hd₁.trans hd₂)
        rcases multiset_map_hyp_eq_add_singleton hsum with ⟨Γ', rfl, rfl⟩
        have hbody₁ := fpcProof_height_lolli_inv hw₁
        have hbody₂ := fpcProof_height_lolli_inv hw₂
        have hdBody₁ :
            ContextDiff (CtxItem.lin (.hyp (.imp A₂ B)) :: Δ₁) (CtxItem.hole :: Δ_O)
              ((.imp A₂ B ::ₘ Γ').map DyckhoffAtom.hyp) := by
          simpa [Multiset.map_cons] using
            ContextDiff.consume (a := DyckhoffAtom.hyp (.imp A₂ B)) hd₂
        have hdBody₂ :
            ContextDiff (CtxItem.lin (.hyp B) :: Δ₁) (CtxItem.hole :: Δ_O)
              ((B ::ₘ Γ').map DyckhoffAtom.hyp) := by
          simpa [Multiset.map_cons] using ContextDiff.consume (a := DyckhoffAtom.hyp B) hd₂
        have hB₁' : bangSet (CtxItem.lin (.hyp (.imp A₂ B)) :: Δ₁) = ∅ := by simpa using hB₁
        have hB₂' : bangSet (CtxItem.lin (.hyp B) :: Δ₁) = ∅ := by simpa using hB₁
        exact .impLI (ih _ hlt hB₁' hdBody₁ hbody₁) (ih _ hlt hB₂' hdBody₂ hbody₂)

/-- Exact adequacy of the Lolli encoding `pv` w.r.t. `LJF_→` (Figure 1, `main.tex:335–342`):
`Γ ⊢ C` in `LJF_→` iff `hyp(Γ) ⇒ pv(C)` has a uniform proof in `pvProgram`. -/
theorem pv_adequate {Atom : Type u} (Γ : Multiset (ImpForm Atom)) (C : ImpForm Atom) :
    LJF Γ C ↔ UniformProof (pvProgram Atom) ∅ (Γ.map DyckhoffAtom.hyp) (.atom (.pv C)) := by
  constructor
  · intro h
    induction h with
    | @impR Γ A B _ ih =>
      refine .unfold (.impR A B) (.lolli ?_)
      simpa [Multiset.map_cons] using ih
    | @init Γ A =>
      refine .unfold (.init A) ?_
      rw [Multiset.map_cons, ← Multiset.singleton_add]
      exact .tensor .init .top
    | @impLA Γ a B C _ ih =>
      refine .unfold (.impLA (.atom a) B C) ?_
      have hctx :
          ((.imp (.atom a) B ::ₘ .atom a ::ₘ Γ).map DyckhoffAtom.hyp) =
            {.hyp (.imp (.atom a) B)} + (0 + ({.hyp (.atom a)} + Γ.map DyckhoffAtom.hyp)) := by
        simp [Multiset.map_cons, Multiset.singleton_add, Multiset.cons_swap]
      rw [hctx]
      refine .tensor .init (.tensor (.unfold (.isAtom a) .one) (.tensor .init (.lolli (.lolli ?_))))
      have hctx' :
          DyckhoffAtom.hyp (.atom a) ::ₘ DyckhoffAtom.hyp B ::ₘ Γ.map DyckhoffAtom.hyp =
            (B ::ₘ .atom a ::ₘ Γ).map DyckhoffAtom.hyp := by
        simp [Multiset.map_cons, Multiset.cons_swap]
      rw [hctx']
      exact ih
    | @impLI Γ A₁ A₂ B C _ _ ih₁ ih₂ =>
      refine .unfold (.impLI A₁ A₂ B C) ?_
      rw [Multiset.map_cons, ← Multiset.singleton_add]
      refine .tensor .init (.with_ (.lolli ?_) (.lolli ?_))
      · simpa [Multiset.map_cons] using ih₁
      · simpa [Multiset.map_cons] using ih₂
  · intro h
    rcases Quot.exists_rep Γ with ⟨l, rfl⟩
    let Δ_I : IOContext (DyckhoffAtom Atom) := (l.map DyckhoffAtom.hyp).map CtxItem.lin
    let Δ_O : IOContext (DyckhoffAtom Atom) := (l.map DyckhoffAtom.hyp).map fun _ => CtxItem.hole
    have hd : ContextDiff Δ_I Δ_O ((l : Multiset (ImpForm Atom)).map DyckhoffAtom.hyp) := by
      simpa [Δ_I, Δ_O] using contextDiff_all_lin (l.map DyckhoffAtom.hyp)
    have hB : bangSet Δ_I = ∅ := bangSet_map_lin _
    have hIO : IOProof (pvProgram Atom) Δ_I Δ_O (.atom (.pv C)) :=
      ioProof_complete hd (by simpa [hB] using h)
    rcases ioProof_iff_exists_height.mp hIO with ⟨n, hn⟩
    exact pv_sound_height n hB hd hn

/-- IO-system adequacy of `pv` on the empty context (`main.tex:729–730`). -/
theorem pv_adequate_io {Atom : Type u} (C : ImpForm Atom) :
    LJF 0 C ↔ IOProof (pvProgram Atom) [] [] (.atom (.pv C)) := by
  rw [pv_adequate, ioProof_iff_uniformProof]
  constructor
  · intro h
    exact ⟨0, .nil, by simpa using h⟩
  · rintro ⟨c, hd, h⟩
    cases hd
    simpa using h

/-- Purported optimization `pvb` factoring the two left implication rules into `pvb_imp`
(`main.tex:380–387`). -/
inductive PvbClause {Atom : Type u} : Clause (DyckhoffAtom Atom) → Prop where
  /-- `pvb(A → B) ← (hypb(A) ⊸ pvb(B))`. -/
  | impR (A B : ImpForm Atom) :
      PvbClause ⟨.pvb (.imp A B), .lolli (.hypb A) (.atom (.pvb B))⟩
  /-- `pvb(C) ← hypb(C) ⊗ ⊤`. -/
  | init (C : ImpForm Atom) :
      PvbClause ⟨.pvb C, .tensor (.atom (.hypb C)) .top⟩
  /-- `pvb(C) ← hypb(A → B) ⊗ pvb_imp(A, B) ⊗ (hypb(B) ⊸ pvb(C))` (`main.tex:382–383`). -/
  | impL (A B C : ImpForm Atom) :
      PvbClause ⟨.pvb C,
        .tensor (.atom (.hypb (.imp A B)))
          (.tensor (.atom (.pvbImp A B))
            (.lolli (.hypb B) (.atom (.pvb C))))⟩
  /-- `pvb_imp(C → D, B) ← (hypb(D → B) ⊸ pvb(C → D))` (`main.tex:385`). -/
  | pvbImpNested (C D B : ImpForm Atom) :
      PvbClause ⟨.pvbImp (.imp C D) B,
        .lolli (.hypb (.imp D B)) (.atom (.pvb (.imp C D)))⟩
  /-- `pvb_imp(A, _) ← hypb(A)` (`main.tex:386`). -/
  | pvbImpBase (A B : ImpForm Atom) :
      PvbClause ⟨.pvbImp A B, .atom (.hypb A)⟩

/-- The grounded Lolli program for the purported optimization `pvb` (`main.tex:380–387`). -/
def pvbProgram (Atom : Type u) : Program (DyckhoffAtom Atom) :=
  {cl : Clause (DyckhoffAtom Atom) | PvbClause cl}

/-- Membership characterization for `pvbProgram`. -/
theorem mem_pvbProgram {Atom : Type u} {cl : Clause (DyckhoffAtom Atom)} :
    cl ∈ pvbProgram Atom ↔ PvbClause cl :=
  Iff.rfl

/-- Formula generator `form(F)` (`main.tex:724–729`). -/
inductive FormClause {Atom : Type u} : Clause (DyckhoffAtom Atom) → Prop where
  /-- `form(a) ← 1`. -/
  | atom (a : Atom) : FormClause ⟨.form (.atom a), .one⟩
  /-- `form(A → B) ← form(A) ⊗ form(B)`. -/
  | imp (A B : ImpForm Atom) :
      FormClause ⟨.form (.imp A B), .tensor (.atom (.form A)) (.atom (.form B))⟩

/-- The grounded Lolli program for the formula generator `form` (`main.tex:724, 729`). -/
def formProgram (Atom : Type u) : Program (DyckhoffAtom Atom) :=
  {cl : Clause (DyckhoffAtom Atom) | FormClause cl}

/-- Membership characterization for `formProgram`. -/
theorem mem_formProgram {Atom : Type u} {cl : Clause (DyckhoffAtom Atom)} :
    cl ∈ formProgram Atom ↔ FormClause cl :=
  Iff.rfl

/-- Every implicational formula is generated by `formProgram`. -/
theorem form_complete {Atom : Type u} (F : ImpForm Atom) :
    IOProof (formProgram Atom) [] [] (.atom (.form F)) := by
  induction F with
  | atom a => exact .unfold (.atom a) .one
  | imp A B ihA ihB => exact .unfold (.imp A B) (.tensor ihA ihB)

/-- The counterexample formula `A → ((A → (A → B)) → B)` from `main.tex:399`. -/
@[expose]
def counterexampleForm {Atom : Type u} (a b : Atom) : ImpForm Atom :=
  .imp (.atom a) (.imp (.imp (.atom a) (.imp (.atom a) (.atom b))) (.atom b))

/-- The counterexample formula `A → ((A → (A → B)) → B)` is provable in `LJF_→`. -/
theorem ljf_counterexampleForm {Atom : Type u} (a b : Atom) :
    LJF 0 (counterexampleForm a b) := by
  apply LJF.impR
  apply LJF.impR
  apply LJF.impLA
  apply LJF.impLA
  exact LJF.init

/-- The counterexample formula is provable in the trusted Lolli encoding `pv`. -/
theorem pv_counterexampleForm {Atom : Type u} (a b : Atom) :
    UniformProof (pvProgram Atom) ∅ 0 (.atom (.pv (counterexampleForm a b))) := by
  simpa using (pv_adequate 0 (counterexampleForm a b)).mp (ljf_counterexampleForm a b)

/-- Height-bounded FPC derivation of `form(A → ((A → (A → B)) → B))` (`main.tex:729`). -/
theorem form_counterexampleForm_height {Atom : Type u} (a b : Atom) :
    FPCProof (heightExperts (formProgram Atom)) 5 [] []
      (.atom (.form (counterexampleForm a b))) := by
  have hAtom : ∀ x : Atom, ∀ n : ℕ,
      FPCProof (heightExperts (formProgram Atom)) (n + 1) [] [] (.atom (.form (.atom x))) :=
    fun x n => .unfold (ξ' := n) (G := .one) (.one heightExperts_oneE)
      (heightExperts_unfoldE.mpr ⟨Nat.succ_pos n, rfl, .atom x⟩)
  have hAB : FPCProof (heightExperts (formProgram Atom)) 2 [] []
      (.atom (.form (.imp (.atom a) (.atom b)))) :=
    .unfold (ξ' := 1) (G := .tensor (.atom (.form (.atom a))) (.atom (.form (.atom b))))
      (.tensor (hAtom a 0) (hAtom b 0) (heightExperts_tensorE.mpr ⟨rfl, rfl⟩))
      (heightExperts_unfoldE.mpr ⟨Nat.succ_pos 1, rfl, .imp (.atom a) (.atom b)⟩)
  have hAAB : FPCProof (heightExperts (formProgram Atom)) 3 [] []
      (.atom (.form (.imp (.atom a) (.imp (.atom a) (.atom b))))) :=
    .unfold (ξ' := 2)
      (G := .tensor (.atom (.form (.atom a))) (.atom (.form (.imp (.atom a) (.atom b)))))
      (.tensor (hAtom a 1) hAB (heightExperts_tensorE.mpr ⟨rfl, rfl⟩))
      (heightExperts_unfoldE.mpr ⟨Nat.succ_pos 2, rfl, .imp (.atom a) (.imp (.atom a) (.atom b))⟩)
  have hMid : FPCProof (heightExperts (formProgram Atom)) 4 [] []
      (.atom (.form (.imp (.imp (.atom a) (.imp (.atom a) (.atom b))) (.atom b)))) :=
    .unfold (ξ' := 3)
      (G := .tensor (.atom (.form (.imp (.atom a) (.imp (.atom a) (.atom b)))))
        (.atom (.form (.atom b))))
      (.tensor hAAB (hAtom b 2) (heightExperts_tensorE.mpr ⟨rfl, rfl⟩))
      (heightExperts_unfoldE.mpr
        ⟨Nat.succ_pos 3, rfl, .imp (.imp (.atom a) (.imp (.atom a) (.atom b))) (.atom b)⟩)
  exact .unfold (ξ' := 4)
    (G := .tensor (.atom (.form (.atom a)))
      (.atom (.form (.imp (.imp (.atom a) (.imp (.atom a) (.atom b))) (.atom b)))))
    (.tensor (hAtom a 3) hMid (heightExperts_tensorE.mpr ⟨rfl, rfl⟩))
    (heightExperts_unfoldE.mpr
      ⟨Nat.succ_pos 4, rfl,
        .imp (.atom a) (.imp (.imp (.atom a) (.imp (.atom a) (.atom b))) (.atom b))⟩)

private theorem uniform_lolli_inv {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {a : Atom} {G : Goal Atom}
    (h : UniformProof P Γ Δ (.lolli a G)) :
    UniformProof P Γ (a ::ₘ Δ) G := by
  cases h with
  | lolli hbody => exact hbody

private theorem uniform_tensor_inv {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G₁ G₂ : Goal Atom}
    (h : UniformProof P Γ Δ (.tensor G₁ G₂)) :
    ∃ Δ₁ Δ₂, Δ = Δ₁ + Δ₂ ∧ UniformProof P Γ Δ₁ G₁ ∧ UniformProof P Γ Δ₂ G₂ := by
  cases h with
  | tensor h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

private theorem pvb_hypb_only {Atom : Type u} {Δ : Multiset (DyckhoffAtom Atom)} {F : ImpForm Atom}
    (h : UniformProof (pvbProgram Atom) ∅ Δ (.atom (.hypb F))) : Δ = {.hypb F} := by
  cases h with
  | init => rfl
  | initBang hm => exact False.elim hm
  | unfold hcl _ => cases hcl

private theorem pvb_pvbImp_atom_only {Atom : Type u} {Δ : Multiset (DyckhoffAtom Atom)}
    {a : Atom} {B : ImpForm Atom}
    (hAllHypb : ∀ x ∈ Δ, ∃ G, x = .hypb G)
    (h : UniformProof (pvbProgram Atom) ∅ Δ (.atom (.pvbImp (.atom a) B))) :
    Δ = {.hypb (.atom a)} := by
  cases h with
  | init =>
    rcases hAllHypb _ (Multiset.mem_singleton_self _) with ⟨G, hG⟩
    simp at hG
  | initBang hm => exact False.elim hm
  | unfold hcl hsub =>
    cases hcl with
    | pvbImpBase _ _ => exact pvb_hypb_only hsub

private theorem not_pvb_single_imp {Atom : Type u} {a b : Atom} :
    ¬ UniformProof (pvbProgram Atom) ∅ {.hypb (.imp (.atom a) (.atom b))}
        (.atom (.pvb (.atom b))) := by
  intro h
  generalize hΔ : ({DyckhoffAtom.hypb (.imp (.atom a) (.atom b))} :
      Multiset (DyckhoffAtom Atom)) = Δ at h
  cases h with
  | init =>
    have hmem : DyckhoffAtom.pvb (.atom b) ∈
        ({DyckhoffAtom.hypb (.imp (.atom a) (.atom b))} : Multiset (DyckhoffAtom Atom)) := by
      rw [hΔ]; exact Multiset.mem_singleton_self _
    simp at hmem
  | initBang hm => exact False.elim hm
  | unfold hcl hsub =>
    cases hcl with
    | init _ =>
      rcases uniform_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, _⟩
      have h1 := pvb_hypb_only h₁
      subst h1
      have hmem : DyckhoffAtom.hypb (.atom b) ∈
          ({DyckhoffAtom.hypb (.imp (.atom a) (.atom b))} : Multiset (DyckhoffAtom Atom)) := by
        rw [hΔ, hsplit]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
      simp at hmem
    | impL A B _ =>
      rcases uniform_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, hrest⟩
      have h1 := pvb_hypb_only h₁
      subst h1
      have hmem : DyckhoffAtom.hypb (.imp A B) ∈
          ({DyckhoffAtom.hypb (.imp (.atom a) (.atom b))} : Multiset (DyckhoffAtom Atom)) := by
        rw [hΔ, hsplit]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
      have hAB : ImpForm.imp A B = .imp (.atom a) (.atom b) := by simpa using hmem
      cases hAB
      have hΔ₂ : Δ₂ = 0 := by
        have hsum : {.hypb (.imp (.atom a) (.atom b))} + Δ₂ =
            ({.hypb (.imp (.atom a) (.atom b))} : Multiset (DyckhoffAtom Atom)) + 0 := by
          simpa using (hΔ.trans hsplit).symm
        exact (Multiset.add_right_inj (s := {.hypb (.imp (.atom a) (.atom b))})).mp hsum
      subst hΔ₂
      rcases uniform_tensor_inv hrest with ⟨Δ₂₁, Δ₂₂, hsplit2, h₂, _⟩
      have hcard := congrArg Multiset.card hsplit2.symm
      rw [Multiset.card_add, Multiset.card_zero] at hcard
      have h21 : Δ₂₁ = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hcard)
      subst h21
      have hEq := pvb_pvbImp_atom_only (fun _ hx => by simp at hx) h₂
      exact Multiset.singleton_ne_zero _ hEq.symm

/-- The counterexample formula `A → ((A → (A → B)) → B)` is unprovable in the purported
optimization `pvb` for any distinct atoms `a ≠ b` (`main.tex:397–400`). -/
theorem not_pvb_counterexampleForm {Atom : Type u} {a b : Atom} (hab : a ≠ b) :
    ¬ UniformProof (pvbProgram Atom) ∅ 0 (.atom (.pvb (counterexampleForm a b))) := by
  intro h0
  have h1 :
      UniformProof (pvbProgram Atom) ∅ {.hypb (.atom a)}
        (.atom (.pvb (.imp (.imp (.atom a) (.imp (.atom a) (.atom b))) (.atom b)))) := by
    generalize hΔ0 : (0 : Multiset (DyckhoffAtom Atom)) = Δ0 at h0
    cases h0 with
    | init => exact absurd hΔ0 (Multiset.singleton_ne_zero _).symm
    | initBang hm => exact False.elim hm
    | unfold hcl hsub =>
      cases hcl with
      | impR _ _ =>
        cases hsub with
        | lolli hbody => simpa [← hΔ0] using hbody
      | init _ =>
        rcases uniform_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, _⟩
        have hEq := pvb_hypb_only h₁
        subst hEq
        have hcard := congrArg Multiset.card (hΔ0.trans hsplit)
        simp at hcard
      | impL _ _ _ =>
        rcases uniform_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, _⟩
        have hEq := pvb_hypb_only h₁
        subst hEq
        have hcard := congrArg Multiset.card (hΔ0.trans hsplit)
        simp at hcard
  have h2 :
      UniformProof (pvbProgram Atom) ∅
        ({.hypb (.imp (.atom a) (.imp (.atom a) (.atom b))), .hypb (.atom a)} :
          Multiset (DyckhoffAtom Atom))
        (.atom (.pvb (.atom b))) := by
    generalize hΔ1 : ({DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) = Δ1 at h1
    cases h1 with
    | init =>
      have hmem :
          DyckhoffAtom.pvb (.imp (.imp (.atom a) (.imp (.atom a) (.atom b))) (.atom b)) ∈
            ({DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) := by
        rw [hΔ1]; exact Multiset.mem_singleton_self _
      simp at hmem
    | initBang hm => exact False.elim hm
    | unfold hcl hsub =>
      cases hcl with
      | impR _ _ =>
        cases hsub with
        | lolli hbody => simpa [← hΔ1] using hbody
      | init _ =>
        rcases uniform_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, _⟩
        have hEq := pvb_hypb_only h₁
        subst hEq
        have hmem :
            DyckhoffAtom.hypb (.imp (.imp (.atom a) (.imp (.atom a) (.atom b))) (.atom b)) ∈
              ({DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) := by
          rw [hΔ1, hsplit]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
        simp at hmem
      | impL A B _ =>
        rcases uniform_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, _⟩
        have hEq := pvb_hypb_only h₁
        subst hEq
        have hmem : DyckhoffAtom.hypb (.imp A B) ∈
            ({DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) := by
          rw [hΔ1, hsplit]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
        simp at hmem
  generalize hΔ2 :
      ({DyckhoffAtom.hypb (.imp (.atom a) (.imp (.atom a) (.atom b))),
        DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) = Δ2 at h2
  cases h2 with
  | init =>
    have hmem : DyckhoffAtom.pvb (.atom b) ∈
        ({DyckhoffAtom.hypb (.imp (.atom a) (.imp (.atom a) (.atom b))),
          DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) := by
      rw [hΔ2]; exact Multiset.mem_singleton_self _
    simp at hmem
  | initBang hm => exact False.elim hm
  | unfold hcl hsub =>
    cases hcl with
    | init _ =>
      rcases uniform_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, _⟩
      have hEq := pvb_hypb_only h₁
      subst hEq
      have hmem : DyckhoffAtom.hypb (.atom b) ∈
          ({DyckhoffAtom.hypb (.imp (.atom a) (.imp (.atom a) (.atom b))),
            DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) := by
        rw [hΔ2, hsplit]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
      simp [hab.symm] at hmem
    | impL A B _ =>
      rcases uniform_tensor_inv hsub with ⟨Δ₁, Δrest, hsplit, h₁, hrest⟩
      have hEq := pvb_hypb_only h₁
      subst hEq
      have hmem : DyckhoffAtom.hypb (.imp A B) ∈
          ({DyckhoffAtom.hypb (.imp (.atom a) (.imp (.atom a) (.atom b))),
            DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) := by
        rw [hΔ2, hsplit]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
      have hAB : ImpForm.imp A B = .imp (.atom a) (.imp (.atom a) (.atom b)) := by
        simpa using hmem
      cases hAB
      have hRestEq : Δrest = {.hypb (.atom a)} := by
        have hsum :
            {.hypb (.imp (.atom a) (.imp (.atom a) (.atom b)))} + Δrest =
              {.hypb (.imp (.atom a) (.imp (.atom a) (.atom b)))} +
                ({.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) := by
          simpa [Multiset.singleton_add] using (hΔ2.trans hsplit).symm
        exact (Multiset.add_right_inj
          (s := {.hypb (.imp (.atom a) (.imp (.atom a) (.atom b)))})).mp hsum
      subst hRestEq
      rcases uniform_tensor_inv hrest with ⟨Δ₂₁, Δ₂₂, hsplit2, h₂, h₃⟩
      have hAll : ∀ x ∈ Δ₂₁, ∃ G, x = .hypb G := by
        intro x hx
        have hm : x ∈ ({DyckhoffAtom.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) := by
          rw [hsplit2]
          exact Multiset.mem_add.mpr (Or.inl hx)
        exact ⟨.atom a, by simpa using hm⟩
      have h21 : Δ₂₁ = {.hypb (.atom a)} := pvb_pvbImp_atom_only hAll h₂
      subst h21
      have h22 : Δ₂₂ = 0 := by
        have hsum : {.hypb (.atom a)} + Δ₂₂ =
            ({.hypb (.atom a)} : Multiset (DyckhoffAtom Atom)) + 0 := by
          simpa using hsplit2.symm
        exact (Multiset.add_right_inj (s := {.hypb (.atom a)})).mp hsum
      subst h22
      exact not_pvb_single_imp (by simpa using uniform_lolli_inv h₃)

/-- IO-system unprovability of `counterexampleForm` in `pvb` for `a ≠ b`. -/
theorem not_pvb_counterexampleForm_io {Atom : Type u} {a b : Atom} (hab : a ≠ b) :
    ¬ IOProof (pvbProgram Atom) [] [] (.atom (.pvb (counterexampleForm a b))) := by
  intro hIO
  rcases ioProof_sound hIO with ⟨c, hd, hU⟩
  cases hd
  exact not_pvb_counterexampleForm hab (by simpa using hU)

/-- Refutation of the motivating conjecture `∀ A : form, pv(A) ⊃ pvb(A)` (`main.tex:390–400`)
for any nontrivial type of propositional atoms. -/
theorem not_pv_implies_pvb {Atom : Type u} [Nontrivial Atom] :
    ¬ (∀ F : ImpForm Atom,
        UniformProof (pvProgram Atom) ∅ 0 (.atom (.pv F)) →
        UniformProof (pvbProgram Atom) ∅ 0 (.atom (.pvb F))) := by
  rcases exists_pair_ne Atom with ⟨a, b, hab⟩
  intro hall
  exact not_pvb_counterexampleForm hab (hall (counterexampleForm a b) (pv_counterexampleForm a b))

/-- End-to-end instantiation of the FPC-driven PBT refutation query from Section 2.1
(`main.tex:728–732`) refuting `∀ F, pv(F) → pvb(F)` using height certificates over `ℕ`. -/
theorem dyckhoff_pbt_refutation :
    ∃ (n : ℕ) (F : ImpForm ℕ),
      FPCProof (heightExperts (formProgram ℕ)) n [] [] (.atom (.form F)) ∧
      FPCProof (heightExperts (pvProgram ℕ)) n [] [] (.atom (.pv F)) ∧
      ¬ IOProof (pvbProgram ℕ) [] [] (.atom (.pvb F)) ∧
      ¬ (∀ G : ImpForm ℕ,
          IOProof (pvProgram ℕ) [] [] (.atom (.pv G)) →
          IOProof (pvbProgram ℕ) [] [] (.atom (.pvb G))) := by
  let F := counterexampleForm (0 : ℕ) 1
  have hPvIO : IOProof (pvProgram ℕ) [] [] (.atom (.pv F)) :=
    (pv_adequate_io F).mp (ljf_counterexampleForm 0 1)
  rcases ioProof_iff_exists_height.mp hPvIO with ⟨nPv, hPvH⟩
  let n := max 5 nPv
  have hFormH : FPCProof (heightExperts (formProgram ℕ)) n [] [] (.atom (.form F)) :=
    fpcProof_height_mono (le_max_left 5 nPv) (form_counterexampleForm_height 0 1)
  have hPvHn : FPCProof (heightExperts (pvProgram ℕ)) n [] [] (.atom (.pv F)) :=
    fpcProof_height_mono (le_max_right 5 nPv) hPvH
  have hNotPvb : ¬ IOProof (pvbProgram ℕ) [] [] (.atom (.pvb F)) :=
    not_pvb_counterexampleForm_io (by decide : (0 : ℕ) ≠ 1)
  have hRef := pbt_counterexample_refutes
    (τ := fun _ : ImpForm ℕ => True)
    (Psem := fun G => IOProof (pvProgram ℕ) [] [] (.atom (.pv G)))
    (Qsem := fun G => IOProof (pvbProgram ℕ) [] [] (.atom (.pvb G)))
    (encτ := fun G => .atom (.form G))
    (encP := fun G => .atom (.pv G))
    (encQ := fun G => .atom (.pvb G))
    (heightExperts_soundFor (formProgram ℕ))
    (heightExperts_soundFor (pvProgram ℕ))
    (fun _ _ => trivial)
    (fun _ h => h)
    (fun _ h => h)
    hFormH hPvHn hNotPvb
  refine ⟨n, F, hFormH, hPvHn, hNotPvb, ?_⟩
  intro hall
  exact hRef (fun G h => hall G h.2)

end Papers.arxiv_2108_01610
