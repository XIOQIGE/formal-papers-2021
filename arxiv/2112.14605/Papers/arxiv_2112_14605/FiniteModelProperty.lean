/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhang, "On the Relational Translation
   Method for Propositional Modal Logics", arXiv:2112.14605, https://arxiv.org/abs/2112.14605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14605.ModalCube
import Mathlib.Data.Finset.Max

/-!
# Finite Model Property for All 15 Modal Cube Logics and S4–S5 Reductions

This module formalizes the finite model property results of Section 2.1 and the S4–S5 modal
reductions used in Section 3 of *On the Relational Translation Method for Propositional Modal
Logics* (arXiv:2112.14605):

1. Every modal logic among all 15 systems of the Modal Cube has the **finite model property**
   (`ModalSystem.fmp_satisfiable`, `ModalSystem.valid_iff_all_fin_valid`), proved via minimal
   filtration (`{K, D, T, B, DB, TB}`), transitive filtration (`{Four, D4, S4}`), and finite
   Euclidean submodel selection (`{Five, D5, K45, D45, KB5, S5}`).
2. Sharp **S5 small-model bound** (`s5_small_finite_model`, `main.tex:78`): every formula `φ`
   satisfiable in **S5** has an **S5** model of size `1 ≤ k ≤ formulaLength φ`.
3. Sharp **S4–S5 validity and satisfiability theorems** (`s5_valid_iff_s4_diamond_box_valid`,
   `s5_sat_iff_s4_box_diamond_sat`), supplying the exact repairs for the flawed satisfiability
   remark at `main.tex:178`.
-/

public section

universe u v w w'

open Cslib.Logic Cslib.Logic.Modal
open scoped InferenceSystem Proposition

namespace Papers.arxiv_2112_14605

/-! ### Formula Measures and Subformula Closure -/

/-- Syntactic connective count of a unimodal formula (`main.tex:78`). -/
@[expose]
def formulaLength {Atom : Type v} : Unimodal.Proposition Atom → ℕ
  | Proposition.atom _ => 1
  | Proposition.false => 1
  | Proposition.not φ => 1 + formulaLength φ
  | Proposition.or φ₁ φ₂ => 1 + formulaLength φ₁ + formulaLength φ₂
  | Proposition.triangle _ φs => 1 + formulaLength (φs default)

/-- List of all subformulas of a unimodal formula. -/
@[expose]
def subformulas {Atom : Type v} : Unimodal.Proposition Atom → List (Unimodal.Proposition Atom)
  | Proposition.atom a => [Proposition.atom a]
  | Proposition.false => [Proposition.false]
  | Proposition.not φ => Proposition.not φ :: subformulas φ
  | Proposition.or φ₁ φ₂ =>
    Proposition.or φ₁ φ₂ :: (subformulas φ₁ ++ subformulas φ₂)
  | Proposition.triangle op φs =>
    Proposition.triangle op φs :: subformulas (φs default)

/-- List of inner bodies of all primitive diamond (`triangle`) subformulas. -/
@[expose]
def diamondBodies {Atom : Type v} : Unimodal.Proposition Atom → List (Unimodal.Proposition Atom)
  | Proposition.atom _ => []
  | Proposition.false => []
  | Proposition.not φ => diamondBodies φ
  | Proposition.or φ₁ φ₂ => diamondBodies φ₁ ++ diamondBodies φ₂
  | Proposition.triangle _ φs => φs default :: diamondBodies (φs default)

theorem formulaLength_pos {Atom : Type v} (φ : Unimodal.Proposition Atom) :
    1 ≤ formulaLength φ := by
  induction φ with
  | atom _ => exact le_rfl
  | false => exact le_rfl
  | not _ _ => exact Nat.le_add_right 1 _
  | or φ₁ φ₂ _ _ =>
    dsimp only [formulaLength]
    omega
  | triangle _ _ _ => exact Nat.le_add_right 1 _

theorem subformulas_length {Atom : Type v} (φ : Unimodal.Proposition Atom) :
    (subformulas φ).length = formulaLength φ := by
  induction φ with
  | atom _ => rfl
  | false => rfl
  | not φ ih => simp [subformulas, formulaLength, ih, Nat.add_comm]
  | or φ₁ φ₂ ih₁ ih₂ => simp [subformulas, formulaLength, ih₁, ih₂]; omega
  | triangle op φs ih =>
    simp only [subformulas, formulaLength, List.length_cons, ih default]
    omega

theorem one_add_diamondBodies_length_le {Atom : Type v} (φ : Unimodal.Proposition Atom) :
    1 + (diamondBodies φ).length ≤ formulaLength φ := by
  induction φ with
  | atom _ => simp [diamondBodies, formulaLength]
  | false => simp [diamondBodies, formulaLength]
  | not φ ih =>
    simp [diamondBodies, formulaLength]
    omega
  | or φ₁ φ₂ ih₁ ih₂ =>
    have h₁ := ih₁
    have h₂ := ih₂
    simp only [diamondBodies, List.length_append, formulaLength]
    omega
  | triangle op φs ih =>
    have h := ih default
    simp only [diamondBodies, List.length_cons, formulaLength]
    omega

theorem self_mem_subformulas {Atom : Type v} (φ : Unimodal.Proposition Atom) :
    φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

theorem mem_subformulas_not {Atom : Type v} {φ ψ : Unimodal.Proposition Atom}
    (h : Proposition.not ψ ∈ subformulas φ) : ψ ∈ subformulas φ := by
  induction φ with
  | atom _ => simp [subformulas] at h
  | false => simp [subformulas] at h
  | not χ ih =>
    simp only [subformulas, List.mem_cons] at h
    rcases h with h1 | hmem
    · cases h1
      exact List.mem_cons_of_mem _ (self_mem_subformulas _)
    · exact List.mem_cons_of_mem _ (ih hmem)
  | or χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h
    rcases h with h1 | h2
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h1))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h2))
  | triangle op χs ih =>
    simp only [subformulas, List.mem_cons, reduceCtorEq, false_or] at h
    exact List.mem_cons_of_mem _ (ih default h)

theorem mem_subformulas_or {Atom : Type v} {φ ψ₁ ψ₂ : Unimodal.Proposition Atom}
    (h : Proposition.or ψ₁ ψ₂ ∈ subformulas φ) :
    ψ₁ ∈ subformulas φ ∧ ψ₂ ∈ subformulas φ := by
  induction φ with
  | atom _ => simp [subformulas] at h
  | false => simp [subformulas] at h
  | not χ ih =>
    simp only [subformulas, List.mem_cons, reduceCtorEq, false_or] at h
    exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
  | or χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h
    rcases h with h1 | h1 | h2
    · cases h1
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas _)),
        List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas _))⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h1).1),
        List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h1).2)⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h2).1),
        List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h2).2)⟩
  | triangle op χs ih =>
    simp only [subformulas, List.mem_cons, reduceCtorEq, false_or] at h
    exact ⟨List.mem_cons_of_mem _ (ih default h).1, List.mem_cons_of_mem _ (ih default h).2⟩

theorem mem_subformulas_triangle {Atom : Type v} {φ : Unimodal.Proposition Atom}
    {op : (τUnimodal Atom).A} {ψs : (τUnimodal Atom).B op → Unimodal.Proposition Atom}
    (h : Proposition.triangle op ψs ∈ subformulas φ) :
    ψs default ∈ subformulas φ ∧ ψs default ∈ diamondBodies φ := by
  induction φ with
  | atom _ => simp [subformulas] at h
  | false => simp [subformulas] at h
  | not χ ih =>
    simp only [subformulas, List.mem_cons, reduceCtorEq, false_or] at h
    exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
  | or χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h
    rcases h with h1 | h2
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h1).1),
        List.mem_append_left _ (ih₁ h1).2⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h2).1),
        List.mem_append_right _ (ih₂ h2).2⟩
  | triangle op' χs ih =>
    simp only [subformulas, List.mem_cons] at h
    rcases h with h1 | hmem
    · cases h1
      exact ⟨List.mem_cons_of_mem _ (self_mem_subformulas _), List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ (ih default hmem).1,
        List.mem_cons_of_mem _ (ih default hmem).2⟩

/-! ### Filtration and Euclidean Submodel Constructions -/

/-- Subformula equivalence of worlds in a Kripke model relative to `φ`. -/
private def subEqv {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (φ : Unimodal.Proposition Atom) : Setoid World where
  r u v := ∀ ψ ∈ subformulas φ, Satisfies m u ψ ↔ Satisfies m v ψ
  iseqv :=
    ⟨fun _ _ _ => Iff.rfl, fun h ψ hψ => (h ψ hψ).symm,
     fun h₁ h₂ ψ hψ => (h₁ ψ hψ).trans (h₂ ψ hψ)⟩

private theorem finite_quotient_subEqv {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (φ : Unimodal.Proposition Atom) :
    Finite (Quotient (subEqv m φ)) := by
  classical
  let f : Quotient (subEqv m φ) → (subformulas φ).toFinset → Bool :=
    Quotient.lift
      (fun u ψ => decide (Satisfies m u ψ.1))
      (fun u v huv => by
        funext ψ
        exact decide_eq_decide.mpr (huv ψ.1 (List.mem_toFinset.mp ψ.2)))
  refine Finite.of_injective f fun q₁ q₂ h => ?_
  induction q₁ using Quotient.ind with | _ u =>
  induction q₂ using Quotient.ind with | _ v =>
  apply Quotient.sound
  intro ψ hψ
  have hval := congrArg (fun g => g ⟨ψ, List.mem_toFinset.mpr hψ⟩) h
  exact decide_eq_decide.mp hval

private def filtModel {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) {φ : Unimodal.Proposition Atom}
    (rf : Quotient (subEqv m φ) → Quotient (subEqv m φ) → Prop) :
    Unimodal.Model (Quotient (subEqv m φ)) Atom where
  r _ q₁ qs := rf q₁ (qs default)
  v q a := m.v q.out a

private theorem filtModel_satisfies_iff {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (φ : Unimodal.Proposition Atom)
    (rf : Quotient (subEqv m φ) → Quotient (subEqv m φ) → Prop)
    (hlow : ∀ u v : World, m.rel u v → rf ⟦u⟧ ⟦v⟧)
    (hhigh : ∀ (u v : World) (op : (τUnimodal Atom).A)
      (ψs : (τUnimodal Atom).B op → Unimodal.Proposition Atom),
      Proposition.triangle op ψs ∈ subformulas φ →
      rf ⟦u⟧ ⟦v⟧ → Satisfies m v (ψs default) → Satisfies m u (Proposition.triangle op ψs)) :
    ∀ {ψ : Unimodal.Proposition Atom}, ψ ∈ subformulas φ → ∀ u : World,
      Satisfies (filtModel m rf) (Quotient.mk (subEqv m φ) u) ψ ↔ Satisfies m u ψ := by
  intro ψ
  induction ψ with
  | atom a =>
    intro hmem u
    change m.v (Quotient.out ⟦u⟧) a ↔ Satisfies m u (Proposition.atom a)
    have hout : (subEqv m φ).r (Quotient.mk (subEqv m φ) u).out u :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (subEqv m φ) u))
    exact hout (Proposition.atom a) hmem
  | false =>
    intro _ _
    exact Iff.rfl
  | not χ ih =>
    intro hmem u
    exact (ih (mem_subformulas_not hmem) u).not
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hmem u
    have h12 := mem_subformulas_or hmem
    change Satisfies (filtModel m rf) (Quotient.mk (subEqv m φ) u) (ψ₁ ∨ ψ₂) ↔
      Satisfies m u (ψ₁ ∨ ψ₂)
    rw [derivation_def, Satisfies.or_iff_or, derivation_def, Satisfies.or_iff_or,
      ← derivation_def, ← derivation_def]
    exact or_congr (ih₁ h12.1 u) (ih₂ h12.2 u)
  | triangle op ψs ih =>
    intro hmem u
    have hinner := (mem_subformulas_triangle hmem).1
    change Satisfies (filtModel m rf) (Quotient.mk (subEqv m φ) u)
        (HasTriangle.triangle op ψs) ↔
      Satisfies m u (HasTriangle.triangle op ψs)
    rw [derivation_def, Satisfies.triangle_iff_exists, derivation_def,
      Satisfies.triangle_iff_exists]
    constructor
    · rintro ⟨qs, hacc, hsat⟩
      induction hq : qs default using Quotient.ind with | _ v =>
      have hacc' : rf ⟦u⟧ ⟦v⟧ := by
        change rf ⟦u⟧ (qs default) at hacc
        rwa [hq] at hacc
      have hv : Satisfies m v (ψs default) := by
        have hsat0 := hsat default
        rw [hq] at hsat0
        exact (ih default hinner v).mp hsat0
      have htri := hhigh u v op ψs hmem hacc' hv
      change Satisfies m u (HasTriangle.triangle op ψs) at htri
      rw [derivation_def, Satisfies.triangle_iff_exists] at htri
      exact htri
    · rintro ⟨ws, hacc, hsat⟩
      have hacc' : m.rel u (ws default) := by
        change m.toFrame.r op u ws at hacc
        rwa [PFunctor.Unary.fun_eq_const op ws] at hacc
      refine ⟨fun _ => ⟦ws default⟧, hlow u (ws default) hacc', fun i => ?_⟩
      rw [Subsingleton.elim i default]
      exact (ih default hinner (ws default)).mpr (hsat default)

private def smallestFiltRel {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (φ : Unimodal.Proposition Atom)
    (q₁ q₂ : Quotient (subEqv m φ)) : Prop :=
  ∃ u v : World, ⟦u⟧ = q₁ ∧ ⟦v⟧ = q₂ ∧ m.rel u v

private def transFiltRel {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (φ : Unimodal.Proposition Atom)
    (q₁ q₂ : Quotient (subEqv m φ)) : Prop :=
  ∀ (op : (τUnimodal Atom).A) (ψs : (τUnimodal Atom).B op → Unimodal.Proposition Atom),
    Proposition.triangle op ψs ∈ subformulas φ →
    (Satisfies m q₂.out (ψs default) ∨ Satisfies m q₂.out (Proposition.triangle op ψs)) →
    Satisfies m q₁.out (Proposition.triangle op ψs)

private theorem fmp_quotient_to_fin {World : Type w} {Atom : Type v}
    (S : ModalSystem) (m' : Unimodal.Model World Atom) (w₀ : World) (hfin : Finite World)
    (hm' : S.ModelCond m') (φ : Unimodal.Proposition Atom) (hsat : Satisfies m' w₀ φ) :
    ∃ (n : ℕ) (mf : Unimodal.Model (Fin n) Atom) (wf : Fin n),
      0 < n ∧ S.ModelCond mf ∧ Satisfies mf wf φ := by
  let _ : Fintype World := Fintype.ofFinite World
  let e := Fintype.equivFin World
  have hpos : 0 < Fintype.card World := Fintype.card_pos_iff.mpr ⟨w₀⟩
  refine ⟨Fintype.card World, comapModel m' e.symm, e w₀, hpos,
    comapModel_modelCond S m' e.symm e.symm.surjective hm', ?_⟩
  rw [satisfies_comapModel m' e.symm e.symm.surjective φ (e w₀)]
  simpa using hsat

private theorem fmp_smallest_filtration {World : Type w} {Atom : Type v}
    (S : ModalSystem) (hS : S = .K ∨ S = .D ∨ S = .T ∨ S = .B ∨ S = .DB ∨ S = .TB)
    (m : Unimodal.Model World Atom) (hm : S.ModelCond m)
    (w₀ : World) (φ : Unimodal.Proposition Atom) (hsat : Satisfies m w₀ φ) :
    ∃ (n : ℕ) (mf : Unimodal.Model (Fin n) Atom) (wf : Fin n),
      0 < n ∧ S.ModelCond mf ∧ Satisfies mf wf φ := by
  let m' := filtModel m (smallestFiltRel m φ)
  have hlow : ∀ u v : World, m.rel u v → smallestFiltRel m φ ⟦u⟧ ⟦v⟧ :=
    fun u v huv => ⟨u, v, rfl, rfl, huv⟩
  have hhigh : ∀ (u v : World) (op : (τUnimodal Atom).A)
      (ψs : (τUnimodal Atom).B op → Unimodal.Proposition Atom),
      Proposition.triangle op ψs ∈ subformulas φ →
      smallestFiltRel m φ ⟦u⟧ ⟦v⟧ → Satisfies m v (ψs default) →
      Satisfies m u (Proposition.triangle op ψs) := by
    rintro u v op ψs hmem ⟨u', v', hu', hv', huv'⟩ hvsat
    have hev' : (subEqv m φ).r v' v := Quotient.exact hv'
    have heu' : (subEqv m φ).r u' u := Quotient.exact hu'
    have hinner := (mem_subformulas_triangle hmem).1
    have hv'sat : Satisfies m v' (ψs default) := (hev' (ψs default) hinner).mpr hvsat
    have hu'sat : Satisfies m u' (Proposition.triangle op ψs) := by
      change Satisfies m u' (HasTriangle.triangle op ψs)
      rw [derivation_def, Satisfies.triangle_iff_exists]
      exact ⟨fun _ => v', huv', fun i => by rw [Subsingleton.elim i default]; exact hv'sat⟩
    exact (heu' _ hmem).mp hu'sat
  have hsat' : Satisfies m' ⟦w₀⟧ φ :=
    (filtModel_satisfies_iff m φ (smallestFiltRel m φ) hlow hhigh
      (self_mem_subformulas φ) w₀).mpr hsat
  have hD : Relation.Serial m.rel → Relation.Serial m'.rel := fun ⟨hd⟩ =>
    ⟨fun q => by
      induction q using Quotient.ind with | _ u =>
      obtain ⟨v, huv⟩ := hd u
      exact ⟨⟦v⟧, u, v, rfl, rfl, huv⟩⟩
  have hT : Std.Refl m.rel → Std.Refl m'.rel := fun ⟨ht⟩ =>
    ⟨fun q => by
      induction q using Quotient.ind with | _ u =>
      exact ⟨u, u, rfl, rfl, ht u⟩⟩
  have hB : Std.Symm m.rel → Std.Symm m'.rel := fun ⟨hb⟩ =>
    ⟨fun q₁ q₂ ⟨u, v, h1, h2, huv⟩ => ⟨v, u, h2, h1, hb u v huv⟩⟩
  have hm' : S.ModelCond m' := by
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact hD ((ModalSystem.modelCond_D m).mp hm)
    · exact hT ((ModalSystem.modelCond_T m).mp hm)
    · exact hB ((ModalSystem.modelCond_B m).mp hm)
    · rcases (ModalSystem.modelCond_DB m).mp hm with ⟨hd, hb⟩
      exact (ModalSystem.modelCond_DB m').mpr ⟨hD hd, hB hb⟩
    · rcases (ModalSystem.modelCond_TB m).mp hm with ⟨ht, hb⟩
      exact (ModalSystem.modelCond_TB m').mpr ⟨hT ht, hB hb⟩
  exact fmp_quotient_to_fin S m' ⟦w₀⟧ (finite_quotient_subEqv m φ) hm' φ hsat'

private theorem fmp_transitive_filtration {World : Type w} {Atom : Type v}
    (S : ModalSystem) (hS : S = .Four ∨ S = .D4 ∨ S = .S4)
    (m : Unimodal.Model World Atom) (hm : S.ModelCond m)
    (w₀ : World) (φ : Unimodal.Proposition Atom) (hsat : Satisfies m w₀ φ) :
    ∃ (n : ℕ) (mf : Unimodal.Model (Fin n) Atom) (wf : Fin n),
      0 < n ∧ S.ModelCond mf ∧ Satisfies mf wf φ := by
  have htrans : IsTrans World m.rel := by
    rcases hS with rfl | rfl | rfl
    · exact (ModalSystem.modelCond_Four m).mp hm
    · exact ((ModalSystem.modelCond_D4 m).mp hm).2
    · exact ((ModalSystem.modelCond_S4 m).mp hm).2
  let m' := filtModel m (transFiltRel m φ)
  have hlow : ∀ u v : World, m.rel u v → transFiltRel m φ ⟦u⟧ ⟦v⟧ := by
    intro u v huv op ψs hmem hor
    have hinner := (mem_subformulas_triangle hmem).1
    have houtu : (subEqv m φ).r (Quotient.mk (subEqv m φ) u).out u :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (subEqv m φ) u))
    have houtv : (subEqv m φ).r (Quotient.mk (subEqv m φ) v).out v :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (subEqv m φ) v))
    refine (houtu _ hmem).mpr ?_
    change Satisfies m u (HasTriangle.triangle op ψs)
    rw [derivation_def, Satisfies.triangle_iff_exists]
    rcases hor with hv | hdiam
    · exact ⟨fun _ => v, huv, fun i => by
        rw [Subsingleton.elim i default]
        exact (houtv _ hinner).mp hv⟩
    · have hdiamv : Satisfies m v (Proposition.triangle op ψs) :=
        (houtv _ hmem).mp hdiam
      change Satisfies m v (HasTriangle.triangle op ψs) at hdiamv
      rw [derivation_def, Satisfies.triangle_iff_exists] at hdiamv
      obtain ⟨ws, hvw, hwsat⟩ := hdiamv
      have hvw' : m.rel v (ws default) := by
        change m.toFrame.r op v ws at hvw
        rwa [PFunctor.Unary.fun_eq_const op ws] at hvw
      exact ⟨fun _ => ws default, htrans.trans u v (ws default) huv hvw', hwsat⟩
  have hhigh : ∀ (u v : World) (op : (τUnimodal Atom).A)
      (ψs : (τUnimodal Atom).B op → Unimodal.Proposition Atom),
      Proposition.triangle op ψs ∈ subformulas φ →
      transFiltRel m φ ⟦u⟧ ⟦v⟧ → Satisfies m v (ψs default) →
      Satisfies m u (Proposition.triangle op ψs) := by
    intro u v op ψs hmem hrel hvsat
    have hinner := (mem_subformulas_triangle hmem).1
    have houtu : (subEqv m φ).r (Quotient.mk (subEqv m φ) u).out u :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (subEqv m φ) u))
    have houtv : (subEqv m φ).r (Quotient.mk (subEqv m φ) v).out v :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (subEqv m φ) v))
    exact (houtu _ hmem).mp (hrel op ψs hmem (Or.inl ((houtv _ hinner).mpr hvsat)))
  have hsat' : Satisfies m' ⟦w₀⟧ φ :=
    (filtModel_satisfies_iff m φ (transFiltRel m φ) hlow hhigh
      (self_mem_subformulas φ) w₀).mpr hsat
  have h4' : IsTrans (Quotient (subEqv m φ)) m'.rel :=
    ⟨fun q₁ q₂ q₃ h12 h23 op ψs hmem hor =>
      h12 op ψs hmem (Or.inr (h23 op ψs hmem hor))⟩
  have hD' : Relation.Serial m.rel → Relation.Serial m'.rel := fun ⟨hd⟩ =>
    ⟨fun q => by
      induction q using Quotient.ind with | _ u =>
      obtain ⟨v, huv⟩ := hd u
      exact ⟨⟦v⟧, hlow u v huv⟩⟩
  have hT' : Std.Refl m.rel → Std.Refl m'.rel := fun ⟨ht⟩ =>
    ⟨fun q => by
      induction q using Quotient.ind with | _ u =>
      exact hlow u u (ht u)⟩
  have hm' : S.ModelCond m' := by
    rcases hS with rfl | rfl | rfl
    · exact (ModalSystem.modelCond_Four m').mpr h4'
    · exact (ModalSystem.modelCond_D4 m').mpr ⟨hD' ((ModalSystem.modelCond_D4 m).mp hm).1, h4'⟩
    · exact (ModalSystem.modelCond_S4 m').mpr ⟨hT' ((ModalSystem.modelCond_S4 m).mp hm).1, h4'⟩
  exact fmp_quotient_to_fin S m' ⟦w₀⟧ (finite_quotient_subEqv m φ) hm' φ hsat'

private theorem euclidean_submodel_truth {World : Type w} {Atom : Type v}
    (φ : Unimodal.Proposition Atom)
    (m : Unimodal.Model World Atom) (_heucl : Relation.RightEuclidean m.rel)
    (P : World → Prop) (w₀ : World) (_hPw₀ : P w₀)
    (hw0witness : ∀ (op : (τUnimodal Atom).A)
      (ψs : (τUnimodal Atom).B op → Unimodal.Proposition Atom),
      Proposition.triangle op ψs ∈ subformulas φ →
      Satisfies m w₀ (Proposition.triangle op ψs) →
      ∃ y : World, P y ∧ m.rel w₀ y ∧ Satisfies m y (ψs default))
    (hother : ∀ (x : World) (op : (τUnimodal Atom).A)
      (ψs : (τUnimodal Atom).B op → Unimodal.Proposition Atom),
      P x → x ≠ w₀ → Proposition.triangle op ψs ∈ subformulas φ →
      Satisfies m x (Proposition.triangle op ψs) →
      ∃ y : World, P y ∧ m.rel x y ∧ Satisfies m y (ψs default)) :
    ∀ {ψ : Unimodal.Proposition Atom}, ψ ∈ subformulas φ → ∀ x : {w : World // P w},
      Satisfies (restrictModel m P) x ψ ↔ Satisfies m x.1 ψ := by
  intro ψ
  induction ψ with
  | atom _ => intro _ _; exact Iff.rfl
  | false => intro _ _; exact Iff.rfl
  | not χ ih => intro hmem x; exact (ih (mem_subformulas_not hmem) x).not
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hmem x
    have h12 := mem_subformulas_or hmem
    change Satisfies (restrictModel m P) x (ψ₁ ∨ ψ₂) ↔ Satisfies m x.1 (ψ₁ ∨ ψ₂)
    rw [derivation_def, Satisfies.or_iff_or, derivation_def, Satisfies.or_iff_or,
      ← derivation_def, ← derivation_def]
    exact or_congr (ih₁ h12.1 x) (ih₂ h12.2 x)
  | triangle op ψs ih =>
    intro hmem x
    have hinner := (mem_subformulas_triangle hmem).1
    change Satisfies (restrictModel m P) x (HasTriangle.triangle op ψs) ↔
      Satisfies m x.1 (HasTriangle.triangle op ψs)
    rw [derivation_def, Satisfies.triangle_iff_exists, derivation_def,
      Satisfies.triangle_iff_exists]
    constructor
    · rintro ⟨ys, hacc, hsat⟩
      refine ⟨fun _ => (ys default).1, hacc, fun i => ?_⟩
      rw [Subsingleton.elim i default]
      exact (ih default hinner (ys default)).mp (hsat default)
    · intro hsat
      have htri : Satisfies m x.1 (Proposition.triangle op ψs) := by
        change Satisfies m x.1 (HasTriangle.triangle op ψs)
        rw [derivation_def, Satisfies.triangle_iff_exists]
        exact hsat
      have ⟨y, hPy, hxy, hysat⟩ :
          ∃ y : World, P y ∧ m.rel x.1 y ∧ Satisfies m y (ψs default) := by
        by_cases hx : x.1 = w₀
        · rw [hx] at htri ⊢
          exact hw0witness op ψs hmem htri
        · exact hother x.1 op ψs x.2 hx hmem htri
      refine ⟨fun _ => ⟨y, hPy⟩, hxy, fun i => ?_⟩
      rw [Subsingleton.elim i default]
      exact (ih default hinner ⟨y, hPy⟩).mpr hysat

/-- **Sharp S5 Small Finite Model Property (`main.tex:78`)**: If a formula `φ` of length
`n = formulaLength φ` is satisfiable in an `S5` model, it has a finite `S5` model on `Fin k`
with `1 ≤ k ≤ formulaLength φ`. -/
theorem s5_small_finite_model {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (hm : ModalSystem.S5.ModelCond m)
    (w₀ : World) (φ : Unimodal.Proposition Atom) (hsat : Satisfies m w₀ φ) :
    ∃ (k : ℕ) (mk : Unimodal.Model (Fin k) Atom) (wk : Fin k),
      1 ≤ k ∧ k ≤ formulaLength φ ∧ ModalSystem.S5.ModelCond mk ∧ Satisfies mk wk φ := by
  classical
  have ht : Std.Refl m.rel := hm.1
  have h4 : IsTrans World m.rel := hm.2.1
  have h5 : Relation.RightEuclidean m.rel := hm.2.2
  have hb : Std.Symm m.rel := ⟨fun a _ hab => h5.rightEuclidean hab (ht.refl a)⟩
  let pick0 : Unimodal.Proposition Atom → World := fun χ =>
    if h : ∃ y : World, m.rel w₀ y ∧ Satisfies m y χ then Classical.choose h else w₀
  let witSet : Finset World := insert w₀ ((diamondBodies φ).map pick0).toFinset
  have hw0mem : w₀ ∈ witSet := Finset.mem_insert_self w₀ _
  have hcard : witSet.card ≤ formulaLength φ := by
    have h1 : witSet.card ≤ 1 + ((diamondBodies φ).map pick0).toFinset.card :=
      (Finset.card_insert_le _ _).trans_eq (Nat.add_comm _ 1)
    have h2 : ((diamondBodies φ).map pick0).toFinset.card ≤ (diamondBodies φ).length :=
      (List.toFinset_card_le _).trans_eq (List.length_map pick0)
    exact h1.trans ((Nat.add_le_add_left h2 1).trans (one_add_diamondBodies_length_le φ))
  have hrel_w0 : ∀ x ∈ witSet, m.rel w₀ x := by
    intro x hx
    simp only [witSet, Finset.mem_insert, List.mem_toFinset, List.mem_map] at hx
    rcases hx with hx0 | ⟨χ, _, rfl⟩
    · rw [hx0]
      exact ht.refl w₀
    · dsimp only [pick0]
      split_ifs with hex
      · exact (Classical.choose_spec hex).1
      · exact ht.refl w₀
  let P : World → Prop := fun x => x ∈ witSet
  have htruth := euclidean_submodel_truth φ m h5 P w₀ hw0mem
    (fun op ψs hmem htri => by
      change Satisfies m w₀ (HasTriangle.triangle op ψs) at htri
      rw [derivation_def, Satisfies.triangle_iff_exists] at htri
      obtain ⟨ws, hacc, hws⟩ := htri
      have hacc' : m.rel w₀ (ws default) := by
        change m.toFrame.r op w₀ ws at hacc
        rwa [PFunctor.Unary.fun_eq_const op ws] at hacc
      have hex : ∃ y, m.rel w₀ y ∧ Satisfies m y (ψs default) :=
        ⟨ws default, hacc', hws default⟩
      have hchi := (mem_subformulas_triangle hmem).2
      have hpick : pick0 (ψs default) = Classical.choose hex := by
        dsimp only [pick0]
        split_ifs
        rfl
      refine ⟨pick0 (ψs default), ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hchi))
      · rw [hpick]
        exact Classical.choose_spec hex)
    (fun x op ψs hPx _ hmem htri => by
      have hwx : m.rel w₀ x := hrel_w0 x hPx
      have hxw : m.rel x w₀ := hb.symm _ _ hwx
      change Satisfies m x (HasTriangle.triangle op ψs) at htri
      rw [derivation_def, Satisfies.triangle_iff_exists] at htri
      obtain ⟨ws, hacc, hws⟩ := htri
      have hacc' : m.rel x (ws default) := by
        change m.toFrame.r op x ws at hacc
        rwa [PFunctor.Unary.fun_eq_const op ws] at hacc
      have hex : ∃ y, m.rel w₀ y ∧ Satisfies m y (ψs default) :=
        ⟨ws default, h4.trans w₀ x (ws default) hwx hacc', hws default⟩
      have hchi := (mem_subformulas_triangle hmem).2
      have hspec := Classical.choose_spec hex
      have hpick : pick0 (ψs default) = Classical.choose hex := by
        dsimp only [pick0]
        split_ifs
        rfl
      refine ⟨pick0 (ψs default), ?_, ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hchi))
      · rw [hpick]
        exact h4.trans x w₀ _ hxw hspec.1
      · rw [hpick]
        exact hspec.2)
    (ψ := φ) (self_mem_subformulas φ) ⟨w₀, hw0mem⟩
  let m' := restrictModel m P
  have hsat' : Satisfies m' ⟨w₀, hw0mem⟩ φ := htruth.mpr hsat
  have hm' : ModalSystem.S5.ModelCond m' :=
    ⟨⟨fun ⟨x, _⟩ => ht.refl x⟩, ⟨fun ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ hab hbc => h4.trans a b c hab hbc⟩,
     ⟨fun hab hac => h5.rightEuclidean hab hac⟩⟩
  let e := Fintype.equivFin {x : World // P x}
  have hcard_sub : Fintype.card {x : World // P x} = witSet.card := Fintype.card_coe witSet
  have hpos : 1 ≤ Fintype.card {x : World // P x} :=
    Fintype.card_pos_iff.mpr ⟨⟨w₀, hw0mem⟩⟩
  refine ⟨Fintype.card {x : World // P x}, comapModel m' e.symm, e ⟨w₀, hw0mem⟩, hpos,
    hcard_sub.symm ▸ hcard, comapModel_modelCond .S5 m' e.symm e.symm.surjective hm', ?_⟩
  rw [satisfies_comapModel m' e.symm e.symm.surjective φ]
  simpa using hsat'

private theorem fmp_euclidean_non_s5 {World : Type w} {Atom : Type v}
    (S : ModalSystem) (hS : S = .Five ∨ S = .D5 ∨ S = .K45 ∨ S = .D45 ∨ S = .KB5)
    (m : Unimodal.Model World Atom) (hm : S.ModelCond m)
    (w₀ : World) (φ : Unimodal.Proposition Atom) (hsat : Satisfies m w₀ φ) :
    ∃ (n : ℕ) (mf : Unimodal.Model (Fin n) Atom) (wf : Fin n),
      0 < n ∧ S.ModelCond mf ∧ Satisfies mf wf φ := by
  classical
  have h5 : Relation.RightEuclidean m.rel := by
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact (ModalSystem.modelCond_Five m).mp hm
    · exact ((ModalSystem.modelCond_D5 m).mp hm).2
    · exact ((ModalSystem.modelCond_K45 m).mp hm).2
    · exact ((ModalSystem.modelCond_D45 m).mp hm).2.2
    · exact ((ModalSystem.modelCond_KB5 m).mp hm).2
  have inherit_cond : ∀ (P : World → Prop)
      (hser : Relation.Serial m.rel → Relation.Serial (restrictModel m P).rel),
      S.ModelCond (restrictModel m P) := by
    intro P hser
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact (ModalSystem.modelCond_Five _).mpr ⟨fun h1 h2 => h5.rightEuclidean h1 h2⟩
    · exact (ModalSystem.modelCond_D5 _).mpr
        ⟨hser ((ModalSystem.modelCond_D5 m).mp hm).1, ⟨fun h1 h2 => h5.rightEuclidean h1 h2⟩⟩
    · exact (ModalSystem.modelCond_K45 _).mpr
        ⟨⟨fun _ _ _ hab hbc => ((ModalSystem.modelCond_K45 m).mp hm).1.trans _ _ _ hab hbc⟩,
          ⟨fun h1 h2 => h5.rightEuclidean h1 h2⟩⟩
    · exact (ModalSystem.modelCond_D45 _).mpr
        ⟨hser ((ModalSystem.modelCond_D45 m).mp hm).1,
          ⟨fun _ _ _ hab hbc => ((ModalSystem.modelCond_D45 m).mp hm).2.1.trans _ _ _ hab hbc⟩,
          ⟨fun h1 h2 => h5.rightEuclidean h1 h2⟩⟩
    · exact (ModalSystem.modelCond_KB5 _).mpr
        ⟨⟨fun _ _ h => ((ModalSystem.modelCond_KB5 m).mp hm).1.symm _ _ h⟩,
          ⟨fun h1 h2 => h5.rightEuclidean h1 h2⟩⟩
  by_cases hsucc : ∃ v : World, m.rel w₀ v
  · obtain ⟨w₁, hw₀₁⟩ := hsucc
    let pick0 : Unimodal.Proposition Atom → World := fun χ =>
      if h : ∃ y, m.rel w₀ y ∧ Satisfies m y χ then Classical.choose h else w₁
    let pick1 : Unimodal.Proposition Atom → World := fun χ =>
      if h : ∃ y, m.rel w₁ y ∧ Satisfies m y χ then Classical.choose h else w₁
    let witList := (diamondBodies φ).map pick0 ++ (diamondBodies φ).map pick1
    let witSet : Finset World := insert w₀ (insert w₁ witList.toFinset)
    have hw0mem : w₀ ∈ witSet := Finset.mem_insert_self w₀ _
    have hw1mem : w₁ ∈ witSet := Finset.mem_insert_of_mem (Finset.mem_insert_self w₁ _)
    have hw1_rel_other : ∀ x ∈ witSet, x ≠ w₀ → m.rel w₁ x := by
      intro x hx hne
      simp only [witSet, witList, Finset.mem_insert, List.mem_toFinset,
        List.mem_append, List.mem_map] at hx
      rcases hx with rfl | rfl | ⟨χ, _, rfl⟩ | ⟨χ, _, rfl⟩
      · exact absurd rfl hne
      · exact h5.rightEuclidean hw₀₁ hw₀₁
      · dsimp only [pick0]
        split_ifs with hex
        · exact h5.rightEuclidean hw₀₁ (Classical.choose_spec hex).1
        · exact h5.rightEuclidean hw₀₁ hw₀₁
      · dsimp only [pick1]
        split_ifs with hex
        · exact (Classical.choose_spec hex).1
        · exact h5.rightEuclidean hw₀₁ hw₀₁
    let P : World → Prop := fun x => x ∈ witSet
    have htruth := euclidean_submodel_truth φ m h5 P w₀ hw0mem
      (fun op ψs hmem htri => by
        change Satisfies m w₀ (HasTriangle.triangle op ψs) at htri
        rw [derivation_def, Satisfies.triangle_iff_exists] at htri
        obtain ⟨ws, hacc, hws⟩ := htri
        have hacc' : m.rel w₀ (ws default) := by
          change m.toFrame.r op w₀ ws at hacc
          rwa [PFunctor.Unary.fun_eq_const op ws] at hacc
        have hex : ∃ y, m.rel w₀ y ∧ Satisfies m y (ψs default) :=
          ⟨ws default, hacc', hws default⟩
        have hchi := (mem_subformulas_triangle hmem).2
        have hpick : pick0 (ψs default) = Classical.choose hex := by
          dsimp only [pick0]
          split_ifs
          rfl
        refine ⟨pick0 (ψs default), ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem hchi))))
        · rw [hpick]
          exact Classical.choose_spec hex)
      (fun x op ψs hPx hx hmem htri => by
        have hw1x : m.rel w₁ x := hw1_rel_other x hPx hx
        have hw11 : m.rel w₁ w₁ := h5.rightEuclidean hw₀₁ hw₀₁
        have hxw1 : m.rel x w₁ := h5.rightEuclidean hw1x hw11
        change Satisfies m x (HasTriangle.triangle op ψs) at htri
        rw [derivation_def, Satisfies.triangle_iff_exists] at htri
        obtain ⟨ws, hacc, hws⟩ := htri
        have hacc' : m.rel x (ws default) := by
          change m.toFrame.r op x ws at hacc
          rwa [PFunctor.Unary.fun_eq_const op ws] at hacc
        have hex : ∃ y, m.rel w₁ y ∧ Satisfies m y (ψs default) :=
          ⟨ws default, h5.rightEuclidean hxw1 hacc', hws default⟩
        have hchi := (mem_subformulas_triangle hmem).2
        have hspec := Classical.choose_spec hex
        have hpick : pick1 (ψs default) = Classical.choose hex := by
          dsimp only [pick1]
          split_ifs
          rfl
        refine ⟨pick1 (ψs default), ?_, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hchi))))
        · rw [hpick]
          exact h5.rightEuclidean hw1x hspec.1
        · rw [hpick]
          exact hspec.2)
      (ψ := φ) (self_mem_subformulas φ) ⟨w₀, hw0mem⟩
    have hser : Relation.Serial m.rel → Relation.Serial (restrictModel m P).rel := fun _ =>
      ⟨fun ⟨x, hPx⟩ => by
        by_cases hx : x = w₀
        · subst hx; exact ⟨⟨w₁, hw1mem⟩, hw₀₁⟩
        · exact ⟨⟨w₁, hw1mem⟩, h5.rightEuclidean (hw1_rel_other x hPx hx)
            (h5.rightEuclidean hw₀₁ hw₀₁)⟩⟩
    exact fmp_quotient_to_fin S (restrictModel m P) ⟨w₀, hw0mem⟩ (witSet.finite_toSet.to_subtype)
      (inherit_cond P hser) φ (htruth.mpr hsat)
  · push Not at hsucc
    let P : World → Prop := fun x => x = w₀
    have htruth := euclidean_submodel_truth φ m h5 P w₀ rfl
      (fun op ψs _ htri => by
        change Satisfies m w₀ (HasTriangle.triangle op ψs) at htri
        rw [derivation_def, Satisfies.triangle_iff_exists] at htri
        obtain ⟨ws, hacc, _⟩ := htri
        have hacc' : m.rel w₀ (ws default) := by
          change m.toFrame.r op w₀ ws at hacc
          rwa [PFunctor.Unary.fun_eq_const op ws] at hacc
        exact absurd hacc' (hsucc (ws default)))
      (fun x _ _ hPx hx _ _ => absurd hPx hx)
      (ψ := φ) (self_mem_subformulas φ) ⟨w₀, rfl⟩
    have hser : Relation.Serial m.rel → Relation.Serial (restrictModel m P).rel := fun ⟨hd⟩ =>
      let ⟨v, hv⟩ := hd w₀; absurd hv (hsucc v)
    exact fmp_quotient_to_fin S (restrictModel m P) ⟨w₀, rfl⟩
      ((Set.finite_singleton w₀).to_subtype) (inherit_cond P hser) φ (htruth.mpr hsat)

/-- **Finite Model Property (Section 2.1)**: Every formula satisfiable in any modal system
`S : ModalSystem` has a finite `S`-model on `Fin n` (`0 < n`). -/
theorem ModalSystem.fmp_satisfiable (S : ModalSystem) {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (hm : S.ModelCond m) (w₀ : World)
    (φ : Unimodal.Proposition Atom) (hsat : Satisfies m w₀ φ) :
    ∃ (n : ℕ) (mf : Unimodal.Model (Fin n) Atom) (wf : Fin n),
      0 < n ∧ S.ModelCond mf ∧ Satisfies mf wf φ := by
  cases S with
  | K | D | T | B | DB | TB =>
    exact fmp_smallest_filtration _ (by simp) m hm w₀ φ hsat
  | Four | D4 | S4 =>
    exact fmp_transitive_filtration _ (by simp) m hm w₀ φ hsat
  | Five | D5 | K45 | D45 | KB5 =>
    exact fmp_euclidean_non_s5 _ (by simp) m hm w₀ φ hsat
  | S5 =>
    obtain ⟨k, mk, wk, hk, _, hmk, hksat⟩ := s5_small_finite_model m hm w₀ φ hsat
    exact ⟨k, mk, wk, hk, hmk, hksat⟩

/-- Validity version of the Finite Model Property across all 15 Modal Cube systems:
`φ` is valid in `S` over all `Type v` worlds iff it holds in all nonempty finite `Fin n`
`S`-models. -/
theorem ModalSystem.valid_iff_all_fin_valid (S : ModalSystem) {Atom : Type v}
    (φ : Unimodal.Proposition Atom) :
    (∀ (World : Type v), φ ∈ S.cslibLogic World Atom) ↔
      ∀ (n : ℕ), 0 < n → ∀ (mf : Unimodal.Model (Fin n) Atom), S.ModelCond mf →
        ∀ wf : Fin n, Satisfies mf wf φ := by
  constructor
  · intro hval n _ mf hmf wf
    have hsat := (S.mem_cslibLogic_iff φ).mp (hval (ULift.{v} (Fin n))) (uliftModel mf)
      (uliftModel_modelCond S mf hmf) ⟨wf⟩
    rwa [satisfies_uliftModel] at hsat
  · intro hfin World
    rw [S.mem_cslibLogic_iff]
    intro m hm w₀
    by_contra hnot
    have hsatnot : Satisfies m w₀ (¬φ) := by
      rw [derivation_def, Satisfies.not_iff_not]
      exact hnot
    obtain ⟨n, mf, wf, hpos, hmf, hnsat⟩ := S.fmp_satisfiable m hm w₀ (¬φ) hsatnot
    rw [derivation_def, Satisfies.not_iff_not] at hnsat
    exact hnsat (hfin n hpos mf hmf wf)

/-! ### S4–S5 Modal Embedding Theorems (Section 3, Problem Set 2 & Repair) -/

/-- **Sharp S4–S5 Validity Theorem (repair of `main.tex:178`)**: A formula `φ` is valid in **S5**
if and only if `◇□φ` is valid in **S4**. -/
theorem s5_valid_iff_s4_diamond_box_valid {Atom : Type v} (φ : Unimodal.Proposition Atom) :
    (∀ (World : Type v), φ ∈ ModalSystem.S5.cslibLogic World Atom) ↔
      (∀ (World : Type v), (◇□φ) ∈ ModalSystem.S4.cslibLogic World Atom) := by
  constructor
  · intro hs5
    rw [ModalSystem.S4.valid_iff_all_fin_valid]
    intro n hn mf hmf wf
    classical
    by_contra hnot
    let C : Finset (Fin n) := Finset.univ.filter fun u => mf.rel wf u
    have hCne : C.Nonempty := ⟨wf, Finset.mem_filter.mpr ⟨Finset.mem_univ wf, hmf.1.refl wf⟩⟩
    let succCount : Fin n → ℕ := fun u => (Finset.univ.filter fun v => mf.rel u v).card
    obtain ⟨u, huC, humin⟩ := Finset.exists_min_image C succCount hCne
    have hwfu : mf.rel wf u := (Finset.mem_filter.mp huC).2
    let P : Fin n → Prop := fun v => mf.rel u v
    have hclosed : ∀ x y : Fin n, P x → mf.rel x y → P y :=
      fun x y hx hxy => hmf.2.trans u x y hx hxy
    have hrev : ∀ x : Fin n, P x → mf.rel x u := by
      intro x hx
      have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmf.2.trans wf u x hwfu hx⟩
      have hsub : (Finset.univ.filter fun v => mf.rel x v) ⊆
          (Finset.univ.filter fun v => mf.rel u v) := by
        intro v hv
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, hmf.2.trans u x v hx (Finset.mem_filter.mp hv).2⟩
      have hcard_le : (Finset.univ.filter fun v => mf.rel u v).card ≤
          (Finset.univ.filter fun v => mf.rel x v).card := humin x hxC
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
      have hu_in : u ∈ Finset.univ.filter (fun v => mf.rel u v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmf.1.refl u⟩
      rw [← heq] at hu_in
      exact (Finset.mem_filter.mp hu_in).2
    have hm_cluster : ModalSystem.S5.ModelCond (restrictModel mf P) := by
      refine ⟨⟨fun ⟨x, _⟩ => hmf.1.refl x⟩,
        ⟨fun ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ hab hbc => hmf.2.trans a b c hab hbc⟩, ?_⟩
      refine ⟨fun {a b c} _ _ => ?_⟩
      exact hmf.2.trans b.1 u c.1 (hrev b.1 b.2) c.2
    have hbox : Satisfies mf u (◇(¬φ)) := by
      have hnot' : ¬ Satisfies mf wf (◇□φ) := hnot
      rw [derivation_def, Satisfies.diamond_iff_exists] at hnot'
      have hunot : ¬ Satisfies mf u (□φ) := fun hbu => hnot' ⟨u, hwfu, hbu⟩
      rw [derivation_def, Satisfies.box_iff_forall] at hunot
      push Not at hunot
      obtain ⟨z, huz, hz⟩ := hunot
      rw [derivation_def, Satisfies.diamond_iff_exists]
      exact ⟨z, huz, by rw [Satisfies.not_iff_not]; exact hz⟩
    rw [derivation_def, Satisfies.diamond_iff_exists] at hbox
    obtain ⟨z, huz, hzn⟩ := hbox
    have hzP : P z := huz
    have hz_cluster : ¬ Satisfies (restrictModel mf P) ⟨z, hzP⟩ φ := by
      rw [satisfies_restrictModel_of_closed mf hclosed φ ⟨z, hzP⟩]
      rw [Satisfies.not_iff_not] at hzn
      exact hzn
    have hs5_world := (ModalSystem.S5.mem_cslibLogic_iff φ).mp (hs5 (ULift.{v} {x : Fin n // P x}))
    have hok := hs5_world (uliftModel (restrictModel mf P))
      (uliftModel_modelCond .S5 (restrictModel mf P) hm_cluster) ⟨⟨z, hzP⟩⟩
    rw [satisfies_uliftModel] at hok
    exact hz_cluster hok
  · intro hs4 World
    rw [ModalSystem.S5.mem_cslibLogic_iff]
    intro m hm w
    have hs4_world := (ModalSystem.S4.mem_cslibLogic_iff (◇□φ)).mp (hs4 World)
    have hdb : Satisfies m w (◇□φ) := hs4_world m ⟨hm.1, hm.2.1⟩ w
    rw [derivation_def, Satisfies.diamond_iff_exists] at hdb
    obtain ⟨u, hwu, hbu⟩ := hdb
    have huw : m.rel u w := hm.2.2.rightEuclidean hwu (hm.1.refl w)
    rw [Satisfies.box_iff_forall] at hbu
    exact hbu w huw

/-- **Sharp S4–S5 Satisfiability Theorem (repair of `main.tex:178`)**: A formula `φ` is
satisfiable in **S5** if and only if `□◇φ` is satisfiable in **S4**. -/
theorem s5_sat_iff_s4_box_diamond_sat {Atom : Type v} (φ : Unimodal.Proposition Atom) :
    (∃ (World : Type v) (m : Unimodal.Model World Atom) (w : World),
        ModalSystem.S5.ModelCond m ∧ Satisfies m w φ) ↔
      (∃ (World : Type v) (m : Unimodal.Model World Atom) (w : World),
        ModalSystem.S4.ModelCond m ∧ Satisfies m w (□◇φ)) := by
  have heqv := s5_valid_iff_s4_diamond_box_valid (Atom := Atom) (¬φ)
  have h1 : (∀ World : Type v, (¬φ) ∈ ModalSystem.S5.cslibLogic World Atom) ↔
      ¬ ∃ (World : Type v) (m : Unimodal.Model World Atom) (w : World),
        ModalSystem.S5.ModelCond m ∧ Satisfies m w φ := by
    simp only [ModalSystem.mem_cslibLogic_iff, derivation_def, Satisfies.not_iff_not]
    constructor
    · intro h ⟨World, m, w, hm, hsat⟩
      exact h World m hm w hsat
    · intro h World m hm w hsat
      exact h ⟨World, m, w, hm, hsat⟩
  have h2 : (∀ World : Type v, (◇□(¬φ)) ∈ ModalSystem.S4.cslibLogic World Atom) ↔
      ¬ ∃ (World : Type v) (m : Unimodal.Model World Atom) (w : World),
        ModalSystem.S4.ModelCond m ∧ Satisfies m w (□◇φ) := by
    simp only [ModalSystem.mem_cslibLogic_iff, derivation_def, Satisfies.diamond_iff_exists,
      Satisfies.box_iff_forall, Satisfies.not_iff_not]
    constructor
    · intro h ⟨World, m, w, hm, hsat⟩
      obtain ⟨u, hwu, hu⟩ := h World m hm w
      obtain ⟨v, huv, hv⟩ := hsat u hwu
      exact hu v huv hv
    · intro h World m hm w
      by_contra hnot
      apply h
      refine ⟨World, m, w, hm, fun u hwu => ?_⟩
      by_contra hu
      exact hnot ⟨u, hwu, fun v huv hv => hu ⟨v, huv, hv⟩⟩
  rw [h1, h2] at heqv
  exact not_iff_not.mp heqv

end Papers.arxiv_2112_14605
