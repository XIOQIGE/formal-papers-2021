module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.FirstOrderSemantics

/-!
# First-Order Theories $\mathsf{TPC}_{\mathcal{R}}$ and $\mathsf{TSoS}$ (§3.3 of `arXiv:2105.07531`)

This module formalizes Section 3.3 (`sec:FOL-axioms`, lines 1331--1407 of
`BA-SoS-full-version.tex`) of *First-Order Reasoning and Efficient Semi-Algebraic Proofs*
(`arXiv:2105.07531`) by Fedor Part, Neil Thapen, and Iddo Tzameret. All results are proved under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.TPCBasicIndPCAxiom`, `Papers.arxiv_2105_07531.TPCAxiom`,
  `Papers.arxiv_2105_07531.TSoSAxiom`: non-logical axioms of $\mathsf{TPC}_{\mathcal{R}}$ and
  $\mathsf{TSoS}$ (`sec:FOL-axioms`).
* `Papers.arxiv_2105_07531.FOLProvable`, `Papers.arxiv_2105_07531.CtxProvable`,
  `Papers.arxiv_2105_07531.TPCProvable`, `Papers.arxiv_2105_07531.TSoSProvable`: two-sorted
  classical first-order deductive system and theories.

## Main results

* `Papers.arxiv_2105_07531.tpcProvable_sound_alg`,
  `Papers.arxiv_2105_07531.tpcProvable_sound_std`,
  `Papers.arxiv_2105_07531.tsosProvable_sound_std`: semantic soundness of
  $\mathsf{TPC}_{\mathcal{R}}$ and $\mathsf{TSoS}$.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 1. Axioms of $\mathsf{TPC}_{\mathcal{R}}$ & $\mathsf{TSoS}$ and Two-Sorted Hilbert FOL -/

/-- Locally-nameless induction-step body abstracting a fresh free index variable `i'` in
`body(i') ⊃ body(i' + 1)` (`BA-SoS-full-version.tex:1367-1371`). -/
@[expose] def Formula.indStepBody {R : Type*} (i' : ℕ) (body : Formula R) : Formula R :=
  ((body.openInd 0 (.fvar i')).imp (body.openInd 0 (.succ (.fvar i')))).closeInd 0 i'


/-- Syntactic representation of `Formula.indStepBody` via `closeInd`. -/
theorem Formula.indStepBody_eq_closeInd {R : Type*} (i' : ℕ) (body : Formula R) :
    Formula.indStepBody i' body =
      ((body.openInd 0 (.fvar i')).imp (body.openInd 0 (.succ (.fvar i')))).closeInd 0 i' := rfl

theorem Formula.indStepBody_isLCAt {R : Type*} (i' : ℕ) {body : Formula R}
    (hLC : body.IsLCAt 1 0) : (Formula.indStepBody i' body).IsLCAt 1 0 := by
  have h₁ : (body.openInd 0 (.fvar i')).IsLC := hLC.openInd_isLCAt trivial
  have h₂ : (body.openInd 0 (.succ (.fvar i'))).IsLC :=
    hLC.openInd_isLCAt (IndTerm.succ_isLC trivial)
  exact Formula.closeInd_isLCAt i' (di := 0) (dr := 0) ⟨h₁, h₂⟩

theorem Formula.openInd_indStepBody {R : Type*} {i' : ℕ} {body : Formula R}
    (hLC : body.IsLCAt 1 0) (hi' : i' ∉ body.freeIndVars) {u : IndTerm} (hu : u.IsLC) :
    (Formula.indStepBody i' body).openInd 0 u =
      (body.openInd 0 u).imp (body.openInd 0 (.succ u)) := by
  have h₁ : (body.openInd 0 (.fvar i')).IsLC := hLC.openInd_isLCAt trivial
  have h₂ : (body.openInd 0 (.succ (.fvar i'))).IsLC :=
    hLC.openInd_isLCAt (IndTerm.succ_isLC trivial)
  have hψ : ((body.openInd 0 (.fvar i')).imp (body.openInd 0 (.succ (.fvar i')))).IsLC := ⟨h₁, h₂⟩
  rw [indStepBody, Formula.openInd_closeInd hψ i' u]
  have hleft : (body.openInd 0 (.fvar i')).substInd i' u = body.openInd 0 u :=
    Formula.substInd_openInd_fvar 0 hi' hu
  have hright : (body.openInd 0 (.succ (.fvar i'))).substInd i' u = body.openInd 0 (.succ u) := by
    rw [Formula.substInd_eq_psubst, Formula.psubst_openInd (σ_r := RingTerm.fvar (R :=
      R)) 0 (fun v ↦ by
        by_cases hv : v = i'
        · subst hv; simpa using hu
        · rw [Function.update_of_ne hv]; trivial) (fun _ ↦ trivial)]
    have hbody_eq : body.psubst (Function.update IndTerm.fvar i' u) RingTerm.fvar = body := by
      refine (body.psubst_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)).trans body.psubst_id
      have hne : v ≠ i' := fun h ↦ hi' (h ▸ hv)
      exact Function.update_of_ne hne u IndTerm.fvar
    have hsucc_eq :
        (IndTerm.succ (.fvar i')).psubst (Function.update IndTerm.fvar i' u) = .succ u := by
      simp only [IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.psubst_app]
      congr 1
      funext j
      by_cases hj : j.val = 0
      · simp [hj, IndTerm.psubst_fvar]
      · simp only [hj, ↓reduceIte, IndTerm.one_eq_const, IndTerm.const_eq_app,
        IndTerm.psubst_app]
        congr 1
        funext x
        exact Fin.elim0 x
    rw [hbody_eq, hsucc_eq]
  change (((body.openInd 0 (.fvar i')).substInd i' u).imp
      ((body.openInd 0 (.succ (.fvar i'))).substInd i' u)) = _
  rw [hleft, hright]

/-- Locally closed `IsIndPC` basic axioms of $\mathsf{TPC}_{\mathcal{R}}$ (`sec:FOL-axioms`,
`BA-SoS-full-version.tex:1336-1365`, `2113-2122`). -/
inductive TPCBasicIndPCAxiom (R : Type*) [CommRing R] : Formula R → Prop
  | add_comm {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      TPCBasicIndPCAxiom R (.eqRing (.add t₁ t₂) (.add t₂ t₁))
  | add_assoc {t₁ t₂ t₃ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      TPCBasicIndPCAxiom R (.eqRing (.add (.add t₁ t₂) t₃) (.add t₁ (.add t₂ t₃)))
  | add_zero {t : RingTerm R} (ht : t.IsLC) :
      TPCBasicIndPCAxiom R (.eqRing (.add t (.zero R)) t)
  | add_neg {t : RingTerm R} (ht : t.IsLC) :
      TPCBasicIndPCAxiom R (.eqRing (.add t (.neg t)) (.zero R))
  | mul_comm {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      TPCBasicIndPCAxiom R (.eqRing (.mul t₁ t₂) (.mul t₂ t₁))
  | mul_assoc {t₁ t₂ t₃ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      TPCBasicIndPCAxiom R (.eqRing (.mul (.mul t₁ t₂) t₃) (.mul t₁ (.mul t₂ t₃)))
  | mul_one {t : RingTerm R} (ht : t.IsLC) :
      TPCBasicIndPCAxiom R (.eqRing (.mul t (.one R)) t)
  | left_distrib {t₁ t₂ t₃ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      TPCBasicIndPCAxiom R (.eqRing (.mul t₁ (.add t₂ t₃)) (.add (.mul t₁ t₂) (.mul t₁ t₃)))
  | const_add (a b : R) :
      TPCBasicIndPCAxiom R (.eqRing (.add (.const a) (.const b)) (.const (a + b)))
  | const_neg (a : R) :
      TPCBasicIndPCAxiom R (.eqRing (.neg (.const a)) (.const (-a)))
  | const_mul (a b : R) :
      TPCBasicIndPCAxiom R (.eqRing (.mul (.const a) (.const b)) (.const (a * b)))
  | bigSum_zero (v : ℕ) {body : RingTerm R} (hb : body.IsLCAt 1 0) :
      TPCBasicIndPCAxiom R (.eqRing (.bigSum v .zero body) (.zero R))
  | bigSum_succ (v : ℕ) {s : IndTerm} {body : RingTerm R} (hs : s.IsLC) (hb : body.IsLCAt 1 0) :
      TPCBasicIndPCAxiom R
        (.eqRing (.bigSum v (.succ s) body) (.add (.bigSum v s body) (body.openInd 0 s)))
  | background {σ : Formula R} (hbg : TrueInBackground σ) :
      TPCBasicIndPCAxiom R σ

theorem TPCBasicIndPCAxiom.isLC {R : Type*} [CommRing R] {φ : Formula R}
    (h : TPCBasicIndPCAxiom R φ) : φ.IsLC := by
  cases h with
  | add_comm h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
  | add_assoc h₁ h₂ h₃ => exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨h₁, ⟨h₂, h₃⟩⟩⟩
  | add_zero ht => exact ⟨⟨ht, RingTerm.zero_isLC R⟩, ht⟩
  | add_neg ht => exact ⟨⟨ht, ht⟩, RingTerm.zero_isLC R⟩
  | mul_comm h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
  | mul_assoc h₁ h₂ h₃ => exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨h₁, ⟨h₂, h₃⟩⟩⟩
  | mul_one ht => exact ⟨⟨ht, RingTerm.one_isLC R⟩, ht⟩
  | left_distrib h₁ h₂ h₃ => exact ⟨⟨h₁, ⟨h₂, h₃⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₁, h₃⟩⟩⟩
  | const_add a b => exact ⟨⟨RingTerm.const_isLC a, RingTerm.const_isLC b⟩, RingTerm.const_isLC _⟩
  | const_neg a => exact ⟨RingTerm.const_isLC a, RingTerm.const_isLC _⟩
  | const_mul a b => exact ⟨⟨RingTerm.const_isLC a, RingTerm.const_isLC b⟩, RingTerm.const_isLC _⟩
  | bigSum_zero _ hb => exact ⟨⟨IndTerm.zero_isLC, hb⟩, RingTerm.zero_isLC R⟩
  | bigSum_succ _ hs hb => exact ⟨⟨hs.succ_isLC, hb⟩, ⟨⟨hs, hb⟩, hb.openInd_isLCAt hs⟩⟩
  | background hbg => exact hbg.1

theorem TPCBasicIndPCAxiom.isIndPC {R : Type*} [CommRing R] {φ : Formula R}
    (h : TPCBasicIndPCAxiom R φ) : φ.IsIndPC := by
  cases h with
  | background hbg => exact .pure hbg.2.1
  | _ => exact .eqRing _ _

theorem TPCBasicIndPCAxiom.noRingQuantifiers {R : Type*} [CommRing R] {φ : Formula R}
    (h : TPCBasicIndPCAxiom R φ) : φ.NoRingQuantifiers := by
  cases h with
  | background hbg => exact .of_isPureIndex hbg.2.1
  | _ => trivial

theorem TPCBasicIndPCAxiom.psubst {R : Type*} [CommRing R] {φ : Formula R}
    (h : TPCBasicIndPCAxiom R φ) {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R}
    (hσi : ∀ v, (σ_i v).IsLC) (hσr : ∀ y, (σ_r y).IsLC) :
    TPCBasicIndPCAxiom R (φ.psubst σ_i σ_r) := by
  cases h with
  | add_comm h₁ h₂ => exact .add_comm (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
  | add_assoc h₁ h₂ h₃ =>
    exact .add_assoc (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
      (h₃.psubst_isLCAt hσi hσr)
  | add_zero ht =>
    have hz : (RingTerm.zero R).psubst σ_i σ_r = .zero R := by
      simp only [RingTerm.zero_eq_const, RingTerm.const_eq_app, RingTerm.psubst_app]
      congr 1; funext j; exact Fin.elim0 j
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum,
      hz] using .add_zero (ht.psubst_isLCAt hσi hσr)
  | add_neg ht =>
    have hz : (RingTerm.zero R).psubst σ_i σ_r = .zero R := by
      simp only [RingTerm.zero_eq_const, RingTerm.const_eq_app, RingTerm.psubst_app]
      congr 1; funext j; exact Fin.elim0 j
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum,
      hz] using .add_neg (ht.psubst_isLCAt hσi hσr)
  | mul_comm h₁ h₂ => exact .mul_comm (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
  | mul_assoc h₁ h₂ h₃ =>
    exact .mul_assoc (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
      (h₃.psubst_isLCAt hσi hσr)
  | mul_one ht =>
    have ho : (RingTerm.one R).psubst σ_i σ_r = .one R := by
      simp only [RingTerm.one_eq_const, RingTerm.const_eq_app, RingTerm.psubst_app]
      congr 1; funext j; exact Fin.elim0 j
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum,
      ho] using .mul_one (ht.psubst_isLCAt hσi hσr)
  | left_distrib h₁ h₂ h₃ =>
    exact .left_distrib (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
      (h₃.psubst_isLCAt hσi hσr)
  | const_add a b =>
    have hc : ∀ r : R, (RingTerm.const r).psubst σ_i σ_r = .const r := fun r ↦ by
      simp only [RingTerm.const_eq_app,
        RingTerm.psubst_app]; congr 1; funext j; exact Fin.elim0 j
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum, hc] using .const_add a b
  | const_neg a =>
    have hc : ∀ r : R, (RingTerm.const r).psubst σ_i σ_r = .const r := fun r ↦ by
      simp only [RingTerm.const_eq_app,
        RingTerm.psubst_app]; congr 1; funext j; exact Fin.elim0 j
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum, hc] using .const_neg a
  | const_mul a b =>
    have hc : ∀ r : R, (RingTerm.const r).psubst σ_i σ_r = .const r := fun r ↦ by
      simp only [RingTerm.const_eq_app,
        RingTerm.psubst_app]; congr 1; funext j; exact Fin.elim0 j
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum, hc] using .const_mul a b
  | bigSum_zero v hb =>
    have hz_i : IndTerm.zero.psubst σ_i = .zero := by
      simp only [IndTerm.zero_eq_const, IndTerm.const_eq_app,
        IndTerm.psubst_app]; congr 1; funext j; exact Fin.elim0 j
    have hz_r : (RingTerm.zero R).psubst σ_i σ_r = .zero R := by
      simp only [RingTerm.zero_eq_const, RingTerm.const_eq_app, RingTerm.psubst_app]
      congr 1; funext j; exact Fin.elim0 j
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum, hz_i, hz_r] using
      .bigSum_zero v (hb.psubst_isLCAt hσi hσr)
  | @bigSum_succ v s body hs hb =>
    have hsucc : (IndTerm.succ s).psubst σ_i = .succ (s.psubst σ_i) := by
      simp only [IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.psubst_app]
      congr 1; funext j
      by_cases hj : j.val = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte, IndTerm.one_eq_const, IndTerm.const_eq_app,
        IndTerm.psubst_app]
        congr 1; funext x; exact Fin.elim0 x
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum, hsucc,
      body.psubst_openInd 0 hσi hσr] using
      .bigSum_succ v (hs.psubst_isLCAt hσi) (hb.psubst_isLCAt hσi hσr)
  | background hbg =>
    have hnoop : φ.psubst σ_i σ_r = φ := by
      refine (φ.psubst_congr (fun v hv ↦ ?_) (fun y hy ↦ ?_)).trans φ.psubst_id
      · rw [hbg.2.2.1] at hv; exact False.elim (Finset.notMem_empty v hv)
      · rw [hbg.2.2.2.1] at hy; exact False.elim (Finset.notMem_empty y hy)
    rw [hnoop]
    exact .background hbg

/-- Non-logical axiom instances of $\mathsf{TPC}_{\mathcal{R}}$ (`sec:FOL-axioms`). -/
inductive TPCAxiom (R : Type*) [CommRing R] : Formula R → Prop
  | basic {φ : Formula R} (h : TPCBasicIndPCAxiom R φ) : TPCAxiom R φ
  | domain {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      TPCAxiom R ((Formula.eqRing (.mul t₁ t₂) (.zero R)).imp
        ((Formula.eqRing t₁ (.zero R)).or (Formula.eqRing t₂ (.zero R))))
  | induction (v n i' : ℕ) {body : Formula R}
      (hLC : body.IsLCAt 1 0) (hφ : body.IsIndPC) (hi' : i' ∉ body.freeIndVars) :
      TPCAxiom R (((body.openInd 0 .zero).and
        (.forallInd v (Formula.indStepBody i' body))).imp
        (.forallInd n body))
  | forallInd_closure (i : ℕ) {φ : Formula R} (h : TPCAxiom R φ) :
      TPCAxiom R (.mkForallInd i φ)
  | forallRing_closure (y : ℕ) {φ : Formula R} (h : TPCAxiom R φ) :
      TPCAxiom R (.mkForallRing y φ)

/-- Non-logical axiom instances of $\mathsf{TSoS}$ (`sec:FOL-axioms`,
`BA-SoS-full-version.tex:1393-1402`). -/
inductive TSoSAxiom : Formula ℝ → Prop
  | tpc {φ : Formula ℝ} (h : TPCAxiom ℝ φ) : TSoSAxiom φ
  | boolean {s : IndTerm} (hs : s.IsLC) :
      TSoSAxiom (.eqRing (.mul (.oracle s) (.sub (.one ℝ) (.oracle s))) (.zero ℝ))
  | sos (v : ℕ) {s_j s_n : IndTerm} {body : RingTerm ℝ}
      (hj : s_j.IsLC) (hn : s_n.IsLC) (hb : body.IsLCAt 1 0) :
      TSoSAxiom (((Formula.eqRing (.bigSum v s_n (.sq body)) (.zero ℝ)).and
        (.ltInd s_j s_n)).imp (.eqRing (body.openInd 0 s_j) (.zero ℝ)))
  | forallInd_closure (i : ℕ) {φ : Formula ℝ} (h : TSoSAxiom φ) :
      TSoSAxiom (.mkForallInd i φ)
  | forallRing_closure (y : ℕ) {φ : Formula ℝ} (h : TSoSAxiom φ) :
      TSoSAxiom (.mkForallRing y φ)

/-- Two-sorted classical Hilbert deductive system over locally closed formulas. -/
inductive FOLProvable {R : Type*} (Ax : Formula R → Prop) : Formula R → Prop
  | ax {φ} (h : Ax φ) : FOLProvable Ax φ
  | lem {φ : Formula R} (hφ : φ.IsLC) : FOLProvable Ax (φ.imp φ)
  | imp_s {φ ψ χ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) (hχ : χ.IsLC) :
      FOLProvable Ax ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | or_inl {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvable Ax (φ.imp (φ.or ψ))
  | or_inr {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvable Ax (ψ.imp (φ.or ψ))
  | or_elim {φ ψ χ : Formula R}
      (h₁ : FOLProvable Ax (φ.imp χ)) (h₂ : FOLProvable Ax (ψ.imp χ)) :
      FOLProvable Ax ((φ.or ψ).imp χ)
  | not_not_elim {φ : Formula R} (hφ : φ.IsLC) :
      FOLProvable Ax ((φ.not.not).imp φ)
  | absurd_imp {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvable Ax (φ.imp (φ.not.imp ψ))
  | and_intro_imp {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvable Ax (φ.imp (ψ.imp (φ.and ψ)))
  | and_left {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvable Ax ((φ.and ψ).imp φ)
  | and_right {φ ψ : Formula R} (hφ : φ.IsLC) (hψ : ψ.IsLC) :
      FOLProvable Ax ((φ.and ψ).imp ψ)
  | mp {φ ψ : Formula R} (himp : FOLProvable Ax (φ.imp ψ)) (hφ : FOLProvable Ax φ) :
      FOLProvable Ax ψ
  | forallInd_elim (v : ℕ) {s : IndTerm} {body : Formula R}
      (hs : s.IsLC) (hb : body.IsLCAt 1 0) :
      FOLProvable Ax ((Formula.forallInd v body).imp (body.openInd 0 s))
  | forallRing_elim (y : ℕ) {t : RingTerm R} {body : Formula R}
      (ht : t.IsLC) (hb : body.IsLCAt 0 1) :
      FOLProvable Ax ((Formula.forallRing y body).imp (body.openRing 0 t))
  | existsInd_intro (v : ℕ) {s : IndTerm} {body : Formula R}
      (hs : s.IsLC) (hb : body.IsLCAt 1 0) :
      FOLProvable Ax ((body.openInd 0 s).imp (Formula.existsInd v body))
  | existsRing_intro (y : ℕ) {t : RingTerm R} {body : Formula R}
      (ht : t.IsLC) (hb : body.IsLCAt 0 1) :
      FOLProvable Ax ((body.openRing 0 t).imp (Formula.existsRing y body))
  | genInd (v i' : ℕ) {ψ body : Formula R}
      (hψ : ψ.IsLC) (hb : body.IsLCAt 1 0)
      (hi'_ψ : i' ∉ ψ.freeIndVars) (hi'_b : i' ∉ body.freeIndVars)
      (h : FOLProvable Ax (ψ.imp (body.openInd 0 (.fvar i')))) :
      FOLProvable Ax (ψ.imp (.forallInd v body))
  | genRing (y y' : ℕ) {ψ body : Formula R}
      (hψ : ψ.IsLC) (hb : body.IsLCAt 0 1)
      (hy'_ψ : y' ∉ ψ.freeRingVars) (hy'_b : y' ∉ body.freeRingVars)
      (h : FOLProvable Ax (ψ.imp (body.openRing 0 (.fvar y')))) :
      FOLProvable Ax (ψ.imp (.forallRing y body))
  | existsInd_elim (v i' : ℕ) {body ψ : Formula R}
      (hb : body.IsLCAt 1 0) (hψ : ψ.IsLC)
      (hi'_ψ : i' ∉ ψ.freeIndVars) (hi'_b : i' ∉ body.freeIndVars)
      (h : FOLProvable Ax ((body.openInd 0 (.fvar i')).imp ψ)) :
      FOLProvable Ax ((Formula.existsInd v body).imp ψ)
  | existsRing_elim (y y' : ℕ) {body ψ : Formula R}
      (hb : body.IsLCAt 0 1) (hψ : ψ.IsLC)
      (hy'_ψ : y' ∉ ψ.freeRingVars) (hy'_b : y' ∉ body.freeRingVars)
      (h : FOLProvable Ax ((body.openRing 0 (.fvar y')).imp ψ)) :
      FOLProvable Ax ((Formula.existsRing y body).imp ψ)
  | eqInd_refl {s : IndTerm} (hs : s.IsLC) : FOLProvable Ax (.eqInd s s)
  | eqRing_refl {t : RingTerm R} (ht : t.IsLC) : FOLProvable Ax (.eqRing t t)
  | eqInd_symm {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      FOLProvable Ax ((Formula.eqInd s₁ s₂).imp (.eqInd s₂ s₁))
  | eqRing_symm {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      FOLProvable Ax ((Formula.eqRing t₁ t₂).imp (.eqRing t₂ t₁))
  | eqInd_trans {s₁ s₂ s₃ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (h₃ : s₃.IsLC) :
      FOLProvable Ax (((Formula.eqInd s₁ s₂).and (.eqInd s₂ s₃)).imp (.eqInd s₁ s₃))
  | eqRing_trans {t₁ t₂ t₃ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      FOLProvable Ax (((Formula.eqRing t₁ t₂).and (.eqRing t₂ t₃)).imp (.eqRing t₁ t₃))
  | congr_indApp (k : ℕ) (f : (Fin k → ℕ) → ℕ) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      FOLProvable Ax
        (((List.finRange k).foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc)
            (.verum R)).imp
          (.eqInd (.app k f args₁) (.app k f args₂)))
  | congr_ringApp (k : ℕ) (f : (Fin k → ℕ) → R) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      FOLProvable Ax
        (((List.finRange k).foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc)
            (.verum R)).imp
          (.eqRing (.app k f args₁) (.app k f args₂)))
  | congr_oracle {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      FOLProvable Ax ((Formula.eqInd s₁ s₂).imp (.eqRing (.oracle s₁) (.oracle s₂)))
  | congr_add {t₁ t₁' t₂ t₂' : RingTerm R}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      FOLProvable Ax
        (((Formula.eqRing t₁ t₁').and (.eqRing t₂ t₂')).imp
          (.eqRing (.add t₁ t₂) (.add t₁' t₂')))
  | congr_neg {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      FOLProvable Ax ((Formula.eqRing t₁ t₂).imp (.eqRing (.neg t₁) (.neg t₂)))
  | congr_mul {t₁ t₁' t₂ t₂' : RingTerm R}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      FOLProvable Ax
        (((Formula.eqRing t₁ t₁').and (.eqRing t₂ t₂')).imp
          (.eqRing (.mul t₁ t₂) (.mul t₁' t₂')))
  | congr_bigSum_bound (v : ℕ) {s₁ s₂ : IndTerm} {body : RingTerm R}
      (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (hb : body.IsLCAt 1 0) :
      FOLProvable Ax
        ((Formula.eqInd s₁ s₂).imp (.eqRing (.bigSum v s₁ body) (.bigSum v s₂ body)))

/-- Provability in $\mathsf{TPC}_{\mathcal{R}}$ (`sec:FOL-axioms`). -/
@[expose] def TPCProvable (R : Type*) [CommRing R] (φ : Formula R) : Prop :=
  FOLProvable (TPCAxiom R) φ

/-- Provability in $\mathsf{TSoS}$ (`sec:FOL-axioms`). -/
@[expose] def TSoSProvable (φ : Formula ℝ) : Prop :=
  FOLProvable TSoSAxiom φ

theorem TPCAxiom.isLC {R : Type*} [CommRing R] {φ : Formula R} (h : TPCAxiom R φ) : φ.IsLC := by
  induction h with
  | basic hb => exact hb.isLC
  | domain h₁ h₂ =>
    exact ⟨⟨⟨h₁, h₂⟩, RingTerm.zero_isLC R⟩,
      ⟨⟨h₁, RingTerm.zero_isLC R⟩, ⟨h₂, RingTerm.zero_isLC R⟩⟩⟩
  | induction _ _ i' hLC _ _ =>
    exact ⟨⟨hLC.openInd_isLCAt IndTerm.zero_isLC, Formula.indStepBody_isLCAt i' hLC⟩, hLC⟩
  | forallInd_closure i _ ih => exact ih.closeInd_isLCAt i
  | forallRing_closure y _ ih => exact ih.closeRing_isLCAt y

theorem TSoSAxiom.isLC {φ : Formula ℝ} (h : TSoSAxiom φ) : φ.IsLC := by
  induction h with
  | tpc ht => exact ht.isLC
  | boolean hs => exact ⟨⟨hs, ⟨RingTerm.one_isLC ℝ, hs⟩⟩, RingTerm.zero_isLC ℝ⟩
  | sos _ hj hn hb =>
    exact ⟨⟨⟨⟨hn, ⟨hb, hb⟩⟩, RingTerm.zero_isLC ℝ⟩, ⟨IndTerm.ltChar_isLC hj hn, IndTerm.one_isLC⟩⟩,
      ⟨hb.openInd_isLCAt hj, RingTerm.zero_isLC ℝ⟩⟩
  | forallInd_closure i _ ih => exact ih.closeInd_isLCAt i
  | forallRing_closure y _ ih => exact ih.closeRing_isLCAt y

theorem FOLProvable.isLC {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ ψ, Ax ψ → ψ.IsLC)
    {φ : Formula R} (h : FOLProvable Ax φ) : φ.IsLC := by
  induction h with
  | ax ha => exact hAx _ ha
  | lem hφ => exact ⟨hφ, hφ⟩
  | imp_s hφ hψ hχ => exact ⟨⟨hφ, ⟨hψ, hχ⟩⟩, ⟨⟨hφ, hψ⟩, ⟨hφ, hχ⟩⟩⟩
  | or_inl hφ hψ => exact ⟨hφ, ⟨hφ, hψ⟩⟩
  | or_inr hφ hψ => exact ⟨hψ, ⟨hφ, hψ⟩⟩
  | or_elim _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, ih₁.2⟩
  | not_not_elim hφ => exact ⟨hφ, hφ⟩
  | absurd_imp hφ hψ => exact ⟨hφ, ⟨hφ, hψ⟩⟩
  | and_intro_imp hφ hψ => exact ⟨hφ, ⟨hψ, ⟨hφ, hψ⟩⟩⟩
  | and_left hφ hψ => exact ⟨⟨hφ, hψ⟩, hφ⟩
  | and_right hφ hψ => exact ⟨⟨hφ, hψ⟩, hψ⟩
  | mp _ _ ih_imp _ => exact ih_imp.2
  | forallInd_elim _ hs hb => exact ⟨hb, hb.openInd_isLCAt hs⟩
  | forallRing_elim _ ht hb => exact ⟨hb, hb.openRing_isLCAt ht⟩
  | existsInd_intro _ hs hb => exact ⟨hb.openInd_isLCAt hs, hb⟩
  | existsRing_intro _ ht hb => exact ⟨hb.openRing_isLCAt ht, hb⟩
  | genInd _ _ hψ hb _ _ _ _ => exact ⟨hψ, hb⟩
  | genRing _ _ hψ hb _ _ _ _ => exact ⟨hψ, hb⟩
  | existsInd_elim _ _ hb hψ _ _ _ _ => exact ⟨hb, hψ⟩
  | existsRing_elim _ _ hb hψ _ _ _ _ => exact ⟨hb, hψ⟩
  | eqInd_refl hs => exact ⟨hs, hs⟩
  | eqRing_refl ht => exact ⟨ht, ht⟩
  | eqInd_symm h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
  | eqRing_symm h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
  | eqInd_trans h₁ h₂ h₃ => exact ⟨⟨⟨h₁, h₂⟩, ⟨h₂, h₃⟩⟩, ⟨h₁, h₃⟩⟩
  | eqRing_trans h₁ h₂ h₃ => exact ⟨⟨⟨h₁, h₂⟩, ⟨h₂, h₃⟩⟩, ⟨h₁, h₃⟩⟩
  | @congr_indApp k _ args₁ args₂ h₁ h₂ =>
    have hfold : ∀ l : List (Fin k),
        (l.foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc) (.verum R)).IsLC := by
      intro l; induction l with
      | nil => exact Formula.verum_isLC R
      | cons j _ ihl => exact ⟨⟨h₁ j, h₂ j⟩, ihl⟩
    exact ⟨hfold _, ⟨h₁, h₂⟩⟩
  | @congr_ringApp k _ args₁ args₂ h₁ h₂ =>
    have hfold : ∀ l : List (Fin k),
        (l.foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc) (.verum R)).IsLC := by
      intro l; induction l with
      | nil => exact Formula.verum_isLC R
      | cons j _ ihl => exact ⟨⟨h₁ j, h₂ j⟩, ihl⟩
    exact ⟨hfold _, ⟨h₁, h₂⟩⟩
  | congr_oracle h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₁, h₂⟩⟩
  | congr_add h₁ h₁' h₂ h₂' => exact ⟨⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩⟩
  | congr_neg h₁ h₂ => exact ⟨⟨h₁, h₂⟩, ⟨h₁, h₂⟩⟩
  | congr_mul h₁ h₁' h₂ h₂' => exact ⟨⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩⟩
  | congr_bigSum_bound _ h₁ h₂ hb => exact ⟨⟨h₁, h₂⟩, ⟨⟨h₁, hb⟩, ⟨h₂, hb⟩⟩⟩

/-- Monotonicity of `FOLProvable` in the axiom predicate. -/
theorem FOLProvable.mono {R : Type*} {Ax₁ Ax₂ : Formula R → Prop} {φ : Formula R}
    (h : FOLProvable Ax₁ φ) (hsub : ∀ ψ, Ax₁ ψ → Ax₂ ψ) :
    FOLProvable Ax₂ φ := by
  induction h with
  | ax hax => exact .ax (hsub _ hax)
  | lem hφ => exact .lem hφ
  | imp_s hφ hψ hχ => exact .imp_s hφ hψ hχ
  | or_inl hφ hψ => exact .or_inl hφ hψ
  | or_inr hφ hψ => exact .or_inr hφ hψ
  | or_elim _ _ ih₁ ih₂ => exact .or_elim ih₁ ih₂
  | not_not_elim hφ => exact .not_not_elim hφ
  | absurd_imp hφ hψ => exact .absurd_imp hφ hψ
  | and_intro_imp hφ hψ => exact .and_intro_imp hφ hψ
  | and_left hφ hψ => exact .and_left hφ hψ
  | and_right hφ hψ => exact .and_right hφ hψ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | forallInd_elim v hs hb => exact .forallInd_elim v hs hb
  | forallRing_elim y ht hb => exact .forallRing_elim y ht hb
  | existsInd_intro v hs hb => exact .existsInd_intro v hs hb
  | existsRing_intro y ht hb => exact .existsRing_intro y ht hb
  | genInd v i' hψ hb hi₁ hi₂ _ ih => exact .genInd v i' hψ hb hi₁ hi₂ ih
  | genRing y y' hψ hb hy₁ hy₂ _ ih => exact .genRing y y' hψ hb hy₁ hy₂ ih
  | existsInd_elim v i' hb hψ hi₁ hi₂ _ ih => exact .existsInd_elim v i' hb hψ hi₁ hi₂ ih
  | existsRing_elim y y' hb hψ hy₁ hy₂ _ ih => exact .existsRing_elim y y' hb hψ hy₁ hy₂ ih
  | eqInd_refl hs => exact .eqInd_refl hs
  | eqRing_refl ht => exact .eqRing_refl ht
  | eqInd_symm h₁ h₂ => exact .eqInd_symm h₁ h₂
  | eqRing_symm h₁ h₂ => exact .eqRing_symm h₁ h₂
  | eqInd_trans h₁ h₂ h₃ => exact .eqInd_trans h₁ h₂ h₃
  | eqRing_trans h₁ h₂ h₃ => exact .eqRing_trans h₁ h₂ h₃
  | congr_indApp k f h₁ h₂ => exact .congr_indApp k f h₁ h₂
  | congr_ringApp k f h₁ h₂ => exact .congr_ringApp k f h₁ h₂
  | congr_oracle h₁ h₂ => exact .congr_oracle h₁ h₂
  | congr_add h₁ h₁' h₂ h₂' => exact .congr_add h₁ h₁' h₂ h₂'
  | congr_neg h₁ h₂ => exact .congr_neg h₁ h₂
  | congr_mul h₁ h₁' h₂ h₂' => exact .congr_mul h₁ h₁' h₂ h₂'
  | congr_bigSum_bound v h₁ h₂ hb => exact .congr_bigSum_bound v h₁ h₂ hb

theorem TPCProvable.toTSoS {φ : Formula ℝ} (h : TPCProvable ℝ φ) : TSoSProvable φ :=
  h.mono fun _ hax ↦ TSoSAxiom.tpc hax

/-! ### 2. Soundness of $\mathsf{TPC}_{\mathcal{R}}$ and $\mathsf{TSoS}$ -/

/-- Soundness of `FOLProvable Ax` in any `R`-algebra structure $\langle \mathbb{N}, S, A \rangle$
satisfying `Ax`. -/
theorem FOLProvable.sound_alg {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {Ax : Formula R → Prop} (A : ℕ → S)
    (hAx : ∀ ψ, Ax ψ → ∀ α : Assignment S, SatisfiesAlg A α ψ)
    {φ : Formula R} (hprov : FOLProvable Ax φ) (α : Assignment S) :
    SatisfiesAlg A α φ := by
  classical
  induction hprov generalizing α with
  | ax h => exact hAx _ h α
  | lem _ => exact (Classical.em _).symm
  | imp_s _ _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or]
    refine Classical.or_iff_not_imp_left.mpr fun h₁ ↦
      Classical.or_iff_not_imp_left.mpr fun h₂ ↦
        Classical.or_iff_not_imp_left.mpr fun hφ ↦ ?_
    have h1' := Decidable.not_not.mp h₁
    have h2' := Decidable.not_not.mp h₂
    have hψ : SatisfiesAlgAt A α [] [] _ := (Classical.or_iff_not_imp_left.mp h2') hφ
    have hψχ := (Classical.or_iff_not_imp_left.mp h1') hφ
    exact (Classical.or_iff_not_imp_left.mp hψχ) (Decidable.not_not.mpr hψ)
  | or_inl _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ Or.inl (Decidable.not_not.mp h)
  | or_inr _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ Or.inr (Decidable.not_not.mp h)
  | or_elim _ _ ih₁ ih₂ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or]
    refine Classical.or_iff_not_imp_left.mpr fun hnot ↦ ?_
    rcases Decidable.not_not.mp hnot with h₁ | h₂
    · exact (Classical.or_iff_not_imp_left.mp (ih₁ α)) (Decidable.not_not.mpr h₁)
    · exact (Classical.or_iff_not_imp_left.mp (ih₂ α)) (Decidable.not_not.mpr h₂)
  | not_not_elim _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      Decidable.not_not.mp (Decidable.not_not.mp h)
  | absurd_imp _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      Or.inl (Decidable.not_not.mpr (Decidable.not_not.mp h))
  | and_intro_imp _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_and]
    exact Classical.or_iff_not_imp_left.mpr fun h₁ ↦
      Classical.or_iff_not_imp_left.mpr fun h₂ ↦
        ⟨Decidable.not_not.mp h₁, Decidable.not_not.mp h₂⟩
  | and_left _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_and]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ (Decidable.not_not.mp h).1
  | and_right _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_and]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ (Decidable.not_not.mp h).2
  | mp _ _ ih_imp ih_φ =>
    rcases ih_imp α with hn | hψ
    · exact False.elim (hn (ih_φ α))
    · exact hψ
  | @forallInd_elim _ s body hs hb =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_forallInd]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    simpa using (satisfiesAlgAt_openInd A α [] [] hs hb).mpr
      ((Decidable.not_not.mp h) (evalIndTerm α.ind s))
  | @forallRing_elim _ t body ht hb =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_forallRing]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    simpa using (satisfiesAlgAt_openRing A α [] [] ht hb).mpr
      ((Decidable.not_not.mp h) (evalAlgRing A α t))
  | @existsInd_intro _ s body hs hb =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_existsInd]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      ⟨evalIndTerm α.ind s, (satisfiesAlgAt_openInd A α [] [] hs hb).mp (Decidable.not_not.mp h)⟩
  | @existsRing_intro _ t body ht hb =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_existsRing]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      ⟨evalAlgRing A α t, (satisfiesAlgAt_openRing A α [] [] ht hb).mp (Decidable.not_not.mp h)⟩
  | @genInd _ i' ψ body _ hb hi'_ψ hi'_b _ ih =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_forallInd]
    refine Classical.or_iff_not_imp_left.mpr fun hψ m ↦ ?_
    have hψ_upd : SatisfiesAlg A (α.updateInd i' m) ψ :=
      (satisfiesAlg_congr A (α₁ := α) (α₂ := α.updateInd i' m) (φ := ψ) (fun v hv ↦ by
        have hne : v ≠ i' := fun h ↦ hi'_ψ (h ▸ hv)
        simp [hne]) (fun _ _ ↦ rfl)).mp (Decidable.not_not.mp hψ)
    rcases ih (α.updateInd i' m) with hn | hopen
    · exact False.elim (hn hψ_upd)
    · have h1 := (satisfiesAlgAt_openInd A (α.updateInd i' m) [] []
        (u := .fvar i') trivial hb).mp hopen
      simp only [List.nil_append, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
        Assignment.updateInd_ind_self] at h1
      exact (satisfiesAlgAt_congr A [m] [] (α₁ := α.updateInd i' m) (α₂ := α) (φ := body)
        (fun v hv ↦ by
          have hne : v ≠ i' := fun h ↦ hi'_b (h ▸ hv)
          simp [hne]) (fun _ _ ↦ rfl)).mp h1
  | @genRing _ y' ψ body _ hb hy'_ψ hy'_b _ ih =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_forallRing]
    refine Classical.or_iff_not_imp_left.mpr fun hψ a ↦ ?_
    have hψ_upd : SatisfiesAlg A (α.updateRing y' a) ψ :=
      (satisfiesAlg_congr A (α₁ := α) (α₂ := α.updateRing y' a) (φ := ψ) (fun _ _ ↦ rfl)
        (fun z hz ↦ by
          have hne : z ≠ y' := fun h ↦ hy'_ψ (h ▸ hz)
          simp [hne])).mp (Decidable.not_not.mp hψ)
    rcases ih (α.updateRing y' a) with hn | hopen
    · exact False.elim (hn hψ_upd)
    · have h1 := (satisfiesAlgAt_openRing A (α.updateRing y' a) [] []
        (r := .fvar y') trivial hb).mp hopen
      simp only [List.nil_append, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
        Assignment.updateRing_ring_self] at h1
      exact (satisfiesAlgAt_congr A [] [a] (α₁ := α.updateRing y' a) (α₂ := α) (φ := body)
        (fun _ _ ↦ rfl) (fun z hz ↦ by
          have hne : z ≠ y' := fun h ↦ hy'_b (h ▸ hz)
          simp [hne])).mp h1
  | @existsInd_elim _ i' body ψ hb _ hi'_ψ hi'_b _ ih =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_existsInd]
    refine Classical.or_iff_not_imp_left.mpr fun hex ↦ ?_
    obtain ⟨m, hm⟩ := Decidable.not_not.mp hex
    have hm_open : SatisfiesAlg A (α.updateInd i' m) (body.openInd 0 (.fvar i')) := by
      rw [satisfiesAlg_eq_at_nil]
      refine (satisfiesAlgAt_openInd A (α.updateInd i' m) [] [] (u := .fvar i') trivial hb).mpr ?_
      simp only [List.nil_append, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
        Assignment.updateInd_ind_self]
      exact (satisfiesAlgAt_congr A [m] [] (α₁ := α) (α₂ := α.updateInd i' m) (φ := body)
        (fun v hv ↦ by
          have hne : v ≠ i' := fun h ↦ hi'_b (h ▸ hv)
          simp [hne]) (fun _ _ ↦ rfl)).mp hm
    rcases ih (α.updateInd i' m) with hn | hψ
    · exact False.elim (hn hm_open)
    · exact (satisfiesAlg_congr A (α₁ := α.updateInd i' m) (α₂ := α) (φ := ψ) (fun v hv ↦ by
        have hne : v ≠ i' := fun h ↦ hi'_ψ (h ▸ hv)
        simp [hne]) (fun _ _ ↦ rfl)).mp hψ
  | @existsRing_elim _ y' body ψ hb _ hy'_ψ hy'_b _ ih =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_existsRing]
    refine Classical.or_iff_not_imp_left.mpr fun hex ↦ ?_
    obtain ⟨a, ha⟩ := Decidable.not_not.mp hex
    have ha_open : SatisfiesAlg A (α.updateRing y' a) (body.openRing 0 (.fvar y')) := by
      rw [satisfiesAlg_eq_at_nil]
      refine (satisfiesAlgAt_openRing A (α.updateRing y' a) [] [] (r := .fvar y') trivial hb).mpr ?_
      simp only [List.nil_append, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
        Assignment.updateRing_ring_self]
      exact (satisfiesAlgAt_congr A [] [a] (α₁ := α) (α₂ := α.updateRing y' a) (φ := body)
        (fun _ _ ↦ rfl) (fun z hz ↦ by
          have hne : z ≠ y' := fun h ↦ hy'_b (h ▸ hz)
          simp [hne])).mp ha
    rcases ih (α.updateRing y' a) with hn | hψ
    · exact False.elim (hn ha_open)
    · exact (satisfiesAlg_congr A (α₁ := α.updateRing y' a) (α₂ := α) (φ := ψ) (fun _ _ ↦ rfl)
        (fun z hz ↦ by
          have hne : z ≠ y' := fun h ↦ hy'_ψ (h ▸ hz)
          simp [hne])).mp hψ
  | eqInd_refl _ | eqRing_refl _ => rfl
  | eqInd_symm _ _ | eqRing_symm _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ (Decidable.not_not.mp h).symm
  | eqInd_trans _ _ _ | eqRing_trans _ _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦
      (Decidable.not_not.mp h).1.trans (Decidable.not_not.mp h).2
  | @congr_indApp k _ args₁ args₂ _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      satisfiesAlgAt_not, satisfiesAlgAt_or, evalIndTermAt_app]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    have hall := Decidable.not_not.mp h
    have h_each : ∀ l : List (Fin k),
        SatisfiesAlgAt A α [] []
          (l.foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc) (.verum R)) →
        ∀ j ∈ l, evalIndTermAt α.ind [] (args₁ j) = evalIndTermAt α.ind [] (args₂ j) := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ihl =>
        intro hc j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hc.1
        · exact ihl hc.2 j hj
    congr 1; funext j
    exact h_each (List.finRange k) hall j (List.mem_finRange j)
  | @congr_ringApp k _ args₁ args₂ _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_app]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    have hall := Decidable.not_not.mp h
    have h_each : ∀ l : List (Fin k),
        SatisfiesAlgAt A α [] []
          (l.foldr (fun j acc ↦ (Formula.eqInd (args₁ j) (args₂ j)).and acc) (.verum R)) →
        ∀ j ∈ l, evalIndTermAt α.ind [] (args₁ j) = evalIndTermAt α.ind [] (args₂ j) := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ihl =>
        intro hc j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hc.1
        · exact ihl hc.2 j hj
    congr 2; funext j
    exact h_each (List.finRange k) hall j (List.mem_finRange j)
  | congr_oracle _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_oracle]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ congrArg A (Decidable.not_not.mp h)
  | congr_add _ _ _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and, evalAlgRingAt_add]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    rcases Decidable.not_not.mp h with ⟨h₁, h₂⟩; rw [h₁, h₂]
  | congr_neg _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_neg]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ congrArg Neg.neg (Decidable.not_not.mp h)
  | congr_mul _ _ _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and, evalAlgRingAt_mul]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    rcases Decidable.not_not.mp h with ⟨h₁, h₂⟩; rw [h₁, h₂]
  | congr_bigSum_bound _ _ _ _ =>
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_bigSum]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    rw [Decidable.not_not.mp h]

/-- Soundness of $\mathsf{TPC}_{\mathcal{R}}$ in every integral-domain `R`-algebra model
$\langle \mathbb{N}, S, A \rangle$ with injective `algebraMap R S`. -/
theorem tpcProvable_sound_alg {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S)) (A : ℕ → S) {φ : Formula R}
    (hprov : TPCProvable R φ) (α : Assignment S) :
    SatisfiesAlg A α φ := by
  classical
  refine hprov.sound_alg A (fun ψ hax ↦ ?_) α
  induction hax with
  | basic hb =>
    intro β
    cases hb with
    | add_comm _ _ => exact add_comm _ _
    | add_assoc _ _ _ => exact add_assoc _ _ _
    | add_zero _ => simp [satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, evalAlgRingAt_app,
      evalAlgRingAt_add, RingTerm.zero_eq_const, RingTerm.const_eq_app]
    | add_neg _ => simp [satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, evalAlgRingAt_app,
      evalAlgRingAt_add, evalAlgRingAt_neg, RingTerm.zero_eq_const, RingTerm.const_eq_app]
    | mul_comm _ _ => exact mul_comm _ _
    | mul_assoc _ _ _ => exact mul_assoc _ _ _
    | mul_one _ => simp [satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, evalAlgRingAt_app,
      evalAlgRingAt_mul, RingTerm.one_eq_const, RingTerm.const_eq_app]
    | left_distrib _ _ _ => exact left_distrib _ _ _
    | const_add _ _ | const_neg _ | const_mul _ _ =>
      simp [satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, evalAlgRingAt_app,
        evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul, RingTerm.const_eq_app]
    | bigSum_zero _ _ =>
      simp [satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, evalAlgRingAt_app,
        evalAlgRingAt_bigSum, IndTerm.zero_eq_const, IndTerm.const_eq_app, evalIndTermAt_app,
        RingTerm.zero_eq_const, RingTerm.const_eq_app]
    | @bigSum_succ _ s body hs hb =>
      simp only [satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing, evalAlgRingAt_add,
        evalAlgRingAt_bigSum, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app, evalIndTermAt_app,
        Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      rw [Finset.sum_range_succ]
      have hop := evalAlgRingAt_openInd A β [] [] hs hb
      dsimp only [List.length_nil, List.nil_append] at hop
      have heq_eval : evalIndTerm β.ind s = evalIndTermAt β.ind [] s := rfl
      rw [hop, heq_eval]
    | background hbg =>
      let α₀ : Assignment R := ⟨β.ind, fun _ ↦ 0⟩
      exact (satisfiesAlg_iff_satisfiesStd_of_isPureIndex hinj A (fun _ ↦ 0) β α₀ rfl hbg.2.1).mpr
        (hbg.2.2.2.2 (fun _ ↦ 0) α₀)
  | domain _ _ =>
    intro β
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_app, evalAlgRingAt_mul,
      RingTerm.zero_eq_const, RingTerm.const_eq_app, map_zero]
    exact Classical.or_iff_not_imp_left.mpr fun h ↦ mul_eq_zero.mp (Decidable.not_not.mp h)
  | @induction _ _ i' body hLC _ hi' =>
    intro β
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_and, satisfiesAlgAt_forallInd]
    refine Classical.or_iff_not_imp_left.mpr fun h m ↦ ?_
    obtain ⟨hbase, hstep⟩ := Decidable.not_not.mp h
    induction m with
    | zero =>
      have hb0 := (satisfiesAlgAt_openInd A β [] [] IndTerm.zero_isLC hLC).mp hbase
      simpa [IndTerm.zero_eq_const, IndTerm.const_eq_app, evalIndTerm_eq_at_nil,
        evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app] using hb0
    | succ k ihk =>
      have hk_eq : [k] = ([] : List ℕ) ++ [evalIndTerm β.ind (.const k)] := rfl
      have hstep_k := hstep k
      rw [hk_eq, ← satisfiesAlgAt_openInd A β [] [] (IndTerm.const_isLC k)
        (Formula.indStepBody_isLCAt i' hLC)] at hstep_k
      dsimp only [List.length_nil] at hstep_k
      rw [Formula.openInd_indStepBody hLC hi' (IndTerm.const_isLC k)] at hstep_k
      have hik_open : SatisfiesAlgAt A β [] [] (body.openInd 0 (.const k)) :=
        (satisfiesAlgAt_openInd A β [] [] (IndTerm.const_isLC k) hLC).mpr ihk
      rcases hstep_k with hn | hnext
      · exact False.elim (hn hik_open)
      · have hnext' := (satisfiesAlgAt_openInd A β [] []
          (IndTerm.succ_isLC (IndTerm.const_isLC k)) hLC).mp hnext
        have hsucc_eval : evalIndTerm β.ind (.succ (.const k)) = k + 1 := rfl
        rwa [List.nil_append, hsucc_eval] at hnext'
  | @forallInd_closure i ψ hax ih =>
    intro β m
    exact (satisfiesAlgAt_closeInd A β [] [] i m hax.isLC).mpr (ih (β.updateInd i m))
  | @forallRing_closure y ψ hax ih =>
    intro β a
    exact (satisfiesAlgAt_closeRing A β [] [] y a hax.isLC).mpr (ih (β.updateRing y a))

/-- Soundness of $\mathsf{TPC}_{\mathcal{R}}$ in the standard model $\langle \mathbb{N}, R,
A \rangle$ over any integral domain `R`. -/
theorem tpcProvable_sound_std {R : Type*} [CommRing R] [IsDomain R]
    (A : ℕ → R) {φ : Formula R} (hprov : TPCProvable R φ) (α : Assignment R) :
    SatisfiesStd A α φ :=
  tpcProvable_sound_alg (fun _ _ h ↦ h) A hprov α

/-- Soundness of $\mathsf{TSoS}$ in every Boolean standard model $\langle \mathbb{N}, \mathbb{R},
A \rangle$ (`∀ m, A m * (1 - A m) = 0`). -/
theorem tsosProvable_sound_std (A : ℕ → ℝ) (hBool : ∀ m, A m * (1 - A m) = 0)
    {φ : Formula ℝ} (hprov : TSoSProvable φ) (α : Assignment ℝ) :
    SatisfiesStd A α φ := by
  classical
  refine hprov.sound_alg A (fun ψ hax ↦ ?_) α
  induction hax with
  | tpc ht => exact tpcProvable_sound_std A (.ax ht)
  | boolean _ =>
    intro β
    dsimp only [satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and, satisfiesAlgAt_forallInd,
      satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing, satisfiesAlgAt_existsRing,
      evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app,
      evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum,
      RingTerm.sub_eq_add_neg, RingTerm.one_eq_const, RingTerm.zero_eq_const,
      RingTerm.const_eq_app]
    have h1 : (algebraMap ℝ ℝ) 1 = 1 := map_one _
    have h0 : (algebraMap ℝ ℝ) 0 = 0 := map_zero _
    rw [h1, h0, ← sub_eq_add_neg]
    exact hBool _
  | @sos _ s_j s_n body hj _ hb =>
    intro β
    simp only [Formula.imp_eq_not_or, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    obtain ⟨hsum, hlt_eq⟩ := Decidable.not_not.mp h
    simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd, evalIndTermAt_app,
      Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] at hlt_eq
    have hj_lt : evalIndTermAt β.ind [] s_j < evalIndTermAt β.ind [] s_n := by
      by_contra hge
      rw [ite_eq_right hge] at hlt_eq
      exact Nat.zero_ne_one hlt_eq
    dsimp only [satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
      satisfiesAlgAt_or, satisfiesAlgAt_and, satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd,
      satisfiesAlgAt_forallRing, satisfiesAlgAt_existsRing, evalAlgRingAt_fvar,
      evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
      evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, RingTerm.sq_eq_mul_self,
      RingTerm.zero_eq_const, RingTerm.const_eq_app] at hsum ⊢
    rw [map_zero] at hsum ⊢
    have hall0 : ∀ m ∈ Finset.range (evalIndTermAt β.ind [] s_n),
        evalAlgRingAt A β [m] [] body * evalAlgRingAt A β [m] [] body = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ mul_self_nonneg _).mp hsum
    have hjm := mul_self_eq_zero.mp (hall0 _ (Finset.mem_range.mpr hj_lt))
    have hop := evalAlgRingAt_openInd A β [] [] hj hb
    dsimp only [List.length_nil, List.nil_append] at hop
    have heq_eval : evalIndTerm β.ind s_j = evalIndTermAt β.ind [] s_j := rfl
    rw [hop, heq_eval]
    exact hjm
  | @forallInd_closure i ψ hax ih =>
    intro β m
    exact (satisfiesAlgAt_closeInd A β [] [] i m hax.isLC).mpr (ih (β.updateInd i m))
  | @forallRing_closure y ψ hax ih =>
    intro β a
    exact (satisfiesAlgAt_closeRing A β [] [] y a hax.isLC).mpr (ih (β.updateRing y a))

/-! ### 3. Derived Propositional & Context Combinators (`CtxProvable`) -/

theorem FOLProvable.imp_k {R : Type*} {Ax : Formula R → Prop} {φ ψ : Formula R}
    (hφ : φ.IsLC) (hψ : ψ.IsLC) : FOLProvable Ax (φ.imp (ψ.imp φ)) :=
  .or_inr hψ hφ

theorem FOLProvable.exfalso_imp {R : Type*} {Ax : Formula R → Prop} {φ ψ : Formula R}
    (hφ : φ.IsLC) (hψ : ψ.IsLC) : FOLProvable Ax (φ.not.imp (φ.imp ψ)) :=
  .or_inl hφ hψ

theorem FOLProvable.imp_trans {R : Type*} {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → χ.IsLC) {φ ψ χ : Formula R}
    (h₁ : FOLProvable Ax (φ.imp ψ)) (h₂ : FOLProvable Ax (ψ.imp χ)) :
    FOLProvable Ax (φ.imp χ) := by
  have hlc₁ := h₁.isLC hAx
  have hlc₂ := h₂.isLC hAx
  exact .mp (.mp (.imp_s hlc₁.1 hlc₁.2 hlc₂.2) (.mp (.imp_k ⟨hlc₁.2, hlc₂.2⟩ hlc₁.1) h₂)) h₁

/-- Iterated implication `Γ.foldl (fun acc ψ ↦ ψ.imp acc) φ`, so
`(ψ :: Γ).ctxImp χ = Γ.ctxImp (ψ ⊃ χ)` holds definitionally. -/
@[expose] def Formula.ctxImp {R : Type*} (Γ : List (Formula R)) (φ : Formula R) : Formula R :=
  Γ.foldl (fun acc ψ ↦ ψ.imp acc) φ

/-- Natural-deduction judgment `Γ ⊢ φ` over locally closed formulas. -/
@[expose]
def CtxProvable {R : Type*} (Ax : Formula R → Prop) (Γ : List (Formula R)) (φ : Formula R) :
    Prop :=
  (∀ ψ ∈ Γ, ψ.IsLC) ∧ φ.IsLC ∧ FOLProvable Ax (Formula.ctxImp Γ φ)

namespace CtxProvable

private theorem ctxImp_eq_foldr_reverse {R : Type*} (Γ : List (Formula R)) (φ : Formula R) :
    Formula.ctxImp Γ φ = Γ.reverse.foldr Formula.imp φ := by
  induction Γ generalizing φ with
  | nil => rfl
  | cons ψ Γ ih =>
    change Formula.ctxImp Γ (ψ.imp φ) = _
    rw [ih (ψ.imp φ)]
    simp [List.foldr_append]

private theorem foldr_imp_isLC {R : Type*} {Δ : List (Formula R)} {φ : Formula R}
    (hΔ : ∀ ψ ∈ Δ, ψ.IsLC) (hφ : φ.IsLC) : (Δ.foldr Formula.imp φ).IsLC := by
  induction Δ with
  | nil => exact hφ
  | cons ψ Δ ih =>
    exact ⟨hΔ ψ List.mem_cons_self, ih fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)⟩

private theorem foldr_const {R : Type*} {Ax : Formula R → Prop} {Δ : List (Formula R)}
    {φ : Formula R} (hΔ : ∀ ψ ∈ Δ, ψ.IsLC) (hφ : φ.IsLC) (h : FOLProvable Ax φ) :
    FOLProvable Ax (Δ.foldr Formula.imp φ) := by
  induction Δ with
  | nil => exact h
  | cons δ Δ ih =>
    have hΔ' : ∀ ψ ∈ Δ, ψ.IsLC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
    exact .mp (.imp_k (foldr_imp_isLC hΔ' hφ) (hΔ δ List.mem_cons_self)) (ih hΔ')

private theorem foldr_imp_congr {R : Type*} {Ax : Formula R → Prop} {Δ : List (Formula R)}
    {φ ψ : Formula R} (hΔ : ∀ χ ∈ Δ, χ.IsLC) (hφ : φ.IsLC) (hψ : ψ.IsLC)
    (h : FOLProvable Ax (φ.imp ψ)) :
    FOLProvable Ax ((Δ.foldr Formula.imp φ).imp (Δ.foldr Formula.imp ψ)) := by
  induction Δ with
  | nil => exact h
  | cons δ Δ ih =>
    have hδ := hΔ δ List.mem_cons_self
    have hΔ' : ∀ χ ∈ Δ, χ.IsLC := fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)
    have hφ' := foldr_imp_isLC hΔ' hφ
    have hψ' := foldr_imp_isLC hΔ' hψ
    exact .mp (.imp_s hδ hφ' hψ') (.mp (.imp_k ⟨hφ', hψ'⟩ hδ) (ih hΔ'))

private theorem foldr_mp {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Δ : List (Formula R)} {φ ψ : Formula R}
    (hΔ : ∀ χ ∈ Δ, χ.IsLC) (hφ : φ.IsLC) (hψ : ψ.IsLC) :
    FOLProvable Ax
      ((Δ.foldr Formula.imp (φ.imp ψ)).imp
        ((Δ.foldr Formula.imp φ).imp (Δ.foldr Formula.imp ψ))) := by
  induction Δ with
  | nil => exact .lem ⟨hφ, hψ⟩
  | cons δ Δ ih =>
    have hδ := hΔ δ List.mem_cons_self
    have hΔ' : ∀ χ ∈ Δ, χ.IsLC := fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)
    have hFG := foldr_imp_isLC (φ := φ.imp ψ) hΔ' ⟨hφ, hψ⟩
    have hF := foldr_imp_isLC hΔ' hφ
    have hG := foldr_imp_isLC hΔ' hψ
    have hstep1 := foldr_imp_congr (Δ := [δ])
      (ψ := (Δ.foldr Formula.imp φ).imp (Δ.foldr Formula.imp ψ))
      (List.forall_mem_singleton.mpr hδ) hFG ⟨hF, hG⟩ (ih hΔ')
    exact FOLProvable.imp_trans hAx hstep1 (.imp_s hδ hF hG)

private theorem imp_foldr_self {R : Type*} {Ax : Formula R → Prop} {Δ : List (Formula R)}
    {φ : Formula R} (hΔ : ∀ ψ ∈ Δ, ψ.IsLC) (hφ : φ.IsLC) :
    FOLProvable Ax (φ.imp (Δ.foldr Formula.imp φ)) := by
  induction Δ with
  | nil => exact .lem hφ
  | cons ψ Δ ih =>
    have hψ := hΔ ψ List.mem_cons_self
    have hΔ' : ∀ χ ∈ Δ, χ.IsLC := fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)
    have hG := foldr_imp_isLC hΔ' hφ
    exact .mp (.mp (.imp_s hφ hG ⟨hψ, hG⟩) (.mp (.imp_k ⟨hG, ⟨hψ, hG⟩⟩ hφ) (.imp_k hG hψ)))
      (ih hΔ')

theorem toFOL {R : Type*} {Ax : Formula R → Prop} {φ : Formula R}
    (h : CtxProvable Ax [] φ) : FOLProvable Ax φ :=
  h.2.2

theorem ofFOL {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ : Formula R}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) (h : FOLProvable Ax φ) : CtxProvable Ax Γ φ := by
  have hφ := h.isLC hAx
  refine ⟨hΓ, hφ, ?_⟩
  rw [ctxImp_eq_foldr_reverse]
  exact foldr_const (fun ψ hψ ↦ hΓ ψ (List.mem_reverse.mp hψ)) hφ h

theorem imp_intro {R : Type*} {Ax : Formula R → Prop} {Γ : List (Formula R)} {φ ψ : Formula R}
    (h : CtxProvable Ax (φ :: Γ) ψ) : CtxProvable Ax Γ (φ.imp ψ) :=
  ⟨fun χ hχ ↦ h.1 χ (List.mem_cons_of_mem _ hχ), ⟨h.1 φ List.mem_cons_self, h.2.1⟩, h.2.2⟩

theorem imp_elim_head {R : Type*} {Ax : Formula R → Prop} {Γ : List (Formula R)}
    {φ ψ : Formula R} (h : CtxProvable Ax Γ (φ.imp ψ)) : CtxProvable Ax (φ :: Γ) ψ :=
  ⟨List.forall_mem_cons.mpr ⟨h.2.1.1, h.1⟩, h.2.1.2, h.2.2⟩

theorem mp {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h₁ : CtxProvable Ax Γ (φ.imp ψ)) (h₂ : CtxProvable Ax Γ φ) : CtxProvable Ax Γ ψ := by
  refine ⟨h₁.1, h₁.2.1.2, ?_⟩
  have h₁' := h₁.2.2
  have h₂' := h₂.2.2
  rw [ctxImp_eq_foldr_reverse] at h₁' h₂' ⊢
  have hrev : ∀ χ ∈ Γ.reverse, χ.IsLC := fun χ hχ ↦ h₁.1 χ (List.mem_reverse.mp hχ)
  exact .mp (.mp (foldr_mp hAx hrev h₂.2.1 h₁.2.1.2) h₁') h₂'

theorem hyp {R : Type*} {Ax : Formula R → Prop} {Γ : List (Formula R)} {φ : Formula R}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) (hmem : φ ∈ Γ) : CtxProvable Ax Γ φ := by
  have hφ : φ.IsLC := hΓ φ hmem
  refine ⟨hΓ, hφ, ?_⟩
  rw [ctxImp_eq_foldr_reverse]
  have hmem_rev : φ ∈ Γ.reverse := List.mem_reverse.mpr hmem
  have hrev : ∀ ψ ∈ Γ.reverse, ψ.IsLC := fun ψ hψ ↦ hΓ ψ (List.mem_reverse.mp hψ)
  have hfold : ∀ (Δ : List (Formula R)), (∀ ψ ∈ Δ, ψ.IsLC) → φ ∈ Δ →
      FOLProvable Ax (Δ.foldr Formula.imp φ) := by
    intro Δ; induction Δ with
    | nil => simp
    | cons δ Δ ih =>
      intro hΔ hm
      have hδ := hΔ δ List.mem_cons_self
      have hΔ' : ∀ ψ ∈ Δ, ψ.IsLC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
      rcases List.mem_cons.mp hm with rfl | hm
      · exact imp_foldr_self hΔ' hφ
      · exact .mp (.imp_k (foldr_imp_isLC hΔ' hφ) hδ) (ih hΔ' hm)
  exact hfold Γ.reverse hrev hmem_rev

theorem and_intro {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h₁ : CtxProvable Ax Γ φ) (h₂ : CtxProvable Ax Γ ψ) : CtxProvable Ax Γ (φ.and ψ) :=
  mp hAx (mp hAx (ofFOL hAx h₁.1 (.and_intro_imp h₁.2.1 h₂.2.1)) h₁) h₂

theorem and_left {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h : CtxProvable Ax Γ (φ.and ψ)) : CtxProvable Ax Γ φ :=
  mp hAx (ofFOL hAx h.1 (.and_left h.2.1.1 h.2.1.2)) h

theorem and_right {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h : CtxProvable Ax Γ (φ.and ψ)) : CtxProvable Ax Γ ψ :=
  mp hAx (ofFOL hAx h.1 (.and_right h.2.1.1 h.2.1.2)) h

theorem or_inl {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h : CtxProvable Ax Γ φ) (hψ : ψ.IsLC) : CtxProvable Ax Γ (φ.or ψ) :=
  mp hAx (ofFOL hAx h.1 (.or_inl h.2.1 hψ)) h

theorem or_inr {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (hφ : φ.IsLC) (h : CtxProvable Ax Γ ψ) : CtxProvable Ax Γ (φ.or ψ) :=
  mp hAx (ofFOL hAx h.1 (.or_inr hφ h.2.1)) h

theorem or_elim {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ χ : Formula R}
    (hor : CtxProvable Ax Γ (φ.or ψ))
    (h₁ : CtxProvable Ax (φ :: Γ) χ) (h₂ : CtxProvable Ax (ψ :: Γ) χ) :
    CtxProvable Ax Γ χ := by
  have hi₁ := imp_intro h₁
  have hi₂ := imp_intro h₂
  have hφ : φ.IsLC := hor.2.1.1
  have hψ : ψ.IsLC := hor.2.1.2
  have hχ : χ.IsLC := h₁.2.1
  let Z : Formula R := (φ.imp χ).imp ((ψ.imp χ).imp χ)
  have hφZ : FOLProvable Ax (φ.imp Z) := by
    let Δ₁ : List (Formula R) := [ψ.imp χ, φ.imp χ, φ]
    have hΔ₁ : ∀ ξ ∈ Δ₁, ξ.IsLC := by
      simp only [Δ₁, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hψ, hχ⟩, ⟨hφ, hχ⟩, hφ]
    have c1 : CtxProvable Ax Δ₁ (φ.imp χ) := hyp hΔ₁ (by simp [Δ₁])
    have c2 : CtxProvable Ax Δ₁ φ := hyp hΔ₁ (by simp [Δ₁])
    exact toFOL (imp_intro (imp_intro (imp_intro (mp hAx c1 c2))))
  have hψZ : FOLProvable Ax (ψ.imp Z) := by
    let Δ₂ : List (Formula R) := [ψ.imp χ, φ.imp χ, ψ]
    have hΔ₂ : ∀ ξ ∈ Δ₂, ξ.IsLC := by
      simp only [Δ₂, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hψ, hχ⟩, ⟨hφ, hχ⟩, hψ]
    have c1 : CtxProvable Ax Δ₂ (ψ.imp χ) := hyp hΔ₂ (by simp [Δ₂])
    have c2 : CtxProvable Ax Δ₂ ψ := hyp hΔ₂ (by simp [Δ₂])
    exact toFOL (imp_intro (imp_intro (imp_intro (mp hAx c1 c2))))
  have horZ : FOLProvable Ax ((φ.or ψ).imp Z) := .or_elim hφZ hψZ
  have hcomb : FOLProvable Ax ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ))) := by
    let Δ₃ : List (Formula R) := [φ.or ψ, ψ.imp χ, φ.imp χ]
    have hΔ₃ : ∀ ξ ∈ Δ₃, ξ.IsLC := by
      simp only [Δ₃, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hφ, hψ⟩, ⟨hψ, hχ⟩, ⟨hφ, hχ⟩]
    have cZ : CtxProvable Ax Δ₃ Z :=
      mp hAx (ofFOL hAx hΔ₃ horZ) (hyp hΔ₃ (by simp [Δ₃]))
    have cχ : CtxProvable Ax Δ₃ χ :=
      mp hAx (mp hAx cZ (hyp hΔ₃ (by simp [Δ₃]))) (hyp hΔ₃ (by simp [Δ₃]))
    exact toFOL (imp_intro (imp_intro (imp_intro cχ)))
  exact mp hAx (mp hAx (mp hAx (ofFOL hAx hor.1 hcomb) hi₁) hi₂) hor

theorem exfalso {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h₁ : CtxProvable Ax Γ φ) (h₂ : CtxProvable Ax Γ φ.not) (hψ : ψ.IsLC) :
    CtxProvable Ax Γ ψ :=
  mp hAx (mp hAx (ofFOL hAx h₁.1 (.absurd_imp h₁.2.1 hψ)) h₁) h₂

theorem by_contra {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ : Formula R}
    (h : CtxProvable Ax (φ.not :: Γ) (.falsum R)) : CtxProvable Ax Γ φ := by
  have hφ : φ.IsLC := h.1 φ.not List.mem_cons_self
  have hlem : CtxProvable Ax Γ (φ.not.or φ) := ofFOL hAx (imp_intro h).1 (.lem hφ)
  have hleft : CtxProvable Ax (φ.not :: Γ) φ :=
    exfalso hAx (ofFOL hAx h.1 (.eqInd_refl IndTerm.zero_isLC)) h hφ
  have hright : CtxProvable Ax (φ :: Γ) φ :=
    hyp (List.forall_mem_cons.mpr ⟨hφ, (imp_intro h).1⟩) List.mem_cons_self
  exact or_elim hAx hlem hleft hright

end CtxProvable

end Papers.arxiv_2105_07531
