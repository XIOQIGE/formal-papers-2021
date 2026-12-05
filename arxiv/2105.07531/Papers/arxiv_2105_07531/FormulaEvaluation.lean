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

public import Papers.arxiv_2105_07531.TermEvaluation
import Mathlib.Data.Nat.Pairing

/-!
# Term and Formula Evaluation in $\mathsf{TPC}_{\mathcal{R}}$ (§7.4)

This module formalizes the first part of Section 7.4 (`BA-SoS-full-version.tex:2932-3023`) of
*First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part,
Neil Thapen, and Iddo Tzameret:

* `term_eval_eq_polyEval`: inside `TPCCtx R`, every locally closed ring term `t` with no free ring
  variables provably equals the first-order evaluation $\langle t \rangle[X]_{t.\mathrm{mulDeg}}$ of
  its propositional translation (`BA-SoS-full-version.tex:2942-2986`);
* `selectTransPoly`, `transFormula_eq_range_selectTransPoly`, `formula_selectTransPoly_eval_zero`:
  canonical $\mathbb{N}$-indexed enumeration of $\langle \varphi \rangle_\alpha$ for any
  ring-quantifier-free $\varphi \in \Phi_=^{\mathcal{R}}$ and object-language proof in `TPCCtx R`
  that every selected equation evaluates to `0` under hypothesis `φ`
  (`BA-SoS-full-version.tex:2988-3023`).

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.assignOfVars`: finite-tuple variable assignment on `Fin k → ℕ`.
* `Papers.arxiv_2105_07531.selectTransPoly`: canonical $\mathbb{N}$-indexed equation selector for
  `transFormula α φ`.

## Main results

* `Papers.arxiv_2105_07531.term_eval_eq_polyEval`: term translation evaluation identity.
* `Papers.arxiv_2105_07531.transFormula_eq_range_selectTransPoly`: range identity for
  `selectTransPoly`.
* `Papers.arxiv_2105_07531.formula_selectTransPoly_eval_zero`: formula translation soundness in
  `TPCCtx R`.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 2. Canonical Equation Selector `selectTransPoly` & Formula Soundness -/

/-- Canonical $\mathbb{N}$-indexed enumeration of all polynomial equations in `transFormula α φ` for
a ring-quantifier-free formula `φ` (`BA-SoS-full-version.tex:2994-3000`). -/
noncomputable def selectTransPoly {R : Type*} [CommRing R] (α : Assignment R)
    (φ : Formula R) (c : ℕ) : MvPolynomial ℕ R :=
  if φ.isPureIndex = true then
    by classical exact if SatisfiesStd (fun _ ↦ 0) α φ then 0 else 1
  else
    match φ with
    | .eqInd _ _ => 0
    | .eqRing t₁ t₂ => transRingTerm α t₁ - transRingTerm α t₂
    | .not _ => 1
    | .or φ₁ φ₂ =>
      selectTransPoly α φ₁ (Nat.unpair c).1 * selectTransPoly α φ₂ (Nat.unpair c).2
    | .and φ₁ φ₂ =>
      if (Nat.unpair c).1 = 0 then selectTransPoly α φ₁ (Nat.unpair c).2
      else selectTransPoly α φ₂ (Nat.unpair c).2
    | .forallInd _ body =>
      selectTransPoly α (body.openInd 0 (.const (Nat.unpair c).1)) (Nat.unpair c).2
    | .existsInd _ _ => 1
    | .forallRing _ _ => 0
    | .existsRing _ _ => 1
termination_by φ.logicalSize
decreasing_by
  all_goals simp [Formula.logicalSize_or, Formula.logicalSize_and,
    Formula.logicalSize_forallInd]

/-- For every ring-quantifier-free `φ ∈ Φ_=^R`, `Set.range (selectTransPoly α φ)` equals
`transFormula α φ` identically. -/
theorem transFormula_eq_range_selectTransPoly {R : Type*} [CommRing R] {φ : Formula R}
    (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (α : Assignment R) :
    transFormula α φ = Set.range (selectTransPoly α φ) := by
  classical
  have hrec : ∀ (n : ℕ) (ψ : Formula R), ψ.logicalSize = n → ψ.IsIndPC → ψ.NoRingQuantifiers →
      ∀ β : Assignment R, transFormula β ψ = Set.range (selectTransPoly β ψ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ψ hsz hψ_ind hψ_no β
      by_cases hpure : ψ.isPureIndex = true
      · have hsel : ∀ c, selectTransPoly β ψ c =
            if SatisfiesStd (fun _ ↦ 0) β ψ then 0 else 1 := fun c ↦ by
          rw [selectTransPoly.eq_def, ite_eq_left hpure]
        by_cases hs : SatisfiesStd (fun _ ↦ 0) β ψ
        · rw [transFormula_of_isPureIndex_sat β hpure hs]
          ext p
          simp [Set.mem_range, hsel, hs, eq_comm]
        · rw [transFormula_of_isPureIndex_unsat β hpure hs]
          ext p
          simp [Set.mem_range, hsel, hs, eq_comm]
      · cases ψ with
        | eqInd _ _ => simp [Formula.isPureIndex_eqInd] at hpure
        | eqRing t₁ t₂ =>
          rw [transFormula_eqRing_of_not_isPureIndex β hpure]
          ext p
          simp only [Set.mem_singleton_iff, Set.mem_range]
          refine ⟨fun hp ↦ ⟨0, by rw [selectTransPoly.eq_def, ite_eq_right hpure]; exact hp.symm⟩,
            fun ⟨c, hc⟩ ↦ ?_⟩
          rw [selectTransPoly.eq_def, ite_eq_right hpure] at hc
          exact hc.symm
        | not _ =>
          simp only [Formula.isPureIndex_not] at hpure
          exact False.elim (hpure (Formula.isPureIndex_of_not_isIndPC hψ_ind))
        | existsInd _ _ =>
          simp only [Formula.isPureIndex_existsInd] at hpure
          exact False.elim (hpure (Formula.isPureIndex_of_existsInd_isIndPC hψ_ind))
        | or ψ₁ ψ₂ =>
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or hψ_ind
          rw [transFormula_or β ψ₁ ψ₂,
            ih ψ₁.logicalSize (by rw [← hsz]; simp [
              Formula.logicalSize_or]) ψ₁ rfl h₁ hψ_no.1 β,
            ih ψ₂.logicalSize (by rw [← hsz]; simp [
              Formula.logicalSize_or]) ψ₂ rfl h₂ hψ_no.2 β]
          ext p
          dsimp only [eqSetMul_eq_setOf]
          simp only [Set.mem_ofPred_eq, Set.mem_range]
          refine ⟨?_, ?_⟩
          · rintro ⟨_, ⟨c₁, rfl⟩, _, ⟨c₂, rfl⟩, rfl⟩
            refine ⟨Nat.pair c₁ c₂, ?_⟩
            rw [selectTransPoly.eq_def, ite_eq_right hpure]; simp
          · rintro ⟨c, rfl⟩
            rw [selectTransPoly.eq_def, ite_eq_right hpure]
            exact ⟨_, ⟨(Nat.unpair c).1, rfl⟩, _, ⟨(Nat.unpair c).2, rfl⟩, rfl⟩
        | and ψ₁ ψ₂ =>
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_and hψ_ind
          rw [transFormula_and_of_not_isPureIndex β hpure,
            ih ψ₁.logicalSize (by rw [← hsz]; simp [
              Formula.logicalSize_and]) ψ₁ rfl h₁ hψ_no.1 β,
            ih ψ₂.logicalSize (by rw [← hsz]; simp [
              Formula.logicalSize_and]) ψ₂ rfl h₂ hψ_no.2 β]
          ext p
          simp only [Set.mem_union, Set.mem_range]
          refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
          · rintro (⟨c₁, rfl⟩ | ⟨c₂, rfl⟩)
            · refine ⟨Nat.pair 0 c₁, ?_⟩
              rw [selectTransPoly.eq_def, ite_eq_right hpure]; simp
            · refine ⟨Nat.pair 1 c₂, ?_⟩
              rw [selectTransPoly.eq_def, ite_eq_right hpure]; simp
          · rw [selectTransPoly.eq_def, ite_eq_right hpure] at hc
            dsimp only at hc
            split_ifs at hc with hb
            · exact Or.inl ⟨(Nat.unpair c).2, hc⟩
            · exact Or.inr ⟨(Nat.unpair c).2, hc⟩
        | forallInd v body =>
          have hb_ind := Formula.isIndPC_of_forallInd hψ_ind
          let i' := body.freshIndVar
          have hi' : i' ∉ body.freeIndVars := body.freshIndVar_notMem
          rw [transFormula_forallInd β v hi' hpure]
          have hconst_eq : ∀ m : ℕ,
              transFormula (β.updateInd i' m) (body.openInd 0 (.fvar i')) =
                transFormula β (body.openInd 0 (.const m)) := fun m ↦ by
            have h1 := transFormula_openInd_eq_updateInd β hi' (IndTerm.const_isLC m)
            have hn : transIndTerm β.ind (.const m) = m := rfl
            rw [hn] at h1
            exact h1.symm
          have hno_m : ∀ m : ℕ, (body.openInd 0 (.const m)).NoRingQuantifiers := fun m ↦ by
            have hgen : ∀ (χ : Formula R) (d : ℕ), χ.NoRingQuantifiers →
                (χ.openInd d (.const m)).NoRingQuantifiers := by
              intro χ; induction χ with
              | eqInd _ _ | eqRing _ _ => intro _ _; trivial
              | not _ ihχ => intro d h; exact ihχ d h
              | or _ _ i₁ i₂ | and _ _ i₁ i₂ => intro d ⟨h1, h2⟩; exact ⟨i₁ d h1, i₂ d h2⟩
              | forallInd _ _ ihχ | existsInd _ _ ihχ => intro d h; exact ihχ (d + 1) h
              | forallRing _ _ | existsRing _ _ => intro _ h; exact h
            exact hgen body 0 hψ_no
          ext p
          simp only [Set.mem_iUnion, Set.mem_range]
          refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
          · rw [hconst_eq m,
              ih (body.openInd 0 (.const m)).logicalSize
                (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl
                (hb_ind.openInd 0 (.const m)) (hno_m m) β] at hm
            obtain ⟨c₂, rfl⟩ := hm
            refine ⟨Nat.pair m c₂, ?_⟩
            rw [selectTransPoly.eq_def, ite_eq_right hpure]; simp
          · rw [selectTransPoly.eq_def, ite_eq_right hpure] at hc
            refine ⟨(Nat.unpair c).1, ?_⟩
            rw [hconst_eq (Nat.unpair c).1,
              ih (body.openInd 0 (.const (Nat.unpair c).1)).logicalSize
                (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl
                (hb_ind.openInd 0 (.const _)) (hno_m _) β]
            exact ⟨(Nat.unpair c).2, hc⟩
        | forallRing _ _ | existsRing _ _ => exact False.elim hψ_no
  exact hrec φ.logicalSize φ rfl hφ hno α

theorem selectTransPoly_mem_transFormula {R : Type*} [CommRing R] {φ : Formula R}
    (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (α : Assignment R) (c : ℕ) :
    selectTransPoly α φ c ∈ transFormula α φ := by
  rw [transFormula_eq_range_selectTransPoly hφ hno α]
  exact ⟨c, rfl⟩

theorem selectTransPoly_congr {R : Type*} [CommRing R] {α₁ α₂ : Assignment R} {φ : Formula R}
    (hi : ∀ x ∈ φ.freeIndVars, α₁.ind x = α₂.ind x)
    (hr : ∀ y ∈ φ.freeRingVars, α₁.ring y = α₂.ring y) (c : ℕ) :
    selectTransPoly α₁ φ c = selectTransPoly α₂ φ c := by
  classical
  have hrec : ∀ (n : ℕ) (ψ : Formula R), ψ.logicalSize = n →
      ∀ {β₁ β₂ : Assignment R},
      (∀ x ∈ ψ.freeIndVars, β₁.ind x = β₂.ind x) →
      (∀ y ∈ ψ.freeRingVars, β₁.ring y = β₂.ring y) →
      ∀ c : ℕ, selectTransPoly β₁ ψ c = selectTransPoly β₂ ψ c := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ψ hsz β₁ β₂ hψi hψr c
      by_cases hpure : ψ.isPureIndex = true
      · rw [selectTransPoly.eq_def, ite_eq_left hpure, selectTransPoly.eq_def,
        ite_eq_left hpure]
        have hs : SatisfiesStd (fun _ ↦ 0) β₁ ψ ↔ SatisfiesStd (fun _ ↦ 0) β₂ ψ :=
          satisfiesAlg_congr (fun _ ↦ 0) hψi hψr
        by_cases h₁ : SatisfiesStd (fun _ ↦ 0) β₁ ψ
        · rw [ite_eq_left h₁, ite_eq_left (hs.mp h₁)]
        · rw [ite_eq_right h₁, ite_eq_right (mt hs.mpr h₁)]
      · cases ψ with
        | eqInd _ _ | not _ | existsInd _ _ | forallRing _ _ | existsRing _ _ =>
          rw [selectTransPoly.eq_def, ite_eq_right hpure, selectTransPoly.eq_def,
            ite_eq_right hpure]
        | eqRing t₁ t₂ =>
          rw [selectTransPoly.eq_def, ite_eq_right hpure, selectTransPoly.eq_def,
            ite_eq_right hpure]
          dsimp only
          rw [transRingTerm_congr (fun x h ↦ hψi x (Finset.mem_union_left _ h))
              (fun y h ↦ hψr y (Finset.mem_union_left _ h)),
            transRingTerm_congr (fun x h ↦ hψi x (Finset.mem_union_right _ h))
              (fun y h ↦ hψr y (Finset.mem_union_right _ h))]
        | or ψ₁ ψ₂ =>
          rw [selectTransPoly.eq_def, ite_eq_right hpure, selectTransPoly.eq_def,
            ite_eq_right hpure]
          dsimp only
          rw [ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₁ rfl
              (fun x h ↦ hψi x (Finset.mem_union_left _ h))
              (fun y h ↦ hψr y (Finset.mem_union_left _ h)),
            ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₂ rfl
              (fun x h ↦ hψi x (Finset.mem_union_right _ h))
              (fun y h ↦ hψr y (Finset.mem_union_right _ h))]
        | and ψ₁ ψ₂ =>
          rw [selectTransPoly.eq_def, ite_eq_right hpure, selectTransPoly.eq_def,
            ite_eq_right hpure]
          dsimp only
          split_ifs
          · exact ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₁ rfl
              (fun x h ↦ hψi x (Finset.mem_union_left _ h))
              (fun y h ↦ hψr y (Finset.mem_union_left _ h)) _
          · exact ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₂ rfl
              (fun x h ↦ hψi x (Finset.mem_union_right _ h))
              (fun y h ↦ hψr y (Finset.mem_union_right _ h)) _
        | forallInd _ body =>
          rw [selectTransPoly.eq_def, ite_eq_right hpure, selectTransPoly.eq_def,
            ite_eq_right hpure]
          dsimp only
          refine ih (body.openInd 0 (.const (Nat.unpair c).1)).logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl (fun x hx ↦ ?_)
            (fun y hy ↦ hψr y (by rwa [freeRingVars_openInd_formula] at hy)) _
          rcases Finset.mem_union.mp (body.freeIndVars_openInd_subset 0 _ hx) with h1 | h2
          · exact hψi x h1
          · simp [IndTerm.const_eq_app, IndTerm.freeIndVars_app] at h2
  exact hrec φ.logicalSize φ rfl hi hr c

private theorem openInd_zero_succ_comm {R : Type*} (ψ : Formula R) (d : ℕ) {u₁ u₂ : IndTerm}
    (hu₁ : u₁.IsLC) (hu₂ : u₂.IsLC) :
    (ψ.openInd (d + 1) u₂).openInd 0 u₁ = (ψ.openInd 0 u₁).openInd (d + 1) u₂ := by
  have hs : ∀ (s : IndTerm) (c : ℕ),
      (s.openInd (c + d + 1) u₂).openInd c u₁ = (s.openInd c u₁).openInd (c + d + 1) u₂ := by
    intro s; induction s with
    | fvar _ => intro _; rfl
    | bvar z =>
      intro c
      by_cases hz1 : z = c + d + 1
      · subst hz1
        have hne : c + d + 1 ≠ c := by omega
        simp [IndTerm.openInd_bvar, hne, IndTerm.openInd_of_isLC hu₂]
      · by_cases hz0 : z = c
        · subst hz0
          simp [IndTerm.openInd_bvar, hz1, IndTerm.openInd_of_isLC hu₁]
        · simp [IndTerm.openInd_bvar, hz1, hz0]
    | app _ _ _ is => intro c; simp [IndTerm.openInd_app, fun q ↦ is q c]
  have hrt : ∀ (t : RingTerm R) (c : ℕ),
      (t.openInd (c + d + 1) u₂).openInd c u₁ = (t.openInd c u₁).openInd (c + d + 1) u₂ := by
    intro t; induction t with
    | fvar _ | bvar _ => intro _; rfl
    | oracle s => intro c; simp [RingTerm.openInd_oracle, hs s c]
    | app _ _ sub => intro c; simp [RingTerm.openInd_app, fun q ↦ hs (sub q) c]
    | add _ _ i₁ i₂ => intro c; simp [RingTerm.openInd_add, i₁ c, i₂ c]
    | neg _ iz => intro c; simp [RingTerm.openInd_neg, iz c]
    | mul _ _ i₁ i₂ => intro c; simp [RingTerm.openInd_mul, i₁ c, i₂ c]
    | bigSum _ bd _ iz =>
      intro c
      simp [RingTerm.openInd_bigSum, hs bd c, show c + d + 1 + 1 = (c + 1) + d + 1 by omega,
        iz (c + 1)]
  have hf : ∀ (χ : Formula R) (c : ℕ),
      (χ.openInd (c + d + 1) u₂).openInd c u₁ = (χ.openInd c u₁).openInd (c + d + 1) u₂ := by
    intro χ; induction χ with
    | eqInd s₁ s₂ => intro c; simp [Formula.openInd_eqInd, hs s₁ c, hs s₂ c]
    | eqRing t₁ t₂ => intro c; simp [Formula.openInd_eqRing, hrt t₁ c, hrt t₂ c]
    | not _ ih | forallRing _ _ ih | existsRing _ _ ih =>
      intro c; simp [Formula.openInd_not, Formula.openInd_forallRing,
        Formula.openInd_existsRing, ih c]
    | or _ _ i₁ i₂ | and _ _ i₁ i₂ => intro c; simp [Formula.openInd_or, Formula.openInd_and,
      i₁ c, i₂ c]
    | forallInd _ _ ih | existsInd _ _ ih =>
      intro c
      simp [Formula.openInd_forallInd, Formula.openInd_existsInd,
        show c + d + 1 + 1 = (c + 1) + d + 1 by omega, ih (c + 1)]
  simpa using hf ψ 0

private theorem selectTransPoly_openInd_fvar.{u} {R : Type u} [CommRing R] (ψ : Formula R)
    {j : ℕ} (hj : j ∉ ψ.freeIndVars) (α : Assignment R) (m c : ℕ) :
    selectTransPoly (α.updateInd j m) (ψ.openInd 0 (.fvar j)) c =
      selectTransPoly α (ψ.openInd 0 (.const m)) c := by
  classical
  have hpure_op : ∀ (χ : Formula R) (d : ℕ) (u : IndTerm),
      (χ.openInd d u).isPureIndex = χ.isPureIndex := by
    have hrt : ∀ (t : RingTerm R) (d : ℕ) (u : IndTerm),
        (t.openInd d u).isPureIndex = t.isPureIndex := by
      intro t; induction t with
      | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _ _; rfl
      | add _ _ i₁ i₂ | mul _ _ i₁ i₂ =>
        intro d u; simp [RingTerm.openInd_add, RingTerm.openInd_mul, RingTerm.isPureIndex_add,
          RingTerm.isPureIndex_mul, i₁ d u, i₂ d u]
      | neg _ it => intro d u; exact it d u
      | bigSum _ _ _ it => intro d u; exact it (d + 1) u
    intro χ; induction χ with
    | eqInd _ _ | forallRing _ _ | existsRing _ _ => intro _ _; rfl
    | eqRing _ _ =>
      intro d u; simp [Formula.openInd_eqRing, Formula.isPureIndex_eqRing, hrt _ d u]
    | not _ ih => intro d u; exact ih d u
    | forallInd _ _ ih | existsInd _ _ ih => intro d u; exact ih (d + 1) u
    | or _ _ i₁ i₂ | and _ _ i₁ i₂ =>
      intro d u; simp [Formula.openInd_or, Formula.openInd_and, Formula.isPureIndex_or,
        Formula.isPureIndex_and, i₁ d u, i₂ d u]
  have hs_eval : ∀ (s : IndTerm) (d : ℕ) (bi : List ℕ),
      j ∉ s.freeIndVars →
      evalIndTermAt (α.updateInd j m).ind bi (s.openInd d (.fvar j)) =
        evalIndTermAt α.ind bi (s.openInd d (.const m)) := by
    intro s; induction s with
    | fvar x =>
      intro _ _ hx
      have hne : x ≠ j := fun h ↦ hx (h ▸ Finset.mem_singleton_self x)
      simp [IndTerm.openInd_fvar, evalIndTermAt_fvar, hne]
    | bvar z =>
      intro d bi _
      by_cases hzd : z =
        d <;> simp [IndTerm.openInd_bvar, hzd, evalIndTermAt_fvar, evalIndTermAt_bvar,
          evalIndTermAt_app, IndTerm.const_eq_app]
    | app _ _ sub is =>
      intro d bi hsub
      dsimp only [IndTerm.openInd_fvar, IndTerm.openInd_bvar, IndTerm.openInd_app,
        evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
      congr 1; funext q
      exact is q d bi fun h ↦ hsub (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, h⟩)
  have hrt_eval : ∀ {S : Type u} [CommRing S] [Algebra R S] (β₁ β₂ : Assignment S)
      (A : ℕ → S) (t : RingTerm R) (d : ℕ) (bi : List ℕ) (br : List S),
      β₁.ind = (α.updateInd j m).ind → β₂.ind = α.ind → β₁.ring = β₂.ring →
      j ∉ t.freeIndVars →
      evalAlgRingAt A β₁ bi br (t.openInd d (.fvar j)) =
        evalAlgRingAt A β₂ bi br (t.openInd d (.const m)) := by
    intro S _ _ β₁ β₂ A t
    induction t with
    | fvar y => intro _ _ _ _ _ hr _; exact congrFun hr y
    | bvar _ => intro _ _ _ _ _ _ _; rfl
    | oracle s =>
      intro d bi _ hi₁ hi₂ _ hs_j
      dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
        evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
        evalAlgRingAt_bigSum]
      rw [hi₁, hi₂, hs_eval s d bi hs_j]
    | app _ _ sub =>
      intro d bi _ hi₁ hi₂ _ hs_j
      dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
        evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
        evalAlgRingAt_bigSum]
      congr 2; funext q
      rw [hi₁, hi₂]
      exact hs_eval (sub q) d bi fun h ↦ hs_j (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, h⟩)
    | add _ _ i₁ i₂ =>
      intro d bi br hi₁ hi₂ hr hj'
      dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
        evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
        evalAlgRingAt_bigSum]
      rw [i₁ d bi br hi₁ hi₂ hr (fun h ↦ hj' (Finset.mem_union_left _ h)),
        i₂ d bi br hi₁ hi₂ hr (fun h ↦ hj' (Finset.mem_union_right _ h))]
    | neg _ it =>
      intro d bi br hi₁ hi₂ hr hj'
      exact congrArg Neg.neg (it d bi br hi₁ hi₂ hr hj')
    | mul _ _ i₁ i₂ =>
      intro d bi br hi₁ hi₂ hr hj'
      dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
        evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
        evalAlgRingAt_bigSum]
      rw [i₁ d bi br hi₁ hi₂ hr (fun h ↦ hj' (Finset.mem_union_left _ h)),
        i₂ d bi br hi₁ hi₂ hr (fun h ↦ hj' (Finset.mem_union_right _ h))]
    | bigSum _ bd _ it =>
      intro d bi br hi₁ hi₂ hr hj'
      dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
        evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
        evalAlgRingAt_bigSum]
      rw [hi₁, hi₂, hs_eval bd d bi (fun h ↦ hj' (Finset.mem_union_left _ h))]
      exact Finset.sum_congr rfl fun idx _ ↦
        it (d + 1) (idx :: bi) br hi₁ hi₂ hr (fun h ↦ hj' (Finset.mem_union_right _ h))
  have hsat_eq : ∀ (χ : Formula R) (d : ℕ) (bi : List ℕ) (br : List R),
      j ∉ χ.freeIndVars →
      (SatisfiesAlgAt (fun _ : ℕ ↦ (0 : R)) (α.updateInd j m) bi br (χ.openInd d (.fvar j)) ↔
        SatisfiesAlgAt (fun _ : ℕ ↦ (0 : R)) α bi br (χ.openInd d (.const m))) := by
    intro χ; induction χ with
    | eqInd s₁ s₂ =>
      intro d bi _ hj'
      dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
        Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
        Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing,
        satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or,
        satisfiesAlgAt_and, satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd,
        satisfiesAlgAt_forallRing, satisfiesAlgAt_existsRing]
      rw [hs_eval s₁ d bi (fun h ↦ hj' (Finset.mem_union_left _ h)),
        hs_eval s₂ d bi (fun h ↦ hj' (Finset.mem_union_right _ h))]
    | eqRing t₁ t₂ =>
      intro d bi br hj'
      dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
        Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
        Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing,
        satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or,
        satisfiesAlgAt_and, satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd,
        satisfiesAlgAt_forallRing, satisfiesAlgAt_existsRing]
      rw [hrt_eval (α.updateInd j m) α (fun _ ↦ 0) t₁ d bi br rfl rfl rfl
          (fun h ↦ hj' (Finset.mem_union_left _ h)),
        hrt_eval (α.updateInd j m) α (fun _ ↦ 0) t₂ d bi br rfl rfl rfl
          (fun h ↦ hj' (Finset.mem_union_right _ h))]
    | not _ ih => intro d bi br hj'; exact not_congr (ih d bi br hj')
    | or _ _ i₁ i₂ =>
      intro d bi br hj'
      exact or_congr (i₁ d bi br fun h ↦ hj' (Finset.mem_union_left _ h))
        (i₂ d bi br fun h ↦ hj' (Finset.mem_union_right _ h))
    | and _ _ i₁ i₂ =>
      intro d bi br hj'
      exact and_congr (i₁ d bi br fun h ↦ hj' (Finset.mem_union_left _ h))
        (i₂ d bi br fun h ↦ hj' (Finset.mem_union_right _ h))
    | forallInd _ _ ih =>
      intro d bi br hj'; exact forall_congr' fun idx ↦ ih (d + 1) (idx :: bi) br hj'
    | existsInd _ _ ih =>
      intro d bi br hj'; exact exists_congr fun idx ↦ ih (d + 1) (idx :: bi) br hj'
    | forallRing _ _ ih =>
      intro d bi br hj'; exact forall_congr' fun a ↦ ih d bi (a :: br) hj'
    | existsRing _ _ ih =>
      intro d bi br hj'; exact exists_congr fun a ↦ ih d bi (a :: br) hj'
  have hrec : ∀ (n : ℕ) (χ : Formula R) (d : ℕ), χ.logicalSize = n → j ∉ χ.freeIndVars →
      ∀ c' : ℕ,
      selectTransPoly (α.updateInd j m) (χ.openInd d (.fvar j)) c' =
        selectTransPoly α (χ.openInd d (.const m)) c' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro χ d hsz hj' c'
      have hpL : (χ.openInd d (.fvar j)).isPureIndex = χ.isPureIndex := hpure_op χ d _
      have hpR : (χ.openInd d (.const m)).isPureIndex = χ.isPureIndex := hpure_op χ d _
      by_cases hpure : χ.isPureIndex = true
      · rw [selectTransPoly.eq_def, ite_eq_left (hpL.trans hpure), selectTransPoly.eq_def,
        ite_eq_left (hpR.trans hpure)]
        have hs := hsat_eq χ d [] [] hj'
        change (SatisfiesStd _ _ _ ↔ SatisfiesStd _ _ _) at hs
        by_cases h₁ : SatisfiesStd (fun _ ↦ 0) (α.updateInd j m) (χ.openInd d (.fvar j))
        · rw [ite_eq_left h₁, ite_eq_left (hs.mp h₁)]
        · rw [ite_eq_right h₁, ite_eq_right (mt hs.mpr h₁)]
      · have hpL' : ¬ ((χ.openInd d (.fvar j)).isPureIndex = true) := by rwa [hpL]
        have hpR' : ¬ ((χ.openInd d (.const m)).isPureIndex = true) := by rwa [hpR]
        cases χ with
        | eqInd _ _ | not _ | existsInd _ _ | forallRing _ _ | existsRing _ _ =>
          rw [selectTransPoly.eq_def, ite_eq_right hpL', selectTransPoly.eq_def,
            ite_eq_right hpR']
          rfl
        | eqRing t₁ t₂ =>
          rw [selectTransPoly.eq_def, ite_eq_right hpL', selectTransPoly.eq_def,
            ite_eq_right hpR']
          dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
            Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
            Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing,
            transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil]
          rw [hrt_eval (α.updateInd j m).toMvPoly α.toMvPoly MvPolynomial.X t₁ d [] []
              rfl rfl rfl (fun h ↦ hj' (Finset.mem_union_left _ h)),
            hrt_eval (α.updateInd j m).toMvPoly α.toMvPoly MvPolynomial.X t₂ d [] []
              rfl rfl rfl (fun h ↦ hj' (Finset.mem_union_right _ h))]
        | or χ₁ χ₂ =>
          rw [selectTransPoly.eq_def, ite_eq_right hpL', selectTransPoly.eq_def,
            ite_eq_right hpR']
          dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
            Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
            Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
          rw [ih χ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) χ₁ d rfl
              (fun h ↦ hj' (Finset.mem_union_left _ h)),
            ih χ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) χ₂ d rfl
              (fun h ↦ hj' (Finset.mem_union_right _ h))]
        | and χ₁ χ₂ =>
          rw [selectTransPoly.eq_def, ite_eq_right hpL', selectTransPoly.eq_def,
            ite_eq_right hpR']
          dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
            Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
            Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
          split_ifs
          · exact ih χ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and]) χ₁ d rfl
              (fun h ↦ hj' (Finset.mem_union_left _ h)) _
          · exact ih χ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and]) χ₂ d rfl
              (fun h ↦ hj' (Finset.mem_union_right _ h)) _
        | forallInd _ inner =>
          rw [selectTransPoly.eq_def, ite_eq_right hpL', selectTransPoly.eq_def,
            ite_eq_right hpR']
          dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
            Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
            Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
          let m₀ := (Nat.unpair c').1
          rw [openInd_zero_succ_comm inner d (IndTerm.const_isLC m₀) (u₂ := .fvar j) trivial,
            openInd_zero_succ_comm inner d (IndTerm.const_isLC m₀) (IndTerm.const_isLC m)]
          refine ih (inner.openInd 0 (.const m₀)).logicalSize
            (by rw [← hsz]; simp [
              Formula.logicalSize_forallInd]) (inner.openInd 0 (.const m₀)) (d + 1) rfl
            (fun h ↦ ?_) _
          rcases Finset.mem_union.mp (inner.freeIndVars_openInd_subset 0 _ h) with h1 | h2
          · exact hj' h1
          · simp [IndTerm.const_eq_app, IndTerm.freeIndVars_app] at h2
  exact hrec ψ.logicalSize ψ 0 rfl hj c

/-- **§7 Formula Translation Soundness** (`BA-SoS-full-version.tex:2988-3023`): for every locally
closed ring-quantifier-free `φ ∈ Φ_=^R` with no free ring variables whose free index variables lie
in an injective tuple `vars : Fin k → ℕ`, if `TPCCtx R Γ φ` holds, then for every locally closed
index term `u_c`, $\mathsf{TPC}_{\mathcal{R}}$ proves in `Γ` that the `u_c`-th equation of
$\langle \varphi \rangle$ evaluates to `0` at `[X]_{φ.eqDeg}`. -/
theorem formula_selectTransPoly_eval_zero {R : Type*} [CommRing R] {Γ : List (Formula R)}
    {k : ℕ} {vars : Fin k → ℕ} (hvars : Function.Injective vars)
    {φ : Formula R} (hφ : φ.IsIndPC) (hno : φ.NoRingQuantifiers) (hfr : φ.freeRingVars = ∅)
    (hfi : ∀ x ∈ φ.freeIndVars, ∃ r : Fin k, vars r = x)
    (hφ_ctx : TPCCtx R Γ φ) {u_c : IndTerm} (hu_c : u_c.IsLC) :
    TPCCtx R Γ
      (.eqRing
        (polyFamilyEvalTerm φ.eqDeg
          (fun w : Fin (k + 1) → ℕ ↦
            selectTransPoly (assignOfVars R vars (fun r ↦ w r.castSucc)) φ (w (Fin.last k)))
          (Fin.snoc (fun r ↦ .fvar (vars r)) u_c))
        (.zero R)) := by
  classical
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hrec : ∀ (n : ℕ) {l : ℕ} (vs : Fin l → ℕ), Function.Injective vs →
      ∀ {Δ : List (Formula R)} (ψ : Formula R), ψ.logicalSize = n →
      ψ.IsIndPC → ψ.NoRingQuantifiers → ψ.freeRingVars = ∅ →
      (∀ x ∈ ψ.freeIndVars, ∃ r : Fin l, vs r = x) →
      TPCCtx R Δ ψ → ∀ {u : IndTerm}, u.IsLC →
      TPCCtx R Δ
        (.eqRing
          (polyFamilyEvalTerm ψ.eqDeg
            (fun w : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ (w (Fin.last l)))
            (Fin.snoc (fun r ↦ .fvar (vs r)) u))
          (.zero R)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l vs hvs Δ ψ hsz hψ_ind hψ_no hψ_fr hψ_fi hψ_ctx u hu
      have hΔ : ∀ χ ∈ Δ, χ.IsLC := hψ_ctx.1
      have hψ_lc : ψ.IsLC := hψ_ctx.2.1
      let fvs : Fin l → IndTerm := fun r ↦ .fvar (vs r)
      have hfvs_lc : ∀ r : Fin l, (fvs r).IsLC := fun _ ↦ trivial
      have hargs_u : ∀ q : Fin (l + 1), (Fin.snoc (α := fun _ ↦ IndTerm) fvs u q).IsLC :=
        snoc_isLCAt hfvs_lc hu
      by_cases hpure : ψ.isPureIndex = true
      · let c_fn : (Fin (l + 1) → ℕ) → R := fun w ↦
          if SatisfiesStd (fun _ ↦ 0) (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ then 0 else 1
        have hfun : (fun w : Fin (l + 1) → ℕ ↦
            selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ (w (Fin.last l))) =
            fun w ↦ MvPolynomial.C (c_fn w) := by
          funext w
          rw [selectTransPoly.eq_def, ite_eq_left hpure]
          dsimp only [c_fn]
          split_ifs <;> simp
        rw [hfun]
        have hc_ev := constPoly_eval_eq hΔ ψ.eqDeg c_fn hargs_u
        have himp : TPCCtx R Δ
            (ψ.imp (.eqRing (.app (l + 1) c_fn (Fin.snoc fvs u)) (.zero R))) := by
          refine tpcCtx_of_pureIndex_valid hΔ ⟨hψ_lc, ⟨hargs_u, RingTerm.zero_isLC R⟩⟩
            (by
              dsimp only [Formula.imp_eq_not_or, Formula.not, Formula.or,
                Formula.isPureIndex_eqInd, Formula.isPureIndex_eqRing, Formula.isPureIndex_not,
                Formula.isPureIndex_or, Formula.isPureIndex_and, Formula.isPureIndex_forallInd,
                Formula.isPureIndex_existsInd, Formula.isPureIndex_forallRing,
                Formula.isPureIndex_existsRing, RingTerm.isPureIndex_fvar,
                RingTerm.isPureIndex_bvar, RingTerm.isPureIndex_oracle, RingTerm.isPureIndex_app,
                RingTerm.isPureIndex_add, RingTerm.isPureIndex_neg, RingTerm.isPureIndex_mul,
                RingTerm.isPureIndex_bigSum, RingTerm.zero_eq_const, RingTerm.const_eq_app]
              simp [hpure])
            (by
              dsimp only [Formula.imp_eq_not_or, Formula.not, Formula.or,
                Formula.freeRingVars_eqInd, Formula.freeRingVars_eqRing,
                Formula.freeRingVars_not, Formula.freeRingVars_or, Formula.freeRingVars_and,
                Formula.freeRingVars_forallInd, Formula.freeRingVars_existsInd,
                Formula.freeRingVars_forallRing, Formula.freeRingVars_existsRing,
                RingTerm.freeRingVars_fvar, RingTerm.freeRingVars_bvar,
                RingTerm.freeRingVars_oracle, RingTerm.freeRingVars_app,
                RingTerm.freeRingVars_add, RingTerm.freeRingVars_neg, RingTerm.freeRingVars_mul,
                RingTerm.freeRingVars_bigSum, RingTerm.zero_eq_const, RingTerm.const_eq_app]
              simp [hψ_fr])
            fun A α ↦ ?_
          change (¬ SatisfiesAlgAt A α [] [] ψ) ∨ evalAlgRingAt A α [] [] _ = _
          by_cases hsat : SatisfiesStd A α ψ
          · right
            have hs0 : SatisfiesStd (fun _ ↦ 0) α ψ :=
              (satisfiesAlg_iff_satisfiesStd_of_isPureIndex (fun _ _ h ↦ h) A (fun _ ↦ 0)
                α α rfl hpure).mp hsat
            have hs_vs : SatisfiesStd (fun _ ↦ 0) (assignOfVars R vs (fun r ↦ α.ind (vs r))) ψ :=
              (satisfiesAlg_congr (fun _ ↦ 0)
                (fun x hx ↦ by
                  obtain ⟨r, rfl⟩ := hψ_fi x hx
                  exact (assignOfVars_ind_apply R hvs (fun q ↦ α.ind (vs q)) r).symm)
                (fun y hy ↦ by rw [hψ_fr] at hy; exact False.elim (Finset.notMem_empty y hy))).mp
                hs0
            dsimp only [c_fn, fvs, RingTerm.zero_eq_const, RingTerm.const_eq_app,
              evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app,
              evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum]
            simp only [Fin.snoc_castSucc, evalIndTermAt_fvar, hs_vs, ↓reduceIte]
          · exact Or.inl hsat
        exact tpc_eqRing_trans hc_ev (CtxNoRingQ.mp hAx himp hψ_ctx)
      · cases ψ with
        | eqInd _ _ => simp [Formula.isPureIndex_eqInd] at hpure
        | eqRing t₁ t₂ =>
          have hfun : (fun w : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) (.eqRing t₁ t₂)
                (w (Fin.last l))) =
              fun w ↦ transRingTerm (assignOfVars R vs (fun r ↦ w r.castSucc)) (.sub t₁ t₂) := by
            funext w
            rw [selectTransPoly.eq_def, ite_eq_right hpure]
            dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
              evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
              evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, RingTerm.sub_eq_add_neg]
            rw [sub_eq_add_neg]
          rw [hfun]
          have hcomp := polyFamilyEvalTerm_comp_args hΔ (Formula.eqRing t₁ t₂).eqDeg
            (fun v : Fin l → ℕ ↦ transRingTerm (assignOfVars R vs v) (.sub t₁ t₂))
            (fun r w ↦ w r.castSucc) hargs_u hfvs_lc
            fun α_ind r ↦ by simp [fvs, evalIndTermAt_fvar]
          have hterm := term_eval_eq_polyEval hΔ hvs (t := .sub t₁ t₂)
            ⟨hψ_lc.1, hψ_lc.2⟩ hψ_fr hψ_fi
          exact tpc_eqRing_trans hcomp
            (tpc_eqRing_trans (tpc_eqRing_symm hterm) (tpc_sub_eq_zero_of_eq hψ_ctx))
        | not _ =>
          simp only [Formula.isPureIndex_not] at hpure
          exact False.elim (hpure (Formula.isPureIndex_of_not_isIndPC hψ_ind))
        | or ψ₁ ψ₂ =>
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or hψ_ind
          have hfr₁ : ψ₁.freeRingVars = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
              Finset.eq_empty_iff_forall_notMem.mp hψ_fr y (Finset.mem_union_left _ hy)
          have hfr₂ : ψ₂.freeRingVars = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
              Finset.eq_empty_iff_forall_notMem.mp hψ_fr y (Finset.mem_union_right _ hy)
          let P₁ : (Fin (l + 1) → ℕ) → MvPolynomial ℕ R := fun w ↦
            selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ₁
              (Nat.unpair (w (Fin.last l))).1
          let P₂ : (Fin (l + 1) → ℕ) → MvPolynomial ℕ R := fun w ↦
            selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ₂
              (Nat.unpair (w (Fin.last l))).2
          have hfun : (fun w : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) (.or ψ₁ ψ₂)
                (w (Fin.last l))) = fun w ↦ P₁ w * P₂ w := by
            funext w; rw [selectTransPoly.eq_def, ite_eq_right hpure]
          have hP₁_deg : ∀ w, (P₁ w).totalDegree ≤ ψ₁.eqDeg := fun w ↦
            totalDegree_le_eqDeg_of_mem_transFormula h₁ _
              (selectTransPoly_mem_transFormula h₁ hψ_no.1 _ _)
          have hP₂_deg : ∀ w, (P₂ w).totalDegree ≤ ψ₂.eqDeg := fun w ↦
            totalDegree_le_eqDeg_of_mem_transFormula h₂ _
              (selectTransPoly_mem_transFormula h₂ hψ_no.2 _ _)
          have hmul := lm_eval_mul hΔ ψ₁.eqDeg ψ₂.eqDeg P₁ P₂ hP₁_deg hP₂_deg hargs_u
          let u₁ : IndTerm := .app 1 (fun z ↦ (Nat.unpair (z 0)).1) (fun _ ↦ u)
          let u₂ : IndTerm := .app 1 (fun z ↦ (Nat.unpair (z 0)).2) (fun _ ↦ u)
          have hu₁ : u₁.IsLC := fun _ ↦ hu
          have hu₂ : u₂.IsLC := fun _ ↦ hu
          let idxFn₁ : Fin (l + 1) → (Fin (l + 1) → ℕ) → ℕ :=
            Fin.snoc (fun r w ↦ w r.castSucc) (fun w ↦ (Nat.unpair (w (Fin.last l))).1)
          let idxFn₂ : Fin (l + 1) → (Fin (l + 1) → ℕ) → ℕ :=
            Fin.snoc (fun r w ↦ w r.castSucc) (fun w ↦ (Nat.unpair (w (Fin.last l))).2)
          have hcomp₁ := polyFamilyEvalTerm_comp_args hΔ ψ₁.eqDeg
            (fun w : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ₁ (w (Fin.last l)))
            idxFn₁ hargs_u (snoc_isLCAt hfvs_lc hu₁) fun α_ind q ↦ by
              refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
              · simp [idxFn₁, u₁, evalIndTermAt_app]
              · simp [idxFn₁, fvs, evalIndTermAt_fvar]
          have hP₁_comp : (fun v : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ idxFn₁ r.castSucc v)) ψ₁
                (idxFn₁ (Fin.last l) v)) = P₁ := by
            funext v; simp [idxFn₁, P₁]
          rw [hP₁_comp] at hcomp₁
          have hcomp₂ := polyFamilyEvalTerm_comp_args hΔ ψ₂.eqDeg
            (fun w : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ₂ (w (Fin.last l)))
            idxFn₂ hargs_u (snoc_isLCAt hfvs_lc hu₂) fun α_ind q ↦ by
              refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
              · simp [idxFn₂, u₂, evalIndTermAt_app]
              · simp [idxFn₂, fvs, evalIndTermAt_fvar]
          have hP₂_comp : (fun v : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ idxFn₂ r.castSucc v)) ψ₂
                (idxFn₂ (Fin.last l) v)) = P₂ := by
            funext v; simp [idxFn₂, P₂]
          rw [hP₂_comp] at hcomp₂
          dsimp only [Formula.eqDeg_eqInd, Formula.eqDeg_eqRing, Formula.eqDeg_not,
            Formula.eqDeg_or, Formula.eqDeg_and, Formula.eqDeg_forallInd,
            Formula.eqDeg_existsInd, Formula.eqDeg_forallRing, Formula.eqDeg_existsRing]
          rw [hfun]
          refine tpc_eqRing_trans hmul (CtxNoRingQ.or_elim hAx hψ_ctx ?_ ?_)
          · have hΔ₁ : ∀ χ ∈ ψ₁ :: Δ, χ.IsLC := List.forall_mem_cons.mpr ⟨hψ_lc.1, hΔ⟩
            have ih₁ := ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) vs hvs
              ψ₁ rfl h₁ hψ_no.1 hfr₁ (fun x hx ↦ hψ_fi x (Finset.mem_union_left _ hx))
              (CtxNoRingQ.hyp hΔ₁ List.mem_cons_self) hu₁
            have hc₁_w := CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ₁ hcomp₁
            exact tpc_eqRing_trans
              (tpc_congr_mul (tpc_eqRing_trans hc₁_w ih₁)
                (tpc_eqRing_refl hΔ₁ (polyEvalTerm_isLCAt ψ₂.eqDeg _ _ hargs_u)))
              (tpc_zero_mul hΔ₁ (polyEvalTerm_isLCAt ψ₂.eqDeg _ _ hargs_u))
          · have hΔ₂ : ∀ χ ∈ ψ₂ :: Δ, χ.IsLC := List.forall_mem_cons.mpr ⟨hψ_lc.2, hΔ⟩
            have ih₂ := ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) vs hvs
              ψ₂ rfl h₂ hψ_no.2 hfr₂ (fun x hx ↦ hψ_fi x (Finset.mem_union_right _ hx))
              (CtxNoRingQ.hyp hΔ₂ List.mem_cons_self) hu₂
            have hc₂_w := CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ₂ hcomp₂
            exact tpc_eqRing_trans
              (tpc_congr_mul (tpc_eqRing_refl hΔ₂ (polyEvalTerm_isLCAt ψ₁.eqDeg _ _ hargs_u))
                (tpc_eqRing_trans hc₂_w ih₂))
              (tpc_mul_zero hΔ₂ (polyEvalTerm_isLCAt ψ₁.eqDeg _ _ hargs_u))
        | and ψ₁ ψ₂ =>
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_and hψ_ind
          have hfr₁ : ψ₁.freeRingVars = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
              Finset.eq_empty_iff_forall_notMem.mp hψ_fr y (Finset.mem_union_left _ hy)
          have hfr₂ : ψ₂.freeRingVars = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
              Finset.eq_empty_iff_forall_notMem.mp hψ_fr y (Finset.mem_union_right _ hy)
          let P_and : (Fin (l + 1) → ℕ) → MvPolynomial ℕ R := fun w ↦
            selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) (.and ψ₁ ψ₂)
              (w (Fin.last l))
          let P₁ : (Fin (l + 1) → ℕ) → MvPolynomial ℕ R := fun w ↦
            selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ₁
              (Nat.unpair (w (Fin.last l))).2
          let P₂ : (Fin (l + 1) → ℕ) → MvPolynomial ℕ R := fun w ↦
            selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ₂
              (Nat.unpair (w (Fin.last l))).2
          have hPand_deg : ∀ w, (P_and w).totalDegree ≤ (Formula.and ψ₁ ψ₂).eqDeg := fun w ↦
            totalDegree_le_eqDeg_of_mem_transFormula hψ_ind _
              (selectTransPoly_mem_transFormula hψ_ind hψ_no _ _)
          have hP₁_deg : ∀ w, (P₁ w).totalDegree ≤ ψ₁.eqDeg := fun w ↦
            totalDegree_le_eqDeg_of_mem_transFormula h₁ _
              (selectTransPoly_mem_transFormula h₁ hψ_no.1 _ _)
          have hP₂_deg : ∀ w, (P₂ w).totalDegree ≤ ψ₂.eqDeg := fun w ↦
            totalDegree_le_eqDeg_of_mem_transFormula h₂ _
              (selectTransPoly_mem_transFormula h₂ hψ_no.2 _ _)
          let bTerm : IndTerm := .app 1 (fun z ↦ (Nat.unpair (z 0)).1) (fun _ ↦ u)
          let u₂ : IndTerm := .app 1 (fun z ↦ (Nat.unpair (z 0)).2) (fun _ ↦ u)
          have hbTerm : bTerm.IsLC := fun _ ↦ hu
          have hu₂ : u₂.IsLC := fun _ ↦ hu
          let idxFn₂ : Fin (l + 1) → (Fin (l + 1) → ℕ) → ℕ :=
            Fin.snoc (fun r w ↦ w r.castSucc) (fun w ↦ (Nat.unpair (w (Fin.last l))).2)
          have hcomp₁ := polyFamilyEvalTerm_comp_args hΔ ψ₁.eqDeg
            (fun w : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ₁ (w (Fin.last l)))
            idxFn₂ hargs_u (snoc_isLCAt hfvs_lc hu₂) fun α_ind q ↦ by
              refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
              · simp [idxFn₂, u₂, evalIndTermAt_app]
              · simp [idxFn₂, fvs, evalIndTermAt_fvar]
          have hP₁_comp : (fun v : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ idxFn₂ r.castSucc v)) ψ₁
                (idxFn₂ (Fin.last l) v)) = P₁ := by
            funext v; simp [idxFn₂, P₁]
          rw [hP₁_comp] at hcomp₁
          have hcomp₂ := polyFamilyEvalTerm_comp_args hΔ ψ₂.eqDeg
            (fun w : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) ψ₂ (w (Fin.last l)))
            idxFn₂ hargs_u (snoc_isLCAt hfvs_lc hu₂) fun α_ind q ↦ by
              refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
              · simp [idxFn₂, u₂, evalIndTermAt_app]
              · simp [idxFn₂, fvs, evalIndTermAt_fvar]
          have hP₂_comp : (fun v : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ idxFn₂ r.castSucc v)) ψ₂
                (idxFn₂ (Fin.last l) v)) = P₂ := by
            funext v; simp [idxFn₂, P₂]
          rw [hP₂_comp] at hcomp₂
          have hlem : TPCCtx R Δ
              (((Formula.eqInd bTerm .zero).not).or (.eqInd bTerm .zero)) :=
            CtxNoRingQ.ofFOL hAx hΔ (.lem ⟨hbTerm, IndTerm.zero_isLC⟩)
          refine CtxNoRingQ.or_elim hAx hlem ?_ ?_
          · let Δne := ((Formula.eqInd (R := R) bTerm .zero).not) :: Δ
            have hΔne : ∀ χ ∈ Δne, χ.IsLC :=
              List.forall_mem_cons.mpr ⟨(show (Formula.eqInd (R := R) bTerm .zero).IsLC from
                ⟨hbTerm, IndTerm.zero_isLC⟩), hΔ⟩
            have hsame : TPCCtx R Δne
                (.eqRing (polyFamilyEvalTerm (Formula.and ψ₁ ψ₂).eqDeg P_and (Fin.snoc fvs u))
                  (polyFamilyEvalTerm ψ₂.eqDeg P₂ (Fin.snoc fvs u))) := by
              refine lm_eval_same_coeffs hΔne _ _ P_and P₂ hPand_deg hP₂_deg hargs_u fun j ↦ ?_
              let Δj := (Formula.ltInd (R := R) (.fvar j)
                (.app (l + 1) (fun v ↦ max (polyIdxBound (P_and v)) (polyIdxBound (P₂ v)))
                  (Fin.snoc fvs u))) :: Δne
              have hΔj : ∀ χ ∈ Δj, χ.IsLC := List.forall_mem_cons.mpr
                ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hargs_u, hΔne⟩
              have himp : TPCCtx R Δj
                  (((Formula.eqInd bTerm .zero).not).imp
                    (.eqRing
                      (.app (l + 2)
                        (fun w ↦ (P_and (fun q ↦ w q.castSucc)).coeff
                          (monomialAt (w (Fin.last (l + 1)))))
                        (Fin.snoc (Fin.snoc fvs u) (.fvar j)))
                      (.app (l + 2)
                        (fun w ↦ (P₂ (fun q ↦ w q.castSucc)).coeff
                          (monomialAt (w (Fin.last (l + 1)))))
                        (Fin.snoc (Fin.snoc fvs u) (.fvar j))))) := by
                refine tpcCtx_of_pureIndex_valid hΔj
                  (show (((Formula.eqInd (R := R) bTerm .zero).not).imp _).IsLC from
                    ⟨⟨hbTerm, IndTerm.zero_isLC⟩,
                      ⟨snoc_isLCAt hargs_u trivial, snoc_isLCAt hargs_u trivial⟩⟩)
                  rfl rfl fun A α ↦ ?_
                change (¬ ¬ SatisfiesAlgAt A α [] [] (.eqInd bTerm .zero)) ∨
                  evalAlgRingAt A α [] [] _ = evalAlgRingAt A α [] [] _
                by_cases hb0 : (Nat.unpair (evalIndTermAt α.ind [] u)).1 = 0
                · left; intro hne; exact hne (by simpa [bTerm, IndTerm.zero_eq_const,
                  IndTerm.const_eq_app, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
                  satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
                  satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
                  satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                  evalIndTermAt_app] using hb0)
                · right
                  dsimp only [evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
                    evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
                    evalAlgRingAt_bigSum]
                  congr 1
                  have hPand_eq :
                      P_and (fun q ↦ evalIndTermAt α.ind []
                        (Fin.snoc (α := fun _ ↦ IndTerm) fvs u q)) =
                      P₂ (fun q ↦ evalIndTermAt α.ind []
                        (Fin.snoc (α := fun _ ↦ IndTerm) fvs u q)) := by
                    dsimp only [P_and, P₂]
                    rw [selectTransPoly.eq_def, ite_eq_right hpure]
                    dsimp only; rw [Fin.snoc_last, ite_eq_right hb0]
                  simp only [Fin.snoc_castSucc, Fin.snoc_last, hPand_eq]
              exact CtxNoRingQ.mp hAx himp
                (CtxNoRingQ.hyp hΔj (List.mem_cons_of_mem _ List.mem_cons_self))
            have ih₂ := ih ψ₂.logicalSize (by rw [← hsz]; simp [
              Formula.logicalSize_and]) vs hvs
              ψ₂ rfl h₂ hψ_no.2 hfr₂ (fun x hx ↦ hψ_fi x (Finset.mem_union_right _ hx))
              (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔne
                (CtxNoRingQ.and_right hAx hψ_ctx)) hu₂
            have hc₂_w := CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔne hcomp₂
            exact tpc_eqRing_trans hsame (tpc_eqRing_trans hc₂_w ih₂)
          · let Δeq := (Formula.eqInd (R := R) bTerm .zero) :: Δ
            have hΔeq : ∀ χ ∈ Δeq, χ.IsLC :=
              List.forall_mem_cons.mpr ⟨⟨hbTerm, IndTerm.zero_isLC⟩, hΔ⟩
            have hsame : TPCCtx R Δeq
                (.eqRing (polyFamilyEvalTerm (Formula.and ψ₁ ψ₂).eqDeg P_and (Fin.snoc fvs u))
                  (polyFamilyEvalTerm ψ₁.eqDeg P₁ (Fin.snoc fvs u))) := by
              refine lm_eval_same_coeffs hΔeq _ _ P_and P₁ hPand_deg hP₁_deg hargs_u fun j ↦ ?_
              let Δj := (Formula.ltInd (R := R) (.fvar j)
                (.app (l + 1) (fun v ↦ max (polyIdxBound (P_and v)) (polyIdxBound (P₁ v)))
                  (Fin.snoc fvs u))) :: Δeq
              have hΔj : ∀ χ ∈ Δj, χ.IsLC := List.forall_mem_cons.mpr
                ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hargs_u, hΔeq⟩
              have himp : TPCCtx R Δj
                  ((Formula.eqInd bTerm .zero).imp
                    (.eqRing
                      (.app (l + 2)
                        (fun w ↦ (P_and (fun q ↦ w q.castSucc)).coeff
                          (monomialAt (w (Fin.last (l + 1)))))
                        (Fin.snoc (Fin.snoc fvs u) (.fvar j)))
                      (.app (l + 2)
                        (fun w ↦ (P₁ (fun q ↦ w q.castSucc)).coeff
                          (monomialAt (w (Fin.last (l + 1)))))
                        (Fin.snoc (Fin.snoc fvs u) (.fvar j))))) := by
                refine tpcCtx_of_pureIndex_valid hΔj
                  ⟨⟨hbTerm, IndTerm.zero_isLC⟩,
                    ⟨snoc_isLCAt hargs_u trivial, snoc_isLCAt hargs_u trivial⟩⟩
                  rfl rfl fun A α ↦ ?_
                change (¬ SatisfiesAlgAt A α [] [] (.eqInd bTerm .zero)) ∨
                  evalAlgRingAt A α [] [] _ = evalAlgRingAt A α [] [] _
                by_cases hb0 : (Nat.unpair (evalIndTermAt α.ind [] u)).1 = 0
                · right
                  dsimp only [evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
                    evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
                    evalAlgRingAt_bigSum]
                  congr 1
                  have hPand_eq :
                      P_and (fun q ↦ evalIndTermAt α.ind []
                        (Fin.snoc (α := fun _ ↦ IndTerm) fvs u q)) =
                      P₁ (fun q ↦ evalIndTermAt α.ind []
                        (Fin.snoc (α := fun _ ↦ IndTerm) fvs u q)) := by
                    dsimp only [P_and, P₁]
                    rw [selectTransPoly.eq_def, ite_eq_right hpure]
                    dsimp only; rw [Fin.snoc_last, ite_eq_left hb0]
                  simp only [Fin.snoc_castSucc, Fin.snoc_last, hPand_eq]
                · left
                  simpa [bTerm, IndTerm.zero_eq_const, IndTerm.const_eq_app,
                    satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
                    satisfiesAlgAt_or, satisfiesAlgAt_and, satisfiesAlgAt_forallInd,
                    satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
                    satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                    evalIndTermAt_app]
                    using hb0
              exact CtxNoRingQ.mp hAx himp
                (CtxNoRingQ.hyp hΔj (List.mem_cons_of_mem _ List.mem_cons_self))
            have ih₁ := ih ψ₁.logicalSize (by rw [← hsz]; simp [
              Formula.logicalSize_and]) vs hvs
              ψ₁ rfl h₁ hψ_no.1 hfr₁ (fun x hx ↦ hψ_fi x (Finset.mem_union_left _ hx))
              (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔeq
                (CtxNoRingQ.and_left hAx hψ_ctx)) hu₂
            have hc₁_w := CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔeq hcomp₁
            exact tpc_eqRing_trans hsame (tpc_eqRing_trans hc₁_w ih₁)
        | forallInd v body =>
          have hb_ind := Formula.isIndPC_of_forallInd hψ_ind
          let u_m : IndTerm := .app 1 (fun z ↦ (Nat.unpair (z 0)).1) (fun _ ↦ u)
          let u₂ : IndTerm := .app 1 (fun z ↦ (Nat.unpair (z 0)).2) (fun _ ↦ u)
          have hu_m : u_m.IsLC := fun _ ↦ hu
          have hu₂ : u₂.IsLC := fun _ ↦ hu
          let extra := body.freeIndVars ∪ Finset.univ.image vs ∪ u.freeIndVars
          let j := freshVarOfFinset (extra ∪ Δ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
          obtain ⟨hj_ex, hj_Δ⟩ := notMem_ctx_of_fresh (Γ := Δ) (extra := extra)
          have hj_body : j ∉ body.freeIndVars :=
            fun h ↦ hj_ex (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hj_vs : ∀ r : Fin l, vs r ≠ j := fun r hr ↦
            hj_ex (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)))
          have hj_u : j ∉ u.freeIndVars :=
            fun h ↦ hj_ex (Finset.mem_union_right _ h)
          have hvs_j : Function.Injective (Fin.snoc vs j) :=
            injective_snoc_of_forall_ne hvs hj_vs
          let eqJ : Formula R := .eqInd (.fvar j) u_m
          let Δj : List (Formula R) := eqJ :: Δ
          have hΔj : ∀ χ ∈ Δj, χ.IsLC :=
            List.forall_mem_cons.mpr ⟨⟨trivial, hu_m⟩, hΔ⟩
          have hbody_j : TPCCtx R Δj (body.openInd 0 (.fvar j)) :=
            CtxNoRingQ.forallInd_elim hAx v (s := .fvar j) trivial hψ_lc
              (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔj hψ_ctx)
          have hb_j_no : (body.openInd 0 (.fvar j)).NoRingQuantifiers := by
            have hgen : ∀ (χ : Formula R) (d : ℕ), χ.NoRingQuantifiers →
                (χ.openInd d (.fvar j)).NoRingQuantifiers := by
              intro χ; induction χ with
              | eqInd _ _ | eqRing _ _ => intro _ _; trivial
              | not _ ihχ => intro d h; exact ihχ d h
              | or _ _ i₁ i₂ | and _ _ i₁ i₂ => intro d ⟨h1, h2⟩; exact ⟨i₁ d h1, i₂ d h2⟩
              | forallInd _ _ ihχ | existsInd _ _ ihχ => intro d h; exact ihχ (d + 1) h
              | forallRing _ _ | existsRing _ _ => intro _ h; exact h
            exact hgen body 0 hψ_no
          have hb_j_fi : ∀ x ∈ (body.openInd 0 (.fvar j)).freeIndVars,
              ∃ q : Fin (l + 1), Fin.snoc (α := fun _ ↦ ℕ) vs j q = x := by
            intro x hx
            rcases Finset.mem_union.mp (body.freeIndVars_openInd_subset 0 (.fvar j) hx) with h1 | h2
            · obtain ⟨r, rfl⟩ := hψ_fi x h1
              exact ⟨r.castSucc, Fin.snoc_castSucc _ _ _⟩
            · rw [Finset.mem_singleton.mp h2]
              exact ⟨Fin.last l, Fin.snoc_last _ _⟩
          have hb_eqDeg : (body.openInd 0 (.fvar j)).eqDeg = body.eqDeg := by
            have hgen : ∀ (χ : Formula R) (d : ℕ), (χ.openInd d (.fvar j)).eqDeg = χ.eqDeg := by
              have hrt : ∀ (t : RingTerm R) (d : ℕ),
                  (t.openInd d (.fvar j)).mulDeg = t.mulDeg := by
                intro t; induction t with
                | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
                | add _ _ i₁ i₂ => intro d; simp [RingTerm.openInd_add, RingTerm.mulDeg_add,
                  i₁ d, i₂ d]
                | neg _ it => intro d; exact it d
                | mul _ _ i₁ i₂ => intro d; simp [RingTerm.openInd_mul, RingTerm.mulDeg_mul,
                  i₁ d, i₂ d]
                | bigSum _ _ _ it => intro d; exact it (d + 1)
              intro χ; induction χ with
              | eqInd _ _ | not _ | existsInd _ _ | existsRing _ _ => intro _; rfl
              | eqRing _ _ => intro d; simp [Formula.openInd_eqRing, Formula.eqDeg_eqRing,
                hrt _ d]
              | or _ _ i₁ i₂ | and _ _ i₁ i₂ =>
                intro d; simp [Formula.openInd_or, Formula.openInd_and, Formula.eqDeg_or,
                  Formula.eqDeg_and, i₁ d, i₂ d]
              | forallInd _ _ ihχ | forallRing _ _ ihχ =>
                intro d; simp [Formula.openInd_forallInd, Formula.openInd_forallRing,
                  Formula.eqDeg_forallInd, Formula.eqDeg_forallRing, ihχ]
            exact hgen body 0
          have ih_j := ih (body.openInd 0 (.fvar j)).logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_forallInd])
            (Fin.snoc vs j) hvs_j (body.openInd 0 (.fvar j)) rfl
            (hb_ind.openInd 0 (.fvar j)) hb_j_no
            ((freeRingVars_openInd_formula 0 (.fvar j) body).trans hψ_fr)
            hb_j_fi hbody_j hu₂
          let P_j : (Fin (l + 2) → ℕ) → MvPolynomial ℕ R := fun z ↦
            selectTransPoly (assignOfVars R vs (fun r ↦ z r.castSucc.castSucc))
              (body.openInd 0 (.const (z (Fin.last l).castSucc))) (z (Fin.last (l + 1)))
          have hPj_eq : (fun z : Fin (l + 2) → ℕ ↦
              selectTransPoly (assignOfVars R (Fin.snoc vs j) (fun q ↦ z q.castSucc))
                (body.openInd 0 (.fvar j)) (z (Fin.last (l + 1)))) = P_j := by
            funext z
            dsimp only [P_j]
            have hcg := selectTransPoly_congr
              (α₁ := assignOfVars R (Fin.snoc vs j) (fun q ↦ z q.castSucc))
              (α₂ := (assignOfVars R vs (fun r ↦ z r.castSucc.castSucc)).updateInd j
                (z (Fin.last l).castSucc))
              (φ := body.openInd 0 (.fvar j))
              (fun x hx ↦ by
                rcases Finset.mem_union.mp (body.freeIndVars_openInd_subset 0 _ hx) with h1 | h2
                · obtain ⟨r, rfl⟩ := hψ_fi x h1
                  have hne : vs r ≠ j := hj_vs r
                  have hL := assignOfVars_ind_apply R hvs_j (fun q ↦ z q.castSucc) r.castSucc
                  have hR := assignOfVars_ind_apply R hvs (fun r₀ ↦ z r₀.castSucc.castSucc) r
                  simpa [Fin.snoc_castSucc, Assignment.updateInd_eq_mk,
                    hne] using hL.trans hR.symm
                · rw [Finset.mem_singleton.mp h2]
                  have hL := assignOfVars_ind_apply R hvs_j (fun q ↦ z q.castSucc) (Fin.last l)
                  simpa [Fin.snoc_last, Assignment.updateInd_eq_mk] using hL)
              (fun _ _ ↦ rfl) (z (Fin.last (l + 1)))
            exact hcg.trans (selectTransPoly_openInd_fvar body hj_body _ _ _)
          have hfvs_snoc : (fun q : Fin (l + 1) ↦ IndTerm.fvar (Fin.snoc (α := fun _ ↦ ℕ) vs j q)) =
              Fin.snoc fvs (.fvar j) := by
            funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q <;> simp [fvs]
          rw [hb_eqDeg, hPj_eq, hfvs_snoc] at ih_j
          -- Substitute `u_m` for `.fvar j` using `eqInd_subst_ringTerm`:
          let bTerm_j : RingTerm R :=
            polyFamilyEvalTerm body.eqDeg P_j (Fin.snoc (Fin.snoc fvs (.bvar 0)) u₂)
          have hbTerm_j_lc : bTerm_j.IsLCAt 1 0 :=
            polyEvalTerm_isLCAt body.eqDeg _ _
              (snoc_isLCAt
                (snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hfvs_lc r) 1) Nat.zero_lt_one)
                (IndTerm.isLCAt_of_isLC hu₂ 1))
          have hsub_eq := eqInd_subst_ringTerm (CtxNoRingQ.hyp hΔj List.mem_cons_self) hbTerm_j_lc
          have hop_j : bTerm_j.openInd 0 (.fvar j) =
              polyFamilyEvalTerm body.eqDeg P_j (Fin.snoc (Fin.snoc fvs (.fvar j)) u₂) := by
            dsimp only [bTerm_j]
            rw [polyFamilyEvalTerm_openInd body.eqDeg 0 _ _ (u := .fvar j) trivial]
            congr 1; funext z; refine Fin.lastCases ?_ (fun q ↦ ?_) z
            · simp [IndTerm.openInd_of_isLC hu₂]
            · refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q <;> simp [fvs, IndTerm.openInd_fvar,
              IndTerm.openInd_bvar]
          have hop_um : bTerm_j.openInd 0 u_m =
              polyFamilyEvalTerm body.eqDeg P_j (Fin.snoc (Fin.snoc fvs u_m) u₂) := by
            dsimp only [bTerm_j]
            rw [polyFamilyEvalTerm_openInd body.eqDeg 0 _ _ hu_m]
            congr 1; funext z; refine Fin.lastCases ?_ (fun q ↦ ?_) z
            · simp [IndTerm.openInd_of_isLC hu₂]
            · refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q <;> simp [fvs, IndTerm.openInd_fvar,
              IndTerm.openInd_bvar]
          rw [hop_j, hop_um] at hsub_eq
          have hum_zero_Δj : TPCCtx R Δj
              (.eqRing (polyFamilyEvalTerm body.eqDeg P_j (Fin.snoc (Fin.snoc fvs u_m) u₂))
                (.zero R)) :=
            tpc_eqRing_trans (tpc_eqRing_symm hsub_eq) ih_j
          -- Discharge `eqJ` via `∀ j, j = u_m → goal`:
          let goalNoJ : Formula R :=
            .eqRing (polyFamilyEvalTerm body.eqDeg P_j (Fin.snoc (Fin.snoc fvs u_m) u₂)) (.zero R)
          have hgoalNoJ_lc : goalNoJ.IsLC :=
            ⟨polyEvalTerm_isLCAt body.eqDeg _ _
              (snoc_isLCAt (snoc_isLCAt hfvs_lc hu_m) hu₂), RingTerm.zero_isLC R⟩
          have hj_um : j ∉ u_m.freeIndVars := by
            intro hm
            obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hm
            exact hj_u hq
          have hj_u₂ : j ∉ u₂.freeIndVars := by
            intro hm
            obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hm
            exact hj_u hq
          have hj_goal : j ∉ goalNoJ.freeIndVars := by
            intro hg
            rcases Finset.mem_union.mp hg with hL | hR
            · obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp
                (polyEvalTerm_freeIndVars_subset body.eqDeg _ _ _ hL)
              revert hz
              refine Fin.lastCases ?_ (fun q ↦ ?_) z
              · simp [hj_u₂]
              · refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
                · simp [hj_um]
                · intro hz; simp only [Fin.snoc_castSucc, fvs, IndTerm.freeIndVars_fvar,
                  Finset.mem_singleton] at hz
                  exact hj_vs r₀ hz.symm
            · simp [RingTerm.zero_eq_const, RingTerm.const_eq_app,
              RingTerm.freeIndVars_app] at hR
          let allBody : Formula R := (Formula.eqInd (.bvar 0) u_m).imp goalNoJ
          have hallBody_lc : allBody.IsLCAt 1 0 :=
            ⟨⟨Nat.zero_lt_one, IndTerm.isLCAt_of_isLC hu_m 1⟩,
              Formula.isLCAt_mono hgoalNoJ_lc (Nat.zero_le 1) le_rfl⟩
          have hj_allBody : j ∉ allBody.freeIndVars := by
            intro ha
            rcases Finset.mem_union.mp ha with h1 | h2
            · rcases Finset.mem_union.mp h1 with ha1 | ha2
              · simp [IndTerm.freeIndVars_bvar] at ha1
              · exact hj_um ha2
            · exact hj_goal h2
          have hop_all : ∀ s₀ : IndTerm, s₀.IsLC →
              allBody.openInd 0 s₀ = (Formula.eqInd s₀ u_m).imp goalNoJ := fun s₀ _ ↦ by
            have hgoal_op : goalNoJ.openInd 0 s₀ = goalNoJ := by
              dsimp only [goalNoJ, Formula.openInd_eqInd, Formula.openInd_eqRing,
                Formula.openInd_not, Formula.openInd_or, Formula.openInd_and,
                Formula.openInd_forallInd, Formula.openInd_existsInd, Formula.openInd_forallRing,
                Formula.openInd_existsRing]
              rw [RingTerm.openInd_of_isLCAt hgoalNoJ_lc.1 le_rfl s₀,
                RingTerm.openInd_of_isLCAt hgoalNoJ_lc.2 le_rfl s₀]
            dsimp only [allBody, Formula.imp_eq_not_or, Formula.not, Formula.openInd_eqInd,
              Formula.openInd_eqRing, Formula.openInd_not, Formula.openInd_or,
              Formula.openInd_and, Formula.openInd_forallInd, Formula.openInd_existsInd,
              Formula.openInd_forallRing, Formula.openInd_existsRing, IndTerm.openInd_fvar,
              IndTerm.openInd_bvar, IndTerm.openInd_app]
            simp only [↓reduceIte]
            rw [IndTerm.openInd_of_isLC hu_m 0 s₀, hgoal_op]
          have himp_j : TPCCtx R Δ (allBody.openInd 0 (.fvar j)) := by
            rw [hop_all (.fvar j) trivial]
            exact CtxNoRingQ.imp_intro hum_zero_Δj
          have hall_j := CtxNoRingQ.forallInd_intro hAx 0 j hallBody_lc hj_Δ hj_allBody himp_j
          have hel_um := CtxNoRingQ.forallInd_elim hAx 0 hu_m hallBody_lc hall_j
          rw [hop_all u_m hu_m] at hel_um
          have hum_zero : TPCCtx R Δ goalNoJ :=
            CtxNoRingQ.mp hAx hel_um (CtxNoRingQ.ofFOL hAx hΔ (.eqInd_refl hu_m))
          have hfun_forall : (fun w : Fin (l + 1) → ℕ ↦
              selectTransPoly (assignOfVars R vs (fun r ↦ w r.castSucc)) (.forallInd v body)
                (w (Fin.last l))) =
              fun w ↦ P_j (Fin.snoc (α := fun _ ↦ ℕ)
                (Fin.snoc (α := fun _ ↦ ℕ) (fun r ↦ w r.castSucc)
                  (Nat.unpair (w (Fin.last l))).1) (Nat.unpair (w (Fin.last l))).2) := by
            funext w
            rw [selectTransPoly.eq_def, ite_eq_right hpure]
            dsimp only [P_j]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
          let idxFnAll : Fin (l + 2) → (Fin (l + 1) → ℕ) → ℕ :=
            Fin.snoc (Fin.snoc (fun r w ↦ w r.castSucc)
                (fun w ↦ (Nat.unpair (w (Fin.last l))).1))
              (fun w ↦ (Nat.unpair (w (Fin.last l))).2)
          have hcomp_forall := polyFamilyEvalTerm_comp_args hΔ body.eqDeg P_j
            idxFnAll hargs_u (snoc_isLCAt (snoc_isLCAt hfvs_lc hu_m) hu₂) fun α_ind z ↦ by
              refine Fin.lastCases ?_ (fun q ↦ ?_) z
              · simp [idxFnAll, u₂, evalIndTermAt_app]
              · refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
                · simp [idxFnAll, u_m, evalIndTermAt_app]
                · simp [idxFnAll, fvs, evalIndTermAt_fvar]
          have hforall_lhs : (fun v : Fin (l + 1) → ℕ ↦ P_j (fun z ↦ idxFnAll z v)) =
              fun w ↦ P_j (Fin.snoc (α := fun _ ↦ ℕ)
                (Fin.snoc (α := fun _ ↦ ℕ) (fun r ↦ w r.castSucc)
                  (Nat.unpair (w (Fin.last l))).1) (Nat.unpair (w (Fin.last l))).2) := by
            funext w
            have harg : (fun z : Fin (l + 2) ↦ idxFnAll z w) =
                Fin.snoc (α := fun _ ↦ ℕ)
                  (Fin.snoc (α := fun _ ↦ ℕ) (fun r ↦ w r.castSucc)
                    (Nat.unpair (w (Fin.last l))).1) (Nat.unpair (w (Fin.last l))).2 := by
              funext z
              refine Fin.lastCases ?_ (fun q ↦ ?_) z
              · simp [idxFnAll]
              · refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q <;> simp [idxFnAll]
            rw [harg]
          rw [hforall_lhs] at hcomp_forall
          dsimp only [Formula.eqDeg_eqInd, Formula.eqDeg_eqRing, Formula.eqDeg_not,
            Formula.eqDeg_or, Formula.eqDeg_and, Formula.eqDeg_forallInd,
            Formula.eqDeg_existsInd, Formula.eqDeg_forallRing, Formula.eqDeg_existsRing]
          rw [hfun_forall]
          exact tpc_eqRing_trans hcomp_forall hum_zero
        | existsInd _ _ =>
          simp only [Formula.isPureIndex_existsInd] at hpure
          exact False.elim (hpure (Formula.isPureIndex_of_existsInd_isIndPC hψ_ind))
        | forallRing _ _ | existsRing _ _ => exact False.elim hψ_no
  exact hrec φ.logicalSize vars hvars φ rfl hφ hno hfr hfi hφ_ctx hu_c

end Papers.arxiv_2105_07531
