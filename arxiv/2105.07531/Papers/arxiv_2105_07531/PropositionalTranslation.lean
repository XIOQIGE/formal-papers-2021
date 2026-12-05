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

public import Papers.arxiv_2105_07531.TermTranslation

/-!
# Propositional Translations of Terms and Formulas (§§5, 6.2 of `arXiv:2105.07531`)

This module formalizes Section 5 (`sec:translate_language`, lines 1888--2071) and the syntactic
variable-invariance lemma of Section 6.2 (lines 2247--2267) of *First-Order Reasoning and
Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part, Neil Thapen, and Iddo
Tzameret. All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.transIndTerm`, `Papers.arxiv_2105_07531.transRingTerm`,
  `Papers.arxiv_2105_07531.transFormula`: propositional translations $\langle t \rangle_\alpha$
  and $\langle \varphi \rangle_\alpha$ (`sec:translate_terms`, `sec:translate_formulas`).

## Main results

* `Papers.arxiv_2105_07531.exists_ringTerm_transRingTerm_eq`: §5.1 polynomial-family
  representation lemma (`BA-SoS-full-version.tex:1946-1953`).
* `Papers.arxiv_2105_07531.satisfiesStd_iff_satisfiesEqSet_transFormula`: semantic faithfulness of
  the propositional translation (`BA-SoS-full-version.tex:2020-2028`).
* `Papers.arxiv_2105_07531.transRingTerm_updateInd_of_not_free`,
  `Papers.arxiv_2105_07531.transFormula_updateInd_of_not_free`,
  `Papers.arxiv_2105_07531.transFormula_updateRing_of_not_free`: §6.2 non-occurring variable
  invariance lemma (`BA-SoS-full-version.tex:2247-2251`).
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 3. Propositional Translation of Formulas (§5.2) & Variable Invariance (§6.2) -/

/-- Propositional translation $\langle \varphi \rangle_\alpha \subseteq R[x_0, x_1, \dots]$ of an
$\mathcal{L}_=^{\mathcal{R}}$ formula (`sec:translate_formulas`,
`BA-SoS-full-version.tex:1974-2016`). -/
noncomputable def transFormula {R : Type*} [CommRing R] (α : Assignment R) (φ : Formula R) :
    Set (MvPolynomial ℕ R) :=
  if φ.isPureIndex = true then
    by classical exact if SatisfiesStd (fun _ ↦ 0) α φ then {0} else {1}
  else
    match φ with
    | .eqInd _ _ => {0}
    | .eqRing t₁ t₂ => {transRingTerm α t₁ - transRingTerm α t₂}
    | .not _ => {1}
    | .or φ₁ φ₂ => eqSetMul (transFormula α φ₁) (transFormula α φ₂)
    | .and φ₁ φ₂ => transFormula α φ₁ ∪ transFormula α φ₂
    | .forallInd _ body =>
      let i' := body.freshIndVar
      ⋃ n : ℕ, transFormula (α.updateInd i' n) (body.openInd 0 (.fvar i'))
    | .existsInd _ _ => {1}
    | .forallRing _ body =>
      let y' := body.freshRingVar
      ⋃ a : R, transFormula (α.updateRing y' a) (body.openRing 0 (.fvar y'))
    | .existsRing _ _ => {1}
termination_by φ.logicalSize
decreasing_by
  all_goals simp [Formula.logicalSize_or, Formula.logicalSize_and,
    Formula.logicalSize_forallInd, Formula.logicalSize_forallRing]

/-- Unconditional product identity for `transFormula` on disjunctions (`or`), valid whether or not
the disjuncts are pure-index. -/
theorem transFormula_or {R : Type*} [CommRing R] (α : Assignment R) (φ₁ φ₂ : Formula R) :
    transFormula α (.or φ₁ φ₂) = eqSetMul (transFormula α φ₁) (transFormula α φ₂) := by
  classical
  by_cases hp : (Formula.or φ₁ φ₂).isPureIndex = true
  · have hp' : φ₁.isPureIndex = true ∧ φ₂.isPureIndex = true := by
      simpa [Formula.isPureIndex_eqInd, Formula.isPureIndex_eqRing, Formula.isPureIndex_not,
        Formula.isPureIndex_or, Formula.isPureIndex_and, Formula.isPureIndex_forallInd,
        Formula.isPureIndex_existsInd, Formula.isPureIndex_forallRing,
        Formula.isPureIndex_existsRing] using hp
    conv_lhs => rw [transFormula.eq_def, ite_eq_left hp]
    conv_rhs => rw [transFormula.eq_def, ite_eq_left hp'.1, transFormula.eq_def,
      ite_eq_left hp'.2]
    have hiff : SatisfiesStd (fun _ ↦ 0) α (.or φ₁ φ₂) ↔
        SatisfiesStd (fun _ ↦ 0) α φ₁ ∨ SatisfiesStd (fun _ ↦ 0) α φ₂ := Iff.rfl
    by_cases h₁ : SatisfiesStd (fun _ ↦ 0) α φ₁ <;> by_cases h₂ : SatisfiesStd (fun _ ↦ 0) α φ₂
    · rw [ite_eq_left (hiff.mpr (Or.inl h₁)), ite_eq_left h₁, ite_eq_left h₂]
      simp [eqSetMul_eq_setOf]
    · rw [ite_eq_left (hiff.mpr (Or.inl h₁)), ite_eq_left h₁, ite_eq_right h₂]
      simp [eqSetMul_eq_setOf]
    · rw [ite_eq_left (hiff.mpr (Or.inr h₂)), ite_eq_right h₁, ite_eq_left h₂]
      simp [eqSetMul_eq_setOf]
    · rw [ite_eq_right (fun h ↦ (hiff.mp h).elim h₁ h₂), ite_eq_right h₁, ite_eq_right h₂]
      simp [eqSetMul_eq_setOf]
  · conv_lhs => rw [transFormula.eq_def, ite_eq_right hp]

/-- Uniform degree bound: every polynomial in `transFormula α φ` has `totalDegree ≤ φ.eqDeg` when
`φ.IsIndPC`. -/
theorem totalDegree_le_eqDeg_of_mem_transFormula {R : Type*} [CommRing R] {φ : Formula R}
    (hφ : φ.IsIndPC) (α : Assignment R) {p : MvPolynomial ℕ R} (hp : p ∈ transFormula α φ) :
    p.totalDegree ≤ φ.eqDeg := by
  classical
  have hrec : ∀ (n : ℕ) (ψ : Formula R), ψ.logicalSize = n → ψ.IsIndPC →
      ∀ (β : Assignment R) (q : MvPolynomial ℕ R), q ∈ transFormula β ψ →
        q.totalDegree ≤ ψ.eqDeg := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ψ hsz hInd β q hq
      by_cases hpure : ψ.isPureIndex = true
      · rw [transFormula.eq_def, ite_eq_left hpure] at hq
        split_ifs at hq <;>
        · rw [Set.mem_singleton_iff.mp hq]; simp
      · cases ψ with
        | eqInd _ _ => simp [Formula.isPureIndex_eqInd] at hpure
        | eqRing t₁ t₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure] at hq
          rw [Set.mem_singleton_iff.mp hq]
          dsimp only [Formula.eqDeg_eqInd, Formula.eqDeg_eqRing, Formula.eqDeg_not,
            Formula.eqDeg_or, Formula.eqDeg_and, Formula.eqDeg_forallInd,
            Formula.eqDeg_existsInd, Formula.eqDeg_forallRing, Formula.eqDeg_existsRing]
          exact (totalDegree_sub _ _).trans
            (max_le_max (totalDegree_transRingTerm_le β t₁) (totalDegree_transRingTerm_le β t₂))
        | not _ =>
          simp only [Formula.isPureIndex_not] at hpure
          exact False.elim (hpure (Formula.isPureIndex_of_not_isIndPC hInd))
        | or ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure] at hq
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or hInd
          obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
          refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
          · exact ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or])
              ψ₁ rfl h₁ β q₁ hq₁
          · exact ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or])
              ψ₂ rfl h₂ β q₂ hq₂
        | and ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure] at hq
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_and hInd
          rcases hq with hq₁ | hq₂
          · exact (ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and])
              ψ₁ rfl h₁ β q hq₁).trans (le_max_left _ _)
          · exact (ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and])
              ψ₂ rfl h₂ β q hq₂).trans (le_max_right _ _)
        | forallInd _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure] at hq
          have hb := Formula.isIndPC_of_forallInd hInd
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hq
          have hd := ih (body.openInd 0 (.fvar body.freshIndVar)).logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl
            (hb.openInd 0 (.fvar body.freshIndVar)) _ q hm
          simpa [Formula.eqDeg_eqInd, Formula.eqDeg_eqRing, Formula.eqDeg_not, Formula.eqDeg_or,
            Formula.eqDeg_and, Formula.eqDeg_forallInd, Formula.eqDeg_existsInd,
            Formula.eqDeg_forallRing, Formula.eqDeg_existsRing] using hd
        | existsInd _ _ =>
          simp only [Formula.isPureIndex_existsInd] at hpure
          exact False.elim (hpure (Formula.isPureIndex_of_existsInd_isIndPC hInd))
        | forallRing _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure] at hq
          have hb := Formula.isIndPC_of_forallRing hInd
          obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
          have hd := ih (body.openRing 0 (.fvar body.freshRingVar)).logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ rfl
            (hb.openRing 0 (.fvar body.freshRingVar)) _ q ha
          exact hd.trans (body.eqDeg_openRing_le 0 (.fvar body.freshRingVar) rfl)
        | existsRing _ _ => exact False.elim (Formula.false_of_existsRing_isIndPC hInd)
  exact hrec φ.logicalSize φ rfl hφ α p hp

/-- **Semantic Faithfulness of Propositional Translation** (`BA-SoS-full-version.tex:2020-2028`):
for every locally closed `φ ∈ Φ_=^R` over an integral domain `R`, every oracle `A : ℕ → R`, and
every assignment `α : Assignment R`, `φ` holds in the standard model $\langle \mathbb{N}, R,
A \rangle$ iff `A` satisfies all polynomial equations in $\langle \varphi \rangle_\alpha$. -/
theorem satisfiesStd_iff_satisfiesEqSet_transFormula {R : Type*} [CommRing R] [IsDomain R]
    (A : ℕ → R) (α : Assignment R) {φ : Formula R} (hLC : φ.IsLC) (hφ : φ.IsIndPC) :
    SatisfiesStd A α φ ↔ SatisfiesEqSet A (transFormula α φ) := by
  classical
  have hrec : ∀ (n : ℕ) (ψ : Formula R), ψ.logicalSize = n → ψ.IsLC → ψ.IsIndPC →
      ∀ β : Assignment R, SatisfiesStd A β ψ ↔ SatisfiesEqSet A (transFormula β ψ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ψ hsz hψLC hψInd β
      by_cases hpure : ψ.isPureIndex = true
      · rw [transFormula.eq_def, ite_eq_left hpure]
        have heq : SatisfiesStd A β ψ ↔ SatisfiesStd (fun _ ↦ 0) β ψ :=
          satisfiesAlg_iff_satisfiesStd_of_isPureIndex (fun _ _ h ↦ h)
            A (fun _ ↦ 0) β β rfl hpure
        rw [heq]
        by_cases hs : SatisfiesStd (fun _ ↦ 0) β ψ
        · simp [hs, satisfiesEqSet_eq_forall]
        · simp [hs, satisfiesEqSet_eq_forall, one_ne_zero]
      · cases ψ with
        | eqInd _ _ => simp [Formula.isPureIndex_eqInd] at hpure
        | eqRing t₁ t₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          simp only [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
            satisfiesAlgAt_eqRing, satisfiesEqSet_eq_forall, Set.mem_singleton_iff, forall_eq,
            map_sub, eval_transRingTerm, evalStdRing_eq_evalAlgRing, evalAlgRing_eq_at_nil,
            sub_eq_zero]
        | not _ =>
          simp only [Formula.isPureIndex_not] at hpure
          exact False.elim (hpure (Formula.isPureIndex_of_not_isIndPC hψInd))
        | or ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or hψInd
          have ih₁ := ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or])
            ψ₁ rfl hψLC.1 h₁ β
          have ih₂ := ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or])
            ψ₂ rfl hψLC.2 h₂ β
          change (SatisfiesStd A β ψ₁ ∨ SatisfiesStd A β ψ₂) ↔ _
          rw [ih₁, ih₂]
          refine ⟨fun hor ↦ ?_, fun hprod ↦ ?_⟩
          · rcases hor with hs₁ | hs₂
            · exact satisfiesEqSet_eqSetMul_of_left hs₁ _
            · exact satisfiesEqSet_eqSetMul_of_right _ hs₂
          · by_contra hnor
            push Not at hnor
            rcases hnor with ⟨hn₁, hn₂⟩
            rw [satisfiesEqSet_iff] at hn₁ hn₂
            push Not at hn₁ hn₂
            obtain ⟨p₁, hp₁, hne₁⟩ := hn₁
            obtain ⟨p₂, hp₂, hne₂⟩ := hn₂
            exact mul_ne_zero hne₁ hne₂ (by simpa using hprod (p₁ * p₂) ⟨p₁, hp₁, p₂, hp₂, rfl⟩)
        | and ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_and hψInd
          have ih₁ := ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and])
            ψ₁ rfl hψLC.1 h₁ β
          have ih₂ := ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and])
            ψ₂ rfl hψLC.2 h₂ β
          change (SatisfiesStd A β ψ₁ ∧ SatisfiesStd A β ψ₂) ↔ _
          rw [ih₁, ih₂]
          exact ⟨fun ⟨s₁, s₂⟩ p hp ↦ hp.elim (s₁ p) (s₂ p),
            fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩⟩
        | forallInd _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          have hb := Formula.isIndPC_of_forallInd hψInd
          let i' := body.freshIndVar
          have hi' : i' ∉ body.freeIndVars := body.freshIndVar_notMem
          change (∀ m : ℕ, SatisfiesAlgAt A β [m] [] body) ↔ _
          simp only [satisfiesEqSet_eq_forall, Set.mem_iUnion, forall_exists_index]
          refine ⟨fun hall p m hp ↦ ?_, fun hall m ↦ ?_⟩
          · have hm_open : SatisfiesStd A (β.updateInd i' m) (body.openInd 0 (.fvar i')) := by
              refine (satisfiesAlgAt_openInd A (β.updateInd i' m) [] []
                (u := .fvar i') trivial hψLC).mpr ?_
              simp only [List.nil_append, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
                Assignment.updateInd_ind_self]
              exact (satisfiesAlgAt_congr A [m] [] (α₁ := β) (α₂ := β.updateInd i' m) (φ := body)
                (fun v hv ↦ by
                  have hne : v ≠ i' := fun h ↦ hi' (h ▸ hv)
                  simp [Assignment.updateInd_eq_mk, hne]) (fun _ _ ↦ rfl)).mp (hall m)
            exact (ih (body.openInd 0 (.fvar i')).logicalSize
              (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl
              (hψLC.openInd_isLCAt (u := .fvar i') trivial) (hb.openInd 0 (.fvar i'))
              (β.updateInd i' m)).mp hm_open p hp
          · have hm_open := (ih (body.openInd 0 (.fvar i')).logicalSize
              (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl
              (hψLC.openInd_isLCAt (u := .fvar i') trivial) (hb.openInd 0 (.fvar i'))
              (β.updateInd i' m)).mpr (fun p hp ↦ hall p m hp)
            have h1 := (satisfiesAlgAt_openInd A (β.updateInd i' m) [] []
              (u := .fvar i') trivial hψLC).mp hm_open
            simp only [List.nil_append, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
              Assignment.updateInd_ind_self] at h1
            exact (satisfiesAlgAt_congr A [m] [] (α₁ := β.updateInd i' m) (α₂ := β) (φ := body)
              (fun v hv ↦ by
                have hne : v ≠ i' := fun h ↦ hi' (h ▸ hv)
                simp [Assignment.updateInd_eq_mk, hne]) (fun _ _ ↦ rfl)).mp h1
        | existsInd _ _ =>
          simp only [Formula.isPureIndex_existsInd] at hpure
          exact False.elim (hpure (Formula.isPureIndex_of_existsInd_isIndPC hψInd))
        | forallRing _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          have hb := Formula.isIndPC_of_forallRing hψInd
          let y' := body.freshRingVar
          have hy' : y' ∉ body.freeRingVars := body.freshRingVar_notMem
          change (∀ a : R, SatisfiesAlgAt A β [] [a] body) ↔ _
          simp only [satisfiesEqSet_eq_forall, Set.mem_iUnion, forall_exists_index]
          refine ⟨fun hall p a hp ↦ ?_, fun hall a ↦ ?_⟩
          · have ha_open : SatisfiesStd A (β.updateRing y' a) (body.openRing 0 (.fvar y')) := by
              refine (satisfiesAlgAt_openRing A (β.updateRing y' a) [] []
                (r := .fvar y') trivial hψLC).mpr ?_
              simp only [List.nil_append, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
                Assignment.updateRing_ring_self]
              exact (satisfiesAlgAt_congr A [] [a] (α₁ := β) (α₂ := β.updateRing y' a) (φ := body)
                (fun _ _ ↦ rfl) (fun z hz ↦ by
                  have hne : z ≠ y' := fun h ↦ hy' (h ▸ hz)
                  simp [Assignment.updateRing_eq_mk, hne])).mp (hall a)
            exact (ih (body.openRing 0 (.fvar y')).logicalSize
              (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ rfl
              (hψLC.openRing_isLCAt (r := .fvar y') trivial) (hb.openRing 0 (.fvar y'))
              (β.updateRing y' a)).mp ha_open p hp
          · have ha_open := (ih (body.openRing 0 (.fvar y')).logicalSize
              (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ rfl
              (hψLC.openRing_isLCAt (r := .fvar y') trivial) (hb.openRing 0 (.fvar y'))
              (β.updateRing y' a)).mpr (fun p hp ↦ hall p a hp)
            have h1 := (satisfiesAlgAt_openRing A (β.updateRing y' a) [] []
              (r := .fvar y') trivial hψLC).mp ha_open
            simp only [List.nil_append, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
              Assignment.updateRing_ring_self] at h1
            exact (satisfiesAlgAt_congr A [] [a] (α₁ := β.updateRing y' a) (α₂ := β) (φ := body)
              (fun _ _ ↦ rfl) (fun z hz ↦ by
                have hne : z ≠ y' := fun h ↦ hy' (h ▸ hz)
                simp [Assignment.updateRing_eq_mk, hne])).mp h1
        | existsRing _ _ => exact False.elim (Formula.false_of_existsRing_isIndPC hψInd)
  exact hrec φ.logicalSize φ rfl hLC hφ α

/-- Assignment congruence for `transRingTerm` on free variables. -/
theorem transRingTerm_congr {R : Type*} [CommRing R] {α₁ α₂ : Assignment R} {t : RingTerm R}
    (hi : ∀ i ∈ t.freeIndVars, α₁.ind i = α₂.ind i)
    (hr : ∀ y ∈ t.freeRingVars, α₁.ring y = α₂.ring y) :
    transRingTerm α₁ t = transRingTerm α₂ t :=
  evalAlgRingAt_congr MvPolynomial.X [] [] (α₁ := α₁.toMvPoly) (α₂ := α₂.toMvPoly) hi fun y hy ↦ by
    simp [Assignment.toMvPoly_eq_mk, hr y hy]

/-- **§6.2 Lemma (Index-Variable Term Invariance)** (`BA-SoS-full-version.tex:2247-2266`):
if index variable `i` does not occur free in `t` (even if `i` is mentioned as a `bigSum` bound
variable), then $\langle t \rangle_{\alpha[i \mapsto n]} = \langle t \rangle_\alpha$. -/
theorem transRingTerm_updateInd_of_not_free {R : Type*} [CommRing R] (α : Assignment R)
    {t : RingTerm R} {i : ℕ} (hi : i ∉ t.freeIndVars) (n : ℕ) :
    transRingTerm (α.updateInd i n) t = transRingTerm α t :=
  transRingTerm_congr (α₁ := α.updateInd i n) (α₂ := α) (fun v hv ↦ by
    have hne : v ≠ i := fun h ↦ hi (h ▸ hv)
    simp [Assignment.updateInd_eq_mk, hne]) (fun _ _ ↦ rfl)

/-- **§6.2 Lemma (Ring-Variable Term Invariance)** (`BA-SoS-full-version.tex:2247-2251`). -/
theorem transRingTerm_updateRing_of_not_free {R : Type*} [CommRing R] (α : Assignment R)
    {t : RingTerm R} {y : ℕ} (hy : y ∉ t.freeRingVars) (a : R) :
    transRingTerm (α.updateRing y a) t = transRingTerm α t :=
  transRingTerm_congr (α₁ := α.updateRing y a) (α₂ := α) (fun _ _ ↦ rfl) (fun z hz ↦ by
    have hne : z ≠ y := fun h ↦ hy (h ▸ hz)
    simp [Assignment.updateRing_eq_mk, hne])

private theorem freeIndVars_openRing_fvar_eq {R : Type*} (φ : Formula R) (k y : ℕ) :
    (φ.openRing k (.fvar y)).freeIndVars = φ.freeIndVars := by
  have hrt : ∀ (t : RingTerm R) (k : ℕ),
      (t.openRing k (.fvar y)).freeIndVars = t.freeIndVars := by
    intro t; induction t with
    | fvar _ | oracle _ | app _ _ _ => intro _; rfl
    | bvar j => intro k; by_cases hjk : j =
      k <;> simp [RingTerm.openRing_bvar, hjk, RingTerm.freeIndVars_fvar,
        RingTerm.freeIndVars_bvar]
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro k; simp [RingTerm.openRing_add, RingTerm.openRing_mul, RingTerm.freeIndVars_add,
        RingTerm.freeIndVars_mul, ih₁ k, ih₂ k]
    | neg _ ih | bigSum _ _ _ ih =>
      intro k; simp [RingTerm.openRing_neg, RingTerm.openRing_bigSum, RingTerm.freeIndVars_neg,
        RingTerm.freeIndVars_bigSum, ih k]
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing _ _ => simp [Formula.openRing_eqRing, Formula.freeIndVars_eqRing, hrt _ k]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih k
  | forallRing _ _ ih | existsRing _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openRing_or, Formula.openRing_and, Formula.freeIndVars_or,
      Formula.freeIndVars_and, ih₁ k, ih₂ k]

private theorem freeRingVars_openRing_fvar_subset {R : Type*} (φ : Formula R) (k y : ℕ) :
    (φ.openRing k (.fvar y)).freeRingVars ⊆ φ.freeRingVars ∪ {y} := by
  have hrt : ∀ (t : RingTerm R) (k : ℕ),
      (t.openRing k (.fvar y)).freeRingVars ⊆ t.freeRingVars ∪ {y} := by
    intro t; induction t with
    | fvar _ => intro _; exact Finset.subset_union_left
    | bvar j =>
      intro k
      by_cases hjk : j = k
      · simp [RingTerm.openRing_bvar, hjk, RingTerm.freeRingVars_fvar,
        RingTerm.freeRingVars_bvar]
      · simp [RingTerm.openRing_bvar, hjk, RingTerm.freeRingVars_bvar]
    | oracle _ | app _ _ _ => intro _; simp [RingTerm.openRing_oracle, RingTerm.openRing_app,
      RingTerm.freeRingVars_oracle, RingTerm.freeRingVars_app]
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro k z hz
      rcases Finset.mem_union.mp hz with h₁ | h₂
      · rcases Finset.mem_union.mp (ih₁ k h₁) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        · exact Finset.mem_union_right _ hb
      · rcases Finset.mem_union.mp (ih₂ k h₂) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
        · exact Finset.mem_union_right _ hb
    | neg _ ih | bigSum _ _ _ ih => intro k; exact ih k
  induction φ generalizing k with
  | eqInd _ _ => simp [Formula.openRing_eqInd, Formula.freeRingVars_eqInd]
  | eqRing t₁ t₂ =>
    intro z hz
    rcases Finset.mem_union.mp hz with h₁ | h₂
    · rcases Finset.mem_union.mp (hrt t₁ k h₁) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_right _ hb
    · rcases Finset.mem_union.mp (hrt t₂ k h₂) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · exact Finset.mem_union_right _ hb
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih k
  | forallRing _ _ ih | existsRing _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    intro z hz
    rcases Finset.mem_union.mp hz with h₁ | h₂
    · rcases Finset.mem_union.mp (ih₁ k h₁) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_right _ hb
    · rcases Finset.mem_union.mp (ih₂ k h₂) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · exact Finset.mem_union_right _ hb

/-- Assignment congruence for `transFormula` on free variables. -/
theorem transFormula_congr {R : Type*} [CommRing R] {α₁ α₂ : Assignment R} {φ : Formula R}
    (hi : ∀ i ∈ φ.freeIndVars, α₁.ind i = α₂.ind i)
    (hr : ∀ y ∈ φ.freeRingVars, α₁.ring y = α₂.ring y) :
    transFormula α₁ φ = transFormula α₂ φ := by
  classical
  have hrec : ∀ (n : ℕ) (ψ : Formula R), ψ.logicalSize = n →
      ∀ {β₁ β₂ : Assignment R},
      (∀ i ∈ ψ.freeIndVars, β₁.ind i = β₂.ind i) →
      (∀ y ∈ ψ.freeRingVars, β₁.ring y = β₂.ring y) →
      transFormula β₁ ψ = transFormula β₂ ψ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ψ hsz β₁ β₂ hψi hψr
      by_cases hpure : ψ.isPureIndex = true
      · rw [transFormula.eq_def, ite_eq_left hpure, transFormula.eq_def, ite_eq_left hpure]
        have hs : SatisfiesStd (fun _ ↦ 0) β₁ ψ ↔ SatisfiesStd (fun _ ↦ 0) β₂ ψ :=
          satisfiesAlg_congr (fun _ ↦ 0) hψi hψr
        by_cases h₁ : SatisfiesStd (fun _ ↦ 0) β₁ ψ
        · rw [ite_eq_left h₁, ite_eq_left (hs.mp h₁)]
        · rw [ite_eq_right h₁, ite_eq_right (mt hs.mpr h₁)]
      · cases ψ with
        | eqInd _ _ | not _ | existsInd _ _ | existsRing _ _ =>
          rw [transFormula.eq_def, ite_eq_right hpure, transFormula.eq_def, ite_eq_right hpure]
        | eqRing t₁ t₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure, transFormula.eq_def, ite_eq_right hpure]
          dsimp only
          rw [transRingTerm_congr (fun i h ↦ hψi i (Finset.mem_union_left _ h))
              (fun y h ↦ hψr y (Finset.mem_union_left _ h)),
            transRingTerm_congr (fun i h ↦ hψi i (Finset.mem_union_right _ h))
              (fun y h ↦ hψr y (Finset.mem_union_right _ h))]
        | or ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure, transFormula.eq_def, ite_eq_right hpure]
          dsimp only
          rw [ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₁ rfl
              (fun i h ↦ hψi i (Finset.mem_union_left _ h))
              (fun y h ↦ hψr y (Finset.mem_union_left _ h)),
            ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₂ rfl
              (fun i h ↦ hψi i (Finset.mem_union_right _ h))
              (fun y h ↦ hψr y (Finset.mem_union_right _ h))]
        | and ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure, transFormula.eq_def, ite_eq_right hpure]
          dsimp only
          rw [ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₁ rfl
              (fun i h ↦ hψi i (Finset.mem_union_left _ h))
              (fun y h ↦ hψr y (Finset.mem_union_left _ h)),
            ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₂ rfl
              (fun i h ↦ hψi i (Finset.mem_union_right _ h))
              (fun y h ↦ hψr y (Finset.mem_union_right _ h))]
        | forallInd v body =>
          rw [transFormula.eq_def, ite_eq_right hpure, transFormula.eq_def, ite_eq_right hpure]
          dsimp only
          let i' := body.freshIndVar
          have hfr_eq : (body.openInd 0 (.fvar i')).freeRingVars =
              (Formula.forallInd v body).freeRingVars := by
            have hrt : ∀ (w : RingTerm R) (k : ℕ),
                (w.openInd k (.fvar i')).freeRingVars = w.freeRingVars := by
              intro w; induction w with
              | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
              | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
                intro k; simp [RingTerm.openInd_add, RingTerm.openInd_mul,
                  RingTerm.freeRingVars_add, RingTerm.freeRingVars_mul, ih₁ k, ih₂ k]
              | neg _ ihw => intro k; exact ihw k
              | bigSum _ _ _ ihw => intro k; exact ihw (k + 1)
            have hf : ∀ (χ : Formula R) (k : ℕ),
                (χ.openInd k (.fvar i')).freeRingVars = χ.freeRingVars := by
              intro χ; induction χ with
              | eqInd _ _ => intro _; rfl
              | eqRing _ _ => intro k; simp [Formula.openInd_eqRing,
                Formula.freeRingVars_eqRing, hrt _ k]
              | not _ ihχ | forallRing _ _ ihχ | existsRing _ _ ihχ => intro k; exact ihχ k
              | forallInd _ _ ihχ | existsInd _ _ ihχ => intro k; exact ihχ (k + 1)
              | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
                intro k; simp [Formula.openInd_or, Formula.openInd_and,
                  Formula.freeRingVars_or, Formula.freeRingVars_and, ih₁ k, ih₂ k]
            exact hf body 0
          refine Set.iUnion_congr fun m ↦ ih _
            (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl
            (fun i hi_o ↦ ?_) (fun y hy_o ↦ hψr y (hfr_eq ▸ hy_o))
          by_cases hii' : i = i'
          · subst hii'; simp [Assignment.updateInd_eq_mk, i']
          · rcases Finset.mem_union.mp
                (body.freeIndVars_openInd_subset 0 (.fvar i') hi_o) with h₁ | h₂
            · simp [Assignment.updateInd_eq_mk, i', hii', hψi i h₁]
            · exact False.elim (hii' (Finset.mem_singleton.mp h₂))
        | forallRing _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure, transFormula.eq_def, ite_eq_right hpure]
          dsimp only
          let y' := body.freshRingVar
          refine Set.iUnion_congr fun a ↦ ih _
            (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ rfl
            (fun i hi_o ↦ hψi i (by rwa [freeIndVars_openRing_fvar_eq] at hi_o))
            (fun y hy_o ↦ ?_)
          by_cases hyy' : y = y'
          · subst hyy'; simp [Assignment.updateRing_eq_mk, y']
          · rcases Finset.mem_union.mp
                (freeRingVars_openRing_fvar_subset body 0 y' hy_o) with h₁ | h₂
            · simp [Assignment.updateRing_eq_mk, y', hyy', hψr y h₁]
            · exact False.elim (hyy' (Finset.mem_singleton.mp h₂))
  exact hrec φ.logicalSize φ rfl hi hr

/-- **§6.2 Lemma (Formula Index-Variable Invariance)** (`BA-SoS-full-version.tex:2247-2251`). -/
theorem transFormula_updateInd_of_not_free {R : Type*} [CommRing R] (α : Assignment R)
    {φ : Formula R} {i : ℕ} (hi : i ∉ φ.freeIndVars) (n : ℕ) :
    transFormula (α.updateInd i n) φ = transFormula α φ :=
  transFormula_congr (α₁ := α.updateInd i n) (α₂ := α) (fun v hv ↦ by
    have hne : v ≠ i := fun h ↦ hi (h ▸ hv)
    simp [Assignment.updateInd_eq_mk, hne]) (fun _ _ ↦ rfl)

/-- **§6.2 Lemma (Formula Ring-Variable Invariance)** (`BA-SoS-full-version.tex:2247-2251`). -/
theorem transFormula_updateRing_of_not_free {R : Type*} [CommRing R] (α : Assignment R)
    {φ : Formula R} {y : ℕ} (hy : y ∉ φ.freeRingVars) (a : R) :
    transFormula (α.updateRing y a) φ = transFormula α φ :=
  transFormula_congr (α₁ := α.updateRing y a) (α₂ := α) (fun _ _ ↦ rfl) (fun z hz ↦ by
    have hne : z ≠ y := fun h ↦ hy (h ▸ hz)
    simp [Assignment.updateRing_eq_mk, hne])

/-- Substituting locally closed index terms `σ_i` and ring-variable renamings `fun y ↦ .fvar (ρ y)`
commutes with `transFormula` (preserving `isPureIndex`). -/
theorem transFormula_psubst_ind_renameRing {R : Type*} [CommRing R] (α : Assignment R)
    {σ_i : ℕ → IndTerm} (hσi : ∀ v, (σ_i v).IsLC) (ρ : ℕ → ℕ) (φ : Formula R) :
    transFormula α (φ.psubst σ_i fun y ↦ .fvar (ρ y)) =
      transFormula ⟨fun v ↦ transIndTerm α.ind (σ_i v), fun y ↦ α.ring (ρ y)⟩ φ := by
  classical
  have hrec : ∀ (n : ℕ) (ψ : Formula R), ψ.logicalSize = n →
      ∀ (β : Assignment R) {τ_i : ℕ → IndTerm} (hτi : ∀ v, (τ_i v).IsLC) (π : ℕ → ℕ),
        transFormula β (ψ.psubst τ_i fun y ↦ .fvar (π y)) =
          transFormula ⟨fun v ↦ transIndTerm β.ind (τ_i v), fun y ↦ β.ring (π y)⟩ ψ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ψ hsz β τ_i hτi π
      let τ_r : ℕ → RingTerm R := fun y ↦ .fvar (π y)
      have hp_all : ∀ χ : Formula R, (χ.psubst τ_i τ_r).isPureIndex = χ.isPureIndex := by
        have hrt_p : ∀ t : RingTerm R, (t.psubst τ_i τ_r).isPureIndex = t.isPureIndex := by
          intro t; induction t with
          | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
          | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
            simp [RingTerm.psubst_add, RingTerm.psubst_mul, RingTerm.isPureIndex_add,
              RingTerm.isPureIndex_mul, ih₁, ih₂]
          | neg _ iht | bigSum _ _ _ iht => exact iht
        intro χ; induction χ with
        | eqInd _ _ | forallRing _ _ | existsRing _ _ => rfl
        | eqRing _ _ => simp [Formula.psubst_eqRing, Formula.isPureIndex_eqRing, hrt_p]
        | not _ ihχ | forallInd _ _ ihχ | existsInd _ _ ihχ => exact ihχ
        | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
          simp [Formula.psubst_or, Formula.psubst_and, Formula.isPureIndex_or,
            Formula.isPureIndex_and, ih₁, ih₂]
      have hp_τ : (ψ.psubst τ_i τ_r).isPureIndex = ψ.isPureIndex := hp_all ψ
      by_cases hpure : ψ.isPureIndex = true
      · have hpure' : (ψ.psubst τ_i τ_r).isPureIndex = true := by rwa [hp_τ]
        rw [transFormula.eq_def, ite_eq_left hpure', transFormula.eq_def, ite_eq_left hpure]
        have hs : SatisfiesStd (fun _ ↦ 0) β (ψ.psubst τ_i τ_r) ↔
            SatisfiesStd (fun _ ↦ 0)
              ⟨fun v ↦ transIndTerm β.ind (τ_i v), fun y ↦ β.ring (π y)⟩ ψ := by
          simpa [satisfiesStd_eq_satisfiesAlg, transIndTerm_eq_evalIndTerm, evalAlgRing_eq_at_nil,
            evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app,
            evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum,
            τ_r] using
            satisfiesAlg_psubst (fun _ ↦ (0 : R)) β hτi (σ_r := τ_r) (fun _ ↦ trivial) ψ
        by_cases h₁ : SatisfiesStd (fun _ ↦ 0) β (ψ.psubst τ_i τ_r)
        · rw [ite_eq_left h₁, ite_eq_left (hs.mp h₁)]
        · rw [ite_eq_right h₁, ite_eq_right (mt hs.mpr h₁)]
      · have hpure' : ¬ (ψ.psubst τ_i τ_r).isPureIndex = true := by rwa [hp_τ]
        cases ψ with
        | eqInd _ _ | not _ | existsInd _ _ | existsRing _ _ =>
          rw [transFormula.eq_def, ite_eq_right hpure', transFormula.eq_def, ite_eq_right hpure]
          rfl
        | eqRing t₁ t₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure', transFormula.eq_def, ite_eq_right hpure]
          dsimp only [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not,
            Formula.psubst_or, Formula.psubst_and, Formula.psubst_forallInd,
            Formula.psubst_existsInd, Formula.psubst_forallRing, Formula.psubst_existsRing]
          have hrt_τ : ∀ t : RingTerm R, transRingTerm β (t.psubst τ_i τ_r) =
              transRingTerm ⟨fun v ↦ transIndTerm β.ind (τ_i v), fun y ↦ β.ring (π y)⟩ t := by
            intro t
            have hind_lc : ∀ (bi' : List ℕ) (u : IndTerm), u.IsLC →
                evalIndTermAt β.ind bi' u = evalIndTerm β.ind u := by
              intro bi' u hu; induction u with
              | fvar _ => rfl
              | bvar k => exact False.elim (Nat.not_lt_zero k hu)
              | app _ _ _ ihu =>
                dsimp only [evalIndTerm_eq_at_nil, evalIndTermAt_fvar, evalIndTermAt_bvar,
                  evalIndTermAt_app]
                congr 1; funext j; exact ihu j (hu j)
            have hind : ∀ (bi' : List ℕ) (s : IndTerm),
                evalIndTermAt β.ind bi' (s.psubst τ_i) =
                  evalIndTermAt (fun v ↦ transIndTerm β.ind (τ_i v)) bi' s := by
              intro bi' s; induction s with
              | fvar v => exact hind_lc bi' _ (hτi v)
              | bvar _ => rfl
              | app _ _ _ ihs => simp [IndTerm.psubst_app, evalIndTermAt_app, ihs]
            have hgen : ∀ (bi : List ℕ) (br : List R) (w : RingTerm R),
                transRingTermAt β bi br (w.psubst τ_i τ_r) =
                  transRingTermAt
                    ⟨fun v ↦ transIndTerm β.ind (τ_i v), fun y ↦ β.ring (π y)⟩ bi br w := by
              intro bi br w; induction w generalizing bi with
              | fvar _ | bvar _ => rfl
              | oracle s =>
                simp [RingTerm.psubst_oracle, transRingTermAt_eq_evalAlgRingAt,
                  evalAlgRingAt_oracle, Assignment.toMvPoly_eq_mk, hind bi s]
              | app _ _ _ =>
                simp [RingTerm.psubst_app, transRingTermAt_eq_evalAlgRingAt, evalAlgRingAt_app,
                  Assignment.toMvPoly_eq_mk, hind bi]
              | add _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) (ih₁ bi) (ih₂ bi)
              | neg _ ihw => exact congrArg Neg.neg (ihw bi)
              | mul _ _ ih₁ ih₂ => exact congrArg₂ (· * ·) (ih₁ bi) (ih₂ bi)
              | bigSum _ _ _ ihw =>
                simp only [RingTerm.psubst_bigSum, transRingTermAt_eq_evalAlgRingAt,
                  evalAlgRingAt_bigSum, Assignment.toMvPoly_eq_mk, hind bi]
                exact Finset.sum_congr rfl fun m _ ↦ ihw (m :: bi)
            exact hgen [] [] t
          change {transRingTerm β (t₁.psubst τ_i τ_r) - transRingTerm β (t₂.psubst τ_i τ_r)} = _
          rw [hrt_τ t₁, hrt_τ t₂]
        | or ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure', transFormula.eq_def, ite_eq_right hpure]
          dsimp only [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not,
            Formula.psubst_or, Formula.psubst_and, Formula.psubst_forallInd,
            Formula.psubst_existsInd, Formula.psubst_forallRing, Formula.psubst_existsRing]
          rw [ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₁ rfl β hτi π,
            ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₂ rfl β hτi π]
        | and ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure', transFormula.eq_def, ite_eq_right hpure]
          dsimp only [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not,
            Formula.psubst_or, Formula.psubst_and, Formula.psubst_forallInd,
            Formula.psubst_existsInd, Formula.psubst_forallRing, Formula.psubst_existsRing]
          rw [ih ψ₁.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₁ rfl β hτi π,
            ih ψ₂.logicalSize (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₂ rfl β hτi π]
        | forallInd _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure', transFormula.eq_def, ite_eq_right hpure]
          dsimp only [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not,
            Formula.psubst_or, Formula.psubst_and, Formula.psubst_forallInd,
            Formula.psubst_existsInd, Formula.psubst_forallRing, Formula.psubst_existsRing]
          let i₁ := (body.psubst τ_i τ_r).freshIndVar
          let i₂ := body.freshIndVar
          refine Set.iUnion_congr fun m ↦ ?_
          let s_all := (body.psubst τ_i τ_r).freeIndVars ∪ body.freeIndVars ∪ {i₁, i₂}
          let i₀ := freshVarOfFinset s_all
          have hi₀_mem := freshVarOfFinset_notMem s_all
          have hi₀_sub : i₀ ∉ (body.psubst τ_i τ_r).freeIndVars := fun h ↦
            hi₀_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hi₁_sub : i₁ ∉ (body.psubst τ_i τ_r).freeIndVars :=
            Formula.freshIndVar_notMem _
          have hi₂_body : i₂ ∉ body.freeIndVars := body.freshIndVar_notMem
          have hren1 : transFormula (β.updateInd i₁ m)
                ((body.psubst τ_i τ_r).openInd 0 (.fvar i₁)) =
              transFormula (β.updateInd i₀ m)
                ((body.psubst τ_i τ_r).openInd 0 (.fvar i₀)) := by
            have heq_open : ((body.psubst τ_i τ_r).openInd 0 (.fvar i₁)).psubst
                (Function.update IndTerm.fvar i₁ (.fvar i₀)) RingTerm.fvar =
                (body.psubst τ_i τ_r).openInd 0 (.fvar i₀) :=
              Formula.substInd_openInd_fvar 0 hi₁_sub (u := .fvar i₀) trivial
            rw [← heq_open]
            have hstep := ih ((body.psubst τ_i τ_r).openInd 0 (.fvar i₁)).logicalSize
              (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl (β.updateInd i₀ m)
              (τ_i := Function.update IndTerm.fvar i₁ (.fvar i₀))
              (fun v ↦ by
                by_cases hv : v = i₁ <;> simp only [Function.update_apply, hv, ↓reduceIte]
                exacts [trivial, trivial]) id
            simp only [id_eq] at hstep
            rw [hstep]
            refine transFormula_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
            by_cases hv1 : v = i₁
            · subst hv1; simp [Assignment.updateInd_eq_mk, transIndTerm_eq_evalIndTerm,
              evalIndTerm_eq_at_nil, evalIndTermAt_fvar]
            · have hv0 : v ≠ i₀ := by
                rintro rfl
                rcases Finset.mem_union.mp
                    ((body.psubst τ_i τ_r).freeIndVars_openInd_subset 0 (.fvar i₁) hv) with ha | hb
                · exact hi₀_sub ha
                · exact hv1 (Finset.mem_singleton.mp hb)
              simp [Assignment.updateInd_eq_mk, Function.update_of_ne hv1, hv0,
                transIndTerm_eq_evalIndTerm, evalIndTerm_eq_at_nil, evalIndTermAt_fvar]
          have hcomm2 : ((body.openInd 0 (.fvar i₂)).psubst
                (Function.update τ_i i₂ (.fvar i₀)) τ_r) =
              (body.psubst τ_i τ_r).openInd 0 (.fvar i₀) := by
            rw [Formula.psubst_openInd 0
              (σ_i := Function.update τ_i i₂ (.fvar i₀)) (σ_r := τ_r)
              (fun v ↦ by
                by_cases hv : v = i₂ <;> simp only [Function.update_apply, hv, ↓reduceIte]
                exacts [trivial, hτi v])
              (fun _ ↦ trivial)]
            have hb_eq : body.psubst (Function.update τ_i i₂ (.fvar i₀)) τ_r =
                body.psubst τ_i τ_r :=
              body.psubst_congr (fun v hv ↦ by
                have hne : v ≠ i₂ := fun h ↦ hi₂_body (h ▸ hv)
                exact Function.update_of_ne hne _ _) (fun _ _ ↦ rfl)
            rw [hb_eq]
            simp [IndTerm.psubst_fvar]
          change transFormula (β.updateInd i₁ m) ((body.psubst τ_i τ_r).openInd 0 (.fvar i₁)) =
            transFormula ((⟨fun v ↦ transIndTerm β.ind (τ_i v),
              fun y ↦ β.ring (π y)⟩ : Assignment R).updateInd i₂ m) (body.openInd 0 (.fvar i₂))
          rw [hren1, ← hcomm2, ih ((body.openInd 0 (.fvar i₂)).logicalSize)
            (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl (β.updateInd i₀ m)
            (τ_i := Function.update τ_i i₂ (.fvar i₀))
            (fun v ↦ by
              by_cases hv : v = i₂ <;> simp only [Function.update_apply, hv, ↓reduceIte]
              exacts [trivial, hτi v]) π]
          refine transFormula_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
          by_cases hv2 : v = i₂
          · subst hv2; simp [Assignment.updateInd_eq_mk, i₂, transIndTerm_eq_evalIndTerm,
            evalIndTerm_eq_at_nil, evalIndTermAt_fvar]
          · dsimp only
            rw [Function.update_of_ne hv2, Assignment.updateInd_ind_of_ne _ m hv2]
            have hv_body : v ∈ body.freeIndVars := by
              rcases Finset.mem_union.mp
                  (body.freeIndVars_openInd_subset 0 (.fvar i₂) hv) with ha | hb
              · exact ha
              · exact False.elim (hv2 (Finset.mem_singleton.mp hb))
            have hi₀_not_τv : i₀ ∉ (τ_i v).freeIndVars := by
              intro hbad
              have hsub_fv : ∀ (χ : Formula R), v ∈ χ.freeIndVars →
                  (τ_i v).freeIndVars ⊆ (χ.psubst τ_i τ_r).freeIndVars := by
                have h_it : ∀ (s : IndTerm), v ∈ s.freeIndVars →
                    (τ_i v).freeIndVars ⊆ (s.psubst τ_i).freeIndVars := by
                  intro s; induction s with
                  | fvar w =>
                    intro hw; rw [Finset.mem_singleton.mp hw]; exact fun _ h ↦ h
                  | bvar _ => simp [IndTerm.freeIndVars_bvar]
                  | app _ _ _ ihs =>
                    intro hw x hx
                    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hw
                    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ihs j hj hx⟩
                have h_rt : ∀ (t : RingTerm R), v ∈ t.freeIndVars →
                    (τ_i v).freeIndVars ⊆ (t.psubst τ_i τ_r).freeIndVars := by
                  intro t; induction t with
                  | fvar _ | bvar _ => simp [RingTerm.freeIndVars_fvar,
                    RingTerm.freeIndVars_bvar]
                  | oracle s => exact h_it s
                  | app _ _ args =>
                    intro hw x hx
                    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hw
                    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h_it (args j) hj hx⟩
                  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
                    intro hw x hx
                    rcases Finset.mem_union.mp hw with h₁ | h₂
                    · exact Finset.mem_union_left _ (ih₁ h₁ hx)
                    · exact Finset.mem_union_right _ (ih₂ h₂ hx)
                  | neg _ iht => exact iht
                  | bigSum _ _ _ iht =>
                    intro hw x hx
                    rcases Finset.mem_union.mp hw with h₁ | h₂
                    · exact Finset.mem_union_left _ (h_it _ h₁ hx)
                    · exact Finset.mem_union_right _ (iht h₂ hx)
                intro χ; induction χ with
                | eqInd _ _ =>
                  intro hw x hx
                  rcases Finset.mem_union.mp hw with h₁ | h₂
                  · exact Finset.mem_union_left _ (h_it _ h₁ hx)
                  · exact Finset.mem_union_right _ (h_it _ h₂ hx)
                | eqRing _ _ =>
                  intro hw x hx
                  rcases Finset.mem_union.mp hw with h₁ | h₂
                  · exact Finset.mem_union_left _ (h_rt _ h₁ hx)
                  · exact Finset.mem_union_right _ (h_rt _ h₂ hx)
                | not _ ihχ | forallInd _ _ ihχ | existsInd _ _ ihχ
                | forallRing _ _ ihχ | existsRing _ _ ihχ => exact ihχ
                | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
                  intro hw x hx
                  rcases Finset.mem_union.mp hw with h₁ | h₂
                  · exact Finset.mem_union_left _ (ih₁ h₁ hx)
                  · exact Finset.mem_union_right _ (ih₂ h₂ hx)
              exact hi₀_sub (hsub_fv body hv_body hbad)
            have hind_congr : ∀ s : IndTerm, i₀ ∉ s.freeIndVars →
                evalIndTermAt (β.updateInd i₀ m).ind [] s = evalIndTermAt β.ind [] s := by
              intro s; induction s with
              | fvar w =>
                intro hw
                have hne : w ≠ i₀ := fun h ↦ hw (Finset.mem_singleton.mpr h.symm)
                exact Assignment.updateInd_ind_of_ne β m hne
              | bvar _ => intro _; rfl
              | app _ _ _ ihs =>
                intro hw
                simp [evalIndTermAt_app,
                  fun j ↦ ihs j fun h ↦ hw (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)]
            exact hind_congr (τ_i v) hi₀_not_τv
        | forallRing _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure', transFormula.eq_def, ite_eq_right hpure]
          dsimp only [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not,
            Formula.psubst_or, Formula.psubst_and, Formula.psubst_forallInd,
            Formula.psubst_existsInd, Formula.psubst_forallRing, Formula.psubst_existsRing]
          let y₁ := (body.psubst τ_i τ_r).freshRingVar
          let y₂ := body.freshRingVar
          refine Set.iUnion_congr fun a ↦ ?_
          let s_all := (body.psubst τ_i τ_r).freeRingVars ∪ body.freeRingVars ∪ {y₁, y₂}
          let y₀ := freshVarOfFinset s_all
          have hy₀_mem := freshVarOfFinset_notMem s_all
          have hy₀_sub : y₀ ∉ (body.psubst τ_i τ_r).freeRingVars := fun h ↦
            hy₀_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hy₁_sub : y₁ ∉ (body.psubst τ_i τ_r).freeRingVars :=
            Formula.freshRingVar_notMem _
          have hy₂_body : y₂ ∉ body.freeRingVars := body.freshRingVar_notMem
          have hren1 : transFormula (β.updateRing y₁ a)
                ((body.psubst τ_i τ_r).openRing 0 (.fvar y₁)) =
              transFormula (β.updateRing y₀ a)
                ((body.psubst τ_i τ_r).openRing 0 (.fvar y₀)) := by
            have heq_open : ((body.psubst τ_i τ_r).openRing 0 (.fvar y₁)).psubst
                IndTerm.fvar (Function.update RingTerm.fvar y₁ (.fvar y₀)) =
                (body.psubst τ_i τ_r).openRing 0 (.fvar y₀) :=
              Formula.substRing_openRing_fvar 0 hy₁_sub (r := .fvar y₀) trivial
            have hfn_eq : Function.update RingTerm.fvar y₁ (.fvar y₀ : RingTerm R) =
                fun z ↦ .fvar (Function.update id y₁ y₀ z) := by
              funext z; by_cases hz : z = y₁ <;> simp [hz]
            rw [hfn_eq] at heq_open
            rw [← heq_open, ih ((body.psubst τ_i τ_r).openRing 0 (.fvar y₁)).logicalSize
              (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ rfl (β.updateRing y₀ a)
              (τ_i := IndTerm.fvar) (fun _ ↦ trivial) (Function.update id y₁ y₀)]
            refine transFormula_congr (fun v _ ↦ rfl) fun z hz ↦ ?_
            by_cases hz1 : z = y₁
            · subst hz1; simp [Assignment.updateRing_eq_mk]
            · have hz0 : z ≠ y₀ := by
                rintro rfl
                rcases Finset.mem_union.mp
                    (freeRingVars_openRing_fvar_subset _ 0 y₁ hz) with ha | hb
                · exact hy₀_sub ha
                · exact hz1 (Finset.mem_singleton.mp hb)
              simp [Assignment.updateRing_eq_mk, Function.update_of_ne hz1, hz0]
          have hcomm2 : ((body.openRing 0 (.fvar y₂)).psubst τ_i
                (fun z ↦ .fvar (Function.update π y₂ y₀ z))) =
              (body.psubst τ_i τ_r).openRing 0 (.fvar y₀) := by
            rw [Formula.psubst_openRing 0
              (σ_r := fun z ↦ .fvar (Function.update π y₂ y₀ z)) (fun _ ↦ trivial)]
            have hb_eq : body.psubst τ_i (fun z ↦ .fvar (Function.update π y₂ y₀ z)) =
                body.psubst τ_i τ_r :=
              body.psubst_congr (fun _ _ ↦ rfl) fun z hz ↦ by
                have hne : z ≠ y₂ := fun h ↦ hy₂_body (h ▸ hz)
                simp [Function.update_of_ne hne, τ_r]
            rw [hb_eq]
            simp [RingTerm.psubst_fvar]
          rw [hren1, ← hcomm2, ih ((body.openRing 0 (.fvar y₂)).logicalSize)
            (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ rfl (β.updateRing y₀ a) hτi
            (Function.update π y₂ y₀)]
          refine transFormula_congr (fun _ _ ↦ rfl) fun z hz ↦ ?_
          by_cases hz2 : z = y₂
          · subst hz2; simp [Assignment.updateRing_eq_mk, y₂]
          · have hz_body : z ∈ body.freeRingVars := by
              rcases Finset.mem_union.mp
                  (freeRingVars_openRing_fvar_subset body 0 y₂ hz) with ha | hb
              · exact ha
              · exact False.elim (hz2 (Finset.mem_singleton.mp hb))
            have hπz_ne : π z ≠ y₀ := by
              intro heq
              have hsub_fr : ∀ χ : Formula R, z ∈ χ.freeRingVars →
                  π z ∈ (χ.psubst τ_i τ_r).freeRingVars := by
                have h_rt : ∀ t : RingTerm R, z ∈ t.freeRingVars →
                    π z ∈ (t.psubst τ_i τ_r).freeRingVars := by
                  intro t; induction t with
                  | fvar w =>
                    intro hw; rw [Finset.mem_singleton.mp hw]
                    exact Finset.mem_singleton_self _
                  | bvar _ | oracle _ | app _ _ _ => simp [RingTerm.freeRingVars_bvar,
                    RingTerm.freeRingVars_oracle, RingTerm.freeRingVars_app]
                  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
                    intro hw; rcases Finset.mem_union.mp hw with h₁ | h₂
                    · exact Finset.mem_union_left _ (ih₁ h₁)
                    · exact Finset.mem_union_right _ (ih₂ h₂)
                  | neg _ iht | bigSum _ _ _ iht => exact iht
                intro χ; induction χ with
                | eqInd _ _ => simp [Formula.freeRingVars_eqInd]
                | eqRing _ _ =>
                  intro hw; rcases Finset.mem_union.mp hw with h₁ | h₂
                  · exact Finset.mem_union_left _ (h_rt _ h₁)
                  · exact Finset.mem_union_right _ (h_rt _ h₂)
                | not _ ihχ | forallInd _ _ ihχ | existsInd _ _ ihχ
                | forallRing _ _ ihχ | existsRing _ _ ihχ => exact ihχ
                | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
                  intro hw; rcases Finset.mem_union.mp hw with h₁ | h₂
                  · exact Finset.mem_union_left _ (ih₁ h₁)
                  · exact Finset.mem_union_right _ (ih₂ h₂)
              exact hy₀_sub (heq ▸ hsub_fr body hz_body)
            simp [Assignment.updateRing_eq_mk, y₂, Function.update_of_ne hz2, hπz_ne]
  exact hrec φ.logicalSize φ rfl α hσi ρ

/-- Opening bound index `0` with `s` (`s.IsLC`) translates identically to opening with `.fvar i'`
under `α.updateInd i' ⟨s⟩_α` for ANY `i' ∉ body.freeIndVars`. -/
theorem transFormula_openInd_eq_updateInd {R : Type*} [CommRing R] (α : Assignment R)
    {body : Formula R} {i' : ℕ} (hi' : i' ∉ body.freeIndVars) {s : IndTerm} (hs : s.IsLC) :
    transFormula α (body.openInd 0 s) =
      transFormula (α.updateInd i' (transIndTerm α.ind s)) (body.openInd 0 (.fvar i')) := by
  rw [← Formula.substInd_openInd_fvar 0 hi' hs, Formula.substInd_eq_psubst]
  have hfn : RingTerm.fvar (R := R) = fun y ↦ .fvar (id y) := rfl
  rw [hfn, transFormula_psubst_ind_renameRing α
    (σ_i := Function.update IndTerm.fvar i' s) (fun v ↦ by
      by_cases h : v = i'
      · subst h; simpa using hs
      · rw [Function.update_of_ne h]; trivial) id]
  refine transFormula_congr (fun v _ ↦ ?_) (fun _ _ ↦ rfl)
  by_cases hvi : v = i'
  · subst hvi; simp [Assignment.updateInd_eq_mk]
  · dsimp only
    rw [Function.update_of_ne hvi, Assignment.updateInd_ind_of_ne _ _ hvi]
    rfl

/-- Characterization of `transFormula` on `.forallInd v body` using ANY fresh variable
`i' ∉ body.freeIndVars` (`BA-SoS-full-version.tex:2007-2008`). -/
theorem transFormula_forallInd {R : Type*} [CommRing R] (α : Assignment R) (v : ℕ)
    {body : Formula R} {i' : ℕ} (hi' : i' ∉ body.freeIndVars) :
    (¬ (Formula.forallInd v body).isPureIndex = true) →
    transFormula α (.forallInd v body) =
      ⋃ n : ℕ, transFormula (α.updateInd i' n) (body.openInd 0 (.fvar i')) := by
  intro hnp
  conv_lhs => rw [transFormula.eq_def, ite_eq_right hnp]
  refine Set.iUnion_congr fun n ↦ ?_
  have h1 := transFormula_openInd_eq_updateInd α body.freshIndVar_notMem (IndTerm.const_isLC n)
  have h2 := transFormula_openInd_eq_updateInd α hi' (IndTerm.const_isLC n)
  have hn : transIndTerm α.ind (.const n) = n := rfl
  rw [hn] at h1 h2
  exact h1.symm.trans h2

/-- Characterization of `transFormula` on `.forallRing y body` using ANY fresh variable
`y' ∉ body.freeRingVars` (`BA-SoS-full-version.tex:2014-2016`). -/
theorem transFormula_forallRing {R : Type*} [CommRing R] (α : Assignment R) (y : ℕ)
    {body : Formula R} {y' : ℕ} (hy' : y' ∉ body.freeRingVars) :
    transFormula α (.forallRing y body) =
      ⋃ a : R, transFormula (α.updateRing y' a) (body.openRing 0 (.fvar y')) := by
  have hnp : ¬ (Formula.forallRing y body).isPureIndex = true := by
    simp [Formula.isPureIndex_forallRing]
  conv_lhs => rw [transFormula.eq_def, ite_eq_right hnp]
  let y₀ := body.freshRingVar
  have hy₀ : y₀ ∉ body.freeRingVars := body.freshRingVar_notMem
  refine Set.iUnion_congr fun a ↦ ?_
  have heq_open : (body.openRing 0 (.fvar y₀)).psubst IndTerm.fvar
      (fun z ↦ .fvar (Function.update id y₀ y' z)) =
      body.openRing 0 (.fvar y') := by
    have hfn : (fun z ↦ (.fvar (Function.update id y₀ y' z) : RingTerm R)) =
        Function.update RingTerm.fvar y₀ (.fvar y') := by
      funext z; by_cases hz : z = y₀ <;> simp [hz]
    rw [hfn]
    exact Formula.substRing_openRing_fvar 0 hy₀ (r := .fvar y') trivial
  rw [← heq_open, transFormula_psubst_ind_renameRing (α.updateRing y' a)
    (σ_i := IndTerm.fvar) (fun _ ↦ trivial) (Function.update id y₀ y')]
  refine transFormula_congr (fun v _ ↦ rfl) fun z hz ↦ ?_
  by_cases hz0 : z = y₀
  · subst hz0; simp [Assignment.updateRing_eq_mk, y₀]
  · have hz' : z ≠ y' := by
      rintro rfl
      rcases Finset.mem_union.mp (freeRingVars_openRing_fvar_subset body 0 y₀ hz) with ha | hb
      · exact hy' ha
      · exact hz0 (Finset.mem_singleton.mp hb)
    simp [Assignment.updateRing_eq_mk, y₀, Function.update_of_ne hz0, hz']

theorem transFormula_of_isPureIndex_sat {R : Type*} [CommRing R] (α : Assignment R)
    {φ : Formula R} (hp : φ.isPureIndex = true) (hs : SatisfiesStd (fun _ ↦ 0) α φ) :
    transFormula α φ = {0} := by
  classical
  conv_lhs => rw [transFormula.eq_def, ite_eq_left hp, ite_eq_left hs]

theorem transFormula_of_isPureIndex_unsat {R : Type*} [CommRing R] (α : Assignment R)
    {φ : Formula R} (hp : φ.isPureIndex = true) (hns : ¬ SatisfiesStd (fun _ ↦ 0) α φ) :
    transFormula α φ = {1} := by
  classical
  conv_lhs => rw [transFormula.eq_def, ite_eq_left hp, ite_eq_right hns]

theorem transFormula_eqRing_of_not_isPureIndex {R : Type*} [CommRing R] (α : Assignment R)
    {t₁ t₂ : RingTerm R} (hnp : ¬ (Formula.eqRing t₁ t₂).isPureIndex = true) :
    transFormula α (.eqRing t₁ t₂) = {transRingTerm α t₁ - transRingTerm α t₂} := by
  conv_lhs => rw [transFormula.eq_def, ite_eq_right hnp]

theorem transFormula_and_of_not_isPureIndex {R : Type*} [CommRing R] (α : Assignment R)
    {φ₁ φ₂ : Formula R} (hnp : ¬ (Formula.and φ₁ φ₂).isPureIndex = true) :
    transFormula α (.and φ₁ φ₂) = transFormula α φ₁ ∪ transFormula α φ₂ := by
  conv_lhs => rw [transFormula.eq_def, ite_eq_right hnp]

theorem transFormula_nonempty {R : Type*} [CommRing R] (α : Assignment R) {φ : Formula R}
    (hφ : φ.IsIndPC) : (transFormula α φ).Nonempty := by
  classical
  have hrec : ∀ (n : ℕ) (ψ : Formula R), ψ.logicalSize = n → ψ.IsIndPC →
      ∀ β : Assignment R, (transFormula β ψ).Nonempty := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ψ hsz hInd β
      by_cases hpure : ψ.isPureIndex = true
      · rw [transFormula.eq_def, ite_eq_left hpure]
        split_ifs <;> exact Set.singleton_nonempty _
      · cases ψ with
        | eqInd _ _ | eqRing _ _ | not _ | existsInd _ _ | existsRing _ _ =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          exact Set.singleton_nonempty _
        | or ψ₁ ψ₂ =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or hInd
          obtain ⟨p₁, hp₁⟩ := ih ψ₁.logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₁ rfl h₁ β
          obtain ⟨p₂, hp₂⟩ := ih ψ₂.logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₂ rfl h₂ β
          exact ⟨p₁ * p₂, p₁, hp₁, p₂, hp₂, rfl⟩
        | and ψ₁ _ =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          obtain ⟨h₁, _⟩ := Formula.isIndPC_of_and hInd
          obtain ⟨p₁, hp₁⟩ := ih ψ₁.logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₁ rfl h₁ β
          exact ⟨p₁, Or.inl hp₁⟩
        | forallInd _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          have hb := Formula.isIndPC_of_forallInd hInd
          obtain ⟨p, hp⟩ := ih (body.openInd 0 (.fvar body.freshIndVar)).logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ rfl
            (hb.openInd 0 (.fvar body.freshIndVar)) (β.updateInd body.freshIndVar 0)
          exact ⟨p, Set.mem_iUnion.mpr ⟨0, hp⟩⟩
        | forallRing _ body =>
          rw [transFormula.eq_def, ite_eq_right hpure]
          have hb := Formula.isIndPC_of_forallRing hInd
          obtain ⟨p, hp⟩ := ih (body.openRing 0 (.fvar body.freshRingVar)).logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ rfl
            (hb.openRing 0 (.fvar body.freshRingVar)) (β.updateRing body.freshRingVar 0)
          exact ⟨p, Set.mem_iUnion.mpr ⟨0, hp⟩⟩
  exact hrec φ.logicalSize φ rfl hφ α

end Papers.arxiv_2105_07531
