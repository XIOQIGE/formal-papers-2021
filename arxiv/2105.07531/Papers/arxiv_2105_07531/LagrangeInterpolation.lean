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

public import Papers.arxiv_2105_07531.OpenRingDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card

/-!
# Lagrange Interpolation for Left Ring $\forall$-Introduction (§6.2 of `arXiv:2105.07531`)

This module proves constant-degree simulation of left ring $\forall$-introduction
(`pcradDerivable_openRing_of_forallRing`) over any infinite field `R` (`[Field R] [Infinite R]`)
via univariate polynomial representation in `(MvPolynomial ℕ R)[X]` and Lagrange interpolation at
`D + 1` distinct field elements.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.RingTerm.bvarDeg`, `Papers.arxiv_2105_07531.Formula.bvarDeg`:
  syntactic degree bound in a bound ring variable.

## Main results

* `Papers.arxiv_2105_07531.pcradDerivable_openRing_of_forallRing`: constant-degree derivation of
  every equation in $\langle \varphi(t/y) \rangle_\alpha$ from $\langle \forall y\,\varphi(y)
  \rangle_\alpha$ over an infinite field.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 5. Univariate Polynomial Lifting & Lagrange Interpolation (`t.isPureIndex = false`) -/

private theorem poly_eval_sum {A : Type*} [CommSemiring A] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial A) (x : A) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem poly_natDegree_sum_le {A : Type*} [Semiring A] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial A) (d : ℕ) (hd : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hd a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)))

private noncomputable def polyRingTermAt {R : Type*} [CommRing R] (α : Assignment R)
    (bi : List ℕ) (k : ℕ) : RingTerm R → Polynomial (MvPolynomial ℕ R)
  | .fvar y => Polynomial.C (MvPolynomial.C (α.ring y))
  | .bvar j => if j = k then Polynomial.X else 0
  | .oracle s => Polynomial.C (MvPolynomial.X (evalIndTermAt α.ind bi s))
  | .app _ f args => Polynomial.C (MvPolynomial.C (f fun j ↦ evalIndTermAt α.ind bi (args j)))
  | .add t₁ t₂ => polyRingTermAt α bi k t₁ + polyRingTermAt α bi k t₂
  | .neg t => -polyRingTermAt α bi k t
  | .mul t₁ t₂ => polyRingTermAt α bi k t₁ * polyRingTermAt α bi k t₂
  | .bigSum _ bound body =>
    ∑ m ∈ Finset.range (evalIndTermAt α.ind bi bound), polyRingTermAt α (m :: bi) k body

private theorem polyRingTermAt_natDegree_le {R : Type*} [CommRing R] (α : Assignment R)
    (bi : List ℕ) (k : ℕ) (w : RingTerm R) :
    (polyRingTermAt α bi k w).natDegree ≤ w.bvarDeg k := by
  induction w generalizing bi with
  | fvar _ | oracle _ | app _ _ _ =>
    simp [polyRingTermAt, RingTerm.bvarDeg_fvar, RingTerm.bvarDeg_oracle, RingTerm.bvarDeg_app]
  | bvar j =>
    by_cases hj : j = k
    · subst hj; simp [polyRingTermAt, RingTerm.bvarDeg_bvar, Polynomial.natDegree_X_le]
    · simp [polyRingTermAt, RingTerm.bvarDeg_bvar, hj]
  | add _ _ ih₁ ih₂ =>
    dsimp only [polyRingTermAt, RingTerm.bvarDeg_add]
    exact Polynomial.natDegree_add_le _ _ |>.trans (max_le_max (ih₁ bi) (ih₂ bi))
  | neg _ ih => simpa [polyRingTermAt, RingTerm.bvarDeg_neg] using ih bi
  | mul _ _ ih₁ ih₂ =>
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ih₁ bi) (ih₂ bi))
  | bigSum _ _ _ ih =>
    exact poly_natDegree_sum_le _ _ _ fun m _ ↦ ih (m :: bi)

private theorem eval_polyRingTermAt_eq_openRing {R : Type*} [CommRing R] (α : Assignment R)
    {r : RingTerm R} (hr : r.IsLC) (bi : List ℕ) {k : ℕ} {w : RingTerm R}
    (hw : w.IsLCOnlyRingBVar bi.length 0 k) :
    (polyRingTermAt α bi k w).eval (transRingTerm α r) =
      transRingTermAt α bi [] (w.openRing k r) := by
  induction w generalizing bi with
  | fvar _ | oracle _ | app _ _ _ => simp [polyRingTermAt, RingTerm.openRing_fvar,
    RingTerm.openRing_oracle, RingTerm.openRing_app, transRingTermAt_eq_evalAlgRingAt,
    evalAlgRingAt_fvar, evalAlgRingAt_oracle, evalAlgRingAt_app, Assignment.toMvPoly_eq_mk]
  | bvar j =>
    rcases hw with hj | rfl
    · exact False.elim (Nat.not_lt_zero j hj)
    · simp only [polyRingTermAt, ↓reduceIte, Polynomial.eval_X, RingTerm.openRing_bvar,
      transRingTermAt_eq_evalAlgRingAt, List.map_nil]
      exact (evalAlgRingAt_lc_stack_irrel MvPolynomial.X α.toMvPoly hr bi []).symm
  | add t₁ t₂ ih₁ ih₂ =>
    dsimp only [polyRingTermAt, RingTerm.openRing_fvar, RingTerm.openRing_bvar,
      RingTerm.openRing_oracle, RingTerm.openRing_app, RingTerm.openRing_add,
      RingTerm.openRing_neg, RingTerm.openRing_mul, RingTerm.openRing_bigSum]
    rw [Polynomial.eval_add, ih₁ bi hw.1, ih₂ bi hw.2]
    rfl
  | neg t ih =>
    dsimp only [polyRingTermAt, RingTerm.openRing_fvar, RingTerm.openRing_bvar,
      RingTerm.openRing_oracle, RingTerm.openRing_app, RingTerm.openRing_add,
      RingTerm.openRing_neg, RingTerm.openRing_mul, RingTerm.openRing_bigSum]
    rw [Polynomial.eval_neg, ih bi hw]
    rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    dsimp only [polyRingTermAt, RingTerm.openRing_fvar, RingTerm.openRing_bvar,
      RingTerm.openRing_oracle, RingTerm.openRing_app, RingTerm.openRing_add,
      RingTerm.openRing_neg, RingTerm.openRing_mul, RingTerm.openRing_bigSum]
    rw [Polynomial.eval_mul, ih₁ bi hw.1, ih₂ bi hw.2]
    rfl
  | bigSum _ _ _ ih =>
    dsimp only [polyRingTermAt, RingTerm.openRing_fvar, RingTerm.openRing_bvar,
      RingTerm.openRing_oracle, RingTerm.openRing_app, RingTerm.openRing_add,
      RingTerm.openRing_neg, RingTerm.openRing_mul, RingTerm.openRing_bigSum,
      transRingTermAt_eq_evalAlgRingAt, evalAlgRingAt_fvar, evalAlgRingAt_bvar,
      evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg,
      evalAlgRingAt_mul, evalAlgRingAt_bigSum, Assignment.toMvPoly_eq_mk, List.map_nil]
    rw [poly_eval_sum]
    exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi) (by simpa using hw.2)

private theorem eval_polyRingTermAt_C_eq_update {R : Type*} [CommRing R] (α : Assignment R)
    (a : R) (bi : List ℕ) {k y' : ℕ} {w : RingTerm R}
    (hw : w.IsLCOnlyRingBVar bi.length 0 k) (hy' : y' ∉ w.freeRingVars) :
    (polyRingTermAt α bi k w).eval (MvPolynomial.C a) =
      transRingTermAt (α.updateRing y' a) bi [] (w.openRing k (.fvar y')) := by
  have hev := eval_polyRingTermAt_eq_openRing α (r := .const a) (RingTerm.const_isLC a) bi hw
  have hca : transRingTerm α (.const a) = MvPolynomial.C a := rfl
  rw [hca] at hev
  rw [hev]
  have hupd := evalAlgRingAt_openRing_eq_update MvPolynomial.X α.toMvPoly
    (RingTerm.const_isLC a) bi [] k hy'
  dsimp only [List.length_nil, Nat.add_zero] at hupd
  have hβ : (α.toMvPoly).updateRing y' (evalAlgRing MvPolynomial.X α.toMvPoly (.const a)) =
      (α.updateRing y' a).toMvPoly := by
    cases α
    simp only [Assignment.toMvPoly_eq_mk, Assignment.updateRing_eq_mk, evalAlgRing_eq_at_nil,
      evalAlgRingAt_app, RingTerm.const_eq_app, Assignment.mk.injEq, true_and]
    funext z
    by_cases hz : z = y' <;> simp [hz]
  rw [hβ] at hupd
  exact hupd

private theorem isPureIndex_openRing_eq_of_not_pure {R : Type*} {t : RingTerm R}
    (ht : t.isPureIndex = false) (χ : Formula R) (k y' : ℕ) :
    (χ.openRing k t).isPureIndex = (χ.openRing k (.fvar y')).isPureIndex := by
  have hrt : ∀ (w : RingTerm R) (m : ℕ),
      (w.openRing m t).isPureIndex = (w.openRing m (.fvar y')).isPureIndex := by
    intro w m; induction w with
    | fvar _ | oracle _ | app _ _ _ => rfl
    | bvar j =>
      by_cases hj : j = m
      · subst hj; simp [RingTerm.openRing_bvar, RingTerm.isPureIndex_fvar, ht]
      · simp [RingTerm.openRing_bvar, hj]
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      simp [RingTerm.openRing_add, RingTerm.openRing_mul, RingTerm.isPureIndex_add,
        RingTerm.isPureIndex_mul, ih₁, ih₂]
    | neg _ ih | bigSum _ _ _ ih => exact ih
  induction χ generalizing k with
  | eqInd _ _ | forallRing _ _ | existsRing _ _ => rfl
  | eqRing t₁ t₂ =>
    simp [Formula.openRing_eqRing, Formula.isPureIndex_eqRing, hrt t₁ k, hrt t₂ k]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih k
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openRing_or, Formula.openRing_and, Formula.isPureIndex_or,
      Formula.isPureIndex_and, ih₁ k, ih₂ k]

private theorem openRing_eq_self_of_openRing_fvar_isPureIndex {R : Type*} {χ : Formula R}
    {k y' : ℕ} (hp : (χ.openRing k (.fvar y')).isPureIndex = true) (r : RingTerm R) :
    χ.openRing k r = χ := by
  have hrt : ∀ (m : ℕ) (w : RingTerm R), (w.openRing m (.fvar y')).isPureIndex = true →
      w.openRing m r = w := by
    intro m w hw; induction w with
    | fvar _ | oracle _ | app _ _ _ => rfl
    | bvar j =>
      by_cases hj : j = m
      · subst hj; simp [RingTerm.openRing_bvar, RingTerm.isPureIndex_fvar] at hw
      · simp [RingTerm.openRing_bvar, hj]
    | add _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
      simp [RingTerm.openRing_add, ih₁ h₁, ih₂ h₂]
    | neg _ ih => simp [RingTerm.openRing_neg, ih hw]
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
      simp [RingTerm.openRing_mul, ih₁ h₁, ih₂ h₂]
    | bigSum _ _ _ ih => simp [RingTerm.openRing_bigSum, ih hw]
  induction χ generalizing k with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    simp [Formula.openRing_eqRing, hrt k t₁ h₁, hrt k t₂ h₂]
  | not _ ih => simp [Formula.openRing_not, ih hp]
  | or _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    simp [Formula.openRing_or, ih₁ h₁, ih₂ h₂]
  | and _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    simp [Formula.openRing_and, ih₁ h₁, ih₂ h₂]
  | forallInd _ _ ih | existsInd _ _ ih => simp [Formula.openRing_forallInd,
    Formula.openRing_existsInd, ih hp]
  | forallRing _ _ _ | existsRing _ _ _ => simp [Formula.openRing_forallRing,
    Formula.openRing_existsRing, Formula.isPureIndex_forallRing,
    Formula.isPureIndex_existsRing] at hp

/-- Case 2 (`t.isPureIndex = false`): every `q_t ∈ transFormula α (χ.openRing k t)` is the
evaluation `P.eval (transRingTerm α t)` of a univariate polynomial `P : (MvPolynomial ℕ R)[X]` of
`natDegree ≤ χ.bvarDeg k` whose specialization at every `C a` (`a : R`) lies in
`transFormula (α.updateRing y' a) (χ.openRing k (.fvar y'))`. -/
private theorem exists_univariate_poly_of_not_pure {R : Type*} [CommRing R]
    {t : RingTerm R} (ht : t.IsLC) (ht_np : t.isPureIndex = false) :
    ∀ (n : ℕ) (χ : Formula R) (k : ℕ), χ.logicalSize = n →
      χ.IsLCOnlyRingBVar 0 0 k → χ.IsIndPC →
      ∀ (α : Assignment R) {q_t : MvPolynomial ℕ R} (_hq : q_t ∈ transFormula α (χ.openRing k t)),
        ∃ P : Polynomial (MvPolynomial ℕ R),
          P.natDegree ≤ χ.bvarDeg k ∧
          P.eval (transRingTerm α t) = q_t ∧
          ∀ (a : R) {y' : ℕ}, y' ∉ χ.freeRingVars →
            P.eval (MvPolynomial.C a) ∈
              transFormula (α.updateRing y' a) (χ.openRing k (.fvar y')) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro χ k hsz hχ_lc hχ_ind α q_t hq
    by_cases hp_t : (χ.openRing k t).isPureIndex = true
    · refine ⟨Polynomial.C q_t, by simp, Polynomial.eval_C, fun a y' hy' ↦ ?_⟩
      rw [Polynomial.eval_C]
      have hp_y : (χ.openRing k (.fvar y')).isPureIndex = true := by
        rwa [← isPureIndex_openRing_eq_of_not_pure ht_np χ k y']
      have hself_t := openRing_eq_self_of_openRing_fvar_isPureIndex hp_y t
      have hself_y := openRing_eq_self_of_openRing_fvar_isPureIndex hp_y (.fvar y')
      rw [hself_y, transFormula_updateRing_of_not_free α hy' a, ← hself_t]
      exact hq
    · cases χ with
      | eqInd _ _ => simp [Formula.openRing_eqInd, Formula.isPureIndex_eqInd] at hp_t
      | eqRing t₁ t₂ =>
        rw [Formula.openRing_eqRing, transFormula_eqRing_of_not_isPureIndex α hp_t,
          Set.mem_singleton_iff] at hq
        let P := polyRingTermAt α [] k t₁ - polyRingTermAt α [] k t₂
        refine ⟨P, ?_, ?_, fun a y' hy' ↦ ?_⟩
        · dsimp only [Formula.bvarDeg_eqRing]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le_max (polyRingTermAt_natDegree_le α [] k t₁)
              (polyRingTermAt_natDegree_le α [] k t₂))
        · simp only [P, Polynomial.eval_sub, eval_polyRingTermAt_eq_openRing α ht [] hχ_lc.1,
          eval_polyRingTermAt_eq_openRing α ht [] hχ_lc.2]
          exact hq.symm
        · have hp_y : ¬ ((Formula.eqRing t₁ t₂).openRing k (.fvar y')).isPureIndex = true := by
            rwa [← isPureIndex_openRing_eq_of_not_pure ht_np _ k y']
          rw [Formula.openRing_eqRing, transFormula_eqRing_of_not_isPureIndex _ hp_y,
            Set.mem_singleton_iff]
          simp only [P, Polynomial.eval_sub,
            eval_polyRingTermAt_C_eq_update α a [] hχ_lc.1
              (fun h ↦ hy' (Finset.mem_union_left _ h)),
            eval_polyRingTermAt_C_eq_update α a [] hχ_lc.2
              (fun h ↦ hy' (Finset.mem_union_right _ h))]
          rfl
      | not _ =>
        simp only [Formula.openRing_not, Formula.isPureIndex_not] at hp_t
        exact False.elim (hp_t (Formula.isPureIndex_of_not_isIndPC (hχ_ind.openRing k t)))
      | existsInd _ _ =>
        simp only [Formula.openRing_existsInd, Formula.isPureIndex_existsInd] at hp_t
        exact False.elim (hp_t (Formula.isPureIndex_of_existsInd_isIndPC (hχ_ind.openRing k t)))
      | existsRing _ _ =>
        exact False.elim (Formula.false_of_existsRing_isIndPC hχ_ind)
      | or ψ₁ ψ₂ =>
        rw [Formula.openRing_or, transFormula_or] at hq
        obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or hχ_ind
        obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
        obtain ⟨P₁, hd₁, hev₁, hmem₁⟩ := ih ψ₁.logicalSize
          (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₁ k rfl hχ_lc.1 h₁ α hq₁
        obtain ⟨P₂, hd₂, hev₂, hmem₂⟩ := ih ψ₂.logicalSize
          (by rw [← hsz]; simp [Formula.logicalSize_or]) ψ₂ k rfl hχ_lc.2 h₂ α hq₂
        refine ⟨P₁ * P₂, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd₁ hd₂),
          by rw [Polynomial.eval_mul, hev₁, hev₂], fun a y' hy' ↦ ?_⟩
        rw [Formula.openRing_or, transFormula_or, Polynomial.eval_mul]
        exact ⟨_, hmem₁ a fun h ↦ hy' (Finset.mem_union_left _ h),
          _, hmem₂ a fun h ↦ hy' (Finset.mem_union_right _ h), rfl⟩
      | and ψ₁ ψ₂ =>
        rw [Formula.openRing_and, transFormula_and_of_not_isPureIndex α hp_t] at hq
        obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_and hχ_ind
        rcases hq with hq₁ | hq₂
        · obtain ⟨P₁, hd₁, hev₁, hmem₁⟩ := ih ψ₁.logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₁ k rfl hχ_lc.1 h₁ α hq₁
          refine ⟨P₁, hd₁.trans (le_max_left _ _), hev₁, fun a y' hy' ↦ ?_⟩
          have hp_y : ¬ ((ψ₁.and ψ₂).openRing k (.fvar y')).isPureIndex = true := by
            rwa [← isPureIndex_openRing_eq_of_not_pure ht_np _ k y']
          rw [Formula.openRing_and, transFormula_and_of_not_isPureIndex _ hp_y]
          exact Or.inl (hmem₁ a fun h ↦ hy' (Finset.mem_union_left _ h))
        · obtain ⟨P₂, hd₂, hev₂, hmem₂⟩ := ih ψ₂.logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_and]) ψ₂ k rfl hχ_lc.2 h₂ α hq₂
          refine ⟨P₂, hd₂.trans (le_max_right _ _), hev₂, fun a y' hy' ↦ ?_⟩
          have hp_y : ¬ ((ψ₁.and ψ₂).openRing k (.fvar y')).isPureIndex = true := by
            rwa [← isPureIndex_openRing_eq_of_not_pure ht_np _ k y']
          rw [Formula.openRing_and, transFormula_and_of_not_isPureIndex _ hp_y]
          exact Or.inr (hmem₂ a fun h ↦ hy' (Finset.mem_union_right _ h))
      | forallInd v θ =>
        have hθ_ind := Formula.isIndPC_of_forallInd hχ_ind
        let s_fv := (θ.openRing k t).freeIndVars ∪ θ.freeIndVars ∪ t.freeIndVars
        let i₀ := freshVarOfFinset s_fv
        have hi₀_mem := freshVarOfFinset_notMem s_fv
        have hi₀_θt : i₀ ∉ (θ.openRing k t).freeIndVars := fun h ↦
          hi₀_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hi₀_θ : i₀ ∉ θ.freeIndVars := fun h ↦
          hi₀_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hi₀_t : i₀ ∉ t.freeIndVars := fun h ↦
          hi₀_mem (Finset.mem_union_right _ h)
        have hq' : q_t ∈ ⋃ m : ℕ,
            transFormula (α.updateInd i₀ m) ((θ.openRing k t).openInd 0 (.fvar i₀)) := by
          rwa [Formula.openRing_forallInd, transFormula_forallInd α v hi₀_θt hp_t] at hq
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hq'
        rw [openInd_comm_openRing_of_isLC ht θ 0 k (.fvar i₀)] at hm
        obtain ⟨P, hd, hev, hmem⟩ := ih (θ.openInd 0 (.fvar i₀)).logicalSize
          (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ k rfl
          (Formula.openInd_onlyRingBVar hχ_lc i₀) (hθ_ind.openInd 0 (.fvar i₀))
          (α.updateInd i₀ m) hm
        rw [θ.bvarDeg_openInd 0 k (.fvar i₀)] at hd
        rw [transRingTerm_updateInd_of_not_free α hi₀_t m] at hev
        refine ⟨P, hd, hev, fun a y' hy' ↦ ?_⟩
        have hp_y : ¬ ((Formula.forallInd v θ).openRing k (.fvar y')).isPureIndex = true := by
          rwa [← isPureIndex_openRing_eq_of_not_pure ht_np _ k y']
        have hi₀_θy : i₀ ∉ (θ.openRing k (.fvar y')).freeIndVars := by
          rwa [freeIndVars_openRing_fvar_eq']
        have hy'_open : y' ∉ (θ.openInd 0 (.fvar i₀)).freeRingVars := by
          rwa [freeRingVars_openInd_fvar_eq]
        have hm' := hmem a hy'_open
        rw [assignment_updateInd_comm_updateRing,
          ← openInd_comm_openRing_of_isLC (t := .fvar y') trivial θ 0 k (.fvar i₀)] at hm'
        rw [Formula.openRing_forallInd, transFormula_forallInd (α.updateRing y' a) v hi₀_θy hp_y]
        exact Set.mem_iUnion.mpr ⟨m, hm'⟩
      | forallRing z θ =>
        have hθ_ind := Formula.isIndPC_of_forallRing hχ_ind
        let s_rv := (θ.openRing (k + 1) t).freeRingVars ∪ θ.freeRingVars ∪ t.freeRingVars
        let z₀ := freshVarOfFinset s_rv
        have hz₀_mem := freshVarOfFinset_notMem s_rv
        have hz₀_θt : z₀ ∉ (θ.openRing (k + 1) t).freeRingVars := fun h ↦
          hz₀_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hz₀_θ : z₀ ∉ θ.freeRingVars := fun h ↦
          hz₀_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hz₀_t : z₀ ∉ t.freeRingVars := fun h ↦
          hz₀_mem (Finset.mem_union_right _ h)
        have hq' : q_t ∈ ⋃ b : R,
            transFormula (α.updateRing z₀ b) ((θ.openRing (k + 1) t).openRing 0 (.fvar z₀)) := by
          rwa [Formula.openRing_forallRing, transFormula_forallRing α z hz₀_θt] at hq
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hq'
        rw [openRing_comm_of_isLC ht θ (Nat.succ_ne_zero k) (.fvar z₀) trivial] at hb
        obtain ⟨P, hd, hev, hmem⟩ := ih (θ.openRing 0 (.fvar z₀)).logicalSize
          (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ (k + 1) rfl
          (Formula.openRing_zero_onlyRingBVar hχ_lc z₀) (hθ_ind.openRing 0 (.fvar z₀))
          (α.updateRing z₀ b) hb
        rw [θ.bvarDeg_openRing_of_ne (Nat.zero_ne_add_one k) z₀] at hd
        rw [transRingTerm_updateRing_of_not_free α hz₀_t b] at hev
        refine ⟨P, hd, hev, fun a y' hy' ↦ ?_⟩
        let w₀ := freshVarOfFinset ((θ.openRing 0 (.fvar z₀)).freeRingVars ∪ θ.freeRingVars ∪
          {y', z₀})
        have hw₀_mem := freshVarOfFinset_notMem
          ((θ.openRing 0 (.fvar z₀)).freeRingVars ∪ θ.freeRingVars ∪ {y', z₀})
        have hw₀_open : w₀ ∉ (θ.openRing 0 (.fvar z₀)).freeRingVars := fun h ↦
          hw₀_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hw₀_θ : w₀ ∉ θ.freeRingVars := fun h ↦
          hw₀_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hw₀_ne_z₀ : w₀ ≠ z₀ := fun h ↦
          hw₀_mem (Finset.mem_union_right _ (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr h))))
        have hm_w := hmem a hw₀_open
        rw [assignment_updateRing_comm α hw₀_ne_z₀.symm b a,
          ← openRing_comm_of_isLC (t :=
            .fvar w₀) trivial θ (Nat.succ_ne_zero k) (.fvar z₀) trivial] at hm_w
        have hw₀_θz : z₀ ∉ (θ.openRing (k + 1) (.fvar w₀)).freeRingVars := fun h ↦ by
          rcases Finset.mem_union.mp (freeRingVars_openRing_fvar_sub θ (k + 1) w₀ h) with h₁ | h₂
          · exact hz₀_θ h₁
          · exact hw₀_ne_z₀.symm (Finset.mem_singleton.mp h₂)
        have hin_w : P.eval (MvPolynomial.C a) ∈
            transFormula (α.updateRing w₀ a) (.forallRing z (θ.openRing (k + 1) (.fvar w₀))) := by
          rw [transFormula_forallRing (α.updateRing w₀ a) z hw₀_θz]
          exact Set.mem_iUnion.mpr ⟨b, hm_w⟩
        -- Finally rename `w₀` to `y'` in `(.forallRing z θ).openRing k (.fvar w₀)`:
        have hren : transFormula (α.updateRing w₀ a)
              ((Formula.forallRing z θ).openRing k (.fvar w₀)) =
            transFormula (α.updateRing y' a)
              ((Formula.forallRing z θ).openRing k (.fvar y')) := by
          have hsub_eq : (((Formula.forallRing z θ).openRing k (.fvar w₀)).psubst IndTerm.fvar
              (fun v ↦ .fvar (Function.update id w₀ y' v))) =
              (Formula.forallRing z θ).openRing k (.fvar y') := by
            have hfn : (fun v ↦ (.fvar (Function.update id w₀ y' v) : RingTerm R)) =
                Function.update RingTerm.fvar w₀ (.fvar y') := by
              funext v; by_cases hv : v = w₀ <;> simp [hv]
            rw [hfn]
            exact Formula.substRing_openRing_fvar (φ := .forallRing z θ) k hw₀_θ
              (r := .fvar y') trivial
          rw [← hsub_eq, transFormula_psubst_ind_renameRing (α.updateRing y' a)
            (σ_i := IndTerm.fvar) (fun _ ↦ trivial) (Function.update id w₀ y')]
          refine transFormula_congr (fun _ _ ↦ rfl) fun v hv ↦ ?_
          by_cases hvw : v = w₀
          · subst hvw; simp [Assignment.updateRing_eq_mk]
          · have hvy : v ≠ y' := by
              rintro rfl
              rcases Finset.mem_union.mp
                  (freeRingVars_openRing_fvar_sub (.forallRing z θ) k w₀ hv) with h₁ | h₂
              · exact hy' h₁
              · exact hvw (Finset.mem_singleton.mp h₂)
            simp [Assignment.updateRing_eq_mk, Function.update_of_ne hvw, hvy]
        exact hren ▸ hin_w

/-- Univariate Lagrange interpolation identity over `(MvPolynomial ℕ R)[X]` for an infinite field
`R`. -/
private theorem lagrange_eval_eq_sum {R : Type*} [Field R] [Infinite R] (D : ℕ)
    (P : Polynomial (MvPolynomial ℕ R)) (hP : P.natDegree ≤ D) (u : MvPolynomial ℕ R) :
    ∃ (pts : Fin (D + 1) → R) (w : Fin (D + 1) → MvPolynomial ℕ R),
      (∀ r, (w r).totalDegree ≤ D * u.totalDegree) ∧
      P.eval u = ∑ r : Fin (D + 1), w r * P.eval (MvPolynomial.C (pts r)) := by
  classical
  let pts : Fin (D + 1) → R := fun r ↦ Infinite.natEmbedding R r.val
  have hpts_inj : Function.Injective pts :=
    (Infinite.natEmbedding R).injective.comp Fin.val_injective
  let L_R : Fin (D + 1) → Polynomial R := fun r ↦
    ∏ s ∈ Finset.univ.erase r,
      Polynomial.C ((pts r - pts s)⁻¹) * (Polynomial.X - Polynomial.C (pts s))
  have hL_deg : ∀ r, (L_R r).natDegree ≤ D := by
    intro r
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h1 : ∑ s ∈ Finset.univ.erase r,
        (Polynomial.C ((pts r - pts s)⁻¹) * (Polynomial.X - Polynomial.C (pts s))).natDegree ≤
        ∑ _s ∈ Finset.univ.erase r, 1 := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_X_sub_C_le _
    refine h1.trans ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
  have hL_eval : ∀ r s : Fin (D + 1), (L_R r).eval (pts s) = if s = r then 1 else 0 := by
    intro r s
    simp only [L_R, Polynomial.eval_prod]
    by_cases hsr : s = r
    · subst hsr
      rw [ite_eq_left rfl]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : pts s - pts j ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hj).symm (hpts_inj h)
      simp [hne]
    · rw [ite_eq_right hsr]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) ?_
      simp
  let L_A : Fin (D + 1) → Polynomial (MvPolynomial ℕ R) :=
    fun r ↦ (L_R r).map MvPolynomial.C
  let Q : Polynomial (MvPolynomial ℕ R) :=
    ∑ r : Fin (D + 1), Polynomial.C (P.eval (MvPolynomial.C (pts r))) * L_A r
  have hPQ_deg : (P - Q).natDegree ≤ D := by
    refine (Polynomial.natDegree_sub_le P Q).trans (max_le hP ?_)
    refine poly_natDegree_sum_le _ _ D fun r _ ↦ ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_map_le).trans (hL_deg r)
  have hPQ_eval : ∀ s : Fin (D + 1), (P - Q).eval (MvPolynomial.C (pts s)) = 0 := by
    intro s
    dsimp only [Q]
    rw [Polynomial.eval_sub, poly_eval_sum]
    have hLA_ev : ∀ r, (L_A r).eval (MvPolynomial.C (pts s)) =
        if s = r then 1 else 0 := by
      intro r
      have hm := Polynomial.eval_map_apply (p := L_R r) (MvPolynomial.C (σ := ℕ)) (pts s)
      rw [hm, hL_eval r s]
      split_ifs <;> simp
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hLA_ev, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have hPQ_zero : P = Q := by
    by_contra hne_poly
    have hdiff_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne_poly
    let C_pts : Fin (D + 1) ↪ MvPolynomial ℕ R :=
      ⟨fun s ↦ MvPolynomial.C (pts s), fun s₁ s₂ h ↦ by
        have hc := congrArg (MvPolynomial.eval (fun _ : ℕ ↦ (0 : R))) h
        simp only [MvPolynomial.eval_C] at hc
        exact hpts_inj hc⟩
    have hsub_roots : (Finset.univ.map C_pts).val ≤ (P - Q).roots := by
      rw [Finset.val_le_iff_val_subset]
      intro x hx
      rw [← Finset.mem_def, Finset.mem_map] at hx
      obtain ⟨s, _, rfl⟩ := hx
      exact (Polynomial.mem_roots hdiff_ne).mpr (hPQ_eval s)
    have hcard_le := (Multiset.card_le_card hsub_roots).trans (Polynomial.card_roots' (P - Q))
    have hcard_map : (Finset.univ.map C_pts).val.card = D + 1 := by
      change (Finset.univ.map C_pts).card = D + 1
      simp
    omega
  refine ⟨pts, fun r ↦ (L_A r).eval u, ?_, ?_⟩
  · intro r
    dsimp only
    have hLA_deg : (L_A r).natDegree ≤ D := Polynomial.natDegree_map_le.trans (hL_deg r)
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hLA_deg)]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcoeff_C : (L_A r).coeff k = MvPolynomial.C ((L_R r).coeff k) :=
      Polynomial.coeff_map _ _
    rw [hcoeff_C]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow u k).trans (Nat.mul_le_mul_right u.totalDegree hk_le)
  · conv_lhs => rw [hPQ_zero]
    dsimp only [Q]
    rw [poly_eval_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- **Left Ring $\forall$-Introduction Translation (`forallRing_left`)**: over any infinite field
`R`, every polynomial in $\langle \mathrm{body}(t/y) \rangle_\alpha$ is derivable in `PCRad` from
$\langle \forall y\,\mathrm{body} \rangle_\alpha$ within uniform constant degree
`(body.bvarDeg 0) * t.mulDeg + body.eqDeg`. -/
theorem pcradDerivable_openRing_of_forallRing {R : Type*} [Field R] [Infinite R]
    (y : ℕ) {t : RingTerm R} {body : Formula R}
    (ht : t.IsLC) (hb : body.IsLCAt 0 1) (hb_ind : body.IsIndPC)
    (α : Assignment R) :
    let d := body.bvarDeg 0 * t.mulDeg + body.eqDeg
    ∀ q ∈ transFormula α (body.openRing 0 t),
      PCRadDerivable (transFormula α (.forallRing y body)) q d := by
  intro d q hq
  let S := transFormula α (.forallRing y body)
  let y' := body.freshRingVar
  have hy' : y' ∉ body.freeRingVars := body.freshRingVar_notMem
  have hS_eq : S = ⋃ a : R, transFormula (α.updateRing y' a) (body.openRing 0 (.fvar y')) :=
    transFormula_forallRing α y hy'
  have hb_only : body.IsLCOnlyRingBVar 0 0 0 := body.isLCOnlyRingBVar_of_isLCAt_one hb
  cases ht_p : t.isPureIndex with
  | true =>
    rcases pure_ringTerm_openRing_scalar_mul ht ht_p body.logicalSize body 0 rfl hb_only hb_ind
        α hy' hq with rfl | ⟨c, p, hp, rfl⟩
    · exact isAlgProofSys_pcrad.zero S d
    · have hp_S : p ∈ S := by
        rw [hS_eq]
        exact Set.mem_iUnion.mpr ⟨_, hp⟩
      have hp_deg : p.totalDegree ≤ body.eqDeg := by
        have h1 := totalDegree_le_eqDeg_of_mem_transFormula
          (hb_ind.openRing 0 (.fvar y')) _ hp
        exact h1.trans (body.eqDeg_openRing_le 0 (.fvar y') rfl)
      have hp_der : PCRadDerivable S p d :=
        isAlgProofSys_pcrad.ax hp_S (hp_deg.trans (Nat.le_add_left _ _))
      simpa using isAlgProofSys_pcrad.add c 0 hp_der hp_der (by
        simp only [C_0, zero_mul, add_zero]
        exact (totalDegree_mul _ _).trans (by simpa using hp_deg.trans (Nat.le_add_left _ _)))
  | false =>
    obtain ⟨P, hP_deg, hP_ev, hP_mem⟩ := exists_univariate_poly_of_not_pure ht ht_p
      body.logicalSize body 0 rfl hb_only hb_ind α hq
    obtain ⟨pts, w, hw_deg, hsum⟩ := lagrange_eval_eq_sum (body.bvarDeg 0) P hP_deg
      (transRingTerm α t)
    rw [← hP_ev, hsum]
    refine (isAlgProofSys_pcrad.sum_finset Finset.univ
      (fun r ↦ w r * P.eval (MvPolynomial.C (pts r))) ?_ ?_).2
    · intro r _
      have hw_r : (w r).totalDegree ≤ body.bvarDeg 0 * t.mulDeg :=
        (hw_deg r).trans (Nat.mul_le_mul_left _ (totalDegree_transRingTerm_le α t))
      have hp_r : (P.eval (MvPolynomial.C (pts r))).totalDegree ≤ body.eqDeg :=
        (totalDegree_le_eqDeg_of_mem_transFormula (hb_ind.openRing 0 (.fvar y')) _
          (hP_mem (pts r) hy')).trans (body.eqDeg_openRing_le 0 (.fvar y') rfl)
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hw_r hp_r)
    · intro r _
      have hp_mem_S : P.eval (MvPolynomial.C (pts r)) ∈ S := by
        rw [hS_eq]
        exact Set.mem_iUnion.mpr ⟨pts r, hP_mem (pts r) hy'⟩
      have hp_r : (P.eval (MvPolynomial.C (pts r))).totalDegree ≤ body.eqDeg :=
        (totalDegree_le_eqDeg_of_mem_transFormula (hb_ind.openRing 0 (.fvar y')) _
          (hP_mem (pts r) hy')).trans (body.eqDeg_openRing_le 0 (.fvar y') rfl)
      have hw_r : (w r).totalDegree ≤ body.bvarDeg 0 * t.mulDeg :=
        (hw_deg r).trans (Nat.mul_le_mul_left _ (totalDegree_transRingTerm_le α t))
      have hp_der : PCRadDerivable S (P.eval (MvPolynomial.C (pts r))) d :=
        isAlgProofSys_pcrad.ax hp_mem_S (hp_r.trans (Nat.le_add_left _ _))
      exact isAlgProofSys_pcrad.mul_left hp_der hp_r (w r) hw_r le_rfl

end Papers.arxiv_2105_07531
