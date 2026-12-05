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

public import CslibFrontier.Logics.FirstOrder.Raw.Basic

/-!
# Cut-Free Gentzen Sequent Calculus and Completeness for Equality-Free First-Order Logic

This module defines a cut-free G3-style Gentzen sequent calculus `LKDeriv` over
`Cslib.Logic.FO.RawFormula` and proves soundness and Hintikka/Herbrand completeness on `ℕ` for
equality-free formulas (`EqFree`).

## Main definitions

* `Papers.arxiv_2112_14605.EqFree`: equality-free fragment of `Cslib.Logic.FO.RawFormula`.
* `Papers.arxiv_2112_14605.substRaw`, `substVar`: structural and capture-avoiding variable
  substitution.
* `Papers.arxiv_2112_14605.LKDeriv`: cut-free Gentzen sequent derivation.

## Main results

* `Papers.arxiv_2112_14605.LKDeriv.sound`: soundness of `LKDeriv`.
* `Papers.arxiv_2112_14605.lkDeriv_complete_of_eqFree`: completeness of `LKDeriv` for
  equality-free sequents.
-/

public section

namespace Papers.arxiv_2112_14605

open Cslib.Logic.FO

/-! ### Equality-Free Formulas and Capture-Avoiding Variable Substitution -/

/-- Equality-free fragment of `Cslib.Logic.FO.RawFormula`. -/
def EqFree : RawFormula → Prop
  | .falsum => True
  | .equal _ _ => False
  | .rel _ _ => True
  | .imp φ ψ => EqFree φ ∧ EqFree ψ
  | .all _ φ => EqFree φ

theorem eqFree_falsum : EqFree .falsum := by rw [EqFree]; trivial

theorem eqFree_rel (r : ℕ) (args : List ℕ) : EqFree (.rel r args) := by rw [EqFree]; trivial

theorem eqFree_imp {φ ψ : RawFormula} (h₁ : EqFree φ) (h₂ : EqFree ψ) :
    EqFree (.imp φ ψ) := by rw [EqFree]; exact ⟨h₁, h₂⟩

theorem eqFree_all (x : ℕ) {φ : RawFormula} (h : EqFree φ) : EqFree (.all x φ) := by
  rw [EqFree]; exact h

/-- Structural size of a raw formula, invariant under bound-variable renaming. -/
def formulaSize : RawFormula → ℕ
  | .falsum => 1
  | .equal _ _ => 1
  | .rel _ _ => 1
  | .imp φ ψ => formulaSize φ + formulaSize ψ + 1
  | .all _ φ => formulaSize φ + 1

theorem formulaSize_pos (φ : RawFormula) : 0 < formulaSize φ := by
  cases φ <;> simp [formulaSize]

/-- Equation lemma for `formulaSize` on `.imp`. -/
theorem formulaSize_imp (φ ψ : RawFormula) :
    formulaSize (.imp φ ψ) = formulaSize φ + formulaSize ψ + 1 := by
  rw [formulaSize]

/-- Equation lemma for `formulaSize` on `.all`. -/
theorem formulaSize_all (x : ℕ) (φ : RawFormula) :
    formulaSize (.all x φ) = formulaSize φ + 1 := by
  rw [formulaSize]

/-- Strict upper bound on all variable indices occurring in a list of formulas. -/
def maxVarBound (l : List RawFormula) : ℕ :=
  l.foldr (fun φ acc => max φ.varBound acc) 0

theorem maxVarBound_eq_foldr (l : List RawFormula) :
    maxVarBound l = l.foldr (fun φ acc => max φ.varBound acc) 0 := by
  rw [maxVarBound]

theorem varBound_le_maxVarBound {l : List RawFormula} {φ : RawFormula} (h : φ ∈ l) :
    φ.varBound ≤ maxVarBound l := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [maxVarBound, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- Naive structural variable substitution (`x ↦ y`), capture-free when `y` is fresh. -/
def substRaw (x y : ℕ) : RawFormula → RawFormula
  | .falsum => .falsum
  | .equal a b => .equal (if a = x then y else a) (if b = x then y else b)
  | .rel r args => .rel r (args.map fun a => if a = x then y else a)
  | .imp φ ψ => .imp (substRaw x y φ) (substRaw x y ψ)
  | .all z φ => if z = x then .all z φ else .all z (substRaw x y φ)

theorem substRaw_size (x y : ℕ) (φ : RawFormula) :
    formulaSize (substRaw x y φ) = formulaSize φ := by
  induction φ with
  | falsum => rfl
  | equal _ _ => rfl
  | rel _ _ => rfl
  | imp φ ψ ih1 ih2 => simp [substRaw, formulaSize, ih1, ih2]
  | all z φ ih =>
    dsimp only [substRaw]
    split_ifs <;> simp [formulaSize, ih]

theorem eqFree_substRaw (x y : ℕ) {φ : RawFormula} (h : EqFree φ) :
    EqFree (substRaw x y φ) := by
  induction φ with
  | falsum => trivial
  | equal _ _ => exact h
  | rel _ _ => trivial
  | imp φ ψ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | all z φ ih =>
    dsimp only [substRaw]
    split_ifs
    · exact h
    · exact ih h

theorem realize_substRaw_of_varBound_le {M : Type*} {I : ℕ → List M → Prop}
    {x w : ℕ} (φ : RawFormula) (v : ℕ → M) (hw : φ.varBound ≤ w) :
    (substRaw x w φ).Realize I v ↔ φ.Realize I (Function.update v x (v w)) := by
  induction φ generalizing v with
  | falsum => rfl
  | equal a b =>
    simp only [substRaw, RawFormula.realize_equal, Function.update]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb]
  | rel r args =>
    simp only [substRaw, RawFormula.realize_rel, List.map_map]
    have hmap : args.map (v ∘ fun a => if a = x then w else a) =
        args.map (Function.update v x (v w)) := by
      refine List.map_congr_left fun a _ => ?_
      by_cases ha : a = x <;> simp [Function.update, ha]
    rw [hmap]
  | imp φ ψ ih1 ih2 =>
    simp only [RawFormula.varBound, max_le_iff] at hw
    simp only [substRaw, RawFormula.realize_imp, ih1 v hw.1, ih2 v hw.2]
  | all z φ ih =>
    simp only [RawFormula.varBound, max_le_iff] at hw
    have hzw : z ≠ w := by omega
    dsimp only [substRaw]
    split_ifs with hzx
    · subst hzx
      simp only [RawFormula.realize_all]
      refine forall_congr' fun m => ?_
      rw [Function.update_idem]
    · simp only [RawFormula.realize_all]
      refine forall_congr' fun m => ?_
      rw [ih (Function.update v z m) hw.2]
      rw [Function.update_of_ne hzw.symm, Function.update_comm (Ne.symm hzx)]

/-- Capture-avoiding substitution of variable `x` by variable `y`. -/
def substVar (x y : ℕ) : RawFormula → RawFormula
  | .falsum => .falsum
  | .equal a b => .equal (if a = x then y else a) (if b = x then y else b)
  | .rel r args => .rel r (args.map fun a => if a = x then y else a)
  | .imp φ ψ => .imp (substVar x y φ) (substVar x y ψ)
  | .all z φ =>
    if z = x then .all z φ
    else if z = y then
      let w := max (max x y + 1) φ.varBound
      .all w (substVar x y (substRaw y w φ))
    else .all z (substVar x y φ)
termination_by φ => formulaSize φ
decreasing_by
  all_goals simp only [formulaSize]
  · omega
  · omega
  · rw [substRaw_size]; omega
  · omega

/-- Equation lemma for `substVar` on `.falsum`. -/
theorem substVar_falsum (x y : ℕ) : substVar x y .falsum = .falsum := by rw [substVar]

/-- Equation lemma for `substVar` on `.equal`. -/
theorem substVar_equal (x y a b : ℕ) :
    substVar x y (.equal a b) = .equal (if a = x then y else a) (if b = x then y else b) := by
  rw [substVar]

/-- Equation lemma for `substVar` on `.rel`. -/
theorem substVar_rel (x y r : ℕ) (args : List ℕ) :
    substVar x y (.rel r args) = .rel r (args.map fun a => if a = x then y else a) := by
  rw [substVar]

/-- Equation lemma for `substVar` on `.imp`. -/
theorem substVar_imp (x y : ℕ) (φ ψ : RawFormula) :
    substVar x y (.imp φ ψ) = .imp (substVar x y φ) (substVar x y ψ) := by
  rw [substVar]

/-- Equation lemma for `substVar` on `.all` when renaming the substituted variable. -/
theorem substVar_all_eq (x y : ℕ) (φ : RawFormula) :
    substVar x y (.all x φ) = .all x φ := by
  rw [substVar]; simp

/-- Equation lemma for `substVar` on `.all` when binder equals target variable `y ≠ x`. -/
theorem substVar_all_rename {x y : ℕ} (hxy : y ≠ x) (φ : RawFormula) :
    substVar x y (.all y φ) =
      .all (max (max x y + 1) φ.varBound)
        (substVar x y (substRaw y (max (max x y + 1) φ.varBound) φ)) := by
  rw [substVar]; simp [hxy]

/-- Equation lemma for `substVar` on `.all` when binder is distinct from both `x` and `y`. -/
theorem substVar_all_ne {x y z : ℕ} (hzx : z ≠ x) (hzy : z ≠ y) (φ : RawFormula) :
    substVar x y (.all z φ) = .all z (substVar x y φ) := by
  rw [substVar]; simp [hzx, hzy]

theorem substVar_size_aux :
    ∀ (k : ℕ) (x y : ℕ) (φ : RawFormula), formulaSize φ ≤ k →
      formulaSize (substVar x y φ) = formulaSize φ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y φ hk
    cases φ with
    | falsum => simp [substVar, formulaSize]
    | equal _ _ => simp [substVar, formulaSize]
    | rel _ _ => simp [substVar, formulaSize]
    | imp φ ψ =>
      simp only [formulaSize] at hk
      simp only [substVar, formulaSize]
      rw [ih (formulaSize φ) (by omega) x y φ le_rfl,
        ih (formulaSize ψ) (by omega) x y ψ le_rfl]
    | all z φ =>
      simp only [formulaSize] at hk
      rw [substVar]
      split_ifs
      · rfl
      · simp only [formulaSize]
        rw [ih (formulaSize φ) (by omega) x y (substRaw y _ φ)
          (by rw [substRaw_size]), substRaw_size]
      · simp only [formulaSize]
        rw [ih (formulaSize φ) (by omega) x y φ le_rfl]

theorem substVar_size (x y : ℕ) (φ : RawFormula) :
    formulaSize (substVar x y φ) = formulaSize φ :=
  substVar_size_aux (formulaSize φ) x y φ le_rfl

theorem substVar_eq_substRaw_of_varBound_le (z w : ℕ) :
    ∀ φ : RawFormula, φ.varBound ≤ w → substVar z w φ = substRaw z w φ
  | .falsum, _ => by simp [substVar, substRaw]
  | .equal _ _, _ => by simp [substVar, substRaw]
  | .rel _ _, _ => by simp [substVar, substRaw]
  | .imp φ ψ, h => by
    simp only [RawFormula.varBound, max_le_iff] at h
    rw [substVar, substRaw, substVar_eq_substRaw_of_varBound_le z w φ h.1,
      substVar_eq_substRaw_of_varBound_le z w ψ h.2]
  | .all u φ, h => by
    simp only [RawFormula.varBound, max_le_iff] at h
    have huw : u ≠ w := by omega
    by_cases huz : u = z
    · subst huz
      simp [substVar, substRaw]
    · simp [substVar, substRaw, huz, huw, substVar_eq_substRaw_of_varBound_le z w φ h.2]

theorem eqFree_substVar_aux :
    ∀ (k : ℕ) (x y : ℕ) (φ : RawFormula), formulaSize φ ≤ k →
      EqFree φ → EqFree (substVar x y φ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y φ hk hEq
    cases φ with
    | falsum => simp [substVar, EqFree]
    | equal _ _ => exact False.elim hEq
    | rel _ _ => simp [substVar, EqFree]
    | imp φ ψ =>
      simp only [formulaSize] at hk
      simp only [substVar, EqFree]
      exact ⟨ih (formulaSize φ) (by omega) x y φ le_rfl hEq.1,
        ih (formulaSize ψ) (by omega) x y ψ le_rfl hEq.2⟩
    | all z φ =>
      simp only [formulaSize] at hk
      rw [substVar]
      split_ifs
      · exact hEq
      · exact ih (formulaSize φ) (by omega) x y (substRaw y _ φ)
          (by rw [substRaw_size]) (eqFree_substRaw _ _ hEq)
      · exact ih (formulaSize φ) (by omega) x y φ le_rfl hEq

theorem eqFree_substVar (x y : ℕ) {φ : RawFormula} (hEq : EqFree φ) :
    EqFree (substVar x y φ) :=
  eqFree_substVar_aux (formulaSize φ) x y φ le_rfl hEq

theorem realize_substVar_aux {M : Type*} {I : ℕ → List M → Prop} :
    ∀ (k : ℕ) (x y : ℕ) (φ : RawFormula) (v : ℕ → M), formulaSize φ ≤ k →
      ((substVar x y φ).Realize I v ↔ φ.Realize I (Function.update v x (v y))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y φ v hk
    cases φ with
    | falsum => simp [substVar]
    | equal a b =>
      simp only [substVar, RawFormula.realize_equal, Function.update]
      by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb]
    | rel r args =>
      simp only [substVar, RawFormula.realize_rel, List.map_map]
      have hmap : args.map (v ∘ fun a => if a = x then y else a) =
          args.map (Function.update v x (v y)) := by
        refine List.map_congr_left fun a _ => ?_
        by_cases ha : a = x <;> simp [Function.update, ha]
      rw [hmap]
    | imp φ ψ =>
      simp only [formulaSize] at hk
      simp only [substVar, RawFormula.realize_imp,
        ih (formulaSize φ) (by omega) x y φ v le_rfl,
        ih (formulaSize ψ) (by omega) x y ψ v le_rfl]
    | all z φ =>
      simp only [formulaSize] at hk
      rw [substVar]
      split_ifs with hzx hzy
      · subst hzx
        simp only [RawFormula.realize_all]
        exact forall_congr' fun m => by rw [Function.update_idem]
      · subst hzy
        let w := max (max x z + 1) φ.varBound
        have hwφ : φ.varBound ≤ w := le_max_right _ _
        have hwx : w ≠ x := by omega
        have hwz : w ≠ z := by omega
        simp only [RawFormula.realize_all]
        refine forall_congr' fun m => ?_
        rw [ih (formulaSize φ) (by omega) x z (substRaw z w φ) (Function.update v w m)
          (by rw [substRaw_size])]
        rw [realize_substRaw_of_varBound_le φ _ hwφ]
        rw [Function.update_of_ne hwz.symm]
        rw [Function.update_of_ne hwx, Function.update_self]
        refine RawFormula.realize_congr_var φ fun u hu => ?_
        have huw : u ≠ w := by omega
        by_cases huz : u = z
        · subst huz; simp [Function.update]
        · by_cases hux : u = x
          · subst hux; simp [Function.update, huz]
          · simp [Function.update, huz, hux, huw]
      · simp only [RawFormula.realize_all]
        refine forall_congr' fun m => ?_
        rw [ih (formulaSize φ) (by omega) x y φ (Function.update v z m) le_rfl]
        rw [Function.update_of_ne (Ne.symm hzy), Function.update_comm (Ne.symm hzx)]

theorem realize_substVar {M : Type*} {I : ℕ → List M → Prop}
    (x y : ℕ) (φ : RawFormula) (v : ℕ → M) :
    (substVar x y φ).Realize I v ↔ φ.Realize I (Function.update v x (v y)) :=
  realize_substVar_aux (formulaSize φ) x y φ v le_rfl

/-! ### Cut-Free Gentzen Sequent Calculus `LKDeriv` -/

/-- Cut-free G3-style Gentzen sequent derivation of `Γ ⊢ Δ`. Appending new active formulas to the
right end preserves existing list indices under Hintikka expansion. -/
inductive LKDeriv : List RawFormula → List RawFormula → Type
  | ax {Γ Δ} (φ : RawFormula) : φ ∈ Γ → φ ∈ Δ → LKDeriv Γ Δ
  | falsumL {Γ Δ} : .falsum ∈ Γ → LKDeriv Γ Δ
  | impL {Γ Δ} (φ ψ : RawFormula) :
      .imp φ ψ ∈ Γ → LKDeriv Γ (Δ ++ [φ]) → LKDeriv (Γ ++ [ψ]) Δ → LKDeriv Γ Δ
  | impR {Γ Δ} (φ ψ : RawFormula) :
      .imp φ ψ ∈ Δ → LKDeriv (Γ ++ [φ]) (Δ ++ [ψ]) → LKDeriv Γ Δ
  | allL {Γ Δ} (x t : ℕ) (φ : RawFormula) :
      .all x φ ∈ Γ → LKDeriv (Γ ++ [substVar x t φ]) Δ → LKDeriv Γ Δ
  | allR {Γ Δ} (x z : ℕ) (φ : RawFormula) :
      .all x φ ∈ Δ → maxVarBound (Γ ++ Δ) ≤ z →
      LKDeriv Γ (Δ ++ [substVar x z φ]) → LKDeriv Γ Δ

/-- Soundness of `LKDeriv` in every first-order interpretation and variable assignment. -/
theorem LKDeriv.sound {Γ Δ : List RawFormula} (d : LKDeriv Γ Δ) {M : Type*}
    (I : ℕ → List M → Prop) (v : ℕ → M) (hΓ : ∀ φ ∈ Γ, φ.Realize I v) :
    ∃ ψ ∈ Δ, ψ.Realize I v := by
  induction d generalizing v with
  | ax φ hL hR => exact ⟨φ, hR, hΓ φ hL⟩
  | falsumL hL => exact False.elim (hΓ .falsum hL)
  | impL φ ψ hmem _ _ ih1 ih2 =>
    obtain ⟨χ, hχ, hreal⟩ := ih1 v hΓ
    simp only [List.mem_append, List.mem_singleton] at hχ
    rcases hχ with hχΔ | hχeq
    · exact ⟨χ, hχΔ, hreal⟩
    · rw [hχeq] at hreal
      have hψ : ψ.Realize I v := (hΓ (.imp φ ψ) hmem) hreal
      refine ih2 v fun α hα => ?_
      simp only [List.mem_append, List.mem_singleton] at hα
      rcases hα with hαΓ | hαeq
      · exact hΓ α hαΓ
      · exact hαeq ▸ hψ
  | impR φ ψ hmem _ ih =>
    by_cases hφ : φ.Realize I v
    · have hΓ' : ∀ α ∈ _ ++ [φ], α.Realize I v := fun α hα => by
        simp only [List.mem_append, List.mem_singleton] at hα
        rcases hα with hαΓ | hαeq
        · exact hΓ α hαΓ
        · exact hαeq ▸ hφ
      obtain ⟨χ, hχ, hreal⟩ := ih v hΓ'
      simp only [List.mem_append, List.mem_singleton] at hχ
      rcases hχ with hχΔ | hχeq
      · exact ⟨χ, hχΔ, hreal⟩
      · exact ⟨.imp φ ψ, hmem, fun _ => hχeq ▸ hreal⟩
    · exact ⟨.imp φ ψ, hmem, fun h => False.elim (hφ h)⟩
  | allL x t φ hmem _ ih =>
    have hall : ∀ m : M, φ.Realize I (Function.update v x m) := hΓ (.all x φ) hmem
    have hsub : (substVar x t φ).Realize I v := (realize_substVar x t φ v).mpr (hall (v t))
    refine ih v fun α hα => ?_
    simp only [List.mem_append, List.mem_singleton] at hα
    rcases hα with hαΓ | hαeq
    · exact hΓ α hαΓ
    · exact hαeq ▸ hsub
  | allR x z φ hmem hz _ ih =>
    rename_i Γ Δ _
    by_contra hnone
    push Not at hnone
    have hnot_all : ¬ (RawFormula.all x φ).Realize I v := hnone (.all x φ) hmem
    simp only [RawFormula.realize_all] at hnot_all
    push Not at hnot_all
    obtain ⟨m, hm⟩ := hnot_all
    let v' := Function.update v z m
    have hΓ' : ∀ α ∈ Γ, α.Realize I v' := fun α hα => by
      have hbd : α.varBound ≤ z :=
        le_trans (varBound_le_maxVarBound (List.mem_append_left Δ hα)) hz
      exact (RawFormula.realize_congr_var α fun u hu =>
        Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hu hbd)) m v).mpr (hΓ α hα)
    obtain ⟨χ, hχ, hreal⟩ := ih v' hΓ'
    simp only [List.mem_append, List.mem_singleton] at hχ
    rcases hχ with hχΔ | hχeq
    · have hbd : χ.varBound ≤ z :=
        le_trans (varBound_le_maxVarBound (List.mem_append_right Γ hχΔ)) hz
      have hχv : χ.Realize I v := (RawFormula.realize_congr_var χ fun u hu =>
        Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hu hbd)) m v).mp hreal
      exact hnone χ hχΔ hχv
    · rw [hχeq, realize_substVar] at hreal
      have hzm : v' z = m := Function.update_self z m v
      rw [hzm] at hreal
      have hallbd : (RawFormula.all x φ).varBound ≤ z :=
        le_trans (varBound_le_maxVarBound (List.mem_append_right Γ hmem)) hz
      have hφbd : φ.varBound ≤ z := le_trans (le_max_right _ _) hallbd
      have hreal' : φ.Realize I (Function.update v x m) :=
        (RawFormula.realize_congr_var φ fun u hu => by
          by_cases hux : u = x
          · subst hux; simp [Function.update]
          · simp [v', Function.update, hux, ne_of_lt (lt_of_lt_of_le hu hφbd)]).mp hreal
      exact hm hreal'

/-! ### Hintikka/Herbrand Completeness on `ℕ` for Equality-Free Sequents -/

private noncomputable def hintikkaStep (s : List RawFormula × List RawFormula) (n : ℕ) :
    List RawFormula × List RawFormula :=
  let p := n.unpair
  let side := p.1 % 2
  let idx := (p.1 / 2).unpair.1
  let term := p.2
  if side = 0 then
    match s.1[idx]? with
    | some (.imp φ ψ) =>
      @ite _ (¬ Nonempty (LKDeriv s.1 (s.2 ++ [φ]))) (Classical.propDecidable _)
        (s.1, s.2 ++ [φ]) (s.1 ++ [ψ], s.2)
    | some (.all x φ) => (s.1 ++ [substVar x term φ], s.2)
    | _ => s
  else
    match s.2[idx]? with
    | some (.imp φ ψ) => (s.1 ++ [φ], s.2 ++ [ψ])
    | some (.all x φ) => (s.1, s.2 ++ [substVar x (maxVarBound (s.1 ++ s.2)) φ])
    | _ => s

private noncomputable def hintikkaPath (Γ₀ Δ₀ : List RawFormula) :
    ℕ → List RawFormula × List RawFormula
  | 0 => (Γ₀, Δ₀)
  | n + 1 => hintikkaStep (hintikkaPath Γ₀ Δ₀ n) n

private theorem hintikkaStep_prefix (s : List RawFormula × List RawFormula) (n : ℕ) :
    s.1 <+: (hintikkaStep s n).1 ∧ s.2 <+: (hintikkaStep s n).2 := by
  dsimp only [hintikkaStep]
  split_ifs
  · rcases h : s.1[(n.unpair.1 / 2).unpair.1]? with _ | χ
    · exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    · cases χ with
      | falsum | equal _ _ | rel _ _ => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
      | imp φ ψ =>
        dsimp only
        split_ifs
        · exact ⟨List.prefix_append _ _, List.prefix_rfl⟩
        · exact ⟨List.prefix_rfl, List.prefix_append _ _⟩
      | all x φ => exact ⟨List.prefix_append _ _, List.prefix_rfl⟩
  · rcases h : s.2[(n.unpair.1 / 2).unpair.1]? with _ | χ
    · exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    · cases χ with
      | falsum | equal _ _ | rel _ _ => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
      | imp φ ψ => exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩
      | all x φ => exact ⟨List.prefix_rfl, List.prefix_append _ _⟩

private theorem hintikkaPath_mono {Γ₀ Δ₀ : List RawFormula} {m n : ℕ} (h : m ≤ n) :
    (hintikkaPath Γ₀ Δ₀ m).1 <+: (hintikkaPath Γ₀ Δ₀ n).1 ∧
      (hintikkaPath Γ₀ Δ₀ m).2 <+: (hintikkaPath Γ₀ Δ₀ n).2 := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · have hmn := ih (Nat.lt_succ_iff.mp hlt)
      have hs := hintikkaStep_prefix (hintikkaPath Γ₀ Δ₀ n) n
      exact ⟨hmn.1.trans hs.1, hmn.2.trans hs.2⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl⟩

private theorem hintikkaPath_unprovable {Γ₀ Δ₀ : List RawFormula}
    (hnop : ¬ Nonempty (LKDeriv Γ₀ Δ₀)) (n : ℕ) :
    ¬ Nonempty (LKDeriv (hintikkaPath Γ₀ Δ₀ n).1 (hintikkaPath Γ₀ Δ₀ n).2) := by
  induction n with
  | zero => exact hnop
  | succ n ih =>
    dsimp only [hintikkaPath, hintikkaStep]
    split_ifs
    · rcases h : (hintikkaPath Γ₀ Δ₀ n).1[(n.unpair.1 / 2).unpair.1]? with _ | χ
      · exact ih
      · cases χ with
        | falsum | equal _ _ | rel _ _ => exact ih
        | imp φ ψ =>
          dsimp only
          by_cases h1 : Nonempty (LKDeriv (hintikkaPath Γ₀ Δ₀ n).1
              ((hintikkaPath Γ₀ Δ₀ n).2 ++ [φ]))
          · split_ifs
            intro ⟨d2⟩
            obtain ⟨d1⟩ := h1
            exact ih ⟨LKDeriv.impL φ ψ (List.mem_of_getElem? h) d1 d2⟩
          · split_ifs
            exact h1
        | all x φ =>
          intro ⟨d⟩
          exact ih ⟨LKDeriv.allL x n.unpair.2 φ (List.mem_of_getElem? h) d⟩
    · rcases h : (hintikkaPath Γ₀ Δ₀ n).2[(n.unpair.1 / 2).unpair.1]? with _ | χ
      · exact ih
      · cases χ with
        | falsum | equal _ _ | rel _ _ => exact ih
        | imp φ ψ =>
          intro ⟨d⟩
          exact ih ⟨LKDeriv.impR φ ψ (List.mem_of_getElem? h) d⟩
        | all x φ =>
          intro ⟨d⟩
          exact ih ⟨LKDeriv.allR x _ φ (List.mem_of_getElem? h) le_rfl d⟩

private theorem schedule_visit (m side idx term : ℕ) (hside : side < 2) :
    ∃ n ≥ m, n.unpair.1 % 2 = side ∧ (n.unpair.1 / 2).unpair.1 = idx ∧ n.unpair.2 = term := by
  let q := Nat.pair idx m
  let fst := 2 * q + side
  let n := Nat.pair fst term
  have hmod : (2 * q + side) % 2 = side := by omega
  have hdiv : (2 * q + side) / 2 = q := by omega
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Nat.right_le_pair idx m) (le_trans (by omega) (Nat.left_le_pair fst term))
  · simp [n, fst, Nat.unpair_pair, hmod]
  · simp [n, fst, q, Nat.unpair_pair, hdiv]
  · simp [n, Nat.unpair_pair]

private theorem hintikkaPath_truth {Γ₀ Δ₀ : List RawFormula}
    (hnop : ¬ Nonempty (LKDeriv Γ₀ Δ₀)) :
    let I : ℕ → List ℕ → Prop := fun r args => ∃ n, RawFormula.rel r args ∈ (hintikkaPath Γ₀ Δ₀ n).1
    ∀ (k : ℕ) (φ : RawFormula), formulaSize φ ≤ k → EqFree φ →
      ((∃ n, φ ∈ (hintikkaPath Γ₀ Δ₀ n).1) → φ.Realize I id) ∧
      ((∃ n, φ ∈ (hintikkaPath Γ₀ Δ₀ n).2) → ¬ φ.Realize I id) := by
  classical
  intro I k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro φ hk hEq
    cases φ with
    | falsum =>
      constructor
      · rintro ⟨n, hn⟩
        exact False.elim (hintikkaPath_unprovable hnop n ⟨LKDeriv.falsumL hn⟩)
      · intro _ h
        exact h
    | equal _ _ => exact False.elim hEq
    | rel r args =>
      simp only [RawFormula.realize_rel, List.map_id]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩ ⟨m, hm⟩
        have h1 := (hintikkaPath_mono (le_max_left m n)).1.subset hm
        have h2 := (hintikkaPath_mono (le_max_right m n)).2.subset hn
        exact hintikkaPath_unprovable hnop (max m n) ⟨LKDeriv.ax (.rel r args) h1 h2⟩
    | imp φ ψ =>
      simp only [formulaSize] at hk
      have hihφ := ih (formulaSize φ) (by omega) φ le_rfl hEq.1
      have hihψ := ih (formulaSize ψ) (by omega) ψ le_rfl hEq.2
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨idx, hidx_lt, hidx⟩ := List.getElem_of_mem hm
        obtain ⟨n, hmn, hs, hi, _⟩ := schedule_visit m 0 idx 0 (by omega)
        obtain ⟨rest, hrest⟩ := (hintikkaPath_mono hmn).1
        have hmemn : (hintikkaPath Γ₀ Δ₀ n).1[idx]? = some (.imp φ ψ) := by
          rw [← hrest, List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt, hidx]
        intro hφ
        by_cases hcond : Nonempty (LKDeriv (hintikkaPath Γ₀ Δ₀ n).1
            ((hintikkaPath Γ₀ Δ₀ n).2 ++ [φ]))
        · have hψΓ : ψ ∈ (hintikkaPath Γ₀ Δ₀ (n + 1)).1 := by
            dsimp only [hintikkaPath, hintikkaStep]
            split_ifs
            rw [hi, hmemn]
            dsimp only
            split_ifs
            exact List.mem_append_right _ (List.mem_singleton_self _)
          exact hihψ.1 ⟨n + 1, hψΓ⟩
        · have hφΔ : φ ∈ (hintikkaPath Γ₀ Δ₀ (n + 1)).2 := by
            dsimp only [hintikkaPath, hintikkaStep]
            split_ifs
            rw [hi, hmemn]
            dsimp only
            split_ifs
            exact List.mem_append_right _ (List.mem_singleton_self _)
          exact False.elim (hihφ.2 ⟨n + 1, hφΔ⟩ hφ)
      · rintro ⟨m, hm⟩
        obtain ⟨idx, hidx_lt, hidx⟩ := List.getElem_of_mem hm
        obtain ⟨n, hmn, hs, hi, _⟩ := schedule_visit m 1 idx 0 (by omega)
        obtain ⟨rest, hrest⟩ := (hintikkaPath_mono hmn).2
        have hmemn : (hintikkaPath Γ₀ Δ₀ n).2[idx]? = some (.imp φ ψ) := by
          rw [← hrest, List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt, hidx]
        have hstep : hintikkaPath Γ₀ Δ₀ (n + 1) =
            ((hintikkaPath Γ₀ Δ₀ n).1 ++ [φ], (hintikkaPath Γ₀ Δ₀ n).2 ++ [ψ]) := by
          dsimp only [hintikkaPath, hintikkaStep]
          split_ifs
          · omega
          · rw [hi, hmemn]
        have hφΓ : φ ∈ (hintikkaPath Γ₀ Δ₀ (n + 1)).1 := by
          rw [hstep]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hψΔ : ψ ∈ (hintikkaPath Γ₀ Δ₀ (n + 1)).2 := by
          rw [hstep]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        intro himp
        exact hihψ.2 ⟨n + 1, hψΔ⟩ (himp (hihφ.1 ⟨n + 1, hφΓ⟩))
    | all x φ =>
      simp only [formulaSize] at hk
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨idx, hidx_lt, hidx⟩ := List.getElem_of_mem hm
        simp only [RawFormula.realize_all]
        intro t
        obtain ⟨n, hmn, hs, hi, ht⟩ := schedule_visit m 0 idx t (by omega)
        obtain ⟨rest, hrest⟩ := (hintikkaPath_mono hmn).1
        have hmemn : (hintikkaPath Γ₀ Δ₀ n).1[idx]? = some (.all x φ) := by
          rw [← hrest, List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt, hidx]
        have hstep : hintikkaPath Γ₀ Δ₀ (n + 1) =
            ((hintikkaPath Γ₀ Δ₀ n).1 ++ [substVar x t φ], (hintikkaPath Γ₀ Δ₀ n).2) := by
          dsimp only [hintikkaPath, hintikkaStep]
          split_ifs
          rw [hi, ht, hmemn]
        have hmem_sub : substVar x t φ ∈ (hintikkaPath Γ₀ Δ₀ (n + 1)).1 := by
          rw [hstep]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hihsub := ih (formulaSize (substVar x t φ)) (by rw [substVar_size]; omega)
          (substVar x t φ) le_rfl (eqFree_substVar x t hEq)
        have hreal := hihsub.1 ⟨n + 1, hmem_sub⟩
        rwa [realize_substVar, id_eq] at hreal
      · rintro ⟨m, hm⟩
        obtain ⟨idx, hidx_lt, hidx⟩ := List.getElem_of_mem hm
        obtain ⟨n, hmn, hs, hi, _⟩ := schedule_visit m 1 idx 0 (by omega)
        obtain ⟨rest, hrest⟩ := (hintikkaPath_mono hmn).2
        have hmemn : (hintikkaPath Γ₀ Δ₀ n).2[idx]? = some (.all x φ) := by
          rw [← hrest, List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt, hidx]
        let z := maxVarBound ((hintikkaPath Γ₀ Δ₀ n).1 ++ (hintikkaPath Γ₀ Δ₀ n).2)
        have hstep : hintikkaPath Γ₀ Δ₀ (n + 1) =
            ((hintikkaPath Γ₀ Δ₀ n).1, (hintikkaPath Γ₀ Δ₀ n).2 ++ [substVar x z φ]) := by
          dsimp only [hintikkaPath, hintikkaStep]
          split_ifs
          · omega
          · rw [hi, hmemn]
        have hmem_sub : substVar x z φ ∈ (hintikkaPath Γ₀ Δ₀ (n + 1)).2 := by
          rw [hstep]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hihsub := ih (formulaSize (substVar x z φ)) (by rw [substVar_size]; omega)
          (substVar x z φ) le_rfl (eqFree_substVar x z hEq)
        have hnotreal := hihsub.2 ⟨n + 1, hmem_sub⟩
        rw [realize_substVar, id_eq] at hnotreal
        simp only [RawFormula.realize_all]
        intro hall
        exact hnotreal (hall z)

/-- **Completeness of Cut-Free `LKDeriv` for Equality-Free Sequents**: if `Γ ⊢ Δ` is equality-free
and semantically valid on `ℕ` (hence over all structures), it has a cut-free `LKDeriv`. -/
theorem lkDeriv_complete_of_eqFree {Γ Δ : List RawFormula}
    (hΓ : ∀ φ ∈ Γ, EqFree φ) (hΔ : ∀ ψ ∈ Δ, EqFree ψ)
    (hSem : ∀ (I : ℕ → List ℕ → Prop) (v : ℕ → ℕ),
      (∀ φ ∈ Γ, φ.Realize I v) → ∃ ψ ∈ Δ, ψ.Realize I v) :
    Nonempty (LKDeriv Γ Δ) := by
  by_contra hnop
  let I : ℕ → List ℕ → Prop := fun r args => ∃ n, RawFormula.rel r args ∈ (hintikkaPath Γ Δ n).1
  have htruth := hintikkaPath_truth hnop
  have hΓsat : ∀ φ ∈ Γ, φ.Realize I id := fun φ hφ =>
    (htruth (formulaSize φ) φ le_rfl (hΓ φ hφ)).1 ⟨0, hφ⟩
  obtain ⟨ψ, hψΔ, hψreal⟩ := hSem I id hΓsat
  exact (htruth (formulaSize ψ) ψ le_rfl (hΔ ψ hψΔ)).2 ⟨0, hψΔ⟩ hψreal

end Papers.arxiv_2112_14605
