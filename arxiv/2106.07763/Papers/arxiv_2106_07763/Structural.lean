module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boisseau, Paweł Sobociński,
   "String Diagrammatic Electrical Circuit Theory", arXiv:2106.07763,
   https://arxiv.org/abs/2106.07763, DOI: https://doi.org/10.4204/EPTCS.372.13. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07763.Circuits

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Structural Invariants (Section 5.1, Appendix A.2)

This module formalizes the global structural invariants from Section 5.1 and Appendix A.2 of
Guillaume Boisseau and Paweł Sobociński, *String Diagrammatic Electrical Circuit Theory*
(`arXiv:2106.07763`, `main.tex:856-894`, `main.tex:1071-1151`):

- **Proposition `prop:relativePotentials`** (`relativity_of_potentials`,
  `relativity_of_potentials_diagram`): shifting every electrical wire potential by the same
  offset `δ` leaves the semantics of any circuit `C : EECirc u v` invariant.
- **Proposition `prop:conservationCurrents`** (`conservation_of_currents`,
  `conservation_of_currents_diagram`): for every circuit `C : EECirc u v`, the sum of currents on
  the input electrical wires equals the sum of currents on the output electrical wires.
-/

namespace Papers.arxiv_2106_07763

public section

section InvariantPrimitives

theorem wireArity_elec : wireArity .elec = 2 := rfl

theorem wireArity_info : wireArity .info = 1 := rfl

/-- Predicate deciding whether coordinate `i : Fin (semObj u)` is the voltage coordinate `φ` of
an electrical wire in `u`. -/
def isVoltageCoord : (u : List WireType) → Fin (semObj u) → Bool
  | [], i => i.elim0
  | .info :: ws, i =>
      if h : i.1 < 1 then false
      else isVoltageCoord ws ⟨i.1 - 1, by
        have := i.2; change i.1 < 1 + semObj ws at this; omega⟩
  | .elec :: ws, i =>
      if h : i.1 < 2 then decide (i.1 = 0)
      else isVoltageCoord ws ⟨i.1 - 2, by
        have := i.2; change i.1 < 2 + semObj ws at this; omega⟩

/-- Predicate deciding whether coordinate `i : Fin (semObj u)` is the current coordinate `i` of
an electrical wire in `u`. -/
def isCurrentCoord : (u : List WireType) → Fin (semObj u) → Bool
  | [], i => i.elim0
  | .info :: ws, i =>
      if h : i.1 < 1 then false
      else isCurrentCoord ws ⟨i.1 - 1, by
        have := i.2; change i.1 < 1 + semObj ws at this; omega⟩
  | .elec :: ws, i =>
      if h : i.1 < 2 then decide (i.1 = 1)
      else isCurrentCoord ws ⟨i.1 - 2, by
        have := i.2; change i.1 < 2 + semObj ws at this; omega⟩

theorem isVoltageCoord_congr {u : List WireType} {i j : Fin (semObj u)} (h : i.1 = j.1) :
    isVoltageCoord u i = isVoltageCoord u j := by
  have : i = j := Fin.ext h
  rw [this]

theorem isCurrentCoord_congr {u : List WireType} {i j : Fin (semObj u)} (h : i.1 = j.1) :
    isCurrentCoord u i = isCurrentCoord u j := by
  have : i = j := Fin.ext h
  rw [this]

theorem isVoltageCoord_and_isCurrentCoord_false (u : List WireType) (i : Fin (semObj u)) :
    ¬ (isVoltageCoord u i = true ∧ isCurrentCoord u i = true) := by
  induction u with
  | nil => exact i.elim0
  | cons w ws ih =>
    cases w with
    | info =>
      dsimp only [isVoltageCoord, isCurrentCoord]
      split_ifs with h
      · simp
      · exact ih _
    | elec =>
      dsimp only [isVoltageCoord, isCurrentCoord]
      split_ifs with h
      · rintro ⟨h0, h1⟩
        simp only [decide_eq_true_eq] at h0 h1
        omega
      · exact ih _

theorem isVoltageCoord_replicate_info (m : ℕ) (i : Fin (semObj (List.replicate m .info))) :
    isVoltageCoord (List.replicate m .info) i = false := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    have hrec : List.replicate (m + 1) WireType.info = WireType.info :: List.replicate m .info :=
      List.replicate_succ
    let i' : Fin (semObj (WireType.info :: List.replicate m .info)) :=
      Fin.cast (congrArg semObj hrec) i
    have hEq : isVoltageCoord (List.replicate (m + 1) .info) i =
        isVoltageCoord (WireType.info :: List.replicate m .info) i' := by
      cases hrec; rfl
    rw [hEq]
    dsimp only [isVoltageCoord]
    split_ifs
    · rfl
    · exact ih _

theorem isCurrentCoord_replicate_info (m : ℕ) (i : Fin (semObj (List.replicate m .info))) :
    isCurrentCoord (List.replicate m .info) i = false := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    have hrec : List.replicate (m + 1) WireType.info = WireType.info :: List.replicate m .info :=
      List.replicate_succ
    let i' : Fin (semObj (WireType.info :: List.replicate m .info)) :=
      Fin.cast (congrArg semObj hrec) i
    have hEq : isCurrentCoord (List.replicate (m + 1) .info) i =
        isCurrentCoord (WireType.info :: List.replicate m .info) i' := by
      cases hrec; rfl
    rw [hEq]
    dsimp only [isCurrentCoord]
    split_ifs
    · rfl
    · exact ih _

theorem isVoltageCoord_append_left (u v : List WireType) (i : Fin (semObj u)) :
    isVoltageCoord (u ++ v) (Fin.cast (semObj_append u v).symm (Fin.castAdd (semObj v) i)) =
      isVoltageCoord u i := by
  induction u with
  | nil => exact i.elim0
  | cons w ws ih =>
    cases w with
    | info =>
      change (if h : i.1 < 1 then false
          else isVoltageCoord (ws ++ v) ⟨i.1 - 1, _⟩) =
        (if h : i.1 < 1 then false else isVoltageCoord ws ⟨i.1 - 1, _⟩)
      split_ifs with h
      · rfl
      · exact (isVoltageCoord_congr (by simp)).trans (ih ⟨i.1 - 1, by
          have := i.2; change i.1 < 1 + semObj ws at this; omega⟩)
    | elec =>
      change (if h : i.1 < 2 then decide (i.1 = 0)
          else isVoltageCoord (ws ++ v) ⟨i.1 - 2, _⟩) =
        (if h : i.1 < 2 then decide (i.1 = 0) else isVoltageCoord ws ⟨i.1 - 2, _⟩)
      split_ifs with h
      · rfl
      · exact (isVoltageCoord_congr (by simp)).trans (ih ⟨i.1 - 2, by
          have := i.2; change i.1 < 2 + semObj ws at this; omega⟩)

theorem isVoltageCoord_append_right (u v : List WireType) (j : Fin (semObj v)) :
    isVoltageCoord (u ++ v) (Fin.cast (semObj_append u v).symm (Fin.natAdd (semObj u) j)) =
      isVoltageCoord v j := by
  induction u with
  | nil => exact isVoltageCoord_congr (by simp)
  | cons w ws ih =>
    cases w with
    | info =>
      have hge : ¬ (semObj (WireType.info :: ws) + j.1 < 1) := by
        change ¬ (1 + semObj ws + j.1 < 1); omega
      change (if h : semObj (WireType.info :: ws) + j.1 < 1 then false
          else isVoltageCoord (ws ++ v) ⟨semObj (WireType.info :: ws) + j.1 - 1, _⟩) = _
      rw [dite_eq_right_of_eq_false (eq_false hge)]
      exact (isVoltageCoord_congr (by
        change 1 + semObj ws + j.1 - 1 = semObj ws + j.1; omega)).trans ih
    | elec =>
      have hge : ¬ (semObj (WireType.elec :: ws) + j.1 < 2) := by
        change ¬ (2 + semObj ws + j.1 < 2); omega
      change (if h : semObj (WireType.elec :: ws) + j.1 < 2 then _
          else isVoltageCoord (ws ++ v) ⟨semObj (WireType.elec :: ws) + j.1 - 2, _⟩) = _
      rw [dite_eq_right_of_eq_false (eq_false hge)]
      exact (isVoltageCoord_congr (by
        change 2 + semObj ws + j.1 - 2 = semObj ws + j.1; omega)).trans ih

theorem isCurrentCoord_append_left (u v : List WireType) (i : Fin (semObj u)) :
    isCurrentCoord (u ++ v) (Fin.cast (semObj_append u v).symm (Fin.castAdd (semObj v) i)) =
      isCurrentCoord u i := by
  induction u with
  | nil => exact i.elim0
  | cons w ws ih =>
    cases w with
    | info =>
      change (if h : i.1 < 1 then false
          else isCurrentCoord (ws ++ v) ⟨i.1 - 1, _⟩) =
        (if h : i.1 < 1 then false else isCurrentCoord ws ⟨i.1 - 1, _⟩)
      split_ifs with h
      · rfl
      · exact (isCurrentCoord_congr (by simp)).trans (ih ⟨i.1 - 1, by
          have := i.2; change i.1 < 1 + semObj ws at this; omega⟩)
    | elec =>
      change (if h : i.1 < 2 then decide (i.1 = 1)
          else isCurrentCoord (ws ++ v) ⟨i.1 - 2, _⟩) =
        (if h : i.1 < 2 then decide (i.1 = 1) else isCurrentCoord ws ⟨i.1 - 2, _⟩)
      split_ifs with h
      · rfl
      · exact (isCurrentCoord_congr (by simp)).trans (ih ⟨i.1 - 2, by
          have := i.2; change i.1 < 2 + semObj ws at this; omega⟩)

theorem isCurrentCoord_append_right (u v : List WireType) (j : Fin (semObj v)) :
    isCurrentCoord (u ++ v) (Fin.cast (semObj_append u v).symm (Fin.natAdd (semObj u) j)) =
      isCurrentCoord v j := by
  induction u with
  | nil => exact isCurrentCoord_congr (by simp)
  | cons w ws ih =>
    cases w with
    | info =>
      have hge : ¬ (semObj (WireType.info :: ws) + j.1 < 1) := by
        change ¬ (1 + semObj ws + j.1 < 1); omega
      change (if h : semObj (WireType.info :: ws) + j.1 < 1 then false
          else isCurrentCoord (ws ++ v) ⟨semObj (WireType.info :: ws) + j.1 - 1, _⟩) = _
      rw [dite_eq_right_of_eq_false (eq_false hge)]
      exact (isCurrentCoord_congr (by
        change 1 + semObj ws + j.1 - 1 = semObj ws + j.1; omega)).trans ih
    | elec =>
      have hge : ¬ (semObj (WireType.elec :: ws) + j.1 < 2) := by
        change ¬ (2 + semObj ws + j.1 < 2); omega
      change (if h : semObj (WireType.elec :: ws) + j.1 < 2 then _
          else isCurrentCoord (ws ++ v) ⟨semObj (WireType.elec :: ws) + j.1 - 2, _⟩) = _
      rw [dite_eq_right_of_eq_false (eq_false hge)]
      exact (isCurrentCoord_congr (by
        change 2 + semObj ws + j.1 - 2 = semObj ws + j.1; omega)).trans ih

/-- Shift the voltage coordinate of every `.elec` wire in `u` by `δ`, leaving currents and
`.info` wires unchanged (`main.tex:865-874`). -/
noncomputable def shiftVolt {u : List WireType} (δ : RatFunc ℝ)
    (x : Fin (semObj u) → RatFunc ℝ) : Fin (semObj u) → RatFunc ℝ :=
  fun i ↦ if isVoltageCoord u i then x i + δ else x i

theorem shiftVolt_nil (δ : RatFunc ℝ) (x : Fin (semObj []) → RatFunc ℝ) :
    shiftVolt δ x = x := by
  ext i; exact i.elim0

theorem shiftVolt_zero {u : List WireType} (x : Fin (semObj u) → RatFunc ℝ) :
    shiftVolt 0 x = x := by
  ext i
  dsimp only [shiftVolt]
  split_ifs <;> simp

theorem shiftVolt_add {u : List WireType} (δ₁ δ₂ : RatFunc ℝ)
    (x : Fin (semObj u) → RatFunc ℝ) :
    shiftVolt δ₁ (shiftVolt δ₂ x) = shiftVolt (δ₁ + δ₂) x := by
  ext i
  dsimp only [shiftVolt]
  split_ifs
  · ring
  · rfl

theorem shiftVolt_elec (δ : RatFunc ℝ) (x : Fin 2 → RatFunc ℝ) :
    shiftVolt (u := [.elec]) δ x = vec2 (x 0 + δ) (x 1) := by
  ext i; fin_cases i <;> rfl

theorem shiftVolt_elec_elec (δ : RatFunc ℝ) (x : Fin 4 → RatFunc ℝ) :
    shiftVolt (u := [.elec, .elec]) δ x = ![x 0 + δ, x 1, x 2 + δ, x 3] := by
  ext i; fin_cases i <;> rfl

theorem shiftVolt_info_elec (δ : RatFunc ℝ) (x : Fin 3 → RatFunc ℝ) :
    shiftVolt (u := [.info, .elec]) δ x = ![x 0, x 1 + δ, x 2] := by
  ext i; fin_cases i <;> rfl

theorem shiftVolt_replicate_info (m : ℕ) (δ : RatFunc ℝ)
    (x : Fin (semObj (List.replicate m .info)) → RatFunc ℝ) :
    shiftVolt δ x = x := by
  ext i
  dsimp only [shiftVolt]
  rw [isVoltageCoord_replicate_info]
  rfl

theorem vecLeft_shiftVolt {u v : List WireType} (δ : RatFunc ℝ)
    (x : Fin (semObj (u ++ v)) → RatFunc ℝ) :
    vecLeft (vecCast (semObj_append u v) (shiftVolt δ x)) =
      shiftVolt δ (vecLeft (vecCast (semObj_append u v) x)) := by
  ext i
  dsimp only [vecLeft_apply, vecCast_apply, shiftVolt]
  rw [isVoltageCoord_append_left]

theorem vecRight_shiftVolt {u v : List WireType} (δ : RatFunc ℝ)
    (x : Fin (semObj (u ++ v)) → RatFunc ℝ) :
    vecRight (vecCast (semObj_append u v) (shiftVolt δ x)) =
      shiftVolt δ (vecRight (vecCast (semObj_append u v) x)) := by
  ext j
  dsimp only [vecRight_apply, vecCast_apply, shiftVolt]
  rw [isVoltageCoord_append_right]

/-- Sum of currents across all `.elec` wires in `u` (`main.tex:881-888`). -/
noncomputable def sumCurrents {u : List WireType} (x : Fin (semObj u) → RatFunc ℝ) : RatFunc ℝ :=
  ∑ i : Fin (semObj u), if isCurrentCoord u i then x i else 0

theorem sumCurrents_nil (x : Fin (semObj []) → RatFunc ℝ) : sumCurrents x = 0 := by
  simp [sumCurrents]

theorem sumCurrents_elec (x : Fin 2 → RatFunc ℝ) :
    sumCurrents (u := [.elec]) x = x 1 := by
  change (∑ i : Fin 2, if isCurrentCoord [.elec] i then x i else 0) = x 1
  rw [Fin.sum_univ_two]
  change (0 : RatFunc ℝ) + x 1 = x 1
  exact zero_add _

theorem sumCurrents_elec_elec (x : Fin 4 → RatFunc ℝ) :
    sumCurrents (u := [.elec, .elec]) x = x 1 + x 3 := by
  change (∑ i : Fin 4, if isCurrentCoord [.elec, .elec] i then x i else 0) = x 1 + x 3
  rw [Fin.sum_univ_four]
  change (0 : RatFunc ℝ) + x 1 + 0 + x 3 = x 1 + x 3
  ring

theorem sumCurrents_info_elec (x : Fin 3 → RatFunc ℝ) :
    sumCurrents (u := [.info, .elec]) x = x 2 := by
  change (∑ i : Fin 3, if isCurrentCoord [.info, .elec] i then x i else 0) = x 2
  rw [Fin.sum_univ_three]
  change (0 : RatFunc ℝ) + 0 + x 2 = x 2
  ring

theorem sumCurrents_replicate_info (m : ℕ)
    (x : Fin (semObj (List.replicate m .info)) → RatFunc ℝ) :
    sumCurrents x = 0 := by
  dsimp only [sumCurrents]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [isCurrentCoord_replicate_info]
  rfl

theorem sumCurrents_append {u v : List WireType} (x : Fin (semObj (u ++ v)) → RatFunc ℝ) :
    sumCurrents x =
      sumCurrents (vecLeft (vecCast (semObj_append u v) x)) +
      sumCurrents (vecRight (vecCast (semObj_append u v) x)) := by
  dsimp only [sumCurrents]
  let e : Fin (semObj u + semObj v) ≃ Fin (semObj (u ++ v)) :=
    finCongr (semObj_append u v).symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (if isCurrentCoord (u ++ v)
        (Fin.cast (semObj_append u v).symm (Fin.castAdd (semObj v) i))
      then x (Fin.cast (semObj_append u v).symm (Fin.castAdd (semObj v) i)) else 0) = _
    rw [isCurrentCoord_append_left]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if isCurrentCoord (u ++ v)
        (Fin.cast (semObj_append u v).symm (Fin.natAdd (semObj u) j))
      then x (Fin.cast (semObj_append u v).symm (Fin.natAdd (semObj u) j)) else 0) = _
    rw [isCurrentCoord_append_right]
    rfl

theorem sumCurrents_shiftVolt {u : List WireType} (δ : RatFunc ℝ)
    (x : Fin (semObj u) → RatFunc ℝ) :
    sumCurrents (shiftVolt δ x) = sumCurrents x := by
  dsimp only [sumCurrents, shiftVolt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hc : isCurrentCoord u i = true
  · have hv : isVoltageCoord u i = false := by
      cases h : isVoltageCoord u i with
      | false => rfl
      | true => exact False.elim (isVoltageCoord_and_isCurrentCoord_false u i ⟨h, hc⟩)
    simp [hc, hv]
  · simp [hc]

end InvariantPrimitives

section StructuralInvariants

/-- Invariant of **Proposition `prop:relativePotentials`** (`main.tex:865-874`): adding the same
voltage offset `δ` to every electrical wire preserves membership in `R`. -/
abbrev RespectsRelativePotentials {u v : List WireType}
    (R : AffRel (RatFunc ℝ) (semObj u) (semObj v)) : Prop :=
  ∀ (δ : RatFunc ℝ) (x : Fin (semObj u) → RatFunc ℝ) (y : Fin (semObj v) → RatFunc ℝ),
    (x, y) ∈ R → (shiftVolt δ x, shiftVolt δ y) ∈ R

/-- Invariant of **Proposition `prop:conservationCurrents`** (`main.tex:881-888`): the sum of
incoming electrical currents equals the sum of outgoing electrical currents. -/
abbrev RespectsConservationCurrents {u v : List WireType}
    (R : AffRel (RatFunc ℝ) (semObj u) (semObj v)) : Prop :=
  ∀ (x : Fin (semObj u) → RatFunc ℝ) (y : Fin (semObj v) → RatFunc ℝ),
    (x, y) ∈ R → sumCurrents x = sumCurrents y

/-- **Proposition `prop:relativePotentials` (Relativity of Potentials; `main.tex:865-879`)**:
every extended electrical circuit constrains only voltage differences — adding the same voltage
offset `δ` to all open electrical wires preserves circuit behavior. -/
theorem relativity_of_potentials {u v : List WireType} (C : EECirc u v) :
    RespectsRelativePotentials C.eval := by
  induction C with
  | id u =>
    intro δ x y h
    rw [mem_eval_circ_id] at h ⊢
    exact congrArg (shiftVolt δ) h
  | comp C₁ C₂ ih₁ ih₂ =>
    intro δ x z h
    rw [mem_eval_circ_comp] at h ⊢
    rcases h with ⟨y, h₁, h₂⟩
    exact ⟨shiftVolt δ y, ih₁ δ x y h₁, ih₂ δ y z h₂⟩
  | tensor C₁ C₂ ih₁ ih₂ =>
    intro δ x y h
    rw [mem_eval_circ_tensor] at h ⊢
    rw [vecLeft_shiftVolt, vecLeft_shiftVolt, vecRight_shiftVolt, vecRight_shiftVolt]
    exact ⟨ih₁ δ _ _ h.1, ih₂ δ _ _ h.2⟩
  | swap u v =>
    intro δ x y h
    rw [mem_eval_circ_swap] at h ⊢
    rw [vecLeft_shiftVolt, vecRight_shiftVolt, vecRight_shiftVolt, vecLeft_shiftVolt, h.1, h.2]
    exact ⟨rfl, rfl⟩
  | ofGAA d =>
    intro δ x y h
    rw [shiftVolt_replicate_info, shiftVolt_replicate_info]
    exact h
  | resistor R =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_elec, mem_eval_resistor]
    rw [mem_eval_resistor] at h
    exact ⟨h.1, by change (y 0 + δ) - (x 0 + δ) = RatFunc.C (R : ℝ) * x 1; rw [← h.2]; ring⟩
  | vsource V =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_elec, mem_eval_vsource]
    rw [mem_eval_vsource] at h
    exact ⟨h.1, by change (y 0 + δ) - (x 0 + δ) = RatFunc.C V; rw [← h.2]; ring⟩
  | csource I =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_elec, mem_eval_csource]
    rw [mem_eval_csource] at h
    exact h
  | inductor L =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_elec, mem_eval_inductor]
    rw [mem_eval_inductor] at h
    exact ⟨h.1, by
      change (y 0 + δ) - (x 0 + δ) = RatFunc.C (L : ℝ) * RatFunc.X * x 1; rw [← h.2]; ring⟩
  | capacitor C =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_elec, mem_eval_capacitor]
    rw [mem_eval_capacitor] at h
    exact ⟨h.1, by
      change x 1 = RatFunc.C (C : ℝ) * RatFunc.X * ((y 0 + δ) - (x 0 + δ))
      have hd : (y 0 + δ) - (x 0 + δ) = y 0 - x 0 := by ring
      rw [hd]; exact h.2⟩
  | junction =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_elec_elec, mem_eval_junction]
    rw [mem_eval_junction] at h
    exact ⟨by change y 0 + δ = x 0 + δ; rw [h.1], by change y 2 + δ = x 0 + δ; rw [h.2.1], h.2.2⟩
  | cojunction =>
    intro δ x y h
    rw [shiftVolt_elec_elec, shiftVolt_elec, mem_eval_cojunction]
    rw [mem_eval_cojunction] at h
    exact ⟨by change x 0 + δ = y 0 + δ; rw [h.1], by change x 2 + δ = y 0 + δ; rw [h.2.1], h.2.2⟩
  | circcounit =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_nil, mem_eval_circcounit]
    rw [mem_eval_circcounit] at h
    exact h
  | circunit =>
    intro δ x y h
    rw [shiftVolt_nil, shiftVolt_elec, mem_eval_circunit]
    rw [mem_eval_circunit] at h
    exact h
  | voltmeter =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_info_elec, mem_eval_voltmeter]
    rw [mem_eval_voltmeter] at h
    exact ⟨h.1, h.2.1, by change y 0 = (y 1 + δ) - (x 0 + δ); rw [h.2.2]; ring⟩
  | ampmeter =>
    intro δ x y h
    rw [shiftVolt_elec, shiftVolt_info_elec, mem_eval_ampmeter]
    rw [mem_eval_ampmeter] at h
    exact ⟨h.1, h.2.1, by change y 1 + δ = x 0 + δ; rw [h.2.2]⟩
  | cvsource =>
    intro δ x y h
    rw [shiftVolt_info_elec, shiftVolt_elec, mem_eval_cvsource]
    rw [mem_eval_cvsource] at h
    exact ⟨h.1, by change (y 0 + δ) - (x 1 + δ) = x 0; rw [← h.2]; ring⟩
  | ccsource =>
    intro δ x y h
    rw [shiftVolt_info_elec, shiftVolt_elec, mem_eval_ccsource]
    rw [mem_eval_ccsource] at h
    exact h
  | genImpedance c =>
    rename_i m n
    intro δ x y h
    rw [mem_eval_genImpedance] at h ⊢
    dsimp only at h ⊢
    have hm2 : semObj (List.replicate m .info ++ [.elec]) = m + 2 := by simp
    have hn2 : semObj (List.replicate n .info ++ [.elec]) = n + 2 := by simp
    have hL_x : vecLeft (m := m) (n := 2) (vecCast hm2 (shiftVolt δ x)) =
        vecLeft (m := m) (n := 2) (vecCast hm2 x) := by
      have h1 := vecLeft_shiftVolt (u := List.replicate m .info) (v := [.elec]) δ x
      rw [shiftVolt_replicate_info] at h1
      ext i
      have hi := congrFun h1 (Fin.cast (semObj_replicate_info m).symm i)
      dsimp only [vecLeft_apply, vecCast_apply] at hi ⊢
      exact (vec_congr (shiftVolt δ x) (by simp)).trans (hi.trans (vec_congr x (by simp)))
    have hL_y : vecLeft (m := n) (n := 2) (vecCast hn2 (shiftVolt δ y)) =
        vecLeft (m := n) (n := 2) (vecCast hn2 y) := by
      have h1 := vecLeft_shiftVolt (u := List.replicate n .info) (v := [.elec]) δ y
      rw [shiftVolt_replicate_info] at h1
      ext i
      have hi := congrFun h1 (Fin.cast (semObj_replicate_info n).symm i)
      dsimp only [vecLeft_apply, vecCast_apply] at hi ⊢
      exact (vec_congr (shiftVolt δ y) (by simp)).trans (hi.trans (vec_congr y (by simp)))
    have hRx := vecRight_shiftVolt (u := List.replicate m .info) (v := [.elec]) δ x
    have hRy := vecRight_shiftVolt (u := List.replicate n .info) (v := [.elec]) δ y
    rw [shiftVolt_elec] at hRx hRy
    have hx0 : vecCast hm2 (shiftVolt δ x) (Fin.natAdd m 0) =
        vecCast hm2 x (Fin.natAdd m 0) + δ := by
      have h0 := congrFun hRx 0
      dsimp only [vecRight_apply, vecCast_apply, vec2_apply] at h0 ⊢
      exact (vec_congr (shiftVolt δ x) (by simp)).trans
        (h0.trans (congrArg (· + δ) (vec_congr x (by simp))))
    have hx1 : vecCast hm2 (shiftVolt δ x) (Fin.natAdd m 1) =
        vecCast hm2 x (Fin.natAdd m 1) := by
      have h1 := congrFun hRx 1
      dsimp only [vecRight_apply, vecCast_apply, vec2_apply] at h1 ⊢
      exact (vec_congr (shiftVolt δ x) (by simp)).trans (h1.trans (vec_congr x (by simp)))
    have hy0 : vecCast hn2 (shiftVolt δ y) (Fin.natAdd n 0) =
        vecCast hn2 y (Fin.natAdd n 0) + δ := by
      have h0 := congrFun hRy 0
      dsimp only [vecRight_apply, vecCast_apply, vec2_apply] at h0 ⊢
      exact (vec_congr (shiftVolt δ y) (by simp)).trans
        (h0.trans (congrArg (· + δ) (vec_congr y (by simp))))
    have hy1 : vecCast hn2 (shiftVolt δ y) (Fin.natAdd n 1) =
        vecCast hn2 y (Fin.natAdd n 1) := by
      have h1 := congrFun hRy 1
      dsimp only [vecRight_apply, vecCast_apply, vec2_apply] at h1 ⊢
      exact (vec_congr (shiftVolt δ y) (by simp)).trans (h1.trans (vec_congr y (by simp)))
    rw [hL_x, hL_y, hx0, hx1, hy0, hy1]
    have hdiff : vecCast hn2 y (Fin.natAdd n 0) + δ -
        (vecCast hm2 x (Fin.natAdd m 0) + δ) =
        vecCast hn2 y (Fin.natAdd n 0) - vecCast hm2 x (Fin.natAdd m 0) := by ring
    rw [hdiff]
    exact h

/-- **Proposition `prop:conservationCurrents` (Conservation of Currents; `main.tex:881-894`)**:
for every extended electrical circuit, the sum of incoming electrical currents equals the sum of
outgoing electrical currents. -/
theorem conservation_of_currents {u v : List WireType} (C : EECirc u v) :
    RespectsConservationCurrents C.eval := by
  induction C with
  | id u =>
    intro x y h
    rw [mem_eval_circ_id] at h
    rw [h]
  | comp C₁ C₂ ih₁ ih₂ =>
    intro x z h
    rw [mem_eval_circ_comp] at h
    rcases h with ⟨y, h₁, h₂⟩
    exact (ih₁ x y h₁).trans (ih₂ y z h₂)
  | tensor C₁ C₂ ih₁ ih₂ =>
    intro x y h
    rw [mem_eval_circ_tensor] at h
    rw [sumCurrents_append, sumCurrents_append, ih₁ _ _ h.1, ih₂ _ _ h.2]
  | swap u v =>
    intro x y h
    rw [mem_eval_circ_swap] at h
    rw [sumCurrents_append, sumCurrents_append, h.1, h.2, add_comm]
  | ofGAA d =>
    intro x y _
    rw [sumCurrents_replicate_info, sumCurrents_replicate_info]
  | resistor R =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_elec]
    exact (mem_eval_resistor R).mp h |>.1
  | vsource V =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_elec]
    exact (mem_eval_vsource V).mp h |>.1
  | csource I =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_elec]
    exact (mem_eval_csource I).mp h |>.1
  | inductor L =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_elec]
    exact (mem_eval_inductor L).mp h |>.1
  | capacitor C =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_elec]
    exact (mem_eval_capacitor C).mp h |>.1
  | junction =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_elec_elec]
    exact (mem_eval_junction.mp h).2.2
  | cojunction =>
    intro x y h
    rw [sumCurrents_elec_elec, sumCurrents_elec]
    exact (mem_eval_cojunction.mp h).2.2.symm
  | circcounit =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_nil]
    exact mem_eval_circcounit.mp h
  | circunit =>
    intro x y h
    rw [sumCurrents_nil, sumCurrents_elec]
    exact (mem_eval_circunit.mp h).symm
  | voltmeter =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_info_elec]
    have hv := mem_eval_voltmeter.mp h
    exact hv.1.trans hv.2.1.symm
  | ampmeter =>
    intro x y h
    rw [sumCurrents_elec, sumCurrents_info_elec]
    exact (mem_eval_ampmeter.mp h).1
  | cvsource =>
    intro x y h
    rw [sumCurrents_info_elec, sumCurrents_elec]
    exact (mem_eval_cvsource.mp h).1
  | ccsource =>
    intro x y h
    rw [sumCurrents_info_elec, sumCurrents_elec]
    exact (mem_eval_ccsource.mp h).1
  | genImpedance c =>
    rename_i m n
    intro x y h
    rw [mem_eval_genImpedance] at h
    rw [sumCurrents_append, sumCurrents_append, sumCurrents_replicate_info,
      sumCurrents_replicate_info, zero_add, zero_add, sumCurrents_elec, sumCurrents_elec]
    have h1 := h.1
    dsimp only [vecRight_apply, vecCast_apply] at h1 ⊢
    exact (vec_congr x (by simp)).trans (h1.trans (vec_congr y (by simp)))

/-! ### Diagrammatic Statements of `prop:relativePotentials` and `prop:conservationCurrents` -/

/-- Circuit shifting every electrical wire of `u` by a shared information input `δ`
(`graffles/potentialsLHS.pdf`, `main.tex:869-873`). -/
def shiftAllVoltagesCirc : (u : List WireType) → EECirc (.info :: u) u
  | [] => .ofGAA .bcounit
  | .info :: ws =>
      .comp (.tensor (.swap [.info] [.info]) (.id ws))
        (.tensor (.id [.info]) (shiftAllVoltagesCirc ws))
  | .elec :: ws =>
      .comp
        (.castHom (by simp) (by simp)
          (.tensor (.ofGAA .bcomult) (.id (.elec :: ws))) :
          EECirc (.info :: .elec :: ws) ([.info] ++ (([.info] ++ [.elec]) ++ ws)))
        (.comp
          (.castHom (by simp) (by simp)
            (.tensor (.id [.info]) (.tensor (.swap [.info] [.elec]) (.id ws))) :
            EECirc ([.info] ++ (([.info] ++ [.elec]) ++ ws)) ([.info, .elec] ++ (.info :: ws)))
          (.tensor .cvsource (shiftAllVoltagesCirc ws)))

theorem mem_eval_shiftAllVoltagesCirc (u : List WireType)
    {w : Fin (semObj (.info :: u)) → RatFunc ℝ} {y : Fin (semObj u) → RatFunc ℝ} :
    (w, y) ∈ (shiftAllVoltagesCirc u).eval ↔
      y = shiftVolt (w ⟨0, by simp⟩) (vecRight (m := 1) w) := by
  induction u with
  | nil =>
    dsimp only [shiftAllVoltagesCirc]
    rw [mem_eval_ofGAA, mem_eval_bcounit]
    exact ⟨fun _ ↦ by ext i; exact i.elim0, fun _ ↦ trivial⟩
  | cons a ws ih =>
    cases a with
    | info =>
      dsimp only [shiftAllVoltagesCirc]
      rw [mem_eval_circ_comp]
      have hlen2 : semObj (.info :: .info :: ws) = 2 + semObj ws := by simp; omega
      constructor
      · rintro ⟨z, hz1, hz2⟩
        have ⟨hsw, hzR'⟩ := mem_eval_circ_tensor.mp hz1
        have ⟨hsL, hsR⟩ := mem_eval_circ_swap.mp hsw
        have hzR := mem_eval_circ_id.mp hzR'
        have ⟨hyL', hyR'⟩ := mem_eval_circ_tensor.mp hz2
        have hyL := mem_eval_circ_id.mp hyL'
        have hyR := ih.mp hyR'
        have h0 : z ⟨0, by simp⟩ = w ⟨1, by simp⟩ := by
          have h := (congrFun hsR 0).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h
          exact (vec_congr z (by simp)).trans (h.trans (vec_congr w (by simp)))
        have h1 : z ⟨1, by simp⟩ = w ⟨0, by simp⟩ := by
          have h := (congrFun hsL 0).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h
          exact (vec_congr z (by simp)).trans (h.trans (vec_congr w (by simp)))
        have hy0 : y ⟨0, by simp⟩ = w ⟨1, by simp⟩ := by
          have h := (congrFun hyL 0).symm
          dsimp only [vecLeft_apply, vecCast_apply] at h
          exact (vec_congr y (by simp)).trans (h.trans ((vec_congr z (by simp)).trans h0))
        ext i
        dsimp only [shiftVolt, isVoltageCoord]
        by_cases hi : i.1 < 1
        · simp only [hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          have hi0 : i.1 = 0 := by omega
          exact (vec_congr y (by simp [hi0])).trans (hy0.trans (vec_congr w (by simp [hi0])))
        · simp only [hi, ↓reduceDIte]
          have hi' : i.1 - 1 < semObj ws := by
            have := i.2; change i.1 < 1 + semObj ws at this; omega
          have hyR'' := congrFun hyR ⟨i.1 - 1, hi'⟩
          dsimp only [shiftVolt] at hyR''
          have hzw : vecRight (m := 1) (vecRight (vecCast (semObj_append [.info] (.info :: ws)) z))
              ⟨i.1 - 1, hi'⟩ = vecRight (m := 1) w i := by
            have hj := congrFun hzR ⟨i.1 - 1, hi'⟩
            dsimp only [vecRight_apply, vecCast_apply] at hj ⊢
            exact (vec_congr z (by simp; omega)).trans
              (hj.symm.trans (vec_congr w (by simp; omega)))
          have hz1' : vecRight (vecCast (semObj_append [.info] (.info :: ws)) z) ⟨0, by simp⟩ =
              w ⟨0, by simp⟩ :=
            (vec_congr z (by simp)).trans h1
          have hyi : y i = vecRight (vecCast (semObj_append [.info] ws) y) ⟨i.1 - 1, hi'⟩ :=
            vec_congr y (by simp; omega)
          rw [hyi, hyR'', hz1', hzw]
      · intro hy
        let z : Fin (semObj (.info :: .info :: ws)) → RatFunc ℝ :=
          vecCast hlen2.symm (vecAppend (vec2 (w ⟨1, by simp⟩) (w ⟨0, by simp⟩))
            (vecRight (m := 2) (vecCast hlen2 w)))
        refine ⟨z, mem_eval_circ_tensor.mpr ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩,
          mem_eval_circ_id.mpr ?_⟩,
          mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_, ih.mpr ?_⟩⟩
        · ext i; fin_cases i
          dsimp only [z, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr w (by simp)
        · ext i; fin_cases i
          dsimp only [z, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr w (by simp)
        · ext j
          dsimp only [z, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          exact vec_congr w (by simp)
        · ext i; fin_cases i
          rw [hy]
          dsimp only [z, shiftVolt, isVoltageCoord, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr w (by simp)
        · rw [hy]
          ext j
          dsimp only [shiftVolt]
          have hz1 : vecRight (vecCast (semObj_append [.info] (.info :: ws)) z) ⟨0, by simp⟩ =
              w ⟨0, by simp⟩ := by
            dsimp only [z, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp)]; rfl
          have hzw : vecRight (m := 1) (vecRight (vecCast (semObj_append [.info] (.info :: ws)) z))
              j = vecRight (m := 1) w (Fin.cast (semObj_append [.info] ws).symm
                (Fin.natAdd (semObj [.info]) j)) := by
            dsimp only [z, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
            exact vec_congr w (by simp; omega)
          have hvc : isVoltageCoord (.info :: ws)
              (Fin.cast (semObj_append [.info] ws).symm (Fin.natAdd (semObj [.info]) j)) =
              isVoltageCoord ws j :=
            isVoltageCoord_append_right [.info] ws j
          change (if isVoltageCoord (.info :: ws)
              (Fin.cast (semObj_append [.info] ws).symm (Fin.natAdd (semObj [.info]) j))
            then vecRight (m := 1) w _ + w ⟨0, by simp⟩ else vecRight (m := 1) w _) = _
          rw [hvc, hz1, hzw]
    | elec =>
      dsimp only [shiftAllVoltagesCirc]
      rw [mem_eval_circ_comp]
      have hlen3 : semObj (.info :: .elec :: ws) = 3 + semObj ws := by simp; omega
      have hlen4a : semObj ([.info] ++ (([.info] ++ [.elec]) ++ ws)) = 4 + semObj ws := by
        simp; omega
      have hlen4b : semObj ([.info, .elec] ++ (.info :: ws)) = 4 + semObj ws := by simp; omega
      constructor
      · rintro ⟨z₁, hz₁, hz₂₃⟩
        rw [mem_eval_circ_comp] at hz₂₃
        rcases hz₂₃ with ⟨z₂, hz₂, hz₃⟩
        rw [mem_eval_circ_castHom] at hz₁ hz₂
        have ⟨hbc', hz1R'⟩ := mem_eval_circ_tensor.mp hz₁
        have ⟨hbc0, hbc1⟩ := mem_eval_bcomult.mp ((mem_eval_ofGAA .bcomult).mp hbc')
        have hz1R := mem_eval_circ_id.mp hz1R'
        have ⟨hz2L', hz2mid⟩ := mem_eval_circ_tensor.mp hz₂
        have hz2L := mem_eval_circ_id.mp hz2L'
        have ⟨hsw, hz2R'⟩ := mem_eval_circ_tensor.mp hz2mid
        have ⟨hsL, hsR⟩ := mem_eval_circ_swap.mp hsw
        have hz2R := mem_eval_circ_id.mp hz2R'
        have ⟨hcv', hyR'⟩ := mem_eval_circ_tensor.mp hz₃
        have ⟨hcv_i, hcv_v⟩ := mem_eval_cvsource.mp hcv'
        have hyR := ih.mp hyR'
        have hδ0 : z₂ ⟨0, by simp⟩ = w ⟨0, by simp⟩ := by
          have a := (congrFun hz2L 0).symm
          dsimp only [vecLeft_apply, vecCast_apply] at a hbc0
          exact (vec_congr z₂ (by simp)).trans
            (a.trans ((vec_congr z₁ (by simp)).trans (hbc0.trans (vec_congr w (by simp)))))
        have hδ1 : z₂ ⟨3, by omega⟩ = w ⟨0, by simp⟩ := by
          have a := (congrFun hsL 0).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a hbc1
          exact (vec_congr z₂ (by simp)).trans
            (a.trans ((vec_congr z₁ (by simp)).trans (hbc1.trans (vec_congr w (by simp)))))
        have hφ : z₂ ⟨1, by omega⟩ = w ⟨1, by omega⟩ := by
          have a := (congrFun hsR 0).symm
          have b := (congrFun hz1R 0).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a b
          exact (vec_congr z₂ (by simp)).trans
            (a.trans ((vec_congr z₁ (by simp)).trans (b.trans (vec_congr w (by simp)))))
        have hi : z₂ ⟨2, by omega⟩ = w ⟨2, by omega⟩ := by
          have a := (congrFun hsR 1).symm
          have b := (congrFun hz1R ⟨1, by simp; omega⟩).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a b
          exact (vec_congr z₂ (by simp)).trans
            (a.trans ((vec_congr z₁ (by simp)).trans (b.trans (vec_congr w (by simp)))))
        ext r
        dsimp only [shiftVolt, isVoltageCoord]
        by_cases hr : r.1 < 2
        · simp only [hr, ↓reduceDIte]
          have h01 : r.1 = 0 ∨ r.1 = 1 := by omega
          rcases h01 with h0 | h1
          · simp only [h0, decide_true, ↓reduceIte]
            have hv : y ⟨0, by simp⟩ - z₂ ⟨1, by omega⟩ = z₂ ⟨0, by simp⟩ := by
              dsimp only [vecLeft_apply, vecCast_apply] at hcv_v
              calc y ⟨0, by simp⟩ - z₂ ⟨1, by omega⟩
                  = y (Fin.cast _ _) - z₂ (Fin.cast _ _) :=
                    congrArg₂ (· - ·) (vec_congr y (by simp)) (vec_congr z₂ (by simp))
                _ = z₂ (Fin.cast _ _) := hcv_v
                _ = z₂ ⟨0, by simp⟩ := vec_congr z₂ (by simp)
            rw [hφ, hδ0] at hv
            have hy0 : y ⟨0, by simp⟩ = w ⟨1, by omega⟩ + w ⟨0, by simp⟩ := by
              linear_combination hv
            exact (vec_congr y (by simp [h0])).trans
              (hy0.trans (congrArg (· + w ⟨0, by simp⟩) (vec_congr w (by simp [h0]))))
          · simp only [h1, one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hy1 : y ⟨1, by simp; omega⟩ = w ⟨2, by omega⟩ := by
              dsimp only [vecLeft_apply, vecCast_apply] at hcv_i
              exact (vec_congr y (by simp)).trans
                (hcv_i.symm.trans ((vec_congr z₂ (by simp)).trans hi))
            exact (vec_congr y (by simp [h1])).trans (hy1.trans (vec_congr w (by simp [h1])))
        · simp only [hr, ↓reduceDIte]
          have hr' : r.1 - 2 < semObj ws := by
            have := r.2; change r.1 < 2 + semObj ws at this; omega
          have hyR'' := congrFun hyR ⟨r.1 - 2, hr'⟩
          dsimp only [vecRight_apply, vecCast_apply, shiftVolt] at hyR''
          have hzr : z₂ (Fin.cast (semObj_append [.info, .elec] (.info :: ws)).symm
              (Fin.natAdd (semObj [.info, .elec]) (Fin.natAdd 1 ⟨r.1 - 2, hr'⟩))) =
              vecRight (m := 1) w r := by
            have h1 := congrFun hz1R ⟨2 + (r.1 - 2), by change 2 + (r.1 - 2) < 2 + semObj ws; omega⟩
            have h2 := congrFun hz2R ⟨r.1 - 2, hr'⟩
            dsimp only [vecRight_apply, vecCast_apply] at h1 h2 ⊢
            exact (vec_congr z₂ (by simp; omega)).trans
              (h2.symm.trans ((vec_congr z₁ (by simp; omega)).trans
                (h1.symm.trans (vec_congr w (by simp; omega)))))
          have hz3' : z₂ (Fin.cast (semObj_append [.info, .elec] (.info :: ws)).symm
              (Fin.natAdd (semObj [.info, .elec]) ⟨0, by simp⟩)) = w ⟨0, by simp⟩ :=
            (vec_congr z₂ (by simp)).trans hδ1
          have hyr : y r = y (Fin.cast (semObj_append [.elec] ws).symm
              (Fin.natAdd (semObj [.elec]) ⟨r.1 - 2, hr'⟩)) := vec_congr y (by simp; omega)
          rw [hyr, hyR'', hz3', hzr]
      · intro hy
        let w0 : RatFunc ℝ := w ⟨0, by simp⟩
        let w1 : RatFunc ℝ := w ⟨1, by omega⟩
        let w2 : RatFunc ℝ := w ⟨2, by omega⟩
        let wt : Fin (semObj ws) → RatFunc ℝ := vecRight (m := 3) (vecCast hlen3 w)
        let z₁ : Fin (semObj ([.info] ++ (([.info] ++ [.elec]) ++ ws))) → RatFunc ℝ :=
          vecCast hlen4a.symm (vecAppend ![w0, w0, w1, w2] wt)
        let z₂ : Fin (semObj ([.info, .elec] ++ (.info :: ws))) → RatFunc ℝ :=
          vecCast hlen4b.symm (vecAppend ![w0, w1, w2, w0] wt)
        refine ⟨z₁, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
          ⟨(mem_eval_ofGAA .bcomult).mpr (mem_eval_bcomult.mpr ⟨?_, ?_⟩), mem_eval_circ_id.mpr ?_⟩),
          mem_eval_circ_comp.mpr ⟨z₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_, mem_eval_circ_tensor.mpr
              ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩),
            mem_eval_circ_tensor.mpr ⟨mem_eval_cvsource.mpr ⟨?_, ?_⟩, ih.mpr ?_⟩⟩⟩
        · dsimp only [z₁, w0, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr w (by simp)
        · dsimp only [z₁, w0, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr w (by simp)
        · ext j
          dsimp only [z₁, w1, w2, wt, vecRight_apply, vecCast_apply]
          by_cases hj : j.1 < 2
          · rw [vecAppend_apply_lt _ _ _ (by simp; omega)]
            have h01 : j.1 = 0 ∨ j.1 = 1 := by omega
            rcases h01 with h0 | h1
            · exact (vec_congr w (by simp [h0])).trans
                (show w ⟨1, by simp⟩ = (![w0, w0, w1, w2] : Fin 4 → RatFunc ℝ) ⟨_, _⟩ by
                  simp [h0, w1])
            · exact (vec_congr w (by simp [h1])).trans
                (show w ⟨2, by simp; omega⟩ = (![w0, w0, w1, w2] : Fin 4 → RatFunc ℝ) ⟨_, _⟩ by
                  simp [h1, w2])
          · rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
            exact vec_congr w (by simp; omega)
        · ext i; fin_cases i
          dsimp only [z₁, z₂, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]; rfl
        · ext i; fin_cases i
          dsimp only [z₁, z₂, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]; rfl
        · ext i; fin_cases i <;>
          · dsimp only [z₁, z₂, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]; rfl
        · ext j
          dsimp only [z₁, z₂, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact vec_congr wt (by simp)
        · rw [hy]
          dsimp only [z₂, w2, shiftVolt, isVoltageCoord, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr w (by simp)
        · rw [hy]
          dsimp only [z₂, w0, w1, shiftVolt, isVoltageCoord, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
          have hw1' : vecRight (m := 1) w ⟨0, by simp⟩ = w ⟨1, by omega⟩ :=
            vec_congr w (by simp)
          change (vecRight (m := 1) w ⟨0, by simp⟩ + w ⟨0, by simp⟩) - w ⟨1, by omega⟩ =
            w ⟨0, by simp⟩
          rw [hw1']; ring
        · rw [hy]
          ext j
          dsimp only [shiftVolt]
          have hvc : isVoltageCoord (.elec :: ws)
              (Fin.cast (semObj_append [.elec] ws).symm (Fin.natAdd (semObj [.elec]) j)) =
              isVoltageCoord ws j :=
            isVoltageCoord_append_right [.elec] ws j
          have hz3 : vecRight (vecCast (semObj_append [.info, .elec] (.info :: ws)) z₂)
              ⟨0, by simp⟩ = w ⟨0, by simp⟩ := by
            dsimp only [z₂, w0, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp)]; rfl
          have hzw : vecRight (m := 1)
              (vecRight (vecCast (semObj_append [.info, .elec] (.info :: ws)) z₂)) j =
              vecRight (m := 1) w (Fin.cast (semObj_append [.elec] ws).symm
                (Fin.natAdd (semObj [.elec]) j)) := by
            dsimp only [z₂, wt, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
            exact vec_congr w (by simp; omega)
          change (if isVoltageCoord (.elec :: ws)
              (Fin.cast (semObj_append [.elec] ws).symm (Fin.natAdd (semObj [.elec]) j))
            then vecRight (m := 1) w _ + w ⟨0, by simp⟩ else vecRight (m := 1) w _) = _
          rw [hvc, hz3, hzw]

/-- Diagrammatic form of **Proposition `prop:relativePotentials`** (`main.tex:869-873`):
shifting all input electrical wires by `δ` before `C` is semantically equivalent to shifting all
output electrical wires by `δ` after `C`. -/
theorem relativity_of_potentials_diagram {u v : List WireType} (C : EECirc u v) :
    SemEq (.comp (shiftAllVoltagesCirc u) C)
      (.comp (.tensor (.id [.info]) C) (shiftAllVoltagesCirc v)) := by
  ext ⟨w, y⟩
  rw [mem_eval_circ_comp, mem_eval_circ_comp]
  constructor
  · rintro ⟨x', hx', hC⟩
    rw [mem_eval_shiftAllVoltagesCirc] at hx'
    rw [hx'] at hC
    let δ : RatFunc ℝ := w ⟨0, by simp⟩
    have hshift := relativity_of_potentials C (-δ) _ _ hC
    rw [shiftVolt_add, neg_add_cancel, shiftVolt_zero] at hshift
    refine ⟨vecAppend (vec1 δ) (shiftVolt (-δ) y),
      mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_, ?_⟩,
      (mem_eval_shiftAllVoltagesCirc v).mpr ?_⟩
    · ext i; fin_cases i
      dsimp only [δ, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr w (by simp)
    · convert hshift using 2
      · ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr w (by simp)
      · ext j; dsimp only [vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr (shiftVolt (-δ) y) (by simp)
    · have h0 : vecAppend (vec1 δ) (shiftVolt (-δ) y) ⟨0, by simp⟩ = δ := by
        rw [vecAppend_apply_lt _ _ _ (by simp)]; rfl
      have hR : vecRight (m := 1) (vecAppend (vec1 δ) (shiftVolt (-δ) y)) = shiftVolt (-δ) y := by
        ext j; dsimp only [vecRight_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr (shiftVolt (-δ) y) (by simp)
      rw [h0, hR, shiftVolt_add, add_neg_cancel, shiftVolt_zero]
  · rintro ⟨z, hz, hy⟩
    have ⟨hzL', hzC⟩ := mem_eval_circ_tensor.mp hz
    have hzL := mem_eval_circ_id.mp hzL'
    rw [mem_eval_shiftAllVoltagesCirc] at hy
    have hz0 : z ⟨0, by simp⟩ = w ⟨0, by simp⟩ := by
      have h := (congrFun hzL 0).symm
      dsimp only [vecLeft_apply, vecCast_apply] at h
      exact (vec_congr z (by simp)).trans (h.trans (vec_congr w (by simp)))
    have hC := relativity_of_potentials C (w ⟨0, by simp⟩) _ _ hzC
    refine ⟨shiftVolt (w ⟨0, by simp⟩) (vecRight (m := 1) w),
      (mem_eval_shiftAllVoltagesCirc u).mpr rfl, ?_⟩
    rw [hy, hz0]
    exact hC

/-- Circuit measuring the sum of currents across all electrical wires of `u` onto an extra `.info`
output wire without altering the electrical wires (`graffles/currentsLHS.pdf`,
`main.tex:883-887`). -/
def measureTotalCurrentCirc : (u : List WireType) → EECirc u (.info :: u)
  | [] => .ofGAA .wunit
  | .info :: ws =>
      .comp (.tensor (.id [.info]) (measureTotalCurrentCirc ws))
        (.tensor (.swap [.info] [.info]) (.id ws))
  | .elec :: ws =>
      .comp
        (.castHom (by simp) (by simp)
          (.tensor .ampmeter (measureTotalCurrentCirc ws)) :
          EECirc (.elec :: ws) ([.info] ++ (([.elec] ++ [.info]) ++ ws)))
        (.comp
          (.castHom (by simp) (by simp)
            (.tensor (.id [.info]) (.tensor (.swap [.elec] [.info]) (.id ws))) :
            EECirc ([.info] ++ (([.elec] ++ [.info]) ++ ws))
              (List.replicate 2 .info ++ (.elec :: ws)))
          (.tensor (.ofGAA .wmult) (.id (.elec :: ws))))

theorem mem_eval_measureTotalCurrentCirc (u : List WireType)
    {x : Fin (semObj u) → RatFunc ℝ} {w : Fin (semObj (.info :: u)) → RatFunc ℝ} :
    (x, w) ∈ (measureTotalCurrentCirc u).eval ↔
      w ⟨0, by simp⟩ = sumCurrents x ∧ vecRight (m := 1) w = x := by
  induction u with
  | nil =>
    dsimp only [measureTotalCurrentCirc]
    rw [mem_eval_ofGAA, mem_eval_wunit]
    exact ⟨fun h ↦ ⟨h.trans (sumCurrents_nil x).symm, by ext i; exact i.elim0⟩,
      fun ⟨h, _⟩ ↦ h.trans (sumCurrents_nil x)⟩
  | cons a ws ih =>
    cases a with
    | info =>
      dsimp only [measureTotalCurrentCirc]
      rw [mem_eval_circ_comp]
      have hlen2 : semObj (.info :: .info :: ws) = 2 + semObj ws := by simp; omega
      have hsc : sumCurrents (u := .info :: ws) x = sumCurrents (vecRight (m := 1) x) := by
        have h := sumCurrents_append (u := [.info]) (v := ws) x
        rw [show sumCurrents (u := [.info]) (vecLeft (vecCast (semObj_append [.info] ws) x)) = 0
            from sumCurrents_replicate_info 1 _, zero_add] at h
        rw [h]; congr 1
      constructor
      · rintro ⟨z, hz1, hz2⟩
        have ⟨hzL', hzR'⟩ := mem_eval_circ_tensor.mp hz1
        have hzL := mem_eval_circ_id.mp hzL'
        have ⟨hz0, hzR⟩ := ih.mp hzR'
        have ⟨hsw, hwR'⟩ := mem_eval_circ_tensor.mp hz2
        have ⟨hsL, hsR⟩ := mem_eval_circ_swap.mp hsw
        have hwR := mem_eval_circ_id.mp hwR'
        have hw0 : w ⟨0, by simp⟩ = z ⟨1, by simp⟩ := by
          have h := (congrFun hsR 0).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h
          exact (vec_congr w (by simp)).trans (h.trans (vec_congr z (by simp)))
        have hw1 : w ⟨1, by simp⟩ = x ⟨0, by simp⟩ := by
          have ha := (congrFun hsL 0).symm
          have hb := (congrFun hzL 0).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at ha hb
          exact (vec_congr w (by simp)).trans
            (ha.trans ((vec_congr z (by simp)).trans (hb.trans (vec_congr x (by simp)))))
        refine ⟨?_, ?_⟩
        · rw [hw0, hsc]
          dsimp only [vecRight_apply, vecCast_apply] at hz0
          exact (vec_congr z (by simp)).trans (hz0.trans (by congr 1))
        · ext i
          by_cases hi : i.1 < 1
          · have hi0 : i.1 = 0 := by omega
            dsimp only [vecRight_apply]
            exact (vec_congr w (by simp [hi0])).trans (hw1.trans (vec_congr x (by simp [hi0])))
          · have hi' : i.1 - 1 < semObj ws := by
              have := i.2; change i.1 < 1 + semObj ws at this; omega
            have h1 := congrFun hwR ⟨i.1 - 1, hi'⟩
            have h2 := congrFun hzR ⟨i.1 - 1, hi'⟩
            dsimp only [vecRight_apply, vecCast_apply] at h1 h2 ⊢
            exact (vec_congr w (by simp; omega)).trans
              (h1.symm.trans ((vec_congr z (by simp; omega)).trans
                (h2.trans (vec_congr x (by simp; omega)))))
      · rintro ⟨hw0, hwR⟩
        let z : Fin (semObj (.info :: .info :: ws)) → RatFunc ℝ :=
          vecCast hlen2.symm (vecAppend (vec2 (x ⟨0, by simp⟩) (sumCurrents x))
            (vecRight (m := 1) x))
        refine ⟨z, mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_, ih.mpr ⟨?_, ?_⟩⟩,
          mem_eval_circ_tensor.mpr ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩
        · ext i; fin_cases i
          dsimp only [z, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr x (by simp)
        · dsimp only [z, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          rw [hsc]
          congr 1
        · ext j
          dsimp only [z, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact vec_congr x (by simp; omega)
        · ext i; fin_cases i
          dsimp only [z, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          have h1 := congrFun hwR ⟨0, by simp⟩
          dsimp only [vecRight_apply] at h1
          exact h1.symm.trans (vec_congr w (by simp))
        · ext i; fin_cases i
          dsimp only [z, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact hw0.symm.trans (vec_congr w (by simp))
        · ext j
          dsimp only [z, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          have hj := congrFun hwR (Fin.natAdd 1 j)
          dsimp only [vecRight_apply] at hj
          exact (vec_congr x (by simp)).trans (hj.symm.trans (vec_congr w (by simp; omega)))
    | elec =>
      dsimp only [measureTotalCurrentCirc]
      rw [mem_eval_circ_comp]
      have hlen4a : semObj ([.info] ++ (([.elec] ++ [.info]) ++ ws)) = 4 + semObj ws := by
        simp; omega
      have hlen4b : semObj (List.replicate 2 .info ++ (.elec :: ws)) = 4 + semObj ws := by
        simp; omega
      have hsc : sumCurrents (u := .elec :: ws) x =
          x ⟨1, by simp; omega⟩ + sumCurrents (vecRight (m := 2) x) := by
        have h := sumCurrents_append (u := [.elec]) (v := ws) x
        rw [sumCurrents_elec] at h
        exact h
      constructor
      · rintro ⟨z₁, hz₁, hz₂₃⟩
        rw [mem_eval_circ_comp] at hz₂₃
        rcases hz₂₃ with ⟨z₂, hz₂, hz₃⟩
        rw [mem_eval_circ_castHom] at hz₁ hz₂
        have ⟨ha', hz1R'⟩ := mem_eval_circ_tensor.mp hz₁
        have ⟨ha_i, ha_out, ha_phi⟩ := mem_eval_ampmeter.mp ha'
        have ⟨hz1_0, hz1_R⟩ := ih.mp hz1R'
        have ⟨hz2_L', hz2mid⟩ := mem_eval_circ_tensor.mp hz₂
        have hz2_L := mem_eval_circ_id.mp hz2_L'
        have ⟨hsw, hz2_R'⟩ := mem_eval_circ_tensor.mp hz2mid
        have ⟨hsL, hsR⟩ := mem_eval_circ_swap.mp hsw
        have hz2_R := mem_eval_circ_id.mp hz2_R'
        have ⟨hwm', hwR'⟩ := mem_eval_circ_tensor.mp hz₃
        have hwm := mem_eval_wmult.mp ((mem_eval_ofGAA .wmult).mp hwm')
        have hwR := mem_eval_circ_id.mp hwR'
        have hz2_0 : z₂ ⟨0, by simp⟩ = x ⟨1, by simp; omega⟩ := by
          have a := (congrFun hz2_L 0).symm
          dsimp only [vecLeft_apply, vecCast_apply] at a ha_out
          exact (vec_congr z₂ (by simp)).trans
            (a.trans ((vec_congr z₁ (by simp)).trans (ha_out.trans (vec_congr x (by simp)))))
        have hz2_1 : z₂ ⟨1, by omega⟩ = sumCurrents (vecRight (m := 2) x) := by
          have h := (congrFun hsR 0).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h hz1_0
          exact (vec_congr z₂ (by simp)).trans (h.trans ((vec_congr z₁ (by simp)).trans
            (hz1_0.trans (by congr 1))))
        refine ⟨?_, ?_⟩
        · dsimp only [vecLeft_apply, vecCast_apply] at hwm
          calc w ⟨0, by simp⟩
              = w (Fin.cast _ _) := vec_congr w (by simp)
            _ = z₂ (Fin.cast _ _) + z₂ (Fin.cast _ _) := hwm
            _ = z₂ ⟨0, by simp⟩ + z₂ ⟨1, by omega⟩ := by
                congr 1
            _ = sumCurrents x := by rw [hz2_0, hz2_1, hsc]
        · ext r
          by_cases hr : r.1 < 2
          · have h01 : r.1 = 0 ∨ r.1 = 1 := by omega
            rcases h01 with h0 | h1
            · have hw1 : w ⟨1, by simp⟩ = x ⟨0, by simp⟩ := by
                have a := (congrFun hwR ⟨0, by simp⟩).symm
                have b := (congrFun hsL 0).symm
                dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a b ha_phi
                exact (vec_congr w (by simp)).trans (a.trans ((vec_congr z₂ (by simp)).trans
                  (b.trans ((vec_congr z₁ (by simp)).trans
                    (ha_phi.trans (vec_congr x (by simp)))))))
              dsimp only [vecRight_apply]
              exact (vec_congr w (by simp [h0])).trans (hw1.trans (vec_congr x (by simp [h0])))
            · have hw2 : w ⟨2, by simp; omega⟩ = x ⟨1, by simp; omega⟩ := by
                have a := (congrFun hwR ⟨1, by simp; omega⟩).symm
                have b := (congrFun hsL 1).symm
                dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a b ha_i
                exact (vec_congr w (by simp)).trans (a.trans ((vec_congr z₂ (by simp)).trans
                  (b.trans ((vec_congr z₁ (by simp)).trans
                    (ha_i.symm.trans (vec_congr x (by simp)))))))
              dsimp only [vecRight_apply]
              exact (vec_congr w (by simp [h1])).trans (hw2.trans (vec_congr x (by simp [h1])))
          · have hr' : r.1 - 2 < semObj ws := by
              have := r.2; change r.1 < 2 + semObj ws at this; omega
            have h1 := congrFun hwR r
            have h2 := congrFun hz2_R ⟨r.1 - 2, hr'⟩
            have h3 := congrFun hz1_R ⟨r.1 - 2, hr'⟩
            dsimp only [vecRight_apply, vecCast_apply] at h1 h2 h3 ⊢
            exact (vec_congr w (by simp)).trans
              (h1.symm.trans ((vec_congr z₂ (by simp; omega)).trans
                (h2.symm.trans ((vec_congr z₁ (by simp; omega)).trans
                  (h3.trans (vec_congr x (by simp; omega)))))))
      · rintro ⟨hw0, hwR⟩
        let x0 : RatFunc ℝ := x ⟨0, by simp⟩
        let x1 : RatFunc ℝ := x ⟨1, by simp; omega⟩
        let s : RatFunc ℝ := sumCurrents (vecRight (m := 2) x)
        let xt : Fin (semObj ws) → RatFunc ℝ := vecRight (m := 2) x
        let z₁ : Fin (semObj ([.info] ++ (([.elec] ++ [.info]) ++ ws))) → RatFunc ℝ :=
          vecCast hlen4a.symm (vecAppend ![x1, x0, x1, s] xt)
        let z₂ : Fin (semObj (List.replicate 2 .info ++ (.elec :: ws))) → RatFunc ℝ :=
          vecCast hlen4b.symm (vecAppend ![x1, s, x0, x1] xt)
        refine ⟨z₁, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
          ⟨mem_eval_ampmeter.mpr ⟨?_, ?_, ?_⟩, ih.mpr ⟨?_, ?_⟩⟩),
          mem_eval_circ_comp.mpr ⟨z₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_, mem_eval_circ_tensor.mpr
              ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩),
            mem_eval_circ_tensor.mpr ⟨(mem_eval_ofGAA .wmult).mpr (mem_eval_wmult.mpr ?_),
              mem_eval_circ_id.mpr ?_⟩⟩⟩
        · dsimp only [z₁, x1, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr x (by simp)
        · dsimp only [z₁, x1, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr x (by simp)
        · dsimp only [z₁, x0, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr x (by simp)
        · dsimp only [z₁, s, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          congr 1
        · ext j
          dsimp only [z₁, xt, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact vec_congr x (by simp; omega)
        · ext i; fin_cases i
          dsimp only [z₁, z₂, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]; rfl
        · ext i; fin_cases i <;>
          · dsimp only [z₁, z₂, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]; rfl
        · ext i; fin_cases i
          dsimp only [z₁, z₂, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]; rfl
        · ext j
          dsimp only [z₁, z₂, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact vec_congr xt (by simp)
        · dsimp only [z₂, x1, s, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
          exact (vec_congr w (by simp)).trans (hw0.trans hsc)
        · ext r
          dsimp only [z₂, x0, x1, xt, vecRight_apply, vecCast_apply]
          have hrw := congrFun hwR r
          dsimp only [vecRight_apply] at hrw
          by_cases hr : r.1 < 2
          · rw [vecAppend_apply_lt _ _ _ (by simp; omega)]
            have h01 : r.1 = 0 ∨ r.1 = 1 := by omega
            rcases h01 with h0 | h1
            · exact (show (![x1, s, x0, x1] : Fin 4 → RatFunc ℝ) ⟨_, _⟩ = x ⟨0, by simp⟩ by
                simp [h0, x0]).trans
                ((vec_congr x (by simp [h0])).trans
                  (hrw.symm.trans (vec_congr w (by simp [h0]))))
            · exact (show (![x1, s, x0, x1] : Fin 4 → RatFunc ℝ) ⟨_, _⟩ = x ⟨1, by simp; omega⟩ by
                simp [h1, x1]).trans
                ((vec_congr x (by simp [h1])).trans
                  (hrw.symm.trans (vec_congr w (by simp [h1]))))
          · rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
            exact (vec_congr x (by simp; omega)).trans
              (hrw.symm.trans (vec_congr w (by simp)))

/-- Diagrammatic form of **Proposition `prop:conservationCurrents`** (`main.tex:883-887`):
measuring the sum of input currents before `C` is semantically equivalent to measuring the sum of
output currents after `C`. -/
theorem conservation_of_currents_diagram {u v : List WireType} (C : EECirc u v) :
    SemEq (.comp (measureTotalCurrentCirc u) (.tensor (.id [.info]) C))
      (.comp C (measureTotalCurrentCirc v)) := by
  ext ⟨x, w⟩
  rw [mem_eval_circ_comp, mem_eval_circ_comp]
  constructor
  · rintro ⟨z, hz, hzw⟩
    have ⟨hz0, hzR⟩ := (mem_eval_measureTotalCurrentCirc u).mp hz
    have ⟨hL', hC⟩ := mem_eval_circ_tensor.mp hzw
    have hL := mem_eval_circ_id.mp hL'
    have hw0 : z ⟨0, by simp⟩ = w ⟨0, by simp⟩ := by
      have h := congrFun hL 0
      dsimp only [vecLeft_apply, vecCast_apply] at h
      exact (vec_congr z (by simp)).trans (h.trans (vec_congr w (by simp)))
    have hzx : vecRight (vecCast (semObj_append [.info] u) z) = x := by
      rw [← hzR]; ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr z (by simp)
    rw [hzx] at hC
    refine ⟨vecRight (m := 1) w, ?_, (mem_eval_measureTotalCurrentCirc v).mpr ⟨?_, rfl⟩⟩
    · convert hC using 2
      ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr w (by simp)
    · have hcons := conservation_of_currents C x (vecRight (m := 1) w) (by
        convert hC using 2
        ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr w (by simp))
      rw [← hw0, hz0, hcons]
  · rintro ⟨y, hC, hyw⟩
    have ⟨hw0, hwR⟩ := (mem_eval_measureTotalCurrentCirc v).mp hyw
    let z : Fin (semObj (.info :: u)) → RatFunc ℝ := vecAppend (vec1 (sumCurrents x)) x
    refine ⟨z, (mem_eval_measureTotalCurrentCirc u).mpr ⟨?_, ?_⟩,
      mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_, ?_⟩⟩
    · dsimp only [z]
      rw [vecAppend_apply_lt _ _ _ (by simp)]; rfl
    · ext j; dsimp only [z, vecRight_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr x (by simp)
    · ext i; fin_cases i
      dsimp only [z, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact (conservation_of_currents C x y hC).trans (hw0.symm.trans (vec_congr w (by simp)))
    · convert hC using 2
      · ext j; dsimp only [z, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr x (by simp)
      · rw [← hwR]; ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr w (by simp)

end StructuralInvariants

end

end Papers.arxiv_2106_07763
