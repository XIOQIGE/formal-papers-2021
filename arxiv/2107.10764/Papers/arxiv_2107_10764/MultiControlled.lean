module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.GatePrimitives
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear-Size Multi-Controlled Phase, Reflection, and Single-Qubit Gates

This module constructs explicit linear-size elementary (`≤ 2`-qubit) circuits with clean work
ancillas implementing arbitrary multi-controlled diagonal phase gates (`multiCtrlPhaseGate`),
multi-controlled reflections (`multiCtrlReflectGate`), and multi-controlled single-qubit unitaries
(`multiCtrlGate1`), covering `S_0`, `ctrl-S_0`, `cc-S_0`, and QSVT controlled phase rotations
(Appendix A.3 `main.tex:534-542`, Lemma 3).

## Main results

* `Papers.«arxiv-2107.10764».implements_multiCtrlPhaseOracleCircuit`: linear-size elementary
  implementation of `multiCtrlPhaseGate` (`≤ 34 * ctrls.length + 3` gates).
* `Papers.«arxiv-2107.10764».implements_multiCtrlGate1OracleCircuit`: linear-size elementary
  implementation of `multiCtrlGate1` (`≤ 34 * ctrls.length + 3` gates).
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset

/-! ### Linear-Size Multi-Controlled Phase, Reflection, and Single-Qubit Gates -/

/-- Helper congruence lemma for `List.all`. -/
private theorem list_all_congr {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)]

/-- Multi-controlled diagonal phase gate: multiplies `|x⟩` by `e^{i φ}` whenever every control
`(i, b) ∈ ctrls` satisfies `x i = b`, and by `1` otherwise. -/
noncomputable def multiCtrlPhaseGate (m : ℕ) (ctrls : List (Fin m × Bool)) (φ : ℝ) : Gate m :=
  diagGate (fun x ↦ if ctrls.all (fun p ↦ x p.1 == p.2) then Complex.exp (Complex.I * φ) else 1)
    (fun x ↦ by split_ifs <;> simp [Complex.norm_exp_I_mul_ofReal])

/-- Multi-controlled reflection `I - 2 Π_ctrls` (`φ = π` specialization of `multiCtrlPhaseGate`). -/
noncomputable def multiCtrlReflectGate (m : ℕ) (ctrls : List (Fin m × Bool)) : Gate m :=
  multiCtrlPhaseGate m ctrls Real.pi

/-- Action of `multiCtrlPhaseGate` on a computational basis state `ket x`. -/
theorem eval_multiCtrlPhaseGate_ket (m : ℕ) (ctrls : List (Fin m × Bool)) (φ : ℝ)
    (x : Fin m → Bool) :
    unitaryEquiv (multiCtrlPhaseGate m ctrls φ) (ket x) =
      (if ctrls.all (fun p ↦ x p.1 == p.2) then Complex.exp (Complex.I * φ) else 1) • ket x := by
  have h := eval_place_diagGate_ket (Function.Embedding.refl (Fin m))
    (fun z ↦ if ctrls.all (fun p ↦ z p.1 == p.2) then Complex.exp (Complex.I * φ) else 1)
    (fun z ↦ by split_ifs <;> simp [Complex.norm_exp_I_mul_ofReal]) x
  have hplace : place (Function.Embedding.refl (Fin m)) (multiCtrlPhaseGate m ctrls φ) =
      multiCtrlPhaseGate m ctrls φ := by
    apply Subtype.ext; ext y r
    rw [place_apply]
    have hcomp : ∀ z : Fin m → Bool, z ∘ Function.Embedding.refl (Fin m) = z := fun _ ↦ rfl
    have hall : (∀ j : Fin m, (¬∃ i : Fin m, Function.Embedding.refl (Fin m) i = j) → y j = r j) =
        True := eq_true fun j hj ↦ absurd ⟨j, rfl⟩ hj
    simp only [hcomp, hall, ↓reduceIte]
  rw [← hplace]
  exact h

/-- Action of `multiCtrlReflectGate` on a computational basis state `ket x`. -/
theorem eval_multiCtrlReflectGate_ket (m : ℕ) (ctrls : List (Fin m × Bool)) (x : Fin m → Bool) :
    unitaryEquiv (multiCtrlReflectGate m ctrls) (ket x) =
      (if ctrls.all (fun p ↦ x p.1 == p.2) then (-1 : ℂ) else 1) • ket x := by
  have h := eval_multiCtrlPhaseGate_ket m ctrls Real.pi x
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  simpa [multiCtrlReflectGate, hpi] using h

/-- Multi-controlled single-qubit unitary `V` acting on wire `t` when every `(i, b) ∈ ctrls`
satisfies `x i = b` (with `t` disjoint from all control wires). -/
noncomputable def multiCtrlGate1 (m : ℕ) (ctrls : List (Fin m × Bool)) (t : Fin m)
    (ht : ∀ p ∈ ctrls, p.1 ≠ t) (V : Gate 1) : Gate m :=
  let M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
    Matrix.of fun y x ↦
      if ∀ j : Fin m, j ≠ t → y j = x j then
        if ctrls.all (fun p ↦ x p.1 == p.2) then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y t) (fun _ ↦ x t)
        else if y t = x t then 1 else 0
      else 0
  ⟨M, by
    change M ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2)
      (fun _ : Fin 1 ↦ y t)) (fun _ : Fin 1 ↦ x t)
    simp only [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply] at hV ⊢
    by_cases hoff : ∀ j : Fin m, j ≠ t → y j = x j
    · have hctrl_eq : ctrls.all (fun p ↦ y p.1 == p.2) = ctrls.all (fun p ↦ x p.1 == p.2) := by
        refine list_all_congr ctrls _ _ fun p hp ↦ ?_
        rw [hoff p.1 (ht p hp)]
      have hsum_two : ∀ f : (Fin m → Bool) → ℂ,
          (∀ r : Fin m → Bool, (¬∀ j, j ≠ t → y j = r j) → f r = 0) →
          ∑ r : Fin m → Bool, f r =
            f (Function.update y t false) + f (Function.update y t true) := by
        intro f hf
        have hsub : {Function.update y t false, Function.update y t true} ⊆
            (Finset.univ : Finset (Fin m → Bool)) := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · have hne : Function.update y t false ≠ Function.update y t true := by
            intro h; have := congrFun h t; simp at this
          rw [Finset.sum_pair hne]
        · intro r _ hr
          apply hf
          intro hagr
          apply hr
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases hrt : r t
          · left; ext j; by_cases hj : j = t
            · subst hj; simp [hrt]
            · simp [Function.update, hj, (hagr j hj).symm]
          · right; ext j; by_cases hj : j = t
            · subst hj; simp [hrt]
            · simp [Function.update, hj, (hagr j hj).symm]
      rw [hsum_two]
      · have hagr_f : (∀ j, j ≠ t → y j = Function.update y t false j) = True :=
          eq_true fun j hj ↦ by simp [Function.update, hj]
        have hagr_t : (∀ j, j ≠ t → y j = Function.update y t true j) = True :=
          eq_true fun j hj ↦ by simp [Function.update, hj]
        have hagr_xf : (∀ j, j ≠ t → x j = Function.update y t false j) = True :=
          eq_true fun j hj ↦ by rw [← hoff j hj]; simp [Function.update, hj]
        have hagr_xt : (∀ j, j ≠ t → x j = Function.update y t true j) = True :=
          eq_true fun j hj ↦ by rw [← hoff j hj]; simp [Function.update, hj]
        have hcf : ctrls.all (fun p ↦ Function.update y t false p.1 == p.2) =
            ctrls.all (fun p ↦ x p.1 == p.2) := by
          rw [← hctrl_eq]; refine list_all_congr ctrls _ _ fun p hp ↦ ?_
          simp [ht p hp]
        have hct' : ctrls.all (fun p ↦ Function.update y t true p.1 == p.2) =
            ctrls.all (fun p ↦ x p.1 == p.2) := by
          rw [← hctrl_eq]; refine list_all_congr ctrls _ _ fun p hp ↦ ?_
          simp [ht p hp]
        have heq_iff : (y = x) ↔ (y t = x t) :=
          ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun j ↦ by
            by_cases hj : j = t
            · subst hj; exact h
            · exact hoff j hj⟩
        simp only [hagr_f, hagr_t, hagr_xf, hagr_xt, hcf, hct', ↓reduceIte, Function.update_self,
          heq_iff]
        cases hc : ctrls.all (fun p ↦ x p.1 == p.2)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases y t <;> cases x t <;> simp
        · simp only [↓reduceIte]
          have hsum1 : ∀ g : (Fin 1 → Bool) → ℂ,
              ∑ b : Fin 1 → Bool, g b = g (fun _ ↦ false) + g (fun _ ↦ true) := fun g ↦ by
            rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]; rfl
          rw [hsum1] at hV
          have hfeq : ((fun _ : Fin 1 ↦ y t) = (fun _ : Fin 1 ↦ x t)) ↔ y t = x t :=
            ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
          simpa [hfeq] using hV
      · intro r hr
        simp [hr]
    · have hyx : y ≠ x := fun h ↦ hoff (fun j _ ↦ h ▸ rfl)
      simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : ∀ j, j ≠ t → y j = r j
      · by_cases h2 : ∀ j, j ≠ t → x j = r j
        · exfalso; exact hoff (fun j hj ↦ (h1 j hj).trans (h2 j hj).symm)
        · simp [h2]
      · simp [h1]⟩

/-- Action of `multiCtrlGate1` on a computational basis state `ket x`. -/
theorem eval_multiCtrlGate1_ket (m : ℕ) (ctrls : List (Fin m × Bool)) (t : Fin m)
    (ht : ∀ p ∈ ctrls, p.1 ≠ t) (V : Gate 1) (x : Fin m → Bool) :
    unitaryEquiv (multiCtrlGate1 m ctrls t ht V) (ket x) =
      if ctrls.all (fun p ↦ x p.1 == p.2) then
        unitaryEquiv (place (wire1 t) V) (ket x)
      else ket x := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one]
    change (if ∀ j, j ≠ t → y j = x j then
      if ctrls.all (fun p ↦ x p.1 == p.2) = true then
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y t) (fun _ ↦ x t)
      else if y t = x t then 1 else 0
    else 0) = _
    cases hc : ctrls.all (fun p ↦ x p.1 == p.2)
    · simp only [Bool.false_eq_true, ↓reduceIte, ket_apply]
      have heq_iff : ((∀ j, j ≠ t → y j = x j) ∧ y t = x t) ↔ y = x :=
        ⟨fun ⟨h1, h2⟩ ↦ funext fun j ↦ by
          by_cases h : j = t
          · subst h; exact h2
          · exact h1 j h,
         fun h ↦ ⟨fun _ _ ↦ h ▸ rfl, h ▸ rfl⟩⟩
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ↓reduceIte]
        split_ifs with h1 h2
        · exact absurd (heq_iff.mp ⟨h1, h2⟩) hyx
        · rfl
        · rfl
    · simp only [↓reduceIte]
      rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
      · simp only [ket_apply, ↓reduceIte, mul_one, place_apply]
        have hiff : (∀ j : Fin m, j ≠ t → y j = x j) ↔
            (∀ j : Fin m, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j) := by
          constructor
          · intro h j hj; exact h j (fun hjt ↦ hj ⟨0, by simp [hjt]⟩)
          · intro h j hj; exact h j (by rintro ⟨i, hi⟩; simp at hi; exact hj hi.symm)
        have hcy : (fun _ : Fin 1 ↦ y t) = y ∘ wire1 t := by ext i; simp
        have hcx : (fun _ : Fin 1 ↦ x t) = x ∘ wire1 t := by ext i; simp
        simp only [hiff, hcy, hcx]
      · intro b _ hbx; simp [ket_apply, hbx]
      · simp
  · intro b _ hbx; simp [ket_apply, hbx]
  · simp

/-- Recursive Toffoli AND-ladder computing `ctrls.all (fun p ↦ x p.1 == p.2)` into work ancilla
wire `m + offset`, using work ancillas `m + offset, …, m + offset + ctrls.length` (all starting at
`false`) and leaving all system wires `< m` unchanged. -/
private noncomputable def andLadder {k m s : ℕ} :
    (ctrls : List (Fin m × Bool)) → (offset : ℕ) → (hfit : offset + ctrls.length < s) →
      OracleCircuit k (m + s)
  | [], offset, hfit =>
      [elemGate1 Gate.not (Fin.natAdd m ⟨offset, by omega⟩)]
  | (c, b) :: rest, offset, hfit =>
      let wCurr : Fin (m + s) := Fin.natAdd m ⟨offset, by omega⟩
      let wNext : Fin (m + s) := Fin.natAdd m ⟨offset + 1, by simp at hfit; omega⟩
      let cWire : Fin (m + s) := Fin.castAdd s c
      let hcw1 : cWire ≠ wNext := by
        intro h; have := congrArg Fin.val h; simp [cWire, wNext] at this; omega
      let hcw0 : cWire ≠ wCurr := by
        intro h; have := congrArg Fin.val h; simp [cWire, wCurr] at this; omega
      let hw10 : wNext ≠ wCurr := by
        intro h; have := congrArg Fin.val h; simp [wNext, wCurr] at this
      andLadder rest (offset + 1) (by simp at hfit; omega) ++
        (if b then [] else [elemGate1 Gate.not cWire]) ++
        toffoliOracleCircuit cWire wNext wCurr hcw1 hcw0 hw10 ++
        (if b then [] else [elemGate1 Gate.not cWire])

private theorem elemCount_andLadder {k m s : ℕ} (ctrls : List (Fin m × Bool)) (offset : ℕ)
    (hfit : offset + ctrls.length < s) :
    OracleCircuit.elemCount (andLadder (k := k) ctrls offset hfit) ≤ 17 * ctrls.length + 1 := by
  induction ctrls generalizing offset with
  | nil => simp [andLadder]
  | cons p rest ih =>
    rcases p with ⟨c, b⟩
    simp only [andLadder, OracleCircuit.elemCount_append, elemCount_toffoliOracleCircuit,
      List.length_cons]
    have hrec := ih (offset + 1) (by simp at hfit; omega)
    cases b <;> simp <;> omega

private theorem oracleCount_andLadder {k m s : ℕ} (ctrls : List (Fin m × Bool)) (offset : ℕ)
    (hfit : offset + ctrls.length < s) :
    OracleCircuit.oracleCount (andLadder (k := k) ctrls offset hfit) = 0 := by
  induction ctrls generalizing offset with
  | nil => simp [andLadder]
  | cons p rest ih =>
    rcases p with ⟨c, b⟩
    simp only [andLadder, OracleCircuit.oracleCount_append, oracleCount_toffoliOracleCircuit]
    rw [ih (offset + 1) (by simp at hfit; omega)]
    cases b <;> simp

private theorem ctrlOracleCount_andLadder {k m s : ℕ} (ctrls : List (Fin m × Bool)) (offset : ℕ)
    (hfit : offset + ctrls.length < s) :
    OracleCircuit.ctrlOracleCount (andLadder (k := k) ctrls offset hfit) = 0 := by
  induction ctrls generalizing offset with
  | nil => simp [andLadder]
  | cons p rest ih =>
    rcases p with ⟨c, b⟩
    simp only [andLadder, OracleCircuit.ctrlOracleCount_append,
      ctrlOracleCount_toffoliOracleCircuit]
    rw [ih (offset + 1) (by simp at hfit; omega)]
    cases b <;> simp

/-- Classical bitstring output of `andLadder` when scratch wires `m + offset .. m + offset + len`
start at `false`. -/
private theorem eval_andLadder_ket {k m s : ℕ} (U : Gate k) (ctrls : List (Fin m × Bool))
    (offset : ℕ) (hfit : offset + ctrls.length < s) (x : Fin (m + s) → Bool)
    (hzero : ∀ j : Fin s, offset ≤ j.1 → j.1 ≤ offset + ctrls.length → x (Fin.natAdd m j) = false) :
    ∃ y : Fin (m + s) → Bool,
      (OracleCircuit.toCircuit U (andLadder ctrls offset hfit)).eval (ket x) = ket y ∧
      (∀ i : Fin m, y (Fin.castAdd s i) = x (Fin.castAdd s i)) ∧
      (∀ j : Fin s, j.1 < offset ∨ offset + ctrls.length < j.1 →
        y (Fin.natAdd m j) = x (Fin.natAdd m j)) ∧
      y (Fin.natAdd m ⟨offset, by omega⟩) =
        ctrls.all (fun p ↦ x (Fin.castAdd s p.1) == p.2) := by
  induction ctrls generalizing offset with
  | nil =>
    refine ⟨Function.update x (Fin.natAdd m ⟨offset, by omega⟩) true, ?_, ?_, ?_, ?_⟩
    · have hx0 := hzero ⟨offset, by omega⟩ le_rfl (by simp)
      simp only [andLadder, OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil,
        toPlacedGate_elemGate1, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
        PlacedGate.matrix]
      rw [eval_place_not_ket, hx0]
      rfl
    · intro i
      have hne : Fin.castAdd s i ≠ Fin.natAdd m ⟨offset, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      exact Function.update_of_ne hne true x
    · intro j hj
      have hne : Fin.natAdd m j ≠ Fin.natAdd m ⟨offset, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      exact Function.update_of_ne hne true x
    · simp
  | cons p rest ih =>
    rcases p with ⟨c, b⟩
    have hfit' : offset + 1 + rest.length < s := by simp at hfit; omega
    obtain ⟨y₁, hy₁_eval, hy₁_sys, hy₁_out, hy₁_bit⟩ :=
      ih (offset + 1) hfit' (fun j h1 h2 ↦ hzero j (by omega) (by simp; omega))
    set wCurr : Fin (m + s) := Fin.natAdd m ⟨offset, by omega⟩
    set wNext : Fin (m + s) := Fin.natAdd m ⟨offset + 1, by simp at hfit; omega⟩
    set cWire : Fin (m + s) := Fin.castAdd s c
    have hcw1 : cWire ≠ wNext := by
      intro h; have := congrArg Fin.val h; simp [cWire, wNext] at this; omega
    have hcw0 : cWire ≠ wCurr := by
      intro h; have := congrArg Fin.val h; simp [cWire, wCurr] at this; omega
    have hw10 : wNext ≠ wCurr := by
      intro h; have := congrArg Fin.val h; simp [wNext, wCurr] at this
    have hy₁_wCurr : y₁ wCurr = false := by
      rw [hy₁_out ⟨offset, by omega⟩ (Or.inl (Nat.lt_succ_self offset))]
      exact hzero ⟨offset, by omega⟩ le_rfl (by simp)
    have hflip_eval : ∀ z : Fin (m + s) → Bool,
        (OracleCircuit.toCircuit U (if b then [] else [elemGate1 (k := k) Gate.not cWire])).eval
          (ket z) = ket (if b then z else Function.update z cWire (!z cWire)) := by
      intro z
      cases b
      · simp [PlacedGate.eval, PlacedGate.matrix, eval_place_not_ket]
      · simp
    set y₂ : Fin (m + s) → Bool := if b then y₁ else Function.update y₁ cWire (!y₁ cWire)
    set y₃ : Fin (m + s) → Bool := Function.update y₂ wCurr (y₂ wCurr ^^ (y₂ cWire && y₂ wNext))
    set y₄ : Fin (m + s) → Bool := if b then y₃ else Function.update y₃ cWire (!y₃ cWire)
    have hstep_eval :
        (OracleCircuit.toCircuit U (andLadder ((c, b) :: rest) offset hfit)).eval (ket x) =
          ket y₄ := by
      simp only [andLadder, OracleCircuit.toCircuit_append, Circuit.eval_append, hy₁_eval]
      rw [hflip_eval]
      have htof : (OracleCircuit.toCircuit U
          (toffoliOracleCircuit cWire wNext wCurr hcw1 hcw0 hw10)).eval (ket y₂) = ket y₃ := by
        simp only [Circuit.eval, matrix_toffoliOracleCircuit]
        exact eval_place_toffoli_ket cWire wNext wCurr hcw1 hcw0 hw10 y₂
      rw [htof, hflip_eval]
    have hy₂_c : y₂ cWire = (x cWire == b) := by
      cases b
      · simp [y₂, hy₁_sys c, cWire]
      · simp [y₂, hy₁_sys c, cWire]
    have hy₂_wCurr : y₂ wCurr = false := by
      cases b
      · simp [y₂, hcw0.symm, hy₁_wCurr]
      · exact hy₁_wCurr
    have hy₂_wNext : y₂ wNext = rest.all (fun p ↦ x (Fin.castAdd s p.1) == p.2) := by
      cases b
      · simp [y₂, hcw1.symm, hy₁_bit]
      · exact hy₁_bit
    refine ⟨y₄, hstep_eval, ?_, ?_, ?_⟩
    · intro i
      by_cases hic : Fin.castAdd s i = cWire
      · have hi : i = c := Fin.castAdd_injective m s hic
        subst hi
        cases b
        · simp [y₄, y₃, y₂, cWire, hcw0, hy₁_sys i]
        · simp [y₄, y₃, y₂, cWire, hcw0, hy₁_sys i]
      · have hiw : Fin.castAdd s i ≠ wCurr := by
          intro h; have := congrArg Fin.val h; simp [wCurr] at this; omega
        cases b
        · simp [y₄, y₃, y₂, hic, hiw, hy₁_sys i]
        · simp [y₄, y₃, y₂, hiw, hy₁_sys i]
    · intro j hj
      have hjc : Fin.natAdd m j ≠ cWire := by
        intro h; have := congrArg Fin.val h; simp [cWire] at this; omega
      have hjw : Fin.natAdd m j ≠ wCurr := by
        intro h; have := congrArg Fin.val h; simp [wCurr] at this
        simp only [List.length_cons] at hj; omega
      have hj' : j.1 < offset + 1 ∨ offset + 1 + rest.length < j.1 := by
        simp only [List.length_cons] at hj; omega
      cases b
      · simp [y₄, y₃, y₂, hjc, hjw, hy₁_out j hj']
      · simp [y₄, y₃, y₂, hjw, hy₁_out j hj']
    · have hwc : wCurr ≠ cWire := hcw0.symm
      have hy₄_wCurr : y₄ wCurr = y₃ wCurr := by
        cases b
        · simp [y₄, hwc]
        · rfl
      rw [hy₄_wCurr]
      simp only [y₃, Function.update_self, hy₂_wCurr, hy₂_c, hy₂_wNext, Bool.false_xor,
        List.all_cons, cWire]

/-- Elementary `OracleCircuit` cleanly implementing `multiCtrlPhaseGate m ctrls φ` using
`ctrls.length + 1` clean work ancillas, `0` oracle calls, `0` controlled oracle calls, and at most
`34 * ctrls.length + 3` elementary 1- and 2-qubit gates. -/
noncomputable def multiCtrlPhaseOracleCircuit {k m : ℕ} (ctrls : List (Fin m × Bool)) (φ : ℝ) :
    OracleCircuit k (m + (ctrls.length + 1)) :=
  let lad := andLadder (k := k) (m := m) (s := ctrls.length + 1) ctrls 0 (by omega)
  lad ++ [elemGate1 (gatePhase φ) (Fin.natAdd m ⟨0, Nat.succ_pos _⟩)] ++ OracleCircuit.adjoint lad

/-- Elementary gate count of `multiCtrlPhaseOracleCircuit`. -/
theorem elemCount_multiCtrlPhaseOracleCircuit {k m : ℕ} (ctrls : List (Fin m × Bool)) (φ : ℝ) :
    OracleCircuit.elemCount (multiCtrlPhaseOracleCircuit (k := k) ctrls φ) ≤
      34 * ctrls.length + 3 := by
  simp only [multiCtrlPhaseOracleCircuit, OracleCircuit.elemCount_append,
    OracleCircuit.elemCount_adjoint, elemCount_cons_elemGate1, OracleCircuit.elemCount_nil]
  have h1 := elemCount_andLadder (k := k) (m := m) (s := ctrls.length + 1) ctrls 0 (by omega)
  omega

/-- Direct oracle count of `multiCtrlPhaseOracleCircuit` is `0`. -/
theorem oracleCount_multiCtrlPhaseOracleCircuit {k m : ℕ} (ctrls : List (Fin m × Bool)) (φ : ℝ) :
    OracleCircuit.oracleCount (multiCtrlPhaseOracleCircuit (k := k) ctrls φ) = 0 := by
  simp [multiCtrlPhaseOracleCircuit, oracleCount_andLadder]

/-- Controlled oracle count of `multiCtrlPhaseOracleCircuit` is `0`. -/
theorem ctrlOracleCount_multiCtrlPhaseOracleCircuit {k m : ℕ} (ctrls : List (Fin m × Bool))
    (φ : ℝ) :
    OracleCircuit.ctrlOracleCount (multiCtrlPhaseOracleCircuit (k := k) ctrls φ) = 0 := by
  simp [multiCtrlPhaseOracleCircuit, ctrlOracleCount_andLadder]

/-- Correctness of `multiCtrlPhaseOracleCircuit`: cleanly implements `multiCtrlPhaseGate m ctrls φ`
with `ctrls.length + 1` clean work ancillas. -/
theorem implements_multiCtrlPhaseOracleCircuit {k m : ℕ} (U : Gate k)
    (ctrls : List (Fin m × Bool)) (φ : ℝ) :
    ImplementsWithAncillas
      (OracleCircuit.toCircuit U (multiCtrlPhaseOracleCircuit ctrls φ))
      (multiCtrlPhaseGate m ctrls φ) := by
  refine implementsWithAncillas_of_ket fun x ↦ ?_
  set s := ctrls.length + 1
  set lad := andLadder (k := k) (m := m) (s := s) ctrls 0 (by omega)
  obtain ⟨y, hy_eval, _, _, hy_bit⟩ := eval_andLadder_ket U ctrls 0 (by omega)
    (rightZeroAncEmbed m s x) (fun j _ _ ↦ by simp)
  have hbit_eq : y (Fin.natAdd m ⟨0, Nat.succ_pos _⟩) =
      ctrls.all (fun p ↦ x p.1 == p.2) := by
    rw [hy_bit]
    refine list_all_congr ctrls _ _ fun p _ ↦ ?_
    simp
  have huncomp : (OracleCircuit.toCircuit U (OracleCircuit.adjoint lad)).eval (ket y) =
      ket (rightZeroAncEmbed m s x) := by
    have hy_eval' : (OracleCircuit.toCircuit U lad).eval (ket (rightZeroAncEmbed m s x)) = ket y :=
      hy_eval
    rw [← hy_eval', ← Circuit.eval_append]
    have hmat : Circuit.matrix
        (OracleCircuit.toCircuit U lad ++
          OracleCircuit.toCircuit U (OracleCircuit.adjoint lad)) = 1 := by
      rw [Circuit.matrix_append, OracleCircuit.matrix_toCircuit_adjoint, Unitary.star_mul_self]
    rw [Circuit.eval, hmat]
    simp
  have hmid : (OracleCircuit.toCircuit U
      [elemGate1 (k := k) (gatePhase φ) (Fin.natAdd m ⟨0, Nat.succ_pos _⟩)]).eval (ket y) =
      (if ctrls.all (fun p ↦ x p.1 == p.2) then Complex.exp (Complex.I * φ) else 1) • ket y := by
    simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1,
      Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix]
    rw [eval_place_gatePhase_ket, hbit_eq]
  change (OracleCircuit.toCircuit U
      (lad ++ [elemGate1 (k := k) (gatePhase φ) (Fin.natAdd m ⟨0, Nat.succ_pos _⟩)] ++
        OracleCircuit.adjoint lad)).eval (ket (rightZeroAncEmbed m s x)) =
      rightZeroAncState m s (unitaryEquiv (multiCtrlPhaseGate m ctrls φ) (ket x))
  simp only [OracleCircuit.toCircuit_append, Circuit.eval_append]
  rw [show (OracleCircuit.toCircuit U lad).eval (ket (rightZeroAncEmbed m s x)) = ket y from
      hy_eval, hmid, map_smul, huncomp, eval_multiCtrlPhaseGate_ket]
  have hlin := (rightZeroAncIsometry m s).map_smul
    (if ctrls.all (fun p ↦ x p.1 == p.2) then Complex.exp (Complex.I * φ) else 1) (ket x)
  simpa [rightZeroAncIsometry_apply, rightZeroAncState_ket] using hlin.symm

/-- Elementary `OracleCircuit` cleanly implementing `multiCtrlGate1 m ctrls t ht V` using
`ctrls.length + 1` clean work ancillas, `0` oracle calls, `0` controlled oracle calls, and at most
`34 * ctrls.length + 3` elementary 1- and 2-qubit gates. -/
noncomputable def multiCtrlGate1OracleCircuit {k m : ℕ} (ctrls : List (Fin m × Bool)) (t : Fin m)
    (V : Gate 1) : OracleCircuit k (m + (ctrls.length + 1)) :=
  let s := ctrls.length + 1
  let lad := andLadder (k := k) (m := m) (s := s) ctrls 0 (by omega)
  let w0 : Fin (m + s) := Fin.natAdd m ⟨0, Nat.succ_pos _⟩
  let tW : Fin (m + s) := Fin.castAdd s t
  let hne : w0 ≠ tW := by intro h; have := congrArg Fin.val h; simp [w0, tW] at this; omega
  lad ++ [elemGate2 (ctrl1Gate V) w0 tW hne] ++ OracleCircuit.adjoint lad

/-- Elementary gate count of `multiCtrlGate1OracleCircuit`. -/
theorem elemCount_multiCtrlGate1OracleCircuit {k m : ℕ} (ctrls : List (Fin m × Bool)) (t : Fin m)
    (V : Gate 1) :
    OracleCircuit.elemCount (multiCtrlGate1OracleCircuit (k := k) ctrls t V) ≤
      34 * ctrls.length + 3 := by
  simp only [multiCtrlGate1OracleCircuit, OracleCircuit.elemCount_append,
    OracleCircuit.elemCount_adjoint, elemCount_cons_elemGate2, OracleCircuit.elemCount_nil]
  have h1 := elemCount_andLadder (k := k) (m := m) (s := ctrls.length + 1) ctrls 0 (by omega)
  omega

/-- Direct oracle count of `multiCtrlGate1OracleCircuit` is `0`. -/
theorem oracleCount_multiCtrlGate1OracleCircuit {k m : ℕ} (ctrls : List (Fin m × Bool)) (t : Fin m)
    (V : Gate 1) :
    OracleCircuit.oracleCount (multiCtrlGate1OracleCircuit (k := k) ctrls t V) = 0 := by
  simp [multiCtrlGate1OracleCircuit, oracleCount_andLadder]

/-- Controlled oracle count of `multiCtrlGate1OracleCircuit` is `0`. -/
theorem ctrlOracleCount_multiCtrlGate1OracleCircuit {k m : ℕ} (ctrls : List (Fin m × Bool))
    (t : Fin m) (V : Gate 1) :
    OracleCircuit.ctrlOracleCount (multiCtrlGate1OracleCircuit (k := k) ctrls t V) = 0 := by
  simp [multiCtrlGate1OracleCircuit, ctrlOracleCount_andLadder]

/-- A placed gate that does not touch wire `t` has zero matrix entry when bit `t` differs. -/
private theorem placedGate_matrix_eq_zero_of_ne {w : ℕ} (g : PlacedGate w) {t : Fin w}
    (hg : ∀ i : Fin g.arity, g.wires i ≠ t) {y x : Fin w → Bool} (hyt : y t ≠ x t) :
    (g.matrix : Matrix _ _ ℂ) y x = 0 := by
  rw [PlacedGate.matrix_apply]
  have hnot : ¬∀ j, (¬∃ i, g.wires i = j) → y j = x j := fun h ↦
    hyt (h t fun ⟨i, hi⟩ ↦ hg i hi)
  simp only [hnot, ↓reduceIte]

/-- A circuit that does not touch wire `t` has zero matrix entry when bit `t` differs. -/
private theorem circuit_matrix_eq_zero_of_ne {w : ℕ} {C : Circuit w} {t : Fin w}
    (hC : ∀ g ∈ C, ∀ i : Fin g.arity, g.wires i ≠ t) {y x : Fin w → Bool} (hyt : y t ≠ x t) :
    (C.matrix : Matrix _ _ ℂ) y x = 0 := by
  induction C generalizing y x with
  | nil =>
    have hyx : y ≠ x := fun h ↦ hyt (h ▸ rfl)
    simp [hyx]
  | cons g C ih =>
    have hg : ∀ i : Fin g.arity, g.wires i ≠ t := hC g List.mem_cons_self
    have hC' : ∀ g' ∈ C, ∀ i : Fin g'.arity, g'.wires i ≠ t :=
      fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg')
    simp only [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrt : r t = x t
    · rw [ih hC' (hrt ▸ hyt), zero_mul]
    · rw [placedGate_matrix_eq_zero_of_ne g hg hrt, mul_zero]

/-- Explicit expansion of a placed 1-qubit gate `V` acting on `ket x`. -/
private theorem eval_place_gate1_ket_expand {m : ℕ} (t : Fin m) (V : Gate 1) (x : Fin m → Bool) :
    unitaryEquiv (place (wire1 t) V) (ket x) =
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x t) •
          ket (Function.update x t false) +
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x t) •
          ket (Function.update x t true) := by
  ext z
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      place_apply]
    have hcx : x ∘ wire1 t = fun _ ↦ x t := by ext i; simp
    rw [hcx]
    have hne_ft : Function.update x t false ≠ Function.update x t true := by
      intro h; have := congrFun h t; simp at this
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, wire1 t i = j) → z j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff)]
      cases hzt : z t
      · have hz : z = Function.update x t false := by
          ext j; by_cases h : j = t
          · subst h; simp [hzt]
          · simp [Function.update, h, hoff j (by rintro ⟨i, hi⟩; simp at hi; exact h hi.symm)]
        have hcz : z ∘ wire1 t = fun _ ↦ false := by ext i; simp [hzt]
        rw [hcz, hz]
        simp [hne_ft]
      · have hz : z = Function.update x t true := by
          ext j; by_cases h : j = t
          · subst h; simp [hzt]
          · simp [Function.update, h, hoff j (by rintro ⟨i, hi⟩; simp at hi; exact h hi.symm)]
        have hcz : z ∘ wire1 t = fun _ ↦ true := by ext i; simp [hzt]
        rw [hcz, hz]
        simp [hne_ft.symm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]
      have hne1 : z ≠ Function.update x t false := by
        intro h; subst h; apply hoff; intro j hj
        have h' : j ≠ t := fun h'' ↦ hj ⟨0, by simp [h'']⟩
        simp [Function.update, h']
      have hne2 : z ≠ Function.update x t true := by
        intro h; subst h; apply hoff; intro j hj
        have h' : j ≠ t := fun h'' ↦ hj ⟨0, by simp [h'']⟩
        simp [Function.update, h']
      simp [hne1, hne2]
  · intro b _ hbx; simp [ket_apply, hbx]
  · simp

/-- A placed gate that does not touch wire `t` has matrix entries invariant under replacing bit `t`
by the same value on both row and column. -/
private theorem placedGate_matrix_update_of_ne {w : ℕ} (g : PlacedGate w) (t : Fin w)
    (hg : ∀ i : Fin g.arity, g.wires i ≠ t) (y x : Fin w → Bool) (b : Bool) :
    (g.matrix : Matrix _ _ ℂ) (Function.update y t b) (Function.update x t b) =
      (g.matrix : Matrix _ _ ℂ) (Function.update y t (x t)) x := by
  rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
  have hcomp_y : Function.update y t b ∘ g.wires = Function.update y t (x t) ∘ g.wires := by
    ext i; simp [Function.update, hg i]
  have hcomp_x : Function.update x t b ∘ g.wires = x ∘ g.wires := by
    ext i; simp [Function.update, hg i]
  have hiff : (∀ j, (¬∃ i, g.wires i = j) → Function.update y t b j = Function.update x t b j) ↔
      (∀ j, (¬∃ i, g.wires i = j) → Function.update y t (x t) j = x j) := by
    constructor <;> intro h j hj
    · by_cases hjt : j = t
      · subst hjt; simp
      · have := h j hj; simpa [Function.update, hjt] using this
    · by_cases hjt : j = t
      · subst hjt; simp
      · have := h j hj; simpa [Function.update, hjt] using this
  rw [hcomp_y, hcomp_x]
  exact if_congr hiff rfl rfl

/-- A circuit that does not touch wire `t` has matrix entries invariant under replacing bit `t` by
the same value on both row and column. -/
private theorem circuit_matrix_update_of_ne {w : ℕ} (C : Circuit w) (t : Fin w)
    (hC : ∀ g ∈ C, ∀ i : Fin g.arity, g.wires i ≠ t) (y x : Fin w → Bool) (b : Bool) :
    (C.matrix : Matrix _ _ ℂ) (Function.update y t b) (Function.update x t b) =
      (C.matrix : Matrix _ _ ℂ) (Function.update y t (x t)) x := by
  induction C generalizing y x with
  | nil =>
    simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    constructor <;> intro h <;> ext j
    · by_cases hjt : j = t
      · subst hjt; simp
      · have := congrFun h j; simpa [Function.update, hjt] using this
    · by_cases hjt : j = t
      · subst hjt; simp
      · have := congrFun h j; simpa [Function.update, hjt] using this
  | cons g C ih =>
    have hg : ∀ i : Fin g.arity, g.wires i ≠ t := hC g List.mem_cons_self
    have hC' : ∀ g' ∈ C, ∀ i : Fin g'.arity, g'.wires i ≠ t :=
      fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg')
    simp only [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    have hsplit : ∀ (f : (Fin w → Bool) → ℂ) (c : Bool),
        (∀ r, r t ≠ c → f r = 0) →
        ∑ r : Fin w → Bool, f r =
          ∑ r ∈ Finset.univ.filter (fun r : Fin w → Bool ↦ r t = c), f r := by
      intro f c hf
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      exact hf r (by simpa [Finset.mem_filter] using hr)
    rw [hsplit _ b (fun r hr ↦ by
        rw [placedGate_matrix_eq_zero_of_ne g hg (by simp [hr]), mul_zero]),
      hsplit _ (x t) (fun r hr ↦ by
        rw [placedGate_matrix_eq_zero_of_ne g hg hr, mul_zero])]
    refine Finset.sum_bij (fun r _ ↦ Function.update r t (x t)) ?_ ?_ ?_ ?_
    · intro r _; simp [Finset.mem_filter]
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ t = b := (Finset.mem_filter.mp hr₁).2
      have h2 : r₂ t = b := (Finset.mem_filter.mp hr₂).2
      ext j
      by_cases hjt : j = t
      · subst hjt; rw [h1, h2]
      · have := congrFun heq j; simpa [Function.update, hjt] using this
    · intro r hr
      have hrt : r t = x t := (Finset.mem_filter.mp hr).2
      refine ⟨Function.update r t b, by simp [Finset.mem_filter], ?_⟩
      ext j
      by_cases hjt : j = t
      · subst hjt; simp [hrt]
      · simp [Function.update, hjt]
    · intro r hr
      have hrt : r t = b := (Finset.mem_filter.mp hr).2
      have hreq : Function.update r t b = r := by
        ext j; by_cases hjt : j = t
        · subst hjt; simp [hrt]
        · simp [Function.update, hjt]
      have hru : Function.update (Function.update r t (x t)) t b = r := by
        ext j; by_cases hjt : j = t
        · subst hjt; simp [hrt]
        · simp [Function.update, hjt]
      have h1 := ih hC' y (Function.update r t (x t))
      rw [hru, Function.update_self] at h1
      have h2 := placedGate_matrix_update_of_ne g t hg r x b
      rw [hreq] at h2
      rw [h1, h2]

/-- Correctness of `multiCtrlGate1OracleCircuit`: cleanly implements `multiCtrlGate1 m ctrls t ht V`
with `ctrls.length + 1` clean work ancillas. -/
theorem implements_multiCtrlGate1OracleCircuit {k m : ℕ} (U : Gate k)
    (ctrls : List (Fin m × Bool)) (t : Fin m) (ht : ∀ p ∈ ctrls, p.1 ≠ t) (V : Gate 1) :
    ImplementsWithAncillas
      (OracleCircuit.toCircuit U (multiCtrlGate1OracleCircuit ctrls t V))
      (multiCtrlGate1 m ctrls t ht V) := by
  refine implementsWithAncillas_of_ket fun x ↦ ?_
  set s := ctrls.length + 1
  set lad := andLadder (k := k) (m := m) (s := s) ctrls 0 (by omega)
  set w0 : Fin (m + s) := Fin.natAdd m ⟨0, Nat.succ_pos _⟩
  set tW : Fin (m + s) := Fin.castAdd s t
  have hne : w0 ≠ tW := by intro h; have := congrArg Fin.val h; simp [w0, tW] at this; omega
  have hnotwire : ∀ (l : List (Fin m × Bool)) (off : ℕ) (hf : off + l.length < s),
      (∀ p ∈ l, p.1 ≠ t) →
      ∀ g ∈ OracleCircuit.toCircuit U (andLadder l off hf), ∀ i : Fin g.arity, g.wires i ≠ tW := by
    intro l off hf hl g hg i
    induction l generalizing off g with
    | nil =>
      simp only [andLadder, OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil,
        toPlacedGate_elemGate1, List.mem_singleton] at hg
      subst hg
      simp only [wire1_apply]
      intro heq; have := congrArg Fin.val heq; simp [tW] at this; omega
    | cons p rest ih =>
      rcases p with ⟨c, bv⟩
      have hct : c ≠ t := hl (c, bv) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 ≠ t := fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
      simp only [andLadder, OracleCircuit.toCircuit_append, List.mem_append] at hg
      rcases hg with ((hg1 | hg2) | hg3) | hg4
      · exact ih (off + 1) (by simp at hf; omega) hrest g hg1 i
      · cases bv
        · simp only [Bool.false_eq_true, ↓reduceIte, OracleCircuit.toCircuit_cons,
            OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1, List.mem_singleton] at hg2
          subst hg2
          simp only [wire1_apply]
          intro heq; exact hct (Fin.castAdd_injective m s heq)
        · simp only [↓reduceIte, OracleCircuit.toCircuit_nil, List.not_mem_nil] at hg2
      · rcases wires_mem_toffoliOracleCircuit U _ _ _ _ _ _ g hg3 i with h | h | h
        · intro heq; exact hct (Fin.castAdd_injective m s (h.symm.trans heq))
        · intro heq; rw [h] at heq; have := congrArg Fin.val heq; simp [tW] at this; omega
        · intro heq; rw [h] at heq; have := congrArg Fin.val heq; simp [tW] at this; omega
      · cases bv
        · simp only [Bool.false_eq_true, ↓reduceIte, OracleCircuit.toCircuit_cons,
            OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1, List.mem_singleton] at hg4
          subst hg4
          simp only [wire1_apply]
          intro heq; exact hct (Fin.castAdd_injective m s heq)
        · simp only [↓reduceIte, OracleCircuit.toCircuit_nil, List.not_mem_nil] at hg4
  have hlad_notwire := hnotwire ctrls 0 (by omega) ht
  obtain ⟨y, hy_eval, hy_sys, _, hy_bit⟩ := eval_andLadder_ket U ctrls 0 (by omega)
    (rightZeroAncEmbed m s x) (fun j _ _ ↦ by simp)
  have hbit_eq : y w0 = ctrls.all (fun p ↦ x p.1 == p.2) := by
    rw [hy_bit]
    refine list_all_congr ctrls _ _ fun p _ ↦ ?_
    simp
  have hyt : y tW = x t := by
    simpa [tW] using hy_sys t
  have hlad_upd : ∀ b : Bool,
      (OracleCircuit.toCircuit U lad).eval (ket (Function.update (rightZeroAncEmbed m s x) tW b)) =
        ket (Function.update y tW b) := by
    intro b
    ext z
    rw [Circuit.eval_ket_apply, ket_apply]
    by_cases hzt : z tW = b
    · have hzeq : z = Function.update z tW b := by
        ext j; by_cases h : j = tW
        · subst h; simp [hzt]
        · simp [Function.update, h]
      rw [hzeq, circuit_matrix_update_of_ne _ tW hlad_notwire z (rightZeroAncEmbed m s x) b,
        ← Circuit.eval_ket_apply, hy_eval, ket_apply]
      have hxtw : rightZeroAncEmbed m s x tW = x t := by
        simp [tW]
      rw [hxtw]
      refine if_congr ?_ rfl rfl
      constructor <;> intro heq <;> ext j
      · by_cases h : j = tW
        · subst h; simp
        · have := congrFun heq j; simpa [Function.update, h] using this
      · by_cases h : j = tW
        · subst h; simp [hyt]
        · have := congrFun heq j; simpa [Function.update, h] using this
    · rw [circuit_matrix_eq_zero_of_ne hlad_notwire (by simp [hzt])]
      have hne_z : z ≠ Function.update y tW b := fun h ↦ hzt (by rw [h]; simp)
      simp [hne_z]
  have huncomp : ∀ b : Bool,
      (OracleCircuit.toCircuit U (OracleCircuit.adjoint lad)).eval (ket (Function.update y tW b)) =
        ket (Function.update (rightZeroAncEmbed m s x) tW b) := by
    intro b
    rw [← hlad_upd b, ← Circuit.eval_append]
    have hmat : Circuit.matrix
        (OracleCircuit.toCircuit U lad ++
          OracleCircuit.toCircuit U (OracleCircuit.adjoint lad)) = 1 := by
      rw [Circuit.matrix_append, OracleCircuit.matrix_toCircuit_adjoint, Unitary.star_mul_self]
    rw [Circuit.eval, hmat]
    simp
  have hmid : (OracleCircuit.toCircuit U [elemGate2 (k := k) (ctrl1Gate V) w0 tW hne]).eval
      (ket y) =
      if ctrls.all (fun p ↦ x p.1 == p.2) then
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x t) •
            ket (Function.update y tW false) +
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x t) •
            ket (Function.update y tW true)
      else ket y := by
    simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil, toPlacedGate_elemGate2,
      Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix]
    rw [eval_place_controlledGate1_ket, hbit_eq]
    split_ifs with hc
    · rw [eval_place_gate1_ket_expand tW V y, hyt]
    · rfl
  change (OracleCircuit.toCircuit U
      (lad ++ [elemGate2 (k := k) (ctrl1Gate V) w0 tW hne] ++
        OracleCircuit.adjoint lad)).eval (ket (rightZeroAncEmbed m s x)) =
      rightZeroAncState m s (unitaryEquiv (multiCtrlGate1 m ctrls t ht V) (ket x))
  simp only [OracleCircuit.toCircuit_append, Circuit.eval_append]
  rw [show (OracleCircuit.toCircuit U lad).eval (ket (rightZeroAncEmbed m s x)) = ket y from
      hy_eval, hmid, eval_multiCtrlGate1_ket]
  split_ifs with hc
  · rw [map_add, map_smul, map_smul, huncomp false, huncomp true]
    have hupd_emb : ∀ b : Bool,
        Function.update (rightZeroAncEmbed m s x) tW b =
          rightZeroAncEmbed m s (Function.update x t b) := fun b ↦ by
      ext j
      refine Fin.addCases ?_ ?_ j
      · intro r
        by_cases hrt : r = t
        · subst hrt; simp [tW]
        · have hne' : Fin.castAdd s r ≠ tW := fun h ↦ hrt (Fin.castAdd_injective m s h)
          simp [Function.update, hrt, hne']
      · intro r
        have hne' : Fin.natAdd m r ≠ tW := by
          intro h; have := congrArg Fin.val h; simp [tW] at this; omega
        simp [Function.update, hne']
    rw [hupd_emb false, hupd_emb true, eval_place_gate1_ket_expand t V x]
    have hlin := (rightZeroAncIsometry m s).map_add
      ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x t) •
          ket (Function.update x t false))
      ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x t) •
          ket (Function.update x t true))
    simpa [rightZeroAncIsometry_apply, map_smul, rightZeroAncState_ket] using hlin.symm
  · have huncomp0 : (OracleCircuit.toCircuit U (OracleCircuit.adjoint lad)).eval (ket y) =
        ket (rightZeroAncEmbed m s x) := by
      have h := huncomp (x t)
      have hy_same : Function.update y tW (x t) = y := by
        ext j; by_cases hj : j = tW
        · subst hj; simp [hyt]
        · simp [Function.update, hj]
      have hx_same : Function.update (rightZeroAncEmbed m s x) tW (x t) =
          rightZeroAncEmbed m s x := by
        ext j; by_cases hj : j = tW
        · subst hj; simp [tW]
        · simp [Function.update, hj]
      rwa [hy_same, hx_same] at h
    rw [huncomp0, rightZeroAncState_ket]


end Papers.arxiv_2107_10764
