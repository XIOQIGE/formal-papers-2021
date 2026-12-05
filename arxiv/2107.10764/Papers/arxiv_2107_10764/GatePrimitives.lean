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

public import Papers.arxiv_2107_10764.Defs
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Gate Primitives and Exact 15-Gate Toffoli Decomposition

This module provides explicit 1- and 2-qubit gate primitives, ket-action lemmas, and the exact
15-gate Toffoli decomposition used throughout our formalization of arXiv:2107.10764:

1. Standard single-qubit gates (`diagGate1`, `gateS`, `gatePhase`, `gateRz`, `gateNegId`,
   `gateRy`) and wire-embedding helpers (`wire1`, `wire2`, `wire3`).
2. Ket-action lemmas for placed elementary gates (`X`, `CNOT`, `Toffoli`, `H`, `Ry`, and
   controlled single-qubit unitaries).
3. The exact 15-gate 1- and 2-qubit decomposition of the 3-qubit Toffoli gate
   (`toffoliElemCircuit`, `toffoliOracleCircuit`, Nielsen & Chuang Fig. 4.9, cited in
   Appendix A.3 `main.tex:537`).

## Main results

* `Papers.«arxiv-2107.10764».matrix_toffoliElemCircuit`: the 15-gate elementary circuit equals
  `Cslib.Quantum.Gate.toffoli`.
* `Papers.«arxiv-2107.10764».matrix_toffoliOracleCircuit`: the lifted `OracleCircuit` compiles to
  the placed `Gate.toffoli` using `15` elementary gates and `0` oracle calls.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset

/-! ### Wire Embeddings and Single-Qubit Gates -/

/-- Embedding of `1` wire `i : Fin m` into `Fin m`. -/
def wire1 {m : ℕ} (i : Fin m) : Fin 1 ↪ Fin m where
  toFun _ := i
  inj' a b _ := Subsingleton.elim a b

/-- Embedding of `2` distinct wires `(i, j)` into `Fin m`. -/
def wire2 {m : ℕ} (i j : Fin m) (hij : i ≠ j) : Fin 2 ↪ Fin m where
  toFun k := if k.1 = 0 then i else j
  inj' a b hab := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hij
    · rfl

/-- Embedding of `3` pairwise distinct wires `(i, j, k)` into `Fin m`. -/
def wire3 {m : ℕ} (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin m where
  toFun r := if r.1 = 0 then i else if r.1 = 1 then j else k
  inj' a b hab := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab hik
    · exact absurd hab.symm hij
    · rfl
    · exact absurd hab hjk
    · exact absurd hab.symm hik
    · exact absurd hab.symm hjk
    · rfl

@[simp] theorem wire1_apply {m : ℕ} (i : Fin m) (r : Fin 1) : wire1 i r = i := by rfl

@[simp] theorem wire2_zero {m : ℕ} (i j : Fin m) (hij : i ≠ j) : wire2 i j hij 0 = i := by rfl

@[simp] theorem wire2_one {m : ℕ} (i j : Fin m) (hij : i ≠ j) : wire2 i j hij 1 = j := by rfl

@[simp] theorem wire3_zero {m : ℕ} (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := by rfl

@[simp] theorem wire3_one {m : ℕ} (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := by rfl

@[simp] theorem wire3_two {m : ℕ} (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := by rfl

/-- Helper to construct a diagonal `k`-qubit unitary gate from unit-modulus diagonal entries. -/
noncomputable def diagGate {k : ℕ} (d : (Fin k → Bool) → ℂ) (hd : ∀ x, ‖d x‖ = 1) : Gate k :=
  ⟨Matrix.diagonal d, by
    change Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd y,
          one_pow, Complex.ofReal_one]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hyb : y = b
      · subst hyb; simp [Ne.symm hyx]
      · simp [hyb]⟩

/-- Entry formula for `diagGate`. -/
theorem diagGate_apply {k : ℕ} (d : (Fin k → Bool) → ℂ) (hd : ∀ x, ‖d x‖ = 1)
    (y x : Fin k → Bool) :
    (diagGate d hd : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x then d y else 0 := by
  simp [diagGate, Matrix.diagonal_apply]

/-- Action of a placed `diagGate` on any computational basis state `ket x`. -/
theorem eval_place_diagGate_ket {k m : ℕ} (A : Fin k ↪ Fin m) (d : (Fin k → Bool) → ℂ)
    (hd : ∀ x, ‖d x‖ = 1) (x : Fin m → Bool) :
    unitaryEquiv (place A (diagGate d hd)) (ket x) = d (x ∘ A) • ket x := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one, PiLp.smul_apply, smul_eq_mul, place_apply,
      diagGate_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte, mul_zero]
      split_ifs with hag hcomp
      · exfalso
        apply hyx
        ext j
        by_cases hj : ∃ i, A i = j
        · obtain ⟨i, rfl⟩ := hj
          exact congrFun hcomp i
        · exact hag j hj
      · rfl
      · rfl
  · intro b _ hbx
    simp [ket_apply, hbx]
  · simp

/-- Single-qubit diagonal gate `diag(d0, d1)`. -/
noncomputable def diagGate1 (d0 d1 : ℂ) (h0 : ‖d0‖ = 1) (h1 : ‖d1‖ = 1) : Gate 1 :=
  diagGate (fun x ↦ if x 0 then d1 else d0) (fun x ↦ by cases x 0 <;> simp [h0, h1])

/-- The phase gate `S = diag(1, i)`. -/
noncomputable def gateS : Gate 1 :=
  diagGate1 1 Complex.I (by simp) (by simp)

/-- The phase gate `P(φ) = diag(1, e^{i φ})`. -/
noncomputable def gatePhase (φ : ℝ) : Gate 1 :=
  diagGate1 1 (Complex.exp (Complex.I * φ)) (by simp) (Complex.norm_exp_I_mul_ofReal φ)

/-- The `Z`-rotation gate `R_z(φ) = diag(e^{i φ}, e^{-i φ})`. -/
noncomputable def gateRz (φ : ℝ) : Gate 1 :=
  diagGate1 (Complex.exp (Complex.I * φ)) (Complex.exp (-(Complex.I * φ)))
    (Complex.norm_exp_I_mul_ofReal φ)
    (by rw [show -(Complex.I * (φ : ℂ)) = Complex.I * ((-φ : ℝ) : ℂ) by push_cast; ring]
        exact Complex.norm_exp_I_mul_ofReal (-φ))

/-- The global-phase `-1` gate on 1 qubit `diag(-1, -1)`. -/
noncomputable def gateNegId : Gate 1 :=
  diagGate1 (-1) (-1) (by simp) (by simp)

/-- Real orthogonal single-qubit rotation `[[a, -b], [b, a]]` with `a^2 + b^2 = 1`, mapping
`|0⟩ ↦ a |0⟩ + b |1⟩` and `|1⟩ ↦ -b |0⟩ + a |1⟩`. -/
noncomputable def gateRy (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : Gate 1 :=
  let M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    Matrix.of fun y x ↦
      match y 0, x 0 with
      | false, false => (a : ℂ)
      | false, true  => (-b : ℂ)
      | true,  false => (b : ℂ)
      | true,  true  => (a : ℂ)
  ⟨M, by
    change M ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
        ∑ r : Fin 1 → Bool, f r = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
      rfl
    have hext : ∀ y x : Fin 1 → Bool, y = x ↔ y 0 = x 0 := fun y x ↦
      ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by rwa [Subsingleton.elim i 0]⟩
    have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by
      exact_mod_cast hab
    ext y x
    simp only [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, hsum, hext]
    cases y 0 <;> cases x 0 <;>
      simp only [RCLike.star_def, map_neg, Complex.conj_ofReal, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false]
    · simpa [sq] using habC
    · ring
    · ring
    · rw [add_comm]; simpa [sq] using habC⟩

/-- Entry formula for `gateRy`. -/
theorem gateRy_apply (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (y x : Fin 1 → Bool) :
    (gateRy a b hab : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (a : ℂ)
      | false, true  => (-b : ℂ)
      | true,  false => (b : ℂ)
      | true,  true  => (a : ℂ) := by
  rfl

/-- Elementary `OracleOp` constructors (all with `arity ≤ 2`). -/
def elemGate1 {k m : ℕ} (G : Gate 1) (w : Fin m) : OracleOp k m :=
  .elem ⟨1, G, wire1 w⟩ (by dsimp; omega)

/-- Elementary 2-qubit `OracleOp` constructor. -/
def elemGate2 {k m : ℕ} (G : Gate 2) (w₀ w₁ : Fin m) (h : w₀ ≠ w₁) : OracleOp k m :=
  .elem ⟨2, G, wire2 w₀ w₁ h⟩ (by dsimp; omega)

@[simp] theorem toPlacedGate_elemGate1 {k m : ℕ} (U : Gate k) (G : Gate 1) (w : Fin m) :
    (elemGate1 (k := k) G w).toPlacedGate U = ⟨1, G, wire1 w⟩ := by
  simp [elemGate1]

@[simp] theorem toPlacedGate_elemGate2 {k m : ℕ} (U : Gate k) (G : Gate 2)
    (w₀ w₁ : Fin m) (h : w₀ ≠ w₁) :
    (elemGate2 (k := k) G w₀ w₁ h).toPlacedGate U = ⟨2, G, wire2 w₀ w₁ h⟩ := by
  simp [elemGate2]

@[simp] theorem elemCount_cons_elemGate1 {k m : ℕ} (G : Gate 1) (w : Fin m)
    (C : OracleCircuit k m) :
    OracleCircuit.elemCount (elemGate1 G w :: C) = OracleCircuit.elemCount C + 1 := by
  simp [elemGate1]

@[simp] theorem elemCount_cons_elemGate2 {k m : ℕ} (G : Gate 2) (w₀ w₁ : Fin m) (h : w₀ ≠ w₁)
    (C : OracleCircuit k m) :
    OracleCircuit.elemCount (elemGate2 G w₀ w₁ h :: C) = OracleCircuit.elemCount C + 1 := by
  simp [elemGate2]

@[simp] theorem oracleCount_cons_elemGate1 {k m : ℕ} (G : Gate 1) (w : Fin m)
    (C : OracleCircuit k m) :
    OracleCircuit.oracleCount (elemGate1 G w :: C) = OracleCircuit.oracleCount C := by
  simp [elemGate1]

@[simp] theorem oracleCount_cons_elemGate2 {k m : ℕ} (G : Gate 2) (w₀ w₁ : Fin m) (h : w₀ ≠ w₁)
    (C : OracleCircuit k m) :
    OracleCircuit.oracleCount (elemGate2 G w₀ w₁ h :: C) = OracleCircuit.oracleCount C := by
  simp [elemGate2]

@[simp] theorem ctrlOracleCount_cons_elemGate1 {k m : ℕ} (G : Gate 1) (w : Fin m)
    (C : OracleCircuit k m) :
    OracleCircuit.ctrlOracleCount (elemGate1 G w :: C) = OracleCircuit.ctrlOracleCount C := by
  simp [elemGate1]

@[simp] theorem ctrlOracleCount_cons_elemGate2 {k m : ℕ} (G : Gate 2) (w₀ w₁ : Fin m) (h : w₀ ≠ w₁)
    (C : OracleCircuit k m) :
    OracleCircuit.ctrlOracleCount (elemGate2 G w₀ w₁ h :: C) = OracleCircuit.ctrlOracleCount C := by
  simp [elemGate2]

/-- Action of a placed `diagGate1 d0 d1` on a computational basis state `ket x`. -/
theorem eval_place_diagGate1_ket {m : ℕ} (d0 d1 : ℂ) (h0 : ‖d0‖ = 1) (h1 : ‖d1‖ = 1)
    (w : Fin m) (x : Fin m → Bool) :
    unitaryEquiv (place (wire1 w) (diagGate1 d0 d1 h0 h1)) (ket x) =
      (if x w then d1 else d0) • ket x := by
  simpa only [diagGate1, Function.comp_apply, wire1_apply] using eval_place_diagGate_ket (wire1 w)
    (fun z ↦ if z 0 then d1 else d0) (fun z ↦ by cases z 0 <;> simp [h0, h1]) x

/-- Action of a placed `gatePhase φ` on a computational basis state `ket x`. -/
theorem eval_place_gatePhase_ket {m : ℕ} (φ : ℝ) (w : Fin m) (x : Fin m → Bool) :
    unitaryEquiv (place (wire1 w) (gatePhase φ)) (ket x) =
      (if x w then Complex.exp (Complex.I * φ) else 1) • ket x :=
  eval_place_diagGate1_ket 1 (Complex.exp (Complex.I * φ)) (by simp)
    (Complex.norm_exp_I_mul_ofReal φ) w x

/-- Action of a placed `gateS` on a computational basis state `ket x`. -/
theorem eval_place_gateS_ket {m : ℕ} (w : Fin m) (x : Fin m → Bool) :
    unitaryEquiv (place (wire1 w) gateS) (ket x) = (if x w then Complex.I else 1) • ket x :=
  eval_place_diagGate1_ket 1 Complex.I (by simp) (by simp) w x

/-- Action of a placed `gateNegId` on a computational basis state `ket x`. -/
theorem eval_place_gateNegId_ket {m : ℕ} (w : Fin m) (x : Fin m → Bool) :
    unitaryEquiv (place (wire1 w) gateNegId) (ket x) = (-1 : ℂ) • ket x := by
  simpa [gateNegId] using eval_place_diagGate1_ket (-1) (-1) (by simp) (by simp) w x

/-- Action of a placed `1`-qubit `X` gate (`Gate.not`) on a computational basis state `ket x`. -/
theorem eval_place_not_ket {m : ℕ} (w : Fin m) (x : Fin m → Bool) :
    unitaryEquiv (place (wire1 w) Gate.not) (ket x) = ket (Function.update x w (!x w)) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one, place_apply]
    have hnot : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (y ∘ wire1 w) (x ∘ wire1 w) = if y w = !x w then 1 else 0 := by
      have h := Gate.ofPerm_apply
        (Function.Involutive.toPerm (fun z : Fin 1 → Bool ↦ fun _ ↦ !z 0)
          (fun z ↦ by funext i; fin_cases i; simp)) (y ∘ wire1 w) (x ∘ wire1 w)
      have hcoe : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          (Gate.ofPerm (Function.Involutive.toPerm (fun z : Fin 1 → Bool ↦ fun _ ↦ !z 0)
            (fun z ↦ by funext i; fin_cases i; simp)) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := rfl
      rw [hcoe, h]
      refine if_congr ⟨fun heq ↦ congrFun heq 0, fun heq ↦ funext fun i ↦ by
        fin_cases i; exact heq⟩ rfl rfl
    rw [hnot]
    have hiff : ((∀ j, (¬∃ i : Fin 1, wire1 w i = j) → y j = x j) ∧ y w = !x w) ↔
        y = Function.update x w (!x w) := by
      constructor
      · rintro ⟨hoff, hw⟩
        ext j
        by_cases hje : j = w
        · subst hje; simp [hw]
        · simp only [Function.update, hje, ↓reduceDIte]
          exact hoff j (by rintro ⟨i, rfl⟩; exact hje rfl)
      · intro heq
        subst heq
        refine ⟨fun j hj ↦ ?_, by simp⟩
        have hne : j ≠ w := fun h ↦ hj ⟨0, h.symm⟩
        simp [Function.update, hne]
    by_cases h : y = Function.update x w (!x w)
    · obtain ⟨h1, h2⟩ := hiff.mpr h
      split_ifs; rfl
    · split_ifs with h1 h2
      · exact absurd (hiff.mp ⟨h1, h2⟩) h
      · rfl
      · rfl
  · intro b _ hbx; simp [ket_apply, hbx]
  · simp

/-- Action of a placed `2`-qubit `CNOT` gate on a computational basis state `ket x`. -/
theorem eval_place_cnot_ket {m : ℕ} (c t : Fin m) (hct : c ≠ t) (x : Fin m → Bool) :
    unitaryEquiv (place (wire2 c t hct) Gate.cnot) (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one, place_apply]
    have hcnot : (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ wire2 c t hct) (x ∘ wire2 c t hct) =
        if y c = x c ∧ y t = (x t ^^ x c) then 1 else 0 := by
      have h := Gate.ofPerm_apply
        (Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
          (fun z ↦ by funext i; fin_cases i <;> simp [Function.update]))
        (y ∘ wire2 c t hct) (x ∘ wire2 c t hct)
      have hcoe : (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
          (Gate.ofPerm (Function.Involutive.toPerm
            (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
            (fun z ↦ by funext i; fin_cases i <;> simp [Function.update])) :
            Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := rfl
      rw [hcoe, h]
      refine if_congr ?_ rfl rfl
      have hperm : ∀ z : Fin 2 → Bool,
          Function.Involutive.toPerm
            (fun w : Fin 2 → Bool ↦ Function.update w 1 (w 1 ^^ w 0))
            (fun w ↦ by funext i; fin_cases i <;> simp [Function.update]) z =
            Function.update z 1 (z 1 ^^ z 0) := fun _ ↦ rfl
      rw [hperm]
      constructor
      · intro heq
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        simp only [Function.comp_apply, wire2_zero, wire2_one,
          Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨hc, ht⟩
        ext i
        fin_cases i
        · simp [Function.update, hc]
        · simp [Function.update, ht]
    rw [hcnot]
    have hiff : ((∀ j, (¬∃ i : Fin 2, wire2 c t hct i = j) → y j = x j) ∧
        (y c = x c ∧ y t = (x t ^^ x c))) ↔ y = Function.update x t (x t ^^ x c) := by
      constructor
      · rintro ⟨hoff, hc, ht⟩
        ext j
        by_cases hjt : j = t
        · subst hjt; simp [ht]
        · simp only [Function.update, hjt, ↓reduceDIte]
          by_cases hjc : j = c
          · subst hjc; exact hc
          · refine hoff j ?_
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hjc hi.symm
            · exact hjt hi.symm
      · intro heq
        subst heq
        refine ⟨fun j hj ↦ ?_, by simp [Function.update, hct], by simp⟩
        have hjt : j ≠ t := fun h ↦ hj ⟨1, h.symm⟩
        simp [Function.update, hjt]
    by_cases h : y = Function.update x t (x t ^^ x c)
    · obtain ⟨h1, h2⟩ := hiff.mpr h
      split_ifs; rfl
    · split_ifs with h1 h2
      · exact absurd (hiff.mp ⟨h1, h2⟩) h
      · rfl
      · rfl
  · intro b _ hbx; simp [ket_apply, hbx]
  · simp

/-- Action of a placed `Gate.toffoli` on a computational basis state `ket x`. -/
theorem eval_place_toffoli_ket {m : ℕ} (c₀ c₁ t : Fin m) (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t)
    (h1t : c₁ ≠ t) (x : Fin m → Bool) :
    unitaryEquiv (place (wire3 c₀ c₁ t h01 h0t h1t) Gate.toffoli) (ket x) =
      ket (Function.update x t (x t ^^ (x c₀ && x c₁))) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one, place_apply]
    have htof : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
        (y ∘ wire3 c₀ c₁ t h01 h0t h1t) (x ∘ wire3 c₀ c₁ t h01 h0t h1t) =
        if y c₀ = x c₀ ∧ y c₁ = x c₁ ∧ y t = (x t ^^ (x c₀ && x c₁)) then 1 else 0 := by
      have h := Gate.ofPerm_apply
        (Function.Involutive.toPerm
          (fun z : Fin 3 → Bool ↦ Function.update z 2 (z 2 ^^ (z 0 && z 1)))
          (fun z ↦ by funext i; fin_cases i <;> simp [Function.update]))
        (y ∘ wire3 c₀ c₁ t h01 h0t h1t) (x ∘ wire3 c₀ c₁ t h01 h0t h1t)
      have hcoe : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
          (Gate.ofPerm (Function.Involutive.toPerm
            (fun z : Fin 3 → Bool ↦ Function.update z 2 (z 2 ^^ (z 0 && z 1)))
            (fun z ↦ by funext i; fin_cases i <;> simp [Function.update])) :
            Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := rfl
      rw [hcoe, h]
      refine if_congr ?_ rfl rfl
      have hperm : ∀ z : Fin 3 → Bool,
          Function.Involutive.toPerm
            (fun w : Fin 3 → Bool ↦ Function.update w 2 (w 2 ^^ (w 0 && w 1)))
            (fun w ↦ by funext i; fin_cases i <;> simp [Function.update]) z =
            Function.update z 2 (z 2 ^^ (z 0 && z 1)) := fun _ ↦ rfl
      rw [hperm]
      constructor
      · intro heq
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        have h2 := congrFun heq 2
        simp only [Function.comp_apply, wire3_zero, wire3_one,
          wire3_two, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] at h0 h1 h2
        exact ⟨h0, h1, h2⟩
      · rintro ⟨h0, h1, h2⟩
        ext i
        fin_cases i
        · simp [Function.update, h0]
        · simp [Function.update, h1]
        · simp [Function.update, h2]
    rw [htof]
    have hiff : ((∀ j, (¬∃ i : Fin 3, wire3 c₀ c₁ t h01 h0t h1t i = j) → y j = x j) ∧
        (y c₀ = x c₀ ∧ y c₁ = x c₁ ∧ y t = (x t ^^ (x c₀ && x c₁)))) ↔
        y = Function.update x t (x t ^^ (x c₀ && x c₁)) := by
      constructor
      · rintro ⟨hoff, h0, h1, h2⟩
        ext j
        by_cases hjt : j = t
        · subst hjt; simp [h2]
        · simp only [Function.update, hjt, ↓reduceDIte]
          by_cases hj0 : j = c₀
          · subst hj0; exact h0
          · by_cases hj1 : j = c₁
            · subst hj1; exact h1
            · refine hoff j ?_
              rintro ⟨i, hi⟩
              fin_cases i
              · exact hj0 hi.symm
              · exact hj1 hi.symm
              · exact hjt hi.symm
      · intro heq
        subst heq
        refine ⟨fun j hj ↦ ?_, by simp [Function.update, h0t], by simp [Function.update, h1t],
          by simp⟩
        have hjt : j ≠ t := fun h ↦ hj ⟨2, h.symm⟩
        simp [Function.update, hjt]
    by_cases h : y = Function.update x t (x t ^^ (x c₀ && x c₁))
    · obtain ⟨h1, h2⟩ := hiff.mpr h
      split_ifs; rfl
    · split_ifs with h1 h2
      · exact absurd (hiff.mp ⟨h1, h2⟩) h
      · rfl
      · rfl
  · intro b _ hbx; simp [ket_apply, hbx]
  · simp

/-- Action of a placed `Gate.hadamard` on a computational basis state `ket x`. -/
theorem eval_place_hadamard_ket {m : ℕ} (w : Fin m) (x : Fin m → Bool) :
    unitaryEquiv (place (wire1 w) Gate.hadamard) (ket x) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • ket (Function.update x w false) +
      ((if x w then -1 else 1 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) •
        ket (Function.update x w true) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      place_apply, Gate.hadamard_apply]
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, wire1 w i = j) → y j = x j
    · have hcases : y = Function.update x w false ∨ y = Function.update x w true := by
        cases hyw : y w
        · left
          ext j
          by_cases h : j = w
          · subst h; simp [hyw]
          · simp [Function.update, h, hoff j (by rintro ⟨i, rfl⟩; exact h rfl)]
        · right
          ext j
          by_cases h : j = w
          · subst h; simp [hyw]
          · simp [Function.update, h, hoff j (by rintro ⟨i, rfl⟩; exact h rfl)]
      have hne_ft : Function.update x w false ≠ Function.update x w true := by
        intro h; have := congrFun h w; simp at this
      rcases hcases with rfl | rfl
      · split_ifs <;> simp_all [Function.update]
      · split_ifs <;> simp_all [Function.update]
    · have hne1 : y ≠ Function.update x w false := by
        intro h; subst h; apply hoff; intro j hj
        have hne : j ≠ w := fun h' ↦ hj ⟨0, h'.symm⟩
        simp [Function.update, hne]
      have hne2 : y ≠ Function.update x w true := by
        intro h; subst h; apply hoff; intro j hj
        have hne : j ≠ w := fun h' ↦ hj ⟨0, h'.symm⟩
        simp [Function.update, hne]
      simp [hne1, hne2, show ¬∀ j, ¬w = j → y j = x j from
        fun h ↦ hoff fun j hj ↦ h j fun hw ↦ hj ⟨0, hw⟩]
  · intro b _ hbx; simp [ket_apply, hbx]
  · simp

/-- Action of a placed `gateRy a b hab` on `ket x` when `x w = false`. -/
theorem eval_place_gateRy_ket_false {m : ℕ} (w : Fin m) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (x : Fin m → Bool) (hxw : x w = false) :
    unitaryEquiv (place (wire1 w) (gateRy a b hab)) (ket x) =
      (a : ℂ) • ket (Function.update x w false) + (b : ℂ) • ket (Function.update x w true) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      place_apply, gateRy_apply, Function.comp_apply, wire1_apply, hxw]
    have hne_ft : Function.update x w false ≠ Function.update x w true := by
      intro h; have := congrFun h w; simp at this
    by_cases hoff : ∀ j, (¬∃ _ : Fin 1, w = j) → y j = x j
    · cases hyw : y w
      · have hy : y = Function.update x w false := by
          ext j; by_cases h : j = w
          · subst h; simp [hyw]
          · simp [Function.update, h, hoff j (by rintro ⟨i, rfl⟩; exact h rfl)]
        rw [hy]
        split_ifs <;> simp_all
      · have hy : y = Function.update x w true := by
          ext j; by_cases h : j = w
          · subst h; simp [hyw]
          · simp [Function.update, h, hoff j (by rintro ⟨i, rfl⟩; exact h rfl)]
        rw [hy]
        split_ifs <;> simp_all
    · have hne1 : y ≠ Function.update x w false := by
        intro h; subst h; apply hoff; intro j hj
        have hne : j ≠ w := fun h' ↦ hj ⟨0, h'.symm⟩
        simp [Function.update, hne]
      have hne2 : y ≠ Function.update x w true := by
        intro h; subst h; apply hoff; intro j hj
        have hne : j ≠ w := fun h' ↦ hj ⟨0, h'.symm⟩
        simp [Function.update, hne]
      simp [hne1, hne2, show ¬∀ j, ¬w = j → y j = x j from
        fun h ↦ hoff fun j hj ↦ h j fun hw ↦ hj ⟨0, hw⟩]
  · intro b _ hbx; simp [ket_apply, hbx]
  · simp

/-- Action of a placed `controlledGate ctrlVal V` (for a `1`-qubit gate `V`) on `ket x`. -/
theorem eval_place_controlledGate1_ket {m : ℕ} (ctrlVal : Bool) (V : Gate 1) (c t : Fin m)
    (hct : c ≠ t) (x : Fin m → Bool) :
    unitaryEquiv (place (wire2 c t hct) (controlledGate ctrlVal V)) (ket x) =
      if x c = ctrlVal then unitaryEquiv (place (wire1 t) V) (ket x) else ket x := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [ket_apply, ↓reduceIte, mul_one, place_apply, controlledGate_apply,
      Function.comp_apply, wire2_zero]
    by_cases hxc : x c = ctrlVal
    · simp only [hxc, ↓reduceIte]
      rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
      · simp only [ket_apply, ↓reduceIte, mul_one, place_apply]
        have hcomp_y : (fun i : Fin 1 ↦ y (wire2 c t hct i.succ)) = y ∘ wire1 t := by
          ext i; fin_cases i; rfl
        have hcomp_x : (fun i : Fin 1 ↦ x (wire2 c t hct i.succ)) = x ∘ wire1 t := by
          ext i; fin_cases i; rfl
        rw [hcomp_y, hcomp_x]
        have hiff : ((∀ j, (¬∃ i : Fin 2, wire2 c t hct i = j) → y j = x j) ∧ y c = x c) ↔
            ∀ j, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j := by
          constructor
          · rintro ⟨h2, hyc⟩ j hj
            by_cases hjc : j = c
            · subst hjc; exact hyc
            · refine h2 j ?_
              rintro ⟨i, hi⟩
              fin_cases i
              · exact hjc hi.symm
              · exact hj ⟨0, hi⟩
          · intro h1
            refine ⟨fun j hj ↦ h1 j (by rintro ⟨i, hi⟩; exact hj ⟨1, hi⟩),
              h1 c (by rintro ⟨i, hi⟩; exact hct hi.symm)⟩
        by_cases h1 : ∀ j, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j
        · obtain ⟨h2, hyc⟩ := hiff.mpr h1
          have hyc' : y c = ctrlVal := hyc.trans hxc
          split_ifs; rfl
        · split_ifs with h2 hyc
          · exact absurd (hiff.mp ⟨h2, hyc.trans hxc.symm⟩) h1
          · rfl
          · rfl
      · intro b _ hbx; simp [ket_apply, hbx]
      · simp
    · simp only [hxc, ↓reduceIte]
      have hiff : ((∀ j, (¬∃ i : Fin 2, wire2 c t hct i = j) → y j = x j) ∧
          y c = x c ∧ (fun i : Fin 1 ↦ y (wire2 c t hct i.succ)) =
            (fun i : Fin 1 ↦ x (wire2 c t hct i.succ))) ↔ y = x := by
        constructor
        · rintro ⟨h2, hyc, hyt⟩
          ext j
          by_cases hjc : j = c
          · subst hjc; exact hyc
          · by_cases hjt : j = t
            · subst hjt; exact congrFun hyt 0
            · refine h2 j ?_
              rintro ⟨i, hi⟩
              fin_cases i
              · exact hjc hi.symm
              · exact hjt hi.symm
        · intro hyx; subst hyx; exact ⟨fun _ _ ↦ rfl, rfl, rfl⟩
      rw [ket_apply]
      split_ifs with h2 hyc hyt hyx
      · rfl
      · exact absurd (hiff.mp ⟨h2, hyc, hyt⟩) hyx
      · exact absurd (hiff.mpr ‹y = x›).2.2 hyt
      · rfl
      · exact absurd (hiff.mpr ‹y = x›).2.1 hyc
      · rfl
      · exact absurd (hiff.mpr ‹y = x›).1 h2
      · rfl
  · intro b _ hbx; simp [ket_apply, hbx]
  · simp

/-- `ctrl0Gate V` decomposes into `X(0) · ctrl1Gate V · X(0)`. -/
theorem ctrl0Gate_eq_not_mul_ctrl1Gate_mul_not {k : ℕ} (V : Gate k) :
    ctrl0Gate V = place (wire1 0) Gate.not * ctrl1Gate V * place (wire1 0) Gate.not := by
  have heq : ∀ x : Fin (k + 1) → Bool,
      unitaryEquiv (ctrl0Gate V) (ket x) =
        unitaryEquiv (place (wire1 0) Gate.not * ctrl1Gate V * place (wire1 0) Gate.not)
          (ket x) := by
    intro x
    ext y
    rw [unitaryEquiv_mul, unitaryEquiv_mul, eval_place_not_ket]
    have hinv : unitaryEquiv (place (wire1 (0 : Fin (k + 1))) Gate.not)
        (unitaryEquiv (ctrl1Gate V) (ket (Function.update x 0 (!x 0)))) =
        unitaryEquiv (ctrl0Gate V) (ket x) := by
      ext z
      have hX : ∀ ψ : Qubits (k + 1),
          (unitaryEquiv (place (wire1 (0 : Fin (k + 1))) Gate.not) ψ).ofLp z =
            ψ.ofLp (Function.update z 0 (!z 0)) := by
        intro ψ
        rw [← sum_smul_ket ψ, map_sum, sum_smul_ket_apply]
        have hstep : ∀ b : Fin (k + 1) → Bool,
            (unitaryEquiv (place (wire1 (0 : Fin (k + 1))) Gate.not) (ψ.ofLp b • ket b)).ofLp z =
              ψ.ofLp b * (if z = Function.update b 0 (!b 0) then 1 else 0) := by
          intro b
          rw [map_smul, eval_place_not_ket, PiLp.smul_apply, smul_eq_mul, ket_apply]
        have hsum : (∑ b : Fin (k + 1) → Bool,
            unitaryEquiv (place (wire1 (0 : Fin (k + 1))) Gate.not) (ψ.ofLp b • ket b)).ofLp z =
            ∑ b : Fin (k + 1) → Bool,
              (unitaryEquiv (place (wire1 (0 : Fin (k + 1))) Gate.not)
                (ψ.ofLp b • ket b)).ofLp z := by
          induction (Finset.univ : Finset (Fin (k + 1) → Bool)) using Finset.cons_induction with
          | empty => simp
          | cons a s ha _ => simp
        rw [hsum]
        simp_rw [hstep]
        rw [Finset.sum_eq_single (Function.update z 0 (!z 0))]
        · simp
        · intro b _ hb
          have hne : z ≠ Function.update b 0 (!b 0) := by
            intro h
            apply hb
            rw [h]
            ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Function.update]) i
          simp [hne]
        · simp
      rw [hX]
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, controlledGate_apply]
      have hz0 : Function.update z 0 (!z 0) 0 = !z 0 := by simp
      have hx0 : Function.update x 0 (!x 0) 0 = !x 0 := by simp
      have hzs : (fun i : Fin k ↦ Function.update z 0 (!z 0) i.succ) = fun i ↦ z i.succ := by
        ext i; simp [Function.update]
      have hxs : (fun i : Fin k ↦ Function.update x 0 (!x 0) i.succ) = fun i ↦ x i.succ := by
        ext i; simp [Function.update]
      rw [hz0, hx0, hzs, hxs]
      cases hz : z 0 <;> cases hx : x 0 <;> simp
    exact congrArg (fun v : Qubits (k + 1) ↦ v.ofLp y) hinv.symm
  apply Subtype.ext
  ext y x
  have := congrArg (fun v : Qubits (k + 1) ↦ v.ofLp y) (heq x)
  simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using this

/-! ### Exact 15-Gate 1- and 2-Qubit Decomposition of the Toffoli Gate -/

private noncomputable def cczElemCircuit : Circuit 3 :=
  [ ⟨2, Gate.cnot, wire2 1 2 (by decide)⟩,
    ⟨1, star (gatePhase (Real.pi / 4)), wire1 2⟩,
    ⟨2, Gate.cnot, wire2 0 2 (by decide)⟩,
    ⟨1, gatePhase (Real.pi / 4), wire1 2⟩,
    ⟨2, Gate.cnot, wire2 1 2 (by decide)⟩,
    ⟨1, star (gatePhase (Real.pi / 4)), wire1 2⟩,
    ⟨2, Gate.cnot, wire2 0 2 (by decide)⟩,
    ⟨1, gatePhase (Real.pi / 4), wire1 1⟩,
    ⟨1, gatePhase (Real.pi / 4), wire1 2⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩,
    ⟨1, gatePhase (Real.pi / 4), wire1 0⟩,
    ⟨1, star (gatePhase (Real.pi / 4)), wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩ ]

/-- Exact 15-gate decomposition of the 3-qubit Toffoli gate into 1- and 2-qubit gates
(Nielsen & Chuang Fig. 4.9, 6 CNOT + 2 Hadamard + 7 `T`/`T†` gates). -/
noncomputable def toffoliElemCircuit : Circuit 3 :=
  [⟨1, Gate.hadamard, wire1 2⟩] ++ cczElemCircuit ++ [⟨1, Gate.hadamard, wire1 2⟩]

/-- `toffoliElemCircuit` consists of exactly 15 gates. -/
theorem length_toffoliElemCircuit : toffoliElemCircuit.length = 15 := by
  rfl

/-- Every gate in `toffoliElemCircuit` acts on at most `2` qubits. -/
theorem arity_le_two_toffoliElemCircuit : ∀ g ∈ toffoliElemCircuit, g.arity ≤ 2 := by
  intro g hg
  simp only [toffoliElemCircuit, cczElemCircuit, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> (dsimp; omega)

private theorem star_gatePhase_eq (φ : ℝ) : star (gatePhase φ) = gatePhase (-φ) := by
  apply Subtype.ext
  ext y x
  simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    gatePhase, diagGate1, diagGate_apply]
  by_cases hyx : y = x
  · subst hyx
    cases hy : y 0
    · simp
    · simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      congr 1; push_cast; ring
  · simp [hyx, Ne.symm hyx]

private theorem eval_cczElemCircuit_ket (x : Fin 3 → Bool) :
    cczElemCircuit.eval (ket x) = (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) • ket x := by
  simp only [cczElemCircuit, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
    PlacedGate.matrix, star_gatePhase_eq]
  simp only [eval_place_cnot_ket, map_smul, gatePhase, diagGate1, eval_place_diagGate_ket]
  simp only [Function.comp_apply, wire1_apply, smul_smul, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  have hrest :
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update x 2 (x 2 ^^ x 1)) 2 (x 2 ^^ x 1 ^^ x 0)) 2
        (x 2 ^^ x 1 ^^ x 0 ^^ x 1)) 2 (x 2 ^^ x 1 ^^ x 0 ^^ x 1 ^^ x 0)) 1 (x 1 ^^ x 0)) 1
        (x 1 ^^ x 0 ^^ x 0) = x := by
    ext i; fin_cases i <;> simp [Function.update]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  rw [hrest]
  congr 1
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [Bool.false_and, Bool.true_and,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, mul_one, one_mul, ← Complex.exp_add]
  all_goals
    first
    | (rw [← hpi]; congr 1; push_cast; ring)
    | (rw [← Complex.exp_zero]; congr 1; push_cast; ring)

/-- **Exact Toffoli decomposition (`app.num.gates`, `main.tex:537`)**: the 15-gate 1- and 2-qubit
circuit `toffoliElemCircuit` realizes `Cslib.Quantum.Gate.toffoli`. -/
theorem matrix_toffoliElemCircuit : toffoliElemCircuit.matrix = Gate.toffoli := by
  have heval : ∀ x : Fin 3 → Bool,
      toffoliElemCircuit.eval (ket x) = unitaryEquiv Gate.toffoli (ket x) := by
    intro x
    have htof : unitaryEquiv Gate.toffoli (ket x) =
        ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
      have h := eval_place_toffoli_ket (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) x
      have hid : wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) =
          Function.Embedding.refl (Fin 3) := by
        ext i; fin_cases i <;> rfl
      have hplace : place (wire3 (0 : Fin 3) 1 2 (by decide) (by decide) (by decide))
          Gate.toffoli = Gate.toffoli := by
        apply Subtype.ext; ext y r
        rw [place_apply, hid]
        have hcomp : ∀ z : Fin 3 → Bool, z ∘ (Function.Embedding.refl (Fin 3)) = z := fun _ ↦ rfl
        rw [hcomp y, hcomp r]
        split_ifs with h
        · rfl
        · exact absurd (fun j hj ↦ absurd ⟨j, rfl⟩ hj) h
      rwa [hplace] at h
    rw [htof]
    simp only [toffoliElemCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      PlacedGate.eval, PlacedGate.matrix]
    rw [eval_place_hadamard_ket, map_add, map_smul, map_smul,
      eval_cczElemCircuit_ket, eval_cczElemCircuit_ket,
      map_add, map_smul, map_smul, map_smul, map_smul,
      eval_place_hadamard_ket, eval_place_hadamard_ket]
    have h2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have huf : ∀ b : Bool, Function.update (Function.update x 2 false) 2 b =
        Function.update x 2 b := fun b ↦ by
      ext i; fin_cases i <;> simp [Function.update]
    have hut : ∀ b : Bool, Function.update (Function.update x 2 true) 2 b =
        Function.update x 2 b := fun b ↦ by
      ext i; fin_cases i <;> simp [Function.update]
    simp only [huf, hut, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    ext y
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
        Bool.false_eq_true, Bool.not_false, Bool.not_true,
        ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      ring_nf <;>
      simp only [show ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 by rw [sq]; exact h2] <;>
      ring
  apply Subtype.ext
  ext y x
  have := congrArg (fun v : Qubits 3 ↦ v.ofLp y) (heval x)
  simpa [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using this

/-- Lift the 15-gate elementary Toffoli decomposition to an `OracleCircuit k m` on wires
`(c₀, c₁, t)`. -/
noncomputable def toffoliOracleCircuit {k m : ℕ} (c₀ c₁ t : Fin m)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) : OracleCircuit k m :=
  OracleCircuit.ofElemCircuit (toffoliElemCircuit.mapWires (wire3 c₀ c₁ t h01 h0t h1t))
    (fun g hg ↦ by
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      exact arity_le_two_toffoliElemCircuit g₀ hg₀)

/-- `toffoliOracleCircuit` uses exactly `15` elementary gates. -/
theorem elemCount_toffoliOracleCircuit {k m : ℕ} (c₀ c₁ t : Fin m)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    OracleCircuit.elemCount (toffoliOracleCircuit (k := k) c₀ c₁ t h01 h0t h1t) = 15 := by
  simp [toffoliOracleCircuit, Circuit.mapWires, length_toffoliElemCircuit]

/-- `toffoliOracleCircuit` uses `0` direct oracle calls. -/
theorem oracleCount_toffoliOracleCircuit {k m : ℕ} (c₀ c₁ t : Fin m)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    OracleCircuit.oracleCount (toffoliOracleCircuit (k := k) c₀ c₁ t h01 h0t h1t) = 0 := by
  simp [toffoliOracleCircuit]

/-- `toffoliOracleCircuit` uses `0` controlled oracle calls. -/
theorem ctrlOracleCount_toffoliOracleCircuit {k m : ℕ} (c₀ c₁ t : Fin m)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    OracleCircuit.ctrlOracleCount (toffoliOracleCircuit (k := k) c₀ c₁ t h01 h0t h1t) = 0 := by
  simp [toffoliOracleCircuit]

/-- `toffoliOracleCircuit` compiles to the placed `Gate.toffoli` unitary. -/
theorem matrix_toffoliOracleCircuit {k m : ℕ} (U : Gate k) (c₀ c₁ t : Fin m)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    Circuit.matrix (OracleCircuit.toCircuit U (toffoliOracleCircuit c₀ c₁ t h01 h0t h1t)) =
      place (wire3 c₀ c₁ t h01 h0t h1t) Gate.toffoli := by
  have hto : OracleCircuit.toCircuit U (toffoliOracleCircuit c₀ c₁ t h01 h0t h1t) =
      toffoliElemCircuit.mapWires (wire3 c₀ c₁ t h01 h0t h1t) := by
    simp [toffoliOracleCircuit]
  rw [hto]
  apply Subtype.ext
  ext y x
  rw [Circuit.matrix_mapWires, matrix_toffoliElemCircuit, place_apply]
  have hiff : AgreeOff (wire3 c₀ c₁ t h01 h0t h1t) y x ↔
      ∀ j, (¬∃ i, wire3 c₀ c₁ t h01 h0t h1t i = j) → y j = x j := by
    simp [AgreeOff]
  simp [hiff]


/-- Every gate in `OracleCircuit.toCircuit U (toffoliOracleCircuit c₀ c₁ t ...)` only touches wires
in `{c₀, c₁, t}`. -/
theorem wires_mem_toffoliOracleCircuit {k m : ℕ} (U : Gate k) (c₀ c₁ t : Fin m)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    ∀ g ∈ OracleCircuit.toCircuit U (toffoliOracleCircuit c₀ c₁ t h01 h0t h1t),
      ∀ i : Fin g.arity, g.wires i = c₀ ∨ g.wires i = c₁ ∨ g.wires i = t := by
  intro g hg i
  have hto : OracleCircuit.toCircuit U (toffoliOracleCircuit c₀ c₁ t h01 h0t h1t) =
      toffoliElemCircuit.mapWires (wire3 c₀ c₁ t h01 h0t h1t) := by
    simp [toffoliOracleCircuit]
  rw [hto] at hg
  obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
  change wire3 c₀ c₁ t h01 h0t h1t (g₀.wires i) = c₀ ∨
    wire3 c₀ c₁ t h01 h0t h1t (g₀.wires i) = c₁ ∨
    wire3 c₀ c₁ t h01 h0t h1t (g₀.wires i) = t
  generalize g₀.wires i = r
  fin_cases r <;> simp [wire3]

end Papers.arxiv_2107_10764
