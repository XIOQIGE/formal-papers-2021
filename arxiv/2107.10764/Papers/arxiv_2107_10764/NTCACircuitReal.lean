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

public import Papers.arxiv_2107_10764.NTCACircuitBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real `3`-Ancilla NTCA Preparation Circuit (Eq. `\label{eq:real-ntca}`, `main.tex:351-357`)

This module builds the `3`-ancilla real-polynomial NTCA preparation circuit saving two ancilla
qubits over the complex `5`-ancilla construction (`main.tex:351-357`).

## Main results

* `Papers.«arxiv-2107.10764».exists_ntca_real_prep_circuit`: exact `3`-ancilla real-polynomial
  preparation unitary & black-box oracle circuit (`Eq. \label{eq:real-ntca}`).
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator

/-- Embedding of `{p_0, A, BCA}` (`1 + (1 + (2 * n + 1))` wires) into `3 + (2 * n + 1) =
1 + 2 + (2 * n + 1)` qubits. -/
def ntcaRealG1Emb (n : ℕ) : Fin (1 + (1 + (2 * n + 1))) ↪ Fin (3 + (2 * n + 1)) where
  toFun := Fin.addCases (fun _ ↦ lcuWire 1 2 (2 * n + 1) 0) (innerWire 1 2 (2 * n + 1))
  inj' x y h := by
    revert h
    refine Fin.addCases (fun i₁ ↦ ?_) (fun r₁ ↦ ?_) x
    · refine Fin.addCases (fun i₂ _ ↦ ?_) (fun r₂ h ↦ ?_) y
      · exact congrArg (Fin.castAdd _) (Subsingleton.elim i₁ i₂)
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (innerWire_ne_lcuWire 1 2 (2 * n + 1) r₂ 0)
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun r₂ h ↦ ?_) y
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (innerWire_ne_lcuWire 1 2 (2 * n + 1) r₁ 0)
      · simp only [Fin.addCases_right] at h
        exact congrArg (Fin.natAdd 1) ((innerWire 1 2 (2 * n + 1)).injective h)

/-- Evaluation of `ntcaRealG1Emb` on control wire `0`. -/
@[simp] theorem ntcaRealG1Emb_castAdd (n : ℕ) (i : Fin 1) :
    ntcaRealG1Emb n (Fin.castAdd (1 + (2 * n + 1)) i) = lcuWire 1 2 (2 * n + 1) 0 := by
  change Fin.addCases (motive := fun _ ↦ Fin (3 + (2 * n + 1)))
    (fun _ ↦ lcuWire 1 2 (2 * n + 1) 0) (innerWire 1 2 (2 * n + 1))
    (Fin.castAdd (1 + (2 * n + 1)) i) = _
  exact Fin.addCases_left i

/-- Evaluation of `ntcaRealG1Emb` on inner wires. -/
@[simp] theorem ntcaRealG1Emb_natAdd (n : ℕ) (r : Fin (1 + (2 * n + 1))) :
    ntcaRealG1Emb n (Fin.natAdd 1 r) = innerWire 1 2 (2 * n + 1) r := by
  change Fin.addCases (motive := fun _ ↦ Fin (3 + (2 * n + 1)))
    (fun _ ↦ lcuWire 1 2 (2 * n + 1) 0) (innerWire 1 2 (2 * n + 1)) (Fin.natAdd 1 r) = _
  exact Fin.addCases_right r

/-- Embedding of `0 + (1 + (2 * n + 1))` wires into `3 + (2 * n + 1)` qubits along `innerWire`. -/
def ntcaRealG0Emb (n : ℕ) : Fin (0 + (1 + (2 * n + 1))) ↪ Fin (3 + (2 * n + 1)) :=
  (Fin.castOrderIso (Nat.zero_add _)).toEmbedding.trans (innerWire 1 2 (2 * n + 1))

/-- Embedding of the `n` address wires `ad` inside `3 + (2 * n + 1)` qubits. -/
def ntcaRealAdEmb (n : ℕ) : Fin n ↪ Fin (3 + (2 * n + 1)) where
  toFun r := Fin.natAdd 3 (adWire n r)
  inj' i j h := by
    have hv := congrArg Fin.val (Fin.natAdd_injective _ _ h)
    simp only [adWire_val] at hv
    exact Fin.ext hv

/-- Evaluation of `ntcaRealAdEmb`. -/
@[simp] theorem ntcaRealAdEmb_apply (n : ℕ) (r : Fin n) :
    ntcaRealAdEmb n r = Fin.natAdd 3 (adWire n r) := by rfl

private theorem place_ntcaRealG0Emb_eq_selectGate (n : ℕ) (U : Gate n) (inv : Bool) :
    place (ntcaRealG0Emb n) (if inv then star (multiCtrlBcaGtildeGate 0 n Fin.elim0 U false)
      else multiCtrlBcaGtildeGate 0 n Fin.elim0 U false) =
      selectGate 1 2 (2 * n + 1) (fun _ ↦
        if inv then star (bcaGtildeGate n U false) else bcaGtildeGate n U false) := by
  have hmc0 : multiCtrlBcaGtildeGate 0 n Fin.elim0 U false =
      place (Fin.castOrderIso (Nat.zero_add _).symm).toEmbedding (bcaGtildeGate n U false) := by
    apply Subtype.ext; ext y x
    have hall : ∀ j, (¬∃ i,
        (Fin.castOrderIso (Nat.zero_add (1 + (2 * n + 1))).symm).toEmbedding i = j) →
        y j = x j := fun j hj ↦
      absurd ⟨(Fin.castOrderIso (Nat.zero_add _)).toEmbedding j, by simp⟩ hj
    simp only [multiCtrlBcaGtildeGate_apply, place_apply, eq_true hall, ↓reduceIte]
    have h1 : (splitBitsEquiv 0 (1 + (2 * n + 1)) y).1 = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    have h2 : (splitBitsEquiv 0 (1 + (2 * n + 1)) x).1 = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp only [h1, h2, ↓reduceIte]
    have hcomp : ∀ z : Fin (0 + (1 + (2 * n + 1))) → Bool,
        (splitBitsEquiv 0 (1 + (2 * n + 1)) z).2 =
          z ∘ (Fin.castOrderIso (Nat.zero_add (1 + (2 * n + 1))).symm).toEmbedding := fun z ↦ by
      ext j; simp
    rw [hcomp y, hcomp x]
  have hst : place (ntcaRealG0Emb n) (star (multiCtrlBcaGtildeGate 0 n Fin.elim0 U false)) =
      place (innerWire 1 2 (2 * n + 1)) (star (bcaGtildeGate n U false)) ∧
      place (ntcaRealG0Emb n) (multiCtrlBcaGtildeGate 0 n Fin.elim0 U false) =
      place (innerWire 1 2 (2 * n + 1)) (bcaGtildeGate n U false) := by
    have hpos : place (ntcaRealG0Emb n) (multiCtrlBcaGtildeGate 0 n Fin.elim0 U false) =
        place (innerWire 1 2 (2 * n + 1)) (bcaGtildeGate n U false) := by
      apply Subtype.ext; ext y x
      simp only [place_apply, ntcaRealG0Emb, hmc0]
      have hiff : (∀ j, (¬∃ i, ((Fin.castOrderIso (Nat.zero_add _)).toEmbedding.trans
          (innerWire 1 2 (2 * n + 1))) i = j) → y j = x j) ↔
          ∀ j, (¬∃ i, innerWire 1 2 (2 * n + 1) i = j) → y j = x j := by
        constructor
        · intro h j hj; exact h j (fun ⟨i, hi⟩ ↦ hj ⟨_, hi⟩)
        · intro h j hj
          exact h j (fun ⟨i, hi⟩ ↦ hj ⟨(Fin.castOrderIso (Nat.zero_add _)).symm i, by
            simpa using hi⟩)
      by_cases h : ∀ j, (¬∃ i, innerWire 1 2 (2 * n + 1) i = j) → y j = x j
      · have hall : ∀ j, (¬∃ i,
            (Fin.castOrderIso (Nat.zero_add (1 + (2 * n + 1))).symm).toEmbedding i = j) →
            (y ∘ ((Fin.castOrderIso (Nat.zero_add _)).toEmbedding.trans
              (innerWire 1 2 (2 * n + 1)))) j =
            (x ∘ ((Fin.castOrderIso (Nat.zero_add _)).toEmbedding.trans
              (innerWire 1 2 (2 * n + 1)))) j := fun j hj ↦
          absurd ⟨(Fin.castOrderIso (Nat.zero_add _)).toEmbedding j, by simp⟩ hj
        simp only [eq_true h, eq_true (hiff.mpr h), eq_true hall, ↓reduceIte]
        have hc : ∀ z : Fin (3 + (2 * n + 1)) → Bool,
            (z ∘ ((Fin.castOrderIso (Nat.zero_add _)).toEmbedding.trans
              (innerWire 1 2 (2 * n + 1)))) ∘
              (Fin.castOrderIso (Nat.zero_add (1 + (2 * n + 1))).symm).toEmbedding =
            z ∘ innerWire 1 2 (2 * n + 1) := fun z ↦ by
          ext j; simp [Function.comp_def]
        rw [hc y, hc x]
      · simp only [eq_false h, eq_false (hiff.not.mpr h), ↓reduceIte]
    refine ⟨?_, hpos⟩
    have hmul : place (ntcaRealG0Emb n) (star (multiCtrlBcaGtildeGate 0 n Fin.elim0 U false)) *
        place (innerWire 1 2 (2 * n + 1)) (bcaGtildeGate n U false) = 1 := by
      rw [← hpos, ← map_mul, Unitary.star_mul_self, map_one]
    calc place (ntcaRealG0Emb n) (star (multiCtrlBcaGtildeGate 0 n Fin.elim0 U false))
        = place (ntcaRealG0Emb n) (star (multiCtrlBcaGtildeGate 0 n Fin.elim0 U false)) *
            (place (innerWire 1 2 (2 * n + 1)) (bcaGtildeGate n U false) *
              place (innerWire 1 2 (2 * n + 1)) (star (bcaGtildeGate n U false))) := by
            rw [← map_mul, Unitary.mul_star_self, map_one, mul_one]
      _ = (place (ntcaRealG0Emb n) (star (multiCtrlBcaGtildeGate 0 n Fin.elim0 U false)) *
            place (innerWire 1 2 (2 * n + 1)) (bcaGtildeGate n U false)) *
            place (innerWire 1 2 (2 * n + 1)) (star (bcaGtildeGate n U false)) := by rw [mul_assoc]
      _ = place (innerWire 1 2 (2 * n + 1)) (star (bcaGtildeGate n U false)) := by
            rw [hmul, one_mul]
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte, hst.2, selectGate_const]
  · simp only [↓reduceIte, hst.1, selectGate_const]

private theorem place_ntcaRealG1Emb_eq_selectGate (n : ℕ) (U : Gate n) (b : Bool) :
    place (ntcaRealG1Emb n) (multiCtrlBcaGtildeGate 1 n (fun _ ↦ b) U false) =
      selectGate 1 2 (2 * n + 1) (fun p ↦ if p 0 = b then bcaGtildeGate n U false else 1) := by
  apply Subtype.ext; ext y x
  simp only [place_apply, selectGate_apply, multiCtrlBcaGtildeGate_apply]
  have hcomp0 : ∀ z : Fin (3 + (2 * n + 1)) → Bool,
      (splitBitsEquiv 1 (1 + (2 * n + 1)) (z ∘ ntcaRealG1Emb n)).1 0 =
        (lcuSplitEquiv 1 2 (2 * n + 1) z).1 0 := fun z ↦ by
    simp only [splitBitsEquiv_fst, Function.comp_apply, ntcaRealG1Emb_castAdd]
    rw [lcuSplitEquiv_fst]
  have hiff : (∀ j : Fin (3 + (2 * n + 1)), (¬∃ i, ntcaRealG1Emb n i = j) → y j = x j) ∧
      (splitBitsEquiv 1 (1 + (2 * n + 1)) (y ∘ ntcaRealG1Emb n)).1 =
        (splitBitsEquiv 1 (1 + (2 * n + 1)) (x ∘ ntcaRealG1Emb n)).1 ↔
      (lcuSplitEquiv 1 2 (2 * n + 1) y).1 = (lcuSplitEquiv 1 2 (2 * n + 1) x).1 := by
    constructor
    · rintro ⟨hoff, h0⟩; ext i
      fin_cases i
      · have h := congrFun h0 0; rwa [hcomp0 y, hcomp0 x] at h
      · rw [lcuSplitEquiv_fst, lcuSplitEquiv_fst]
        exact hoff (lcuWire 1 2 (2 * n + 1) 1) (by
          rintro ⟨r, hr⟩; revert hr
          refine Fin.addCases (fun t h ↦ ?_) (fun t h ↦ ?_) r
          · rw [ntcaRealG1Emb_castAdd] at h; have := congrArg Fin.val h; simp at this
          · rw [ntcaRealG1Emb_natAdd] at h; exact innerWire_ne_lcuWire 1 2 (2 * n + 1) t 1 h)
    · intro hp
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ by
        rw [Subsingleton.elim i 0, hcomp0 y, hcomp0 x]; exact congrFun hp 0⟩
      have h1 : ¬(j.1 < 1) := fun h ↦ hj ⟨Fin.natAdd 1 ⟨0, by omega⟩, by
        rw [ntcaRealG1Emb_natAdd]; apply Fin.ext
        have hv := innerWire_val 1 2 (2 * n + 1) ⟨0, by omega⟩
        change (innerWire 1 2 (2 * n + 1) ⟨0, by omega⟩).1 = j.1
        rw [hv]; simp; omega⟩
      have h2 : j.1 < 3 := by
        by_contra hge
        exact hj ⟨Fin.natAdd 1 ⟨j.1 - 2, by omega⟩, by
          rw [ntcaRealG1Emb_natAdd]; apply Fin.ext
          have hv := innerWire_val 1 2 (2 * n + 1) ⟨j.1 - 2, by omega⟩
          change (innerWire 1 2 (2 * n + 1) ⟨j.1 - 2, by omega⟩).1 = j.1
          rw [hv]
          have hnot : ¬(j.1 - 2 < 1) := by omega
          simp only [hnot, ↓reduceIte]; omega⟩
      have hjeq : j = lcuWire 1 2 (2 * n + 1) ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hjeq, ← lcuSplitEquiv_fst 1 2 (2 * n + 1) y, ← lcuSplitEquiv_fst 1 2 (2 * n + 1) x]
      exact congrFun hp ⟨j.1 - 1, by omega⟩
  have hcomp2 : ∀ z : Fin (3 + (2 * n + 1)) → Bool,
      (splitBitsEquiv 1 (1 + (2 * n + 1)) (z ∘ ntcaRealG1Emb n)).2 =
        (lcuSplitEquiv 1 2 (2 * n + 1) z).2 := fun z ↦ by
    ext j
    simp only [splitBitsEquiv_snd, Function.comp_apply, ntcaRealG1Emb_natAdd]
    rw [lcuSplitEquiv_snd]
  have hpat_iff : (splitBitsEquiv 1 (1 + (2 * n + 1)) (x ∘ ntcaRealG1Emb n)).1 = (fun _ ↦ b) ↔
      (lcuSplitEquiv 1 2 (2 * n + 1) x).1 0 = b :=
    ⟨fun h ↦ by have h0 := congrFun h 0; rwa [hcomp0 x] at h0,
     fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, hcomp0 x]; exact h⟩
  by_cases hp : (lcuSplitEquiv 1 2 (2 * n + 1) y).1 = (lcuSplitEquiv 1 2 (2 * n + 1) x).1
  · obtain ⟨hoff, h0⟩ := hiff.mpr hp
    simp only [eq_true hoff, h0, hp, hcomp2, hpat_iff, ↓reduceIte]
    by_cases hb : (lcuSplitEquiv 1 2 (2 * n + 1) x).1 0 = b <;>
      simp [hb, OneMemClass.coe_one, Matrix.one_apply]
  · simp only [hp, ↓reduceIte]
    have hnot := hiff.not.mpr hp
    by_cases hoff : ∀ j, (¬∃ i, ntcaRealG1Emb n i = j) → y j = x j
    · have hne : (splitBitsEquiv 1 (1 + (2 * n + 1)) (y ∘ ntcaRealG1Emb n)).1 ≠
          (splitBitsEquiv 1 (1 + (2 * n + 1)) (x ∘ ntcaRealG1Emb n)).1 := fun h ↦ hnot ⟨hoff, h⟩
      simp only [eq_true hoff, hne, ↓reduceIte]
    · simp only [eq_false hoff, ↓reduceIte]

/-- Recursive real-QSVT loop circuit on `(3 + (2 * n + 1)) + (n + 5)` qubits. -/
noncomputable def ntcaRealLoopCircuit (n : ℕ) :
    (m : ℕ) → ((Fin 2 → Bool) → Fin (m + 1) → ℝ) →
      OracleCircuit n ((3 + (2 * n + 1)) + (n + 5))
  | 0, Ψ =>
      OracleCircuit.mapWires (embedWithAnc (by omega : 2 + 1 + 1 ≤ n + 5)
        (Function.Embedding.refl (Fin (3 + (2 * n + 1)))))
        (selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) (fun p ↦ Ψ p 0))
  | m + 1, Ψ =>
      let inv : Bool := decide (m % 2 = 0)
      let c0 := multiCtrlBcaGtildeCircuit 0 n Fin.elim0 false
      let step := OracleCircuit.mapWires
        (embedWithAnc (by omega : 0 + n + 3 ≤ n + 5) (ntcaRealG0Emb n))
        (if inv then OracleCircuit.adjoint c0 else c0)
      let ph0 := OracleCircuit.mapWires (embedWithAnc (by omega : 2 + 1 + 1 ≤ n + 5)
        (Function.Embedding.refl (Fin (3 + (2 * n + 1)))))
        (selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) (fun p ↦ Ψ p 0))
      ntcaRealLoopCircuit n m (fun p i ↦ Ψ p i.succ) ++ step ++ ph0

private theorem oracleCount_ntcaRealLoopCircuit (n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin 2 → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.oracleCount (ntcaRealLoopCircuit n m Ψ) = 0
  | 0, Ψ => by simp [ntcaRealLoopCircuit, oracleCount_selectProjPhaseCircuit]
  | m + 1, Ψ => by
    have ih := oracleCount_ntcaRealLoopCircuit n m (fun p i ↦ Ψ p i.succ)
    simp only [ntcaRealLoopCircuit, OracleCircuit.oracleCount_append,
      OracleCircuit.oracleCount_mapWires, oracleCount_selectProjPhaseCircuit, ih]
    cases decide (m % 2 = 0) <;> simp

private theorem ctrlOracleCount_ntcaRealLoopCircuit (n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin 2 → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.ctrlOracleCount (ntcaRealLoopCircuit n m Ψ) = 2 * m
  | 0, Ψ => by simp [ntcaRealLoopCircuit, ctrlOracleCount_selectProjPhaseCircuit]
  | m + 1, Ψ => by
    have ih := ctrlOracleCount_ntcaRealLoopCircuit n m (fun p i ↦ Ψ p i.succ)
    simp only [ntcaRealLoopCircuit, OracleCircuit.ctrlOracleCount_append,
      OracleCircuit.ctrlOracleCount_mapWires, ctrlOracleCount_selectProjPhaseCircuit, ih]
    cases decide (m % 2 = 0) <;> simp <;> omega

private theorem elemCount_ntcaRealLoopCircuit (n : ℕ) :
    ∀ (m : ℕ) (Ψ : (Fin 2 → Bool) → Fin (m + 1) → ℝ),
      OracleCircuit.elemCount (ntcaRealLoopCircuit n m Ψ) ≤ (m + 1) * (64 * n + 1000)
  | 0, Ψ => by
    simp only [ntcaRealLoopCircuit, OracleCircuit.elemCount_mapWires]
    have h : OracleCircuit.elemCount
        (selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) (fun p ↦ Ψ p 0)) ≤ 704 := by
      simpa using elemCount_selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) (fun p ↦ Ψ p 0)
    exact h.trans (by omega)
  | m + 1, Ψ => by
    have ih := elemCount_ntcaRealLoopCircuit n m (fun p i ↦ Ψ p i.succ)
    simp only [ntcaRealLoopCircuit, OracleCircuit.elemCount_append,
      OracleCircuit.elemCount_mapWires]
    have hph : OracleCircuit.elemCount
        (selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) (fun p ↦ Ψ p 0)) ≤ 704 := by
      simpa using elemCount_selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) (fun p ↦ Ψ p 0)
    have h0 := elemCount_multiCtrlBcaGtildeCircuit 0 n Fin.elim0 false
    have hstep : (m + 1 + 1) * (64 * n + 1000) =
        (m + 1) * (64 * n + 1000) + (64 * n + 1000) := by ring
    cases decide (m % 2 = 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, OracleCircuit.elemCount_adjoint]; omega

private theorem implements_ntcaRealLoopCircuit (n : ℕ) (U : Gate n) :
    ∀ (m : ℕ) (Ψ : (Fin 2 → Bool) → Fin (m + 1) → ℝ),
      ImplementsWithAncillas (OracleCircuit.toCircuit U (ntcaRealLoopCircuit n m Ψ))
        (selectGate 1 2 (2 * n + 1) (fun p ↦
          qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U false)) (Ψ p)))
  | 0, Ψ => by
    have h := implementsWithAncillas_embed_oracle (by omega : 2 + 1 + 1 ≤ n + 5)
      (Function.Embedding.refl (Fin (3 + (2 * n + 1)))) U
      (implements_selectProjPhaseCircuit U 1 2 (2 * n + 1) (fun p ↦ Ψ p 0))
    rw [place_refl_eq] at h
    simpa [ntcaRealLoopCircuit, qsvtDefParityGate_zero] using h
  | m + 1, Ψ => by
    have ih := implements_ntcaRealLoopCircuit n U m (fun p i ↦ Ψ p i.succ)
    let inv : Bool := decide (m % 2 = 0)
    have hph := implementsWithAncillas_embed_oracle (by omega : 2 + 1 + 1 ≤ n + 5)
      (Function.Embedding.refl (Fin (3 + (2 * n + 1)))) U
      (implements_selectProjPhaseCircuit U 1 2 (2 * n + 1) (fun p ↦ Ψ p 0))
    rw [place_refl_eq] at hph
    have hstep : ImplementsWithAncillas
        (OracleCircuit.toCircuit U (OracleCircuit.mapWires
          (embedWithAnc (by omega : 0 + n + 3 ≤ n + 5) (ntcaRealG0Emb n))
          (if inv then OracleCircuit.adjoint (multiCtrlBcaGtildeCircuit 0 n Fin.elim0 false)
            else multiCtrlBcaGtildeCircuit 0 n Fin.elim0 false)))
        (selectGate 1 2 (2 * n + 1) (fun _ ↦
          if inv then star (bcaGtildeGate n U false) else bcaGtildeGate n U false)) := by
      rw [← place_ntcaRealG0Emb_eq_selectGate n U inv]
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact implementsWithAncillas_embed_oracle (by omega : 0 + n + 3 ≤ n + 5)
          (ntcaRealG0Emb n) U (implements_multiCtrlBcaGtildeCircuit 0 n Fin.elim0 U false)
      · simp only [↓reduceIte]
        exact implementsWithAncillas_embed_oracle (by omega : 0 + n + 3 ≤ n + 5)
          (ntcaRealG0Emb n) U
          (implements_multiCtrlBcaGtildeCircuit 0 n Fin.elim0 U false).adjoint
    have hcomb := (ih.append hstep).append hph
    have hprod :
        selectGate 1 2 (2 * n + 1) (fun p ↦ projPhaseGate 1 (2 * n + 1) (Ψ p 0)) *
        (selectGate 1 2 (2 * n + 1) (fun _ ↦
          if inv then star (bcaGtildeGate n U false) else bcaGtildeGate n U false) *
        selectGate 1 2 (2 * n + 1) (fun p ↦
          qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U false))
            (fun i ↦ Ψ p i.succ))) =
        selectGate 1 2 (2 * n + 1) (fun p ↦
          qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U false)) (Ψ p)) := by
      rw [selectGate_mul, selectGate_mul]
      congr 1; funext p
      rw [qsvtDefParityGate_succ]
      by_cases hm : m % 2 = 0 <;> simp [inv, hm, mul_assoc]
    simpa only [ntcaRealLoopCircuit, OracleCircuit.toCircuit_append, hprod] using hcomb

/-- **Real `3`-Ancilla NTCA Preparation Theorem (Eq. `\label{eq:real-ntca}`, `main.tex:351-357`)**:
For a real polynomial `P' : ℝ[X]` of degree `≤ d` with `|P'(x)| ≤ γ_eff` on `[-1, 1]` (`γ_eff > 0`)
and `0 < N₁ ≤ 2^n`, only `3` block-encoding ancilla qubits are needed to prepare
`(2 γ_eff √N₁)⁻¹ ∑_{k < N₁} P'(x_k) |0^3⟩ |k⟩_ad |0^{n+1}⟩_{da,B} + …`, using `0` direct `U` calls,
`≤ 2 * (max d 1) + 2` `ctrl-U`/`ctrl-U†` calls, and `≤ (max d 1) * (164 * n + 2500)` elementary
1- and 2-qubit gates. -/
theorem exists_ntca_real_prep_circuit {n N₁ d : ℕ} (hN₁0 : 0 < N₁) (hN₁ : N₁ ≤ 2 ^ n)
    (U : Gate n) {γ_eff : ℝ} (hγ : 0 < γ_eff)
    (P' : ℝ[X]) (hdegP : P'.natDegree ≤ d)
    (hbdP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P'.eval x| ≤ γ_eff) :
    ∃ (U_prep : Gate (3 + (2 * n + 1)))
      (C_prep : OracleCircuit n ((3 + (2 * n + 1)) + (n + 5))),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C_prep) U_prep ∧
      ancZeroPart 3 (2 * n + 1) (preparedState U_prep) =
        (((2 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin N₁,
            ((P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℝ) : ℂ) •
            ket (zeroAncEmbed 3 (2 * n + 1)
              (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)) ∧
      OracleCircuit.oracleCount C_prep = 0 ∧
      OracleCircuit.ctrlOracleCount C_prep ≤ 2 * (max d 1) + 2 ∧
      OracleCircuit.elemCount C_prep ≤ (max d 1) * (164 * n + 2500) := by
  let m : ℕ := max d 1 - 1
  have hm1 : m + 1 = max d 1 := by omega
  let P_sc : ℝ[X] := C ((2 * γ_eff)⁻¹) * P'
  have hPsc_deg : P_sc.natDegree ≤ m + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hdegP.trans (by omega))
  have hPsc_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_sc.eval x| ≤ 1 / 2 := fun x hx ↦ by
    simp only [P_sc, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * γ_eff)⁻¹)]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [hbdP x hx]
  obtain ⟨bigBit, φ_last, Ψ_loop, hsched⟩ := exists_qsvt_real_schedule P_sc hPsc_deg hPsc_bd
  let w2 : (Fin 2 → Bool) → ℂ := fun _ ↦ 1
  have hw2 : ∀ p, ‖w2 p‖ = 1 := fun _ ↦ by simp [w2]
  have hw2_one : lcuWeightGate 1 2 (2 * n + 1) w2 hw2 = 1 := by
    apply Subtype.ext; ext y x
    simp [lcuWeightGate_apply, w2, OneMemClass.coe_one, Matrix.one_apply]
  let V : (Fin 2 → Bool) → Gate (1 + (2 * n + 1)) := fun p ↦
    qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U false)) (Ψ_loop p) *
    (if p 0 = bigBit then bcaGtildeGate n U false else 1) *
    projPhaseGate 1 (2 * n + 1) (φ_last p)
  let U_P : Gate (3 + (2 * n + 1)) :=
    lcuHadamardGate 1 2 (2 * n + 1) * selectGate 1 2 (2 * n + 1) V *
    lcuWeightGate 1 2 (2 * n + 1) w2 hw2 * lcuHadamardGate 1 2 (2 * n + 1)
  have hHre_norm : ‖bcaHermOp n U false‖ ≤ 1 := by
    rw [← blockExtract_bcaGtildeGate n U false, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact l2OpNorm_blockExtract_gate_le_one 1 (2 * n + 1) _
  have hUP_be : blockExtract 3 (2 * n + 1) (U_P : Matrix _ _ ℂ) =
      Polynomial.aeval (bcaHermOp n U false) (polyOfReal P_sc) := by
    have h := hsched (bcaGtildeGate n U false) (bcaHermOp n U false)
      (bcaHermOp_isHermitian n U false) hHre_norm (isBlockEncoding_bcaGtildeGate n U false)
    simp only [zero_div, Real.sqrt_zero, mul_zero, inv_one, Complex.ofReal_one, one_smul] at h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm
  let U_unif : Gate n := (OracleCircuit.toCircuit U (uniformSuperposCircuit N₁ n hN₁)).matrix
  let W_l : Gate (3 + (2 * n + 1)) := place (Fin.natAddEmb 3) (bcaWGate n U false)
  let U_prep : Gate (3 + (2 * n + 1)) := star W_l * U_P * W_l * place (ntcaRealAdEmb n) U_unif
  let cUnif : OracleCircuit n ((3 + (2 * n + 1)) + (n + 5)) :=
    OracleCircuit.mapWires ((ntcaRealAdEmb n).trans (Fin.castAddEmb (n + 5)))
      (uniformSuperposCircuit (k := n) N₁ n hN₁)
  let cW : OracleCircuit n ((3 + (2 * n + 1)) + (n + 5)) :=
    OracleCircuit.mapWires ((Fin.natAddEmb 3).trans (Fin.castAddEmb (n + 5)))
      (bcaWCircuit n false)
  let cH2 : OracleCircuit n ((3 + (2 * n + 1)) + (n + 5)) :=
    OracleCircuit.mapWires ((Function.Embedding.refl _).trans (Fin.castAddEmb (n + 5)))
      (lcuHadamardCircuit (k := n) 1 2 (2 * n + 1))
  let cPh : OracleCircuit n ((3 + (2 * n + 1)) + (n + 5)) :=
    OracleCircuit.mapWires (embedWithAnc (by omega : 2 + 1 + 1 ≤ n + 5)
      (Function.Embedding.refl (Fin (3 + (2 * n + 1)))))
      (selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) φ_last)
  let cBig : OracleCircuit n ((3 + (2 * n + 1)) + (n + 5)) :=
    OracleCircuit.mapWires (embedWithAnc (by omega : 1 + n + 3 ≤ n + 5) (ntcaRealG1Emb n))
      (multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ bigBit) false)
  let cLoop : OracleCircuit n ((3 + (2 * n + 1)) + (n + 5)) := ntcaRealLoopCircuit n m Ψ_loop
  let C_prep : OracleCircuit n ((3 + (2 * n + 1)) + (n + 5)) :=
    cUnif ++ cW ++ cH2 ++ cPh ++ cBig ++ cLoop ++ cH2 ++ OracleCircuit.adjoint cW
  have hUnif_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cUnif)
      (place (ntcaRealAdEmb n) U_unif) :=
    implementsWithAncillas_embed_zero (ntcaRealAdEmb n) U rfl
  have hW_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cW) W_l :=
    implementsWithAncillas_embed_zero (Fin.natAddEmb 3) U (matrix_bcaWCircuit n U false)
  have hWadj_impl : ImplementsWithAncillas
      (OracleCircuit.toCircuit U (OracleCircuit.adjoint cW)) (star W_l) := hW_impl.adjoint
  have hH2_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cH2)
      (lcuHadamardGate 1 2 (2 * n + 1)) := by
    have h := implementsWithAncillas_embed_zero (s := n + 5) (Function.Embedding.refl _) U
      (matrix_lcuHadamardCircuit U 1 2 (2 * n + 1))
    rwa [place_refl_eq] at h
  have hPh_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cPh)
      (selectGate 1 2 (2 * n + 1) (fun p ↦ projPhaseGate 1 (2 * n + 1) (φ_last p))) := by
    have h := implementsWithAncillas_embed_oracle (by omega : 2 + 1 + 1 ≤ n + 5)
      (Function.Embedding.refl _) U (implements_selectProjPhaseCircuit U 1 2 (2 * n + 1) φ_last)
    rwa [place_refl_eq] at h
  have hBig_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cBig)
      (selectGate 1 2 (2 * n + 1) (fun p ↦
        if p 0 = bigBit then bcaGtildeGate n U false else 1)) := by
    rw [← place_ntcaRealG1Emb_eq_selectGate n U bigBit]
    exact implementsWithAncillas_embed_oracle (by omega : 1 + n + 3 ≤ n + 5) (ntcaRealG1Emb n) U
      (implements_multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ bigBit) U false)
  have hLoop_impl := implements_ntcaRealLoopCircuit n U m Ψ_loop
  have hC_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U C_prep) U_prep := by
    have hsel_eq :
        selectGate 1 2 (2 * n + 1) (fun p ↦
          qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U false)) (Ψ_loop p)) *
        selectGate 1 2 (2 * n + 1) (fun p ↦ if p 0 = bigBit then bcaGtildeGate n U false else 1) *
        selectGate 1 2 (2 * n + 1) (fun p ↦ projPhaseGate 1 (2 * n + 1) (φ_last p)) =
        selectGate 1 2 (2 * n + 1) V := by
      rw [selectGate_mul, selectGate_mul]
    have hmid : ImplementsWithAncillas
        (OracleCircuit.toCircuit U (cPh ++ cBig ++ cLoop)) (selectGate 1 2 (2 * n + 1) V) := by
      simp only [OracleCircuit.toCircuit_append]
      rw [← hsel_eq]
      simpa only [mul_assoc] using (hPh_impl.append hBig_impl).append hLoop_impl
    have hUP_impl : ImplementsWithAncillas
        (OracleCircuit.toCircuit U (cH2 ++ (cPh ++ cBig ++ cLoop) ++ cH2)) U_P := by
      rw [OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append]
      simpa only [U_P, hw2_one, one_mul, mul_one, mul_assoc] using
        (hH2_impl.append hmid).append hH2_impl
    have hall := (((hUnif_impl.append hW_impl).append hUP_impl).append hWadj_impl)
    simpa only [C_prep, U_prep, OracleCircuit.toCircuit_append, List.append_assoc, mul_assoc] using
      hall
  have hanc : ancZeroPart 3 (2 * n + 1) (preparedState U_prep) =
      (((2 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin N₁,
          ((P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℝ) : ℂ) •
          ket (zeroAncEmbed 3 (2 * n + 1)
            (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)) := by
    have hunif_eval :
        unitaryEquiv (place (ntcaRealAdEmb n) U_unif) (ket (zeroBits (3 + (2 * n + 1)))) =
        (((Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin N₁,
          ket (zeroAncEmbed 3 (2 * n + 1)
            (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)) := by
      have h0 := eval_uniformSuperposCircuit U N₁ n hN₁0 hN₁
      ext w
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, place_apply, PiLp.smul_apply,
        WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
      have hzcomp : zeroBits (3 + (2 * n + 1)) ∘ ntcaRealAdEmb n = zeroBits n := rfl
      rw [hzcomp]
      have hu_ent : ∀ r : Fin n → Bool,
          (U_unif : Matrix _ _ ℂ) r (zeroBits n) =
            if ∃ j : Fin N₁, natToBitsEmb hN₁ j = r then (((Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ)
            else 0 := fun r ↦ by
        have h := congrFun (congrArg WithLp.ofLp h0) r
        simp only [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul] at h
        rw [h]
        by_cases hex : ∃ j : Fin N₁, natToBitsEmb hN₁ j = r
        · obtain ⟨j, rfl⟩ := hex
          simp only [exists_apply_eq_apply, ↓reduceIte]
          rw [Finset.sum_eq_single j (fun j' _ hne ↦ by
            simp [(natToBitsEmb hN₁).injective.ne hne.symm]) (by simp)]
          simp
        · simp only [hex, ↓reduceIte]
          rw [Finset.sum_eq_zero fun j _ ↦ by
            have hne : r ≠ natToBitsEmb hN₁ j := fun h ↦ hex ⟨j, h.symm⟩
            simp [hne], mul_zero]
      rw [hu_ent]
      have hzero_off : (∀ j : Fin (3 + (2 * n + 1)), (¬∃ i, ntcaRealAdEmb n i = j) →
            w j = zeroBits (3 + (2 * n + 1)) j) ↔
          ∃ r : Fin n → Bool, w = zeroAncEmbed 3 (2 * n + 1) (bcaBits n r (zeroBits n) false) := by
        constructor
        · intro hoff
          refine ⟨w ∘ ntcaRealAdEmb n, funext fun j ↦ ?_⟩
          by_cases hj : ∃ i, ntcaRealAdEmb n i = j
          · obtain ⟨i, rfl⟩ := hj
            simp
          · rw [hoff j hj]
            have h1 : j.1 < 3 ∨ 3 + n ≤ j.1 := by
              by_contra h; push Not at h
              exact hj ⟨⟨j.1 - 3, by omega⟩, Fin.ext (by simp; omega)⟩
            rcases h1 with hlt | hge
            · have hjeq : j = Fin.castAdd (2 * n + 1) ⟨j.1, hlt⟩ := Fin.ext rfl
              rw [hjeq, zeroAncEmbed_castAdd, zeroBits_apply]
            · by_cases hda : j.1 < 3 + 2 * n
              · have hjeq : j = Fin.natAdd 3 (daWire n ⟨j.1 - (3 + n), by omega⟩) :=
                  Fin.ext (by simp; omega)
                rw [hjeq]; simp
              · have hjeq : j = Fin.natAdd 3 (bWire n) := Fin.ext (by simp; omega)
                rw [hjeq]; simp
        · rintro ⟨r, rfl⟩ j hj
          have h1 : j.1 < 3 ∨ 3 + n ≤ j.1 := by
            by_contra h; push Not at h
            exact hj ⟨⟨j.1 - 3, by omega⟩, Fin.ext (by simp; omega)⟩
          rcases h1 with hlt | hge
          · have hjeq : j = Fin.castAdd (2 * n + 1) ⟨j.1, hlt⟩ := Fin.ext rfl
            rw [hjeq, zeroAncEmbed_castAdd, zeroBits_apply]
          · by_cases hda : j.1 < 3 + 2 * n
            · have hjeq : j = Fin.natAdd 3 (daWire n ⟨j.1 - (3 + n), by omega⟩) :=
                Fin.ext (by simp; omega)
              rw [hjeq]; simp
            · have hjeq : j = Fin.natAdd 3 (bWire n) := Fin.ext (by simp; omega)
              rw [hjeq]; simp
      by_cases hoff : ∀ j, (¬∃ i, ntcaRealAdEmb n i = j) → w j = zeroBits (3 + (2 * n + 1)) j
      · obtain ⟨r, rfl⟩ := hzero_off.mp hoff
        have hcomp : zeroAncEmbed 3 (2 * n + 1) (bcaBits n r (zeroBits n) false) ∘ ntcaRealAdEmb n =
            r := by
          ext i; simp
        simp only [eq_true hoff, hcomp, ↓reduceIte]
        by_cases hex : ∃ j : Fin N₁, natToBitsEmb hN₁ j = r
        · obtain ⟨j, rfl⟩ := hex
          simp only [exists_apply_eq_apply, ↓reduceIte]
          rw [Finset.sum_eq_single j (fun j' _ hne ↦ by
            have hne2 : zeroAncEmbed 3 (2 * n + 1)
                  (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) ≠
                zeroAncEmbed 3 (2 * n + 1)
                  (bcaBits n (natToBitsEmb hN₁ j') (zeroBits n) false) := by
              intro h; apply hne
              have h1 := congrArg
                (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 3 (2 * n + 1) u).2).1) h
              simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
              exact (natToBitsEmb hN₁).injective h1.symm
            simp [hne2]) (by simp)]
          simp
        · simp only [hex, ↓reduceIte]
          rw [Finset.sum_eq_zero fun j _ ↦ by
            have hne : zeroAncEmbed 3 (2 * n + 1) (bcaBits n r (zeroBits n) false) ≠
                zeroAncEmbed 3 (2 * n + 1)
                  (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) := by
              intro h; apply hex; refine ⟨j, ?_⟩
              have h1 := congrArg
                (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 3 (2 * n + 1) u).2).1) h
              simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
              exact h1.symm
            simp [hne], mul_zero]
      · simp only [eq_false hoff, ↓reduceIte]
        symm
        rw [Finset.sum_eq_zero fun j _ ↦ by
          have hne : w ≠ zeroAncEmbed 3 (2 * n + 1)
              (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) :=
            fun h ↦ hoff (hzero_off.mpr ⟨natToBitsEmb hN₁ j, h⟩)
          simp [hne], mul_zero]
    have hWl_ket : ∀ v : Fin (2 * n + 1) → Bool,
        unitaryEquiv W_l (ket (zeroAncEmbed 3 (2 * n + 1) v)) =
        ∑ r : Fin (2 * n + 1) → Bool,
          (bcaWGate n U false : Matrix _ _ ℂ) r v • ket (zeroAncEmbed 3 (2 * n + 1) r) := fun v ↦ by
      ext w
      simp only [W_l, unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, place_apply, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      have hiff : (∀ j : Fin (3 + (2 * n + 1)), (¬∃ i, Fin.natAddEmb 3 i = j) →
            w j = zeroAncEmbed 3 (2 * n + 1) v j) ↔
          (splitBitsEquiv 3 (2 * n + 1) w).1 = zeroBits 3 := by
        constructor
        · intro h; ext i
          have hnot : ¬∃ r, Fin.natAddEmb 3 r = Fin.castAdd (2 * n + 1) i := by
            rintro ⟨r, hr⟩; have := congrArg Fin.val hr; simp at this; omega
          simpa using h (Fin.castAdd (2 * n + 1) i) hnot
        · intro hw j hj
          have hlt : j.1 < 3 := by
            by_contra hge
            exact hj ⟨⟨j.1 - 3, by omega⟩, Fin.ext (by simp; omega)⟩
          have hjeq : j = Fin.castAdd (2 * n + 1) ⟨j.1, hlt⟩ := Fin.ext rfl
          rw [hjeq, zeroAncEmbed_castAdd]
          simpa using congrFun hw ⟨j.1, hlt⟩
      by_cases hw : (splitBitsEquiv 3 (2 * n + 1) w).1 = zeroBits 3
      · simp only [eq_true (hiff.mpr hw), ↓reduceIte]
        have hw_eq : w = zeroAncEmbed 3 (2 * n + 1) (splitBitsEquiv 3 (2 * n + 1) w).2 := by
          apply (splitBitsEquiv 3 (2 * n + 1)).injective
          rw [splitBitsEquiv_zeroAncEmbed]; exact Prod.ext hw rfl
        rw [Finset.sum_eq_single (splitBitsEquiv 3 (2 * n + 1) w).2
          (fun r _ hr ↦ by
            have hne : w ≠ zeroAncEmbed 3 (2 * n + 1) r := fun h ↦ hr (by
              have := congrArg (fun u ↦ (splitBitsEquiv 3 (2 * n + 1) u).2) h
              simpa [splitBitsEquiv_zeroAncEmbed] using this.symm)
            simp [hne]) (by simp)]
        have hcomp_v : zeroAncEmbed 3 (2 * n + 1) v ∘ Fin.natAddEmb 3 = v := by
          ext r; simp
        simp only [eq_true hw_eq, ↓reduceIte, hcomp_v]
        rfl
      · simp only [eq_false (hiff.not.mpr hw), ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : w ≠ zeroAncEmbed 3 (2 * n + 1) r := fun h ↦ hw (by
          rw [h, splitBitsEquiv_zeroAncEmbed])
        simp [hne]
    have hmid_entry : ∀ (kBits : Fin n → Bool) (z : Fin (2 * n + 1) → Bool),
        ((star W_l * U_P * W_l : Gate (3 + (2 * n + 1))) : Matrix _ _ ℂ)
          (zeroAncEmbed 3 (2 * n + 1) z)
          (zeroAncEmbed 3 (2 * n + 1) (bcaBits n kBits (zeroBits n) false)) =
        if z = bcaBits n kBits (zeroBits n) false then
          (((2 * γ_eff : ℝ)⁻¹ : ℂ)) * ((P'.eval ((preparedState U).ofLp kBits).re : ℝ) : ℂ)
        else 0 := by
      intro kBits z
      let u₀ := bcaBits n kBits (zeroBits n) false
      have hent : ((star W_l * U_P * W_l : Gate (3 + (2 * n + 1))) : Matrix _ _ ℂ)
            (zeroAncEmbed 3 (2 * n + 1) z) (zeroAncEmbed 3 (2 * n + 1) u₀) =
          inner ℂ (unitaryEquiv W_l (ket (zeroAncEmbed 3 (2 * n + 1) z)))
            (unitaryEquiv U_P (unitaryEquiv W_l (ket (zeroAncEmbed 3 (2 * n + 1) u₀)))) := by
        have h1 : ((star W_l * U_P * W_l : Gate (3 + (2 * n + 1))) : Matrix _ _ ℂ)
              (zeroAncEmbed 3 (2 * n + 1) z) (zeroAncEmbed 3 (2 * n + 1) u₀) =
            inner ℂ (ket (zeroAncEmbed 3 (2 * n + 1) z))
              (unitaryEquiv (star W_l * U_P * W_l) (ket (zeroAncEmbed 3 (2 * n + 1) u₀))) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply,
            unitaryEquiv_apply, mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_eq_single (zeroAncEmbed 3 (2 * n + 1) z)
            (fun _ _ h ↦ by simp [h]) (by simp)]
          simp
        rw [h1, unitaryEquiv_mul, unitaryEquiv_mul]
        have hadj := (unitaryEquiv W_l).inner_map_map (ket (zeroAncEmbed 3 (2 * n + 1) z))
          (unitaryEquiv (star W_l) (unitaryEquiv U_P (unitaryEquiv W_l
            (ket (zeroAncEmbed 3 (2 * n + 1) u₀)))))
        rw [← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one] at hadj
        exact hadj.symm
      rw [hent, hWl_ket z, hWl_ket u₀, map_sum, sum_inner]
      have hUP_ket : ∀ r₁ r₂ : Fin (2 * n + 1) → Bool,
          inner ℂ (ket (zeroAncEmbed 3 (2 * n + 1) r₁))
            (unitaryEquiv U_P (ket (zeroAncEmbed 3 (2 * n + 1) r₂))) =
          (Polynomial.aeval (bcaHermOp n U false) (polyOfReal P_sc)) r₁ r₂ := fun r₁ r₂ ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply,
          unitaryEquiv_apply, mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_eq_single (zeroAncEmbed 3 (2 * n + 1) r₁)
          (fun _ _ h ↦ by simp [h]) (by simp)]
        simp only [↓reduceIte, star_one, mul_one]
        simpa [blockExtract_apply] using congrFun (congrFun hUP_be r₁) r₂
      have hsum1 : ∑ r₁ : Fin (2 * n + 1) → Bool,
          inner ℂ ((bcaWGate n U false : Matrix _ _ ℂ) r₁ z • ket (zeroAncEmbed 3 (2 * n + 1) r₁))
            (∑ r₂ : Fin (2 * n + 1) → Bool,
              unitaryEquiv U_P ((bcaWGate n U false : Matrix _ _ ℂ) r₂ u₀ •
                ket (zeroAncEmbed 3 (2 * n + 1) r₂))) =
          ∑ r₁ : Fin (2 * n + 1) → Bool, star ((bcaWGate n U false : Matrix _ _ ℂ) r₁ z) *
            (Polynomial.aeval (bcaHermOp n U false) (polyOfReal P_sc) *ᵥ
              (bcaPsiState n U false kBits).ofLp) r₁ := by
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [inner_sum]
        simp only [map_smul, inner_smul_left, inner_smul_right, hUP_ket, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        have hpsi : (bcaPsiState n U false kBits).ofLp r₂ =
            (bcaWGate n U false : Matrix _ _ ℂ) r₂ u₀ := by
          simp only [bcaPsiState_eq, u₀, unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hpsi, ← RCLike.star_def]; ring
      rw [hsum1]
      have heig := aeval_mulVec_of_eigenvec (bcaHermOp n U false)
        (bcaPsiState n U false kBits).ofLp _ (bcaHermOp_eigenvec n U false kBits) (polyOfReal P_sc)
      simp_rw [heig, Pi.smul_apply, smul_eq_mul]
      have hpsi : ∀ r₁, (bcaPsiState n U false kBits).ofLp r₁ =
          (bcaWGate n U false : Matrix _ _ ℂ) r₁ u₀ := fun r₁ ↦ by
        simp only [bcaPsiState_eq, u₀, unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hpsi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfac : (∑ r₁ : Fin (2 * n + 1) → Bool, star ((bcaWGate n U false : Matrix _ _ ℂ) r₁ z) *
          ((polyOfReal P_sc).eval (((preparedState U).ofLp kBits).re : ℂ) *
            (bcaWGate n U false : Matrix _ _ ℂ) r₁ u₀)) =
          (polyOfReal P_sc).eval (((preparedState U).ofLp kBits).re : ℂ) *
          ∑ r₁ : Fin (2 * n + 1) → Bool,
            star ((bcaWGate n U false : Matrix _ _ ℂ) r₁ z) *
            (bcaWGate n U false : Matrix _ _ ℂ) r₁ u₀ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ ↦ by ring
      rw [hfac]
      have hunit :=
        congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (bcaWGate n U false).2) z) u₀
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hunit
      rw [hunit, polyOfReal_eval]
      simp only [P_sc, Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul,
        Complex.ofReal_inv]
      split_ifs <;> simp
    ext w
    simp only [ancZeroPart_apply, preparedState_eq, U_prep, unitaryEquiv_mul, hunif_eval, map_smul,
      map_sum, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    by_cases hw : (splitBitsEquiv 3 (2 * n + 1) w).1 = zeroBits 3
    · simp only [hw, ↓reduceIte]
      have hw_eq : w = zeroAncEmbed 3 (2 * n + 1) (splitBitsEquiv 3 (2 * n + 1) w).2 := by
        apply (splitBitsEquiv 3 (2 * n + 1)).injective
        rw [splitBitsEquiv_zeroAncEmbed]; exact Prod.ext hw rfl
      rw [hw_eq]
      have hterm : ∀ j : Fin N₁,
          (unitaryEquiv (star W_l) (unitaryEquiv U_P (unitaryEquiv W_l
            (ket (zeroAncEmbed 3 (2 * n + 1)
              (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)))))).ofLp
            (zeroAncEmbed 3 (2 * n + 1) (splitBitsEquiv 3 (2 * n + 1) w).2) =
          (((2 * γ_eff : ℝ)⁻¹ : ℂ)) *
            (((P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℝ) : ℂ) *
            (ket (zeroAncEmbed 3 (2 * n + 1)
              (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false))).ofLp
              (zeroAncEmbed 3 (2 * n + 1) (splitBitsEquiv 3 (2 * n + 1) w).2)) := fun j ↦ by
        rw [← unitaryEquiv_mul, ← unitaryEquiv_mul]
        simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          (zeroAncEmbed_injective 3 (2 * n + 1)).eq_iff]
        rw [hmid_entry (natToBitsEmb hN₁ j) (splitBitsEquiv 3 (2 * n + 1) w).2]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← mul_assoc]
      refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun j _ ↦ by rw [preparedState_eq])
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, mul_comm]
    · simp only [hw, ↓reduceIte]
      symm
      rw [Finset.sum_eq_zero fun j _ ↦ by
        have hne : w ≠ zeroAncEmbed 3 (2 * n + 1)
            (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) := fun h ↦ by
          apply hw; rw [h, splitBitsEquiv_zeroAncEmbed]
        simp [hne], mul_zero]
  refine ⟨U_prep, C_prep, hC_impl, hanc, ?_, ?_, ?_⟩
  · simp [C_prep, cUnif, cW, cH2, cPh, cBig, cLoop, oracleCount_uniformSuperposCircuit,
      oracleCount_selectProjPhaseCircuit, oracleCount_ntcaRealLoopCircuit]
  · simp only [C_prep, cUnif, cW, cH2, cPh, cBig, cLoop,
      OracleCircuit.ctrlOracleCount_append, OracleCircuit.ctrlOracleCount_mapWires,
      OracleCircuit.ctrlOracleCount_adjoint, ctrlOracleCount_uniformSuperposCircuit,
      ctrlOracleCount_bcaWCircuit, ctrlOracleCount_lcuHadamardCircuit,
      ctrlOracleCount_selectProjPhaseCircuit, ctrlOracleCount_multiCtrlBcaGtildeCircuit,
      ctrlOracleCount_ntcaRealLoopCircuit]
    omega
  · simp only [C_prep, cUnif, cW, cH2, cPh, cBig, cLoop,
      OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
      OracleCircuit.elemCount_adjoint, elemCount_lcuHadamardCircuit]
    have h1 := elemCount_uniformSuperposCircuit (k := n) N₁ n hN₁
    have h2 := elemCount_bcaWCircuit n false
    have h3 : OracleCircuit.elemCount (selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) φ_last) ≤
        704 := by
      simpa using elemCount_selectProjPhaseCircuit (k := n) 1 2 (2 * n + 1) φ_last
    have h4 := elemCount_multiCtrlBcaGtildeCircuit 1 n (fun _ ↦ bigBit) false
    have h5 := elemCount_ntcaRealLoopCircuit n m Ψ_loop
    have hm_ge1 : 1 ≤ max d 1 := le_max_right d 1
    have hprod_le : (m + 1) * (64 * n + 1000) + 100 * n + 1500 ≤
        (max d 1) * (164 * n + 2500) := by
      rw [hm1]; nlinarith
    omega

end Papers.arxiv_2107_10764
