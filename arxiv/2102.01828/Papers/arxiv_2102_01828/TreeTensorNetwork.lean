module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2102_01828.TreeTensorNetworkExpand

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 & Appendix F.2: Tree Tensor Network Ansatz (Theorem 6)

Formalizes the tree tensor network (TTN) ansatz (`eq-gao42`, `main.tex:520-639, 966-1082`), its
building-block tensor `tensorTTN` (`eq:integration-TTN`, `main.tex:553-568`), the backward rules
`eq:TTN-analysis-1` (`main.tex:594-596`), the input functional `tildeI_TTN ≥ 0` (`eq:tilde-I-u`,
`main.tex:609-612, 1042-1055`), the exact binary-tree TTN circuit `ttnPQC d` on `n = 2^d` qubits,
its exact variance expansion `ttn_variance_eq_sum_tildeI`, two compiling disproofs of the literal
`1 / n²` bound in Theorem 6 (`main.tex:627, 1072`), and the sharp repaired lower bound.

## Main definitions

* `singleQubitObs`: single-qubit Hermitian observable `k₀ I + k₁ X + k₂ Y + k₃ Z` on qubit `r`.
* `pauliState`: stabilizer density matrix `(I + P_p) / 2ⁿ` (or `I / 2ⁿ` for `p = 0`).
* `tensorTTN`, `ttnBackward`, `tildeH_TTN`, `ttnVecWeight`, `tildeI_TTN`: exact TTN tensor,
  backward contraction, output vector, and input state functional.
* `ttnSubPQC`, `ttnPQC`: recursive `2^d`-qubit binary-tree TTN ansatz with `2^(d+1) - 1`
  distinct `R_Y` rotation parameters and `2^d - 1` `CNOT` entanglers.
* `ttnTreeExpectCoeffs`, `ttnTreeDerivCoeffs`: exact recursive expansion coefficients of the
  TTN gradient variance in the `{v₁₃, v₂, v₁₃⁻}` basis.

## Main results

* `pauliState_isDensityMatrix`, `pauliExpect_pauliState`: density-matrix witnesses with isolated
  Pauli expectations.
* `ttnBackward_rules`: exact backward rules `eq:TTN-analysis-1` of `8 · T_TTN`.
* `tildeI_TTN_nonneg`, `tildeI_TTN_pos_exists`: nonnegativity and strict positivity of `tildeI_TTN`.
* `ttnPQC_distinctParams`, `ttn_variance_eq_sum_tildeI`: exact closed-form expansion of
  `Var(∂_j ⟨H⟩)` as a nonnegative linear combination of `tildeI_TTN ρ u`.
* `ttn_literal_lower_bound_false_pauliY`, `ttn_literal_lower_bound_false_n16`: compiling disproofs
  of literal Theorem 6 (`main.tex:627`) at `H = Y` (rightmost spine) and at `d = 4, n = 16, H = X`
  (leftmost leaf `θ₁`, where the exact count of `v₂` contractions is `d(d+1)/2 = 10 > 2d = 8`).
* `ttn_variance_lower_bound_repaired`: sharp repaired lower bound `2^{-d(d+1)/2}` for every
  parameter (and `2^{-d} = 1/n` on the rightmost spine, matching `≥ 1/n²` for `d ≤ 3`).
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum


/-! ### Part 5: Off-Diagonal Elimination & Exact Variance Formula (`ttn_variance_eq_sum_tildeI`) -/

/-- Support predicate for the off-diagonal `(I, Z)` / `(Z, I)` pair on qubit `a` that is
annihilated by the left subtree's root `R_Y` gate. -/
private def IsOffDiagIZ {n : ℕ} (a : Fin n) (T : PauliPairTensor n) : Prop :=
  ∀ p q : Fin n → Fin 4, T p q ≠ 0 → (p a = 0 ∧ q a = 3) ∨ (p a = 3 ∧ q a = 0)

private theorem peel_ttnSub_offDiagIZ_expect (n m : ℕ) :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (a : Fin n), ¬(base ≤ a.1 ∧ a.1 < base + 2 ^ h) →
      ∀ (C : PQC n m),
        (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 1) - 1) → C.paramCount r = 0) →
        ∀ (T : PauliPairTensor n), IsOffDiagIZ a T →
          ∀ (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
            ∃ T' : PauliPairTensor n, IsOffDiagIZ a T' ∧
              uniformExpect m
                  (circuit2CopyExpect (C ++ ttnSubPQC n m h base pbase hb hp) T ρ) =
                uniformExpect m (circuit2CopyExpect C T' ρ) := by
  have havg_pres : ∀ (q a : Fin n) (hqa : q ≠ a) (T : PauliPairTensor n),
      IsOffDiagIZ a T → IsOffDiagIZ a (avgRotPullback .Y q T) := by
    intro q a hqa T hT p r hne
    rw [avgRotPullback_apply] at hne
    split_ifs at hne with h1 h2
    · exact hT p r hne
    · by_cases hp0 : T p r = 0
      · have h2ne : T (Function.update p q (RotAxis.Y.partner (p q)))
            (Function.update r q (RotAxis.Y.partner (r q))) ≠ 0 := by
          intro h0; apply hne; rw [hp0, h0]; ring
        have := hT _ _ h2ne
        simpa [Function.update_of_ne hqa.symm] using this
      · exact hT p r hp0
    · exact absurd rfl hne
  have hcn_pres : ∀ (x y a : Fin n) (hxa : x ≠ a) (hya : y ≠ a) (T : PauliPairTensor n),
      IsOffDiagIZ a T → IsOffDiagIZ a (cnotPullback x y T) := by
    intro x y a hxa hya T hT p r hne
    rw [cnotPullback_apply] at hne
    have hnz : T (Function.update (Function.update p x (cnotPerm (p x, p y)).1) y
          (cnotPerm (p x, p y)).2)
        (Function.update (Function.update r x (cnotPerm (r x, r y)).1) y
          (cnotPerm (r x, r y)).2) ≠ 0 := fun h0 => hne (by simp [h0])
    have := hT _ _ hnz
    simpa [Function.update_of_ne hya.symm, Function.update_of_ne hxa.symm] using this
  intro h
  induction h with
  | zero =>
    intro base pbase hb hp a ha C hC0 T hT ρ
    have hqa : (⟨base, by simp at hb; omega⟩ : Fin n) ≠ a := fun h => by
      apply ha; rw [← h]; simp
    refine ⟨avgRotPullback .Y ⟨base, by simp at hb; omega⟩ T,
      havg_pres _ a hqa T hT, ?_⟩
    rw [ttnSubPQC_zero, uniformExpect_circuit2CopyExpect_append_rot C .Y _ _
      (hC0 ⟨pbase, by simp at hp; omega⟩ le_rfl (by dsimp; omega))]
  | succ h ih =>
    intro base pbase hb hp a ha C hC0 T hT ρ
    rcases ttn_pow_arith h with ⟨h2, h2p, hpos⟩
    let L := ttnSubPQC n m h base pbase (by omega) (by omega)
    let R := ttnSubPQC n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega)
    let x : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let y : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    have hxy : x ≠ y := fun heq => by have := congrArg Fin.val heq; dsimp [x, y] at this; omega
    have hxa : x ≠ a := fun heq => by apply ha; rw [← heq]; dsimp [x]; omega
    have hya : y ≠ a := fun heq => by apply ha; rw [← heq]; dsimp [y]; omega
    let rparam : Fin m := ⟨pbase + (2 ^ (h + 2) - 2), by
      have := two_pow_sub_one_pos (h + 1); omega⟩
    have happ : C ++ ttnSubPQC n m (h + 1) base pbase hb hp =
        (((C ++ L) ++ R) ++ [.cnot x y hxy]) ++ RotAxis.Y.gadget y rparam := by
      simp only [ttnSubPQC_succ, L, R, x, y, rparam, List.append_assoc]
    have hcr : (((C ++ L) ++ R) ++ [ParameterizedGate.cnot x y hxy]).paramCount rparam = 0 := by
      simp only [L, R, PQC.paramCount_append, PQC.paramCount_cons, PQC.paramCount_nil,
        ParameterizedGate.param?_cnot, add_zero, ttnSubPQC_paramCount]
      have h0C := hC0 rparam (by dsimp [rparam]; omega) (by dsimp [rparam]; omega)
      have hnotL : ¬(pbase ≤ rparam.1 ∧ rparam.1 < pbase + (2 ^ (h + 1) - 1)) := by
        dsimp [rparam]; omega
      have hnotR : ¬(pbase + (2 ^ (h + 1) - 1) ≤ rparam.1 ∧
          rparam.1 < pbase + (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1)) := by
        dsimp [rparam]; omega
      simp only [h0C, iff_false_intro hnotL, iff_false_intro hnotR, reduceCtorEq, ↓reduceIte,
        add_zero]
    have hCL0 : ∀ r : Fin m, pbase + (2 ^ (h + 1) - 1) ≤ r.1 →
        r.1 < pbase + (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) → (C ++ L).paramCount r = 0 := by
      intro r hlo hhi
      rw [PQC.paramCount_append, hC0 r (by omega) (by omega), ttnSubPQC_paramCount]
      have hnotL : ¬(pbase ≤ r.1 ∧ r.1 < pbase + (2 ^ (h + 1) - 1)) := by omega
      simp only [iff_false_intro hnotL, ↓reduceIte, add_zero]
    have hC0L : ∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 1) - 1) → C.paramCount r = 0 :=
      fun r hlo hhi => hC0 r hlo (by omega)
    let T1 := cnotPullback x y (avgRotPullback .Y y T)
    have hT1 : IsOffDiagIZ a T1 := hcn_pres x y a hxa hya _ (havg_pres y a hya T hT)
    rcases ih (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega) a (by omega)
      (C ++ L) hCL0 T1 hT1 ρ with ⟨T2, hT2, heq2⟩
    rcases ih base pbase (by omega) (by omega) a (by omega) C hC0L T2 hT2 ρ with ⟨T3, hT3, heq3⟩
    refine ⟨T3, hT3, ?_⟩
    rw [happ, uniformExpect_circuit2CopyExpect_append_rot _ .Y y rparam hcr,
      uniformExpect_congr fun θ => circuit2CopyExpect_append_cnot _ x y hxy _ _ θ]
    exact heq2.trans heq3

private theorem peel_ttnSub_offDiagIZ_derivSq (n m : ℕ) :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (a : Fin n), ¬(base ≤ a.1 ∧ a.1 < base + 2 ^ h) →
      ∀ (C : PQC n m) (j : Fin m),
        (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 1) - 1) → C.paramCount r = 0) →
        (C ++ ttnSubPQC n m h base pbase hb hp).DistinctParams →
        ∀ (T : PauliPairTensor n), IsOffDiagIZ a T →
          ∀ (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
            (pbase ≤ j.1 ∧ j.1 < pbase + (2 ^ (h + 1) - 1) →
              ∃ T' : PauliPairTensor n, IsOffDiagIZ a T' ∧
                uniformExpect m
                    (circuit2CopyDerivSq (C ++ ttnSubPQC n m h base pbase hb hp) j T ρ) =
                  uniformExpect m (circuit2CopyExpect C T' ρ)) ∧
            (¬(pbase ≤ j.1 ∧ j.1 < pbase + (2 ^ (h + 1) - 1)) →
              ∃ T' : PauliPairTensor n, IsOffDiagIZ a T' ∧
                uniformExpect m
                    (circuit2CopyDerivSq (C ++ ttnSubPQC n m h base pbase hb hp) j T ρ) =
                  uniformExpect m (circuit2CopyDerivSq C j T' ρ)) := by
  have havg_pres : ∀ (q a : Fin n) (hqa : q ≠ a) (T : PauliPairTensor n),
      IsOffDiagIZ a T → IsOffDiagIZ a (avgRotPullback .Y q T) := by
    intro q a hqa T hT p r hne
    rw [avgRotPullback_apply] at hne
    split_ifs at hne with h1 h2
    · exact hT p r hne
    · by_cases hp0 : T p r = 0
      · have h2ne : T (Function.update p q (RotAxis.Y.partner (p q)))
            (Function.update r q (RotAxis.Y.partner (r q))) ≠ 0 := by
          intro h0; apply hne; rw [hp0, h0]; ring
        have := hT _ _ h2ne
        simpa [Function.update_of_ne hqa.symm] using this
      · exact hT p r hp0
    · exact absurd rfl hne
  have hder_pres : ∀ (q a : Fin n) (hqa : q ≠ a) (T : PauliPairTensor n),
      IsOffDiagIZ a T → IsOffDiagIZ a (derivRotPullback .Y q T) := by
    intro q a hqa T hT p r hne
    rw [derivRotPullback_apply] at hne
    split_ifs at hne with h1
    · by_cases hp0 : T p r = 0
      · have h2ne : T (Function.update p q (RotAxis.Y.partner (p q)))
            (Function.update r q (RotAxis.Y.partner (r q))) ≠ 0 := by
          intro h0; apply hne; rw [hp0, h0]; ring
        have := hT _ _ h2ne
        simpa [Function.update_of_ne hqa.symm] using this
      · exact hT p r hp0
    · exact absurd rfl hne
  have hcn_pres : ∀ (x y a : Fin n) (hxa : x ≠ a) (hya : y ≠ a) (T : PauliPairTensor n),
      IsOffDiagIZ a T → IsOffDiagIZ a (cnotPullback x y T) := by
    intro x y a hxa hya T hT p r hne
    rw [cnotPullback_apply] at hne
    have hnz : T (Function.update (Function.update p x (cnotPerm (p x, p y)).1) y
          (cnotPerm (p x, p y)).2)
        (Function.update (Function.update r x (cnotPerm (r x, r y)).1) y
          (cnotPerm (r x, r y)).2) ≠ 0 := fun h0 => hne (by simp [h0])
    have := hT _ _ hnz
    simpa [Function.update_of_ne hya.symm, Function.update_of_ne hxa.symm] using this
  intro h
  induction h with
  | zero =>
    intro base pbase hb hp a ha C j hC0 hdist T hT ρ
    have hqa : (⟨base, by simp at hb; omega⟩ : Fin n) ≠ a := fun h => by
      apply ha; rw [← h]; simp
    constructor
    · intro hj
      have hjeq : (⟨pbase, by simp at hp; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      refine ⟨derivRotPullback .Y ⟨base, by simp at hb; omega⟩ T,
        hder_pres _ a hqa T hT, ?_⟩
      rw [ttnSubPQC_zero] at hdist ⊢
      rw [hjeq,
        uniformExpect_circuit2CopyDerivSq_append_rot_eq C .Y _ j (hC0 j hj.1 hj.2) (hjeq ▸ hdist)]
    · intro hj
      have hne : (⟨pbase, by simp at hp; omega⟩ : Fin m) ≠ j := fun h => by
        apply hj; rw [← h]; simp
      refine ⟨avgRotPullback .Y ⟨base, by simp at hb; omega⟩ T,
        havg_pres _ a hqa T hT, ?_⟩
      rw [ttnSubPQC_zero] at hdist ⊢
      rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne C .Y _ hne
        (hC0 ⟨pbase, by simp at hp; omega⟩ le_rfl (by dsimp; omega)) hdist]
  | succ h ih =>
    intro base pbase hb hp a ha C j hC0 hdist T hT ρ
    rcases ttn_pow_arith h with ⟨h2, h2p, hpos⟩
    let L := ttnSubPQC n m h base pbase (by omega) (by omega)
    let R := ttnSubPQC n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega)
    let x : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let y : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    have hxy : x ≠ y := fun heq => by have := congrArg Fin.val heq; dsimp [x, y] at this; omega
    have hxa : x ≠ a := fun heq => by apply ha; rw [← heq]; dsimp [x]; omega
    have hya : y ≠ a := fun heq => by apply ha; rw [← heq]; dsimp [y]; omega
    let rparam : Fin m := ⟨pbase + (2 ^ (h + 2) - 2), by
      have := two_pow_sub_one_pos (h + 1); omega⟩
    have happ : C ++ ttnSubPQC n m (h + 1) base pbase hb hp =
        (((C ++ L) ++ R) ++ [.cnot x y hxy]) ++ RotAxis.Y.gadget y rparam := by
      simp only [ttnSubPQC_succ, L, R, x, y, rparam, List.append_assoc]
    have hdl : ∀ {A B : PQC n m}, (A ++ B).DistinctParams → A.DistinctParams := by
      intro A B hAB; rw [PQC.distinctParams_iff]; intro r
      have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
    have hd_all : ((((C ++ L) ++ R) ++ [ParameterizedGate.cnot x y hxy]) ++
        RotAxis.Y.gadget y rparam).DistinctParams := happ ▸ hdist
    have hd_R : ((C ++ L) ++ R).DistinctParams := hdl (hdl hd_all)
    have hd_L : (C ++ L).DistinctParams := hdl hd_R
    have hcr : (((C ++ L) ++ R) ++ [ParameterizedGate.cnot x y hxy]).paramCount rparam = 0 := by
      simp only [L, R, PQC.paramCount_append, PQC.paramCount_cons, PQC.paramCount_nil,
        ParameterizedGate.param?_cnot, add_zero, ttnSubPQC_paramCount]
      have h0C := hC0 rparam (by dsimp [rparam]; omega) (by dsimp [rparam]; omega)
      have hnotL : ¬(pbase ≤ rparam.1 ∧ rparam.1 < pbase + (2 ^ (h + 1) - 1)) := by
        dsimp [rparam]; omega
      have hnotR : ¬(pbase + (2 ^ (h + 1) - 1) ≤ rparam.1 ∧
          rparam.1 < pbase + (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1)) := by
        dsimp [rparam]; omega
      simp only [h0C, iff_false_intro hnotL, iff_false_intro hnotR, reduceCtorEq, ↓reduceIte,
        add_zero]
    have hCL0 : ∀ r : Fin m, pbase + (2 ^ (h + 1) - 1) ≤ r.1 →
        r.1 < pbase + (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) → (C ++ L).paramCount r = 0 := by
      intro r hlo hhi
      rw [PQC.paramCount_append, hC0 r (by omega) (by omega), ttnSubPQC_paramCount]
      have hnotL : ¬(pbase ≤ r.1 ∧ r.1 < pbase + (2 ^ (h + 1) - 1)) := by omega
      simp only [iff_false_intro hnotL, ↓reduceIte, add_zero]
    have hC0L : ∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 1) - 1) → C.paramCount r = 0 :=
      fun r hlo hhi => hC0 r hlo (by omega)
    constructor
    · intro hj
      by_cases hL : j.1 < pbase + (2 ^ (h + 1) - 1)
      · have hrne : rparam ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp [rparam] at this; omega
        let T1 := cnotPullback x y (avgRotPullback .Y y T)
        have hT1 : IsOffDiagIZ a T1 := hcn_pres x y a hxa hya _ (havg_pres y a hya T hT)
        rcases (ih (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega) a (by omega)
          (C ++ L) j hCL0 hd_R T1 hT1 ρ).2 (by omega) with ⟨T2, hT2, heq2⟩
        rcases (ih base pbase (by omega) (by omega) a (by omega) C j hC0L hd_L T2 hT2 ρ).1
          ⟨hj.1, hL⟩ with ⟨T3, hT3, heq3⟩
        refine ⟨T3, hT3, ?_⟩
        rw [happ, uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Y y hrne hcr hd_all,
          uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j x y hxy _ _ θ]
        exact heq2.trans heq3
      · by_cases hR : j.1 < pbase + (2 ^ (h + 2) - 2)
        · have hrne : rparam ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp [rparam] at this; omega
          let T1 := cnotPullback x y (avgRotPullback .Y y T)
          have hT1 : IsOffDiagIZ a T1 := hcn_pres x y a hxa hya _ (havg_pres y a hya T hT)
          rcases (ih (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega) a (by omega)
            (C ++ L) j hCL0 hd_R T1 hT1 ρ).1 ⟨by omega, by omega⟩ with ⟨T2, hT2, heq2⟩
          rcases peel_ttnSub_offDiagIZ_expect n m h base pbase (by omega) (by omega) a (by omega)
            C hC0L T2 hT2 ρ with ⟨T3, hT3, heq3⟩
          refine ⟨T3, hT3, ?_⟩
          rw [happ, uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Y y hrne hcr hd_all,
            uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j x y hxy _ _ θ]
          exact heq2.trans heq3
        · have hreq : rparam = j := Fin.ext (by dsimp [rparam]; omega)
          let T1 := cnotPullback x y (derivRotPullback .Y y T)
          have hT1 : IsOffDiagIZ a T1 := hcn_pres x y a hxa hya _ (hder_pres y a hya T hT)
          rcases peel_ttnSub_offDiagIZ_expect n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) a (by omega) (C ++ L) hCL0 T1 hT1 ρ with ⟨T2, hT2, heq2⟩
          rcases peel_ttnSub_offDiagIZ_expect n m h base pbase (by omega) (by omega) a (by omega)
            C hC0L T2 hT2 ρ with ⟨T3, hT3, heq3⟩
          refine ⟨T3, hT3, ?_⟩
          rw [happ, hreq,
            uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .Y y j (hreq ▸ hcr) (hreq ▸ hd_all),
            uniformExpect_congr fun θ => circuit2CopyExpect_append_cnot _ x y hxy _ _ θ]
          exact heq2.trans heq3
    · intro hj
      have hrne : rparam ≠ j := fun h => by apply hj; rw [← h]; dsimp [rparam]; omega
      let T1 := cnotPullback x y (avgRotPullback .Y y T)
      have hT1 : IsOffDiagIZ a T1 := hcn_pres x y a hxa hya _ (havg_pres y a hya T hT)
      rcases (ih (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega) a (by omega)
        (C ++ L) j hCL0 hd_R T1 hT1 ρ).2 (by omega) with ⟨T2, hT2, heq2⟩
      rcases (ih base pbase (by omega) (by omega) a (by omega) C j hC0L hd_L T2 hT2 ρ).2
        (by omega) with ⟨T3, hT3, heq3⟩
      refine ⟨T3, hT3, ?_⟩
      rw [happ, uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Y y hrne hcr hd_all,
        uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j x y hxy _ _ θ]
      exact heq2.trans heq3

/-- **Exact TTN Variance Expansion**: for every depth `d ≥ 1` (`n = 2^d` qubits), every 1-qubit
Hermitian observable `H = k₀ I + k₁ X + k₂ Y + k₃ Z` on the root wire `2^d - 1`, every state `ρ`,
and every parameter `j : Fin (2^(d+1) - 1)`, the exact gradient variance of `ttnPQC d` is
`(k₁² + k₃²) ∑_u a₁(d, j, u) tildeI_TTN ρ u + k₂² ∑_u a₂(d, j, u) tildeI_TTN ρ u`. -/
theorem ttn_variance_eq_sum_tildeI (d : ℕ) (hd : 1 ≤ d) (j : Fin (2 ^ (d + 1) - 1))
    (ρ : Matrix (Fin (2 ^ d) → Bool) (Fin (2 ^ d) → Bool) ℂ) (k₀ k₁ k₂ k₃ : ℝ) :
    uniformVariance (2 ^ (d + 1) - 1)
        (fun θ => partialDeriv
          (fun φ => realCostExpectation ρ
            (singleQubitObs ⟨2 ^ d - 1, by
              have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩ k₀ k₁ k₂ k₃)
            ((ttnPQC d).unitary φ : Matrix _ _ ℂ)) j θ) =
      (k₁ ^ 2 + k₃ ^ 2) * ∑ u : Fin (2 ^ d) → Fin 3,
          ttnTreeDerivCoeffs d j 1 u * tildeI_TTN ρ u +
      k₂ ^ 2 * ∑ u : Fin (2 ^ d) → Fin 3,
          ttnTreeDerivCoeffs d j 2 u * tildeI_TTN ρ u := by
  obtain ⟨h, rfl⟩ : ∃ h, d = h + 1 := ⟨d - 1, by omega⟩
  rcases ttn_pow_arith h with ⟨h2, h2p, hpos⟩
  let n := 2 ^ (h + 1)
  let m := 2 ^ (h + 2) - 1
  let a : Fin n := ⟨2 ^ h - 1, by omega⟩
  let b : Fin n := ⟨2 ^ (h + 1) - 1, by omega⟩
  have hab : a ≠ b := fun heq => by have := congrArg Fin.val heq; dsimp [a, b] at this; omega
  let H := singleQubitObs b k₀ k₁ k₂ k₃
  have hH : H.IsHermitian := singleQubitObs_isHermitian b k₀ k₁ k₂ k₃
  rw [uniformVariance_pqc_eq_circuit2CopyDerivSq (ttnPQC (h + 1)) (ttnPQC_distinctParams (h + 1))
    ρ hH]
  let L := ttnSubPQC n m h 0 0 (by omega) (by omega)
  let R := ttnSubPQC n m h (2 ^ h) (2 ^ (h + 1) - 1) (by omega) (by omega)
  let rparam : Fin m := ⟨2 ^ (h + 2) - 2, by
    have := two_pow_sub_one_pos (h + 1); omega⟩
  have happ : ttnPQC (h + 1) =
      ((L ++ R) ++ [ParameterizedGate.cnot a b hab]) ++ RotAxis.Y.gadget b rparam := by
    dsimp only [n, m, L, R, a, b, rparam]
    simp only [ttnPQC_eq, ttnSubPQC_succ, zero_add, List.append_assoc]
  have hdl : ∀ {A B : PQC n m}, (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB; rw [PQC.distinctParams_iff]; intro r
    have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
  have hd_all : (((L ++ R) ++ [ParameterizedGate.cnot a b hab]) ++
      RotAxis.Y.gadget b rparam).DistinctParams :=
    happ ▸ ttnPQC_distinctParams (h + 1)
  have hd_R : (L ++ R).DistinctParams := hdl (hdl hd_all)
  have hcr : ((L ++ R) ++ [ParameterizedGate.cnot a b hab]).paramCount rparam = 0 := by
    simp only [L, R, PQC.paramCount_append, PQC.paramCount_cons, PQC.paramCount_nil,
      ParameterizedGate.param?_cnot, add_zero, ttnSubPQC_paramCount]
    have hnotL : ¬(0 ≤ rparam.1 ∧ rparam.1 < 0 + (2 ^ (h + 1) - 1)) := by dsimp [rparam]; omega
    have hnotR : ¬(2 ^ (h + 1) - 1 ≤ rparam.1 ∧
        rparam.1 < 2 ^ (h + 1) - 1 + (2 ^ (h + 1) - 1)) := by dsimp [rparam]; omega
    simp only [iff_false_intro hnotL, iff_false_intro hnotR, reduceCtorEq, ↓reduceIte, add_zero]
  -- Define the exact diagonal root weight `wH` matching `H̃`!
  let wH : (Fin n → Fin 4) → ℝ := fun p =>
    k₀ ^ 2 * ttnSubRootWeight (h + 1) 0 (by simp [n]) 0 p +
    (k₁ ^ 2 + k₃ ^ 2) * ttnSubRootWeight (h + 1) 0 (by simp [n]) 1 p +
    k₂ ^ 2 * ttnSubRootWeight (h + 1) 0 (by simp [n]) 2 p
  have hroot_eval : ∀ (x : Fin 3) (p : Fin n → Fin 4),
      ttnSubRootWeight (h + 1) 0 (by simp [n]) x p =
        if ∀ i : Fin n, i ≠ b → p i = 0 then ttnVecWeight x (p b) else 0 := by
    intro x p; rw [ttnSubRootWeight_apply]
    by_cases hall : ∀ i : Fin n, i ≠ b → p i = 0
    · simp only [iff_true_intro hall, ↓reduceIte]
      rw [Finset.prod_eq_single b]
      · simp [b]
      · intro i _ hib
        have hne : i.1 ≠ 2 ^ (h + 1) - 1 := fun h => hib (Fin.ext h)
        simp [hne, hall i hib]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [iff_false_intro hall, ↓reduceIte]
      push Not at hall; rcases hall with ⟨i, hib, hpi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hne : i.1 ≠ 2 ^ (h + 1) - 1 := fun h => hib (Fin.ext h)
      have hi_eq : (⟨0 + i.1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      simp only [iff_false_intro hne, ↓reduceIte, hi_eq]
      generalize p i = c at hpi; fin_cases c <;> simp at hpi ⊢
  -- Step 1: compare `pauliOuter (Re ∘ pauliCoord H)` with `pauliDiag wH` after peeling `R_Y(b)`!
  have hT_split :
      uniformExpect m (circuit2CopyDerivSq (ttnPQC (h + 1)) j
          (pauliOuter fun p => (pauliCoord H p).re) ρ) =
        uniformExpect m (circuit2CopyDerivSq (ttnPQC (h + 1)) j (pauliDiag wH) ρ) := by
    -- Helper: split `circuit2CopyDerivSq` / `circuit2CopyExpect` across `T₁ + T₂`!
    have hadd_exp : ∀ (C : PQC n m) (T₁ T₂ : PauliPairTensor n) (θ : Fin m → ℝ),
        circuit2CopyExpect C (fun p q => T₁ p q + T₂ p q) ρ θ =
          circuit2CopyExpect C T₁ ρ θ + circuit2CopyExpect C T₂ ρ θ := by
      intro C T₁ T₂ θ; simp only [circuit2CopyExpect_eq, add_mul, Finset.sum_add_distrib]
    have hadd_der : ∀ (C : PQC n m) (j : Fin m) (T₁ T₂ : PauliPairTensor n) (θ : Fin m → ℝ),
        circuit2CopyDerivSq C j (fun p q => T₁ p q + T₂ p q) ρ θ =
          circuit2CopyDerivSq C j T₁ ρ θ + circuit2CopyDerivSq C j T₂ ρ θ := by
      intro C j T₁ T₂ θ; simp only [circuit2CopyDerivSq_eq, add_mul, Finset.sum_add_distrib]
    have hcoord : ∀ r : Fin n → Fin 4, (pauliCoord H r).re =
        if ∀ i : Fin n, i ≠ b → r i = 0 then
          match r b with | 0 => k₀ | 1 => k₁ | 2 => k₂ | 3 => k₃
        else 0 := fun r => pauliCoord_singleQubitObs b k₀ k₁ k₂ k₃ r
    have hder_eq : derivRotPullback .Y b (pauliOuter fun r => (pauliCoord H r).re) =
        derivRotPullback .Y b (pauliDiag wH) := by
      funext p q
      rw [derivRotPullback_apply, derivRotPullback_apply, pauliOuter_apply, pauliDiag_apply]
      by_cases hfix : p b = 0 ∨ p b = RotAxis.Y.idx
      · simp only [iff_true_intro hfix, not_true_eq_false, false_and, ↓reduceIte]
      · by_cases hfixq : q b = 0 ∨ q b = RotAxis.Y.idx
        · simp only [iff_true_intro hfixq, not_true_eq_false, and_false, ↓reduceIte]
        · have hand : ¬(p b = 0 ∨ p b = RotAxis.Y.idx) ∧ ¬(q b = 0 ∨ q b = RotAxis.Y.idx) :=
            ⟨hfix, hfixq⟩
          simp only [iff_true_intro hand, ↓reduceIte, pauliOuter_apply, pauliDiag_apply]
          by_cases hpq : p = q
          · subst hpq
            simp only [↓reduceIte, hcoord, hroot_eval, wH]
            by_cases hall : ∀ i : Fin n, i ≠ b → p i = 0
            · have hall' : ∀ i : Fin n, i ≠ b →
                  Function.update p b (RotAxis.Y.partner (p b)) i = 0 := fun i hi => by
                rw [Function.update_of_ne hi]; exact hall i hi
              simp only [iff_true_intro hall, iff_true_intro hall', ↓reduceIte,
                Function.update_self]
              generalize p b = c at hfix ⊢
              fin_cases c <;>
                simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.idx_Y,
                  RotAxis.partner_Y_one, RotAxis.partner_Y_three, RotAxis.sinSign_Y_one,
                  RotAxis.sinSign_Y_three, ttnVecWeight_zero, ttnVecWeight_one, ttnVecWeight_two,
                  Fin.reduceEq, or_self, or_true, or_false, not_true_eq_false,
                  ↓reduceIte] at hfix ⊢ <;>
                ring
            · have hall' : ¬∀ i : Fin n, i ≠ b →
                  Function.update p b (RotAxis.Y.partner (p b)) i = 0 := by
                intro h'; apply hall; intro i hi
                have := h' i hi; rwa [Function.update_of_ne hi] at this
              simp only [iff_false_intro hall, iff_false_intro hall', ↓reduceIte]; ring
          · have hpq' : Function.update p b (RotAxis.Y.partner (p b)) ≠
                Function.update q b (RotAxis.Y.partner (q b)) := by
              intro h'; apply hpq; funext i
              by_cases hi : i = b
              · subst hi
                have hb' := congrFun h' b
                simp only [Function.update_self] at hb'
                have hinj : ∀ x y : Fin 4, RotAxis.Y.partner x = RotAxis.Y.partner y → x = y := by
                  decide
                exact hinj _ _ hb'
              · have hi' := congrFun h' i
                rwa [Function.update_of_ne hi, Function.update_of_ne hi] at hi'
            simp only [iff_false_intro hpq, iff_false_intro hpq', ↓reduceIte, mul_zero, add_zero]
            by_cases hboth : (∀ i : Fin n, i ≠ b → p i = 0) ∧ (∀ i : Fin n, i ≠ b → q i = 0)
            · have hpbne : p b ≠ q b := by
                intro heq; apply hpq; funext i
                by_cases hi : i = b
                · subst hi; exact heq
                · exact (hboth.1 i hi).trans (hboth.2 i hi).symm
              have hallp' : ∀ i : Fin n, i ≠ b →
                  Function.update p b (RotAxis.Y.partner (p b)) i = 0 := fun i hi => by
                rw [Function.update_of_ne hi]; exact hboth.1 i hi
              have hallq' : ∀ i : Fin n, i ≠ b →
                  Function.update q b (RotAxis.Y.partner (q b)) i = 0 := fun i hi => by
                rw [Function.update_of_ne hi]; exact hboth.2 i hi
              simp only [hcoord, iff_true_intro hboth.1, iff_true_intro hboth.2,
                iff_true_intro hallp', iff_true_intro hallq', ↓reduceIte, Function.update_self]
              generalize p b = c at hfix hpbne ⊢
              generalize q b = d at hfixq hpbne ⊢
              fin_cases c <;> fin_cases d <;>
                simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.idx_Y,
                  RotAxis.partner_Y_one, RotAxis.partner_Y_three, RotAxis.sinSign_Y_one,
                  RotAxis.sinSign_Y_three, Fin.reduceEq, or_self, or_true, or_false,
                  not_true_eq_false, ne_eq] at hfix hfixq hpbne ⊢ <;>
                ring
            · by_cases hpall : ∀ i : Fin n, i ≠ b → p i = 0
              · have hqall : ¬∀ i : Fin n, i ≠ b → q i = 0 := fun hq0 => hboth ⟨hpall, hq0⟩
                have hqall' : ¬∀ i : Fin n, i ≠ b →
                    Function.update q b (RotAxis.Y.partner (q b)) i = 0 := fun hq0 =>
                  hqall fun r hr => by have := hq0 r hr; rwa [Function.update_of_ne hr] at this
                simp only [hcoord, iff_false_intro hqall, iff_false_intro hqall', ↓reduceIte,
                  mul_zero, add_zero]
              · have hpall' : ¬∀ i : Fin n, i ≠ b →
                    Function.update p b (RotAxis.Y.partner (p b)) i = 0 := fun hp0 =>
                  hpall fun r hr => by have := hp0 r hr; rwa [Function.update_of_ne hr] at this
                simp only [hcoord, iff_false_intro hpall, iff_false_intro hpall', ↓reduceIte,
                  zero_mul, mul_zero, add_zero]
    by_cases hjr : rparam = j
    · -- When `j = rparam`, `derivRotPullback .Y b` is ALREADY purely diagonal and equals `wH`!
      rw [happ, hjr,
        uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .Y b j (hjr ▸ hcr) (hjr ▸ hd_all),
        uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .Y b j (hjr ▸ hcr) (hjr ▸ hd_all),
        hder_eq]
    · -- When `j ≠ rparam`, peel `R_Y(b)` + `CNOT(a → b)`, split off `T_off` (supported on
      -- `(I, Z)/(Z, I)` at qubit `a`), peel `R`, and kill `T_off` at `L`'s root `R_Y(a)`!
      rw [happ,
        uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Y b hjr hcr hd_all,
        uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Y b hjr hcr hd_all,
        uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j a b hab _ _ θ,
        uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j a b hab _ _ θ]
      let T_full := cnotPullback a b (avgRotPullback .Y b
        (pauliOuter fun p => (pauliCoord H p).re))
      let T_diag := cnotPullback a b (avgRotPullback .Y b (pauliDiag wH))
      let T_off : PauliPairTensor n := fun p q => T_full p q - T_diag p q
      have hdecomp : T_full = fun p q => T_diag p q + T_off p q := by
        funext p q; simp [T_off]
      have hToff_IZ : IsOffDiagIZ a T_off := by
        intro p q hne
        simp only [T_off, T_full, T_diag, cnotPullback_apply] at hne
        let p' := Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
          (cnotPerm (p a, p b)).2
        let q' := Function.update (Function.update q a (cnotPerm (q a, q b)).1) b
          (cnotPerm (q a, q b)).2
        have hpa : p' a = (cnotPerm (p a, p b)).1 := by simp [p', Function.update_of_ne hab]
        have hpb : p' b = (cnotPerm (p a, p b)).2 := by simp [p']
        have hqa : q' a = (cnotPerm (q a, q b)).1 := by simp [q', Function.update_of_ne hab]
        have hqb : q' b = (cnotPerm (q a, q b)).2 := by simp [q']
        have hdiff : avgRotPullback .Y b (pauliOuter fun r => (pauliCoord H r).re) p' q' ≠
            avgRotPullback .Y b (pauliDiag wH) p' q' := by
          intro heq; apply hne
          change (cnotSign (p a, p b) : ℝ) * (cnotSign (q a, q b) : ℝ) *
              avgRotPullback .Y b (pauliOuter fun r => (pauliCoord H r).re) p' q' -
            (cnotSign (p a, p b) : ℝ) * (cnotSign (q a, q b) : ℝ) *
              avgRotPullback .Y b (pauliDiag wH) p' q' = 0
          rw [heq, sub_self]
        -- Compute the exact support where `avgRotPullback .Y b` differs on `pauliOuter` vs `wH`!
        have hsupp : (p' = 0 ∧ q' = Function.update (0 : Fin n → Fin 4) b 2) ∨
            (p' = Function.update (0 : Fin n → Fin 4) b 2 ∧ q' = 0) := by
          by_contra hnot
          apply hdiff
          rw [avgRotPullback_apply, avgRotPullback_apply]
          by_cases h1 : (p' b = 0 ∨ p' b = RotAxis.Y.idx) ∧ (q' b = 0 ∨ q' b = RotAxis.Y.idx)
          · simp only [iff_true_intro h1, ↓reduceIte, pauliOuter_apply, pauliDiag_apply]
            by_cases hpq' : p' = q'
            · rw [hpq']; simp only [↓reduceIte, hcoord, hroot_eval, wH]
              by_cases hall : ∀ i : Fin n, i ≠ b → q' i = 0
              · simp only [iff_true_intro hall, ↓reduceIte]
                have hq1 := h1.2; generalize q' b = c at hq1 ⊢
                fin_cases c <;> simp at hq1 ⊢ <;> ring
              · simp only [iff_false_intro hall, ↓reduceIte]; ring
            · simp only [iff_false_intro hpq', ↓reduceIte, hcoord]
              by_cases hpall : ∀ i : Fin n, i ≠ b → p' i = 0
              · by_cases hqall : ∀ i : Fin n, i ≠ b → q' i = 0
                · have hne_b : p' b ≠ q' b := fun hb => hpq' (funext fun i => by
                    by_cases hi : i = b
                    · subst hi; exact hb
                    · exact (hpall i hi).trans (hqall i hi).symm)
                  exfalso; apply hnot
                  have hp_eq : ∀ c, p' b = c →
                      p' = Function.update (0 : Fin n → Fin 4) b c := fun c hc => by
                    funext i; by_cases hi : i = b
                    · subst hi; simp [hc]
                    · simp [hi, hpall i hi]
                  have hq_eq : ∀ c, q' b = c →
                      q' = Function.update (0 : Fin n → Fin 4) b c := fun c hc => by
                    funext i; by_cases hi : i = b
                    · subst hi; simp [hc]
                    · simp [hi, hqall i hi]
                  rcases h1 with ⟨hp02, hq02⟩
                  simp only [RotAxis.idx_Y] at hp02 hq02
                  rcases hp02 with hp0 | hp2 <;> rcases hq02 with hq0 | hq2
                  · exact absurd (hp0.trans hq0.symm) hne_b
                  · left; refine ⟨?_, hq_eq 2 hq2⟩
                    rw [hp_eq 0 hp0]; funext i; by_cases hi : i = b <;> simp [hi]
                  · right; refine ⟨hp_eq 2 hp2, ?_⟩
                    rw [hq_eq 0 hq0]; funext i; by_cases hi : i = b <;> simp [hi]
                  · exact absurd (hp2.trans hq2.symm) hne_b
                · simp only [iff_false_intro hqall, ↓reduceIte, mul_zero]
              · simp only [iff_false_intro hpall, ↓reduceIte, zero_mul]
          · simp only [iff_false_intro h1, ↓reduceIte]
            have hde := congrFun (congrFun hder_eq p') q'
            simp only [derivRotPullback_apply] at hde
            exact hde
        -- Now invert `cnotPerm` on `(p a, p b)` and `(q a, q b)`!
        have hcnot_00 : ∀ x y : Fin 4, cnotPerm (x, y) = (0, 0) → x = 0 := by decide
        have hcnot_02 : ∀ x y : Fin 4, cnotPerm (x, y) = (0, 2) → x = 3 := by decide
        rcases hsupp with ⟨hp0, hq2⟩ | ⟨hp2, hq0⟩
        · left
          have h1 : cnotPerm (p a, p b) = (0, 0) := Prod.ext (by rw [← hpa, hp0]; rfl)
            (by rw [← hpb, hp0]; rfl)
          have h2 : cnotPerm (q a, q b) = (0, 2) := Prod.ext
            (by rw [← hqa, hq2, Function.update_of_ne hab]; rfl)
            (by rw [← hqb, hq2, Function.update_self])
          exact ⟨hcnot_00 _ _ h1, hcnot_02 _ _ h2⟩
        · right
          have h1 : cnotPerm (p a, p b) = (0, 2) := Prod.ext
            (by rw [← hpa, hp2, Function.update_of_ne hab]; rfl)
            (by rw [← hpb, hp2, Function.update_self])
          have h2 : cnotPerm (q a, q b) = (0, 0) := Prod.ext (by rw [← hqa, hq0]; rfl)
            (by rw [← hqb, hq0]; rfl)
          exact ⟨hcnot_02 _ _ h1, hcnot_00 _ _ h2⟩
      -- Now split `T_full = T_diag + T_off` and prove the `T_off` term equals `0`!
      change uniformExpect m (circuit2CopyDerivSq (L ++ R) j T_full ρ) =
        uniformExpect m (circuit2CopyDerivSq (L ++ R) j T_diag ρ)
      rw [hdecomp, uniformExpect_congr fun θ => hadd_der (L ++ R) j T_diag T_off θ,
        uniformExpect_add (continuous_circuit2CopyDerivSq _ hd_R _ _ _)
          (continuous_circuit2CopyDerivSq _ hd_R _ _ _)]
      suffices hz : uniformExpect m (circuit2CopyDerivSq (L ++ R) j T_off ρ) = 0 by
        rw [hz, add_zero]
      -- First peel `R` (all qubits ≥ 2^h, never touching `a = 2^h - 1`)!
      have ha_out_R : ¬(2 ^ h ≤ a.1 ∧ a.1 < 2 ^ h + 2 ^ h) := by dsimp [a]; omega
      have hL0_R : ∀ r : Fin m, 2 ^ (h + 1) - 1 ≤ r.1 →
          r.1 < 2 ^ (h + 1) - 1 + (2 ^ (h + 1) - 1) → L.paramCount r = 0 := by
        intro r hlo hhi; simp only [L, ttnSubPQC_paramCount]
        have : ¬(0 ≤ r.1 ∧ r.1 < 0 + (2 ^ (h + 1) - 1)) := by omega
        simp only [iff_false_intro this, ↓reduceIte]
      -- Helper: any `IsOffDiagIZ a T'` is killed by the final `RotAxis.Y.gadget a` of `L`!
      have hkill_avg : ∀ T' : PauliPairTensor n, IsOffDiagIZ a T' →
          avgRotPullback .Y a T' = 0 := by
        intro T' hT'; funext p q
        rw [avgRotPullback_apply, Pi.zero_apply, Pi.zero_apply]
        by_contra hne
        split_ifs at hne with h1 h2
        · rcases hT' p q hne with ⟨_, hq3⟩ | ⟨hp3, _⟩
          · rcases h1.2 with h0 | h2'
            · simp [hq3] at h0
            · simp [hq3] at h2'
          · rcases h1.1 with h0 | h2'
            · simp [hp3] at h0
            · simp [hp3] at h2'
        · by_cases h0 : T' p q = 0
          · have h2ne : T' (Function.update p a (RotAxis.Y.partner (p a)))
                (Function.update q a (RotAxis.Y.partner (q a))) ≠ 0 := fun hz => by
              apply hne; rw [h0, hz]; ring
            rcases hT' _ _ h2ne with ⟨hp0, _⟩ | ⟨_, hq0⟩
            · simp only [Function.update_self] at hp0
              have := h2.1; generalize p a = c at hp0 this
              fin_cases c <;> simp at hp0 this
            · simp only [Function.update_self] at hq0
              have := h2.2; generalize q a = c at hq0 this
              fin_cases c <;> simp at hq0 this
          · rcases hT' p q h0 with ⟨hp0, _⟩ | ⟨_, hq0⟩
            · exact h2.1 (Or.inl hp0)
            · exact h2.2 (Or.inl hq0)
        · exact hne rfl
      have hkill_der : ∀ T' : PauliPairTensor n, IsOffDiagIZ a T' →
          derivRotPullback .Y a T' = 0 := by
        intro T' hT'; funext p q
        rw [derivRotPullback_apply, Pi.zero_apply, Pi.zero_apply]
        by_contra hne
        split_ifs at hne with h1
        · by_cases h0 : T' p q = 0
          · have h2ne : T' (Function.update p a (RotAxis.Y.partner (p a)))
                (Function.update q a (RotAxis.Y.partner (q a))) ≠ 0 := fun hz => by
              apply hne; rw [h0, hz]; ring
            rcases hT' _ _ h2ne with ⟨hp0, _⟩ | ⟨_, hq0⟩
            · simp only [Function.update_self] at hp0
              have := h1.1; generalize p a = c at hp0 this
              fin_cases c <;> simp at hp0 this
            · simp only [Function.update_self] at hq0
              have := h1.2; generalize q a = c at hq0 this
              fin_cases c <;> simp at hq0 this
          · rcases hT' p q h0 with ⟨hp0, _⟩ | ⟨_, hq0⟩
            · exact h1.1 (Or.inl hp0)
            · exact h1.2 (Or.inl hq0)
        · exact hne rfl
      -- Decompose `L = L_pre ++ RotAxis.Y.gadget a lparam`!
      have hL_split : ∃ (L_pre : PQC n m) (lparam : Fin m),
          L = L_pre ++ RotAxis.Y.gadget a lparam ∧ L_pre.paramCount lparam = 0 := by
        cases h with
        | zero =>
          refine ⟨[], ⟨0, by omega⟩, ?_, by simp⟩
          simp only [L, ttnSubPQC_zero, a, List.nil_append]
          rfl
        | succ h' =>
          have h2' : 2 ^ (h' + 1) = 2 ^ h' + 2 ^ h' := by ring
          have h2p' : 2 ^ (h' + 2) - 1 = (2 ^ (h' + 1) - 1) + (2 ^ (h' + 1) - 1) + 1 := by
            have := two_pow_sub_one_pos h'
            have : 2 ^ (h' + 2) = 2 ^ (h' + 1) + 2 ^ (h' + 1) := by ring
            omega
          have hpos' : 1 ≤ 2 ^ h' := Nat.one_le_pow _ _ (by norm_num)
          let L1 := ttnSubPQC n m h' 0 0 (by omega) (by omega)
          let R1 := ttnSubPQC n m h' (2 ^ h') (2 ^ (h' + 1) - 1) (by omega) (by omega)
          let x1 : Fin n := ⟨2 ^ h' - 1, by omega⟩
          have hx1a : x1 ≠ a := fun heq => by
            have := congrArg Fin.val heq; dsimp [x1, a] at this; omega
          let lp : Fin m := ⟨2 ^ (h' + 2) - 2, by
            have := two_pow_sub_one_pos (h' + 1); omega⟩
          refine ⟨(L1 ++ R1) ++ [ParameterizedGate.cnot x1 a hx1a], lp, ?_, ?_⟩
          · simp only [L, ttnSubPQC_succ, L1, R1, x1, a, lp, zero_add, List.append_assoc]
          · simp only [L1, R1, PQC.paramCount_append, PQC.paramCount_cons, PQC.paramCount_nil,
              ParameterizedGate.param?_cnot, add_zero, ttnSubPQC_paramCount]
            have hnot1 : ¬(0 ≤ lp.1 ∧ lp.1 < 0 + (2 ^ (h' + 1) - 1)) := by dsimp [lp]; omega
            have hnot2 : ¬(2 ^ (h' + 1) - 1 ≤ lp.1 ∧
                lp.1 < 2 ^ (h' + 1) - 1 + (2 ^ (h' + 1) - 1)) := by dsimp [lp]; omega
            simp only [iff_false_intro hnot1, iff_false_intro hnot2, reduceCtorEq, ↓reduceIte,
              add_zero]
      rcases hL_split with ⟨L_pre, lparam, hL_eq, hLpre_0⟩
      have hd_L : L.DistinctParams := hdl hd_R
      by_cases hjR : 2 ^ (h + 1) - 1 ≤ j.1 ∧ j.1 < 2 ^ (h + 1) - 1 + (2 ^ (h + 1) - 1)
      · rcases (peel_ttnSub_offDiagIZ_derivSq n m h (2 ^ h) (2 ^ (h + 1) - 1) (by omega)
          (by omega) a ha_out_R L j hL0_R hd_R T_off hToff_IZ ρ).1 hjR with ⟨T', hT', heq'⟩
        rw [heq', hL_eq,
          uniformExpect_circuit2CopyExpect_append_rot L_pre .Y a lparam hLpre_0,
          hkill_avg T' hT']
        have hz0 : ∀ θ, circuit2CopyExpect L_pre 0 ρ θ = 0 := fun θ => by
          simp [circuit2CopyExpect_eq]
        rw [uniformExpect_congr hz0, uniformExpect_zero]
      · rcases (peel_ttnSub_offDiagIZ_derivSq n m h (2 ^ h) (2 ^ (h + 1) - 1) (by omega)
          (by omega) a ha_out_R L j hL0_R hd_R T_off hToff_IZ ρ).2 hjR with ⟨T', hT', heq'⟩
        rw [heq', hL_eq]
        by_cases hjl : lparam = j
        · rw [hjl,
            uniformExpect_circuit2CopyDerivSq_append_rot_eq L_pre .Y a j (hjl ▸ hLpre_0)
              (hjl ▸ hL_eq ▸ hd_L),
            hkill_der T' hT']
          have hz0 : ∀ θ, circuit2CopyExpect L_pre 0 ρ θ = 0 := fun θ => by
            simp [circuit2CopyExpect_eq]
          rw [uniformExpect_congr hz0, uniformExpect_zero]
        · rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne L_pre .Y a hjl hLpre_0
              (hL_eq ▸ hd_L),
            hkill_avg T' hT']
          have hz0 : ∀ θ, circuit2CopyDerivSq L_pre j 0 ρ θ = 0 := fun θ => by
            simp [circuit2CopyDerivSq_eq]
          rw [uniformExpect_congr hz0, uniformExpect_zero]
  -- Step 2: peel `ttnPQC (h + 1)` on `pauliDiag wH` and expand via `ttnSubDerivOp_expand`!
  rw [hT_split]
  have hpeel := peel_ttnSub_derivSq_eq n m (h + 1) 0 0 (by simp [n]) (by simp [m]) [] (j := j)
    ⟨Nat.zero_le _, by have := j.2; dsimp [m]; omega⟩ (fun _ _ _ => by simp)
    (by simpa [ttnPQC_eq] using ttnPQC_distinctParams (h + 1)) wH ρ
  simp only [List.nil_append] at hpeel
  rw [ttnPQC_eq, hpeel, uniformExpect_congr fun θ => circuit2CopyExpect_nil_diag _ ρ θ,
    uniformExpect_const]
  -- Decompose `wH` as a 3-term linear combination of `ttnSubRootWeight`s!
  have hwH_sum : wH = fun q => ∑ x : Fin 3,
      (match x with | 0 => k₀ ^ 2 | 1 => k₁ ^ 2 + k₃ ^ 2 | 2 => k₂ ^ 2) *
        ttnSubRootWeight (h + 1) 0 (by simp [n]) x q := by
    funext q; simp only [wH, Fin.sum_univ_three]
  have hder0 : ∀ u : Fin n → Fin 3, ttnTreeDerivCoeffs (h + 1) j 0 u = 0 := by
    intro u; rw [ttnTreeDerivCoeffs_succ]; split_ifs <;> rfl
  have hpeel_p : ∀ p : Fin n → Fin 4,
      ttnSubDerivOp n m (h + 1) 0 0 (by simp [n]) (by simp [m]) j wH p =
        (k₁ ^ 2 + k₃ ^ 2) * ∑ u : Fin n → Fin 3,
          ttnTreeDerivCoeffs (h + 1) j 1 u * (∏ i : Fin n, ttnVecWeight (u i) (p i)) +
        k₂ ^ 2 * ∑ u : Fin n → Fin 3,
          ttnTreeDerivCoeffs (h + 1) j 2 u * (∏ i : Fin n, ttnVecWeight (u i) (p i)) := by
    intro p
    rw [hwH_sum, ttnSubDerivOp_linear (h + 1) 0 0 (by simp [n]) (by simp) j Finset.univ _ _ p,
      Fin.sum_univ_three]
    have hexp := fun x : Fin 3 =>
      ttnSubDerivOp_expand (h + 1) 0 0 (by simp [n]) (by simp) j
        ⟨Nat.zero_le _, by have := j.2; omega⟩ x p
    have hj_eta : (⟨j.1 - 0, by omega⟩ : Fin (2 ^ (h + 1 + 1) - 1)) = j := Fin.ext (by simp)
    have htw : ∀ u : Fin n → Fin 3,
        ttnSubTupleWeight (h + 1) 0 (by simp [n]) u p = ∏ i : Fin n, ttnVecWeight (u i) (p i) := by
      intro u; rw [ttnSubTupleWeight_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : (⟨0 + i.1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      rw [this]
    simp_rw [hexp, hj_eta, htw]
    have hz0 : (∑ u : Fin n → Fin 3,
        ttnTreeDerivCoeffs (h + 1) j 0 u * ∏ i : Fin n, ttnVecWeight (u i) (p i)) = 0 :=
      Finset.sum_eq_zero fun u _ => by rw [hder0, zero_mul]
    rw [hz0, mul_zero, zero_add]
  simp_rw [hpeel_p]
  have hsplit : ∀ p : Fin n → Fin 4,
      ((k₁ ^ 2 + k₃ ^ 2) *
          (∑ u, ttnTreeDerivCoeffs (h + 1) j 1 u * ∏ i, ttnVecWeight (u i) (p i)) +
        k₂ ^ 2 *
          (∑ u, ttnTreeDerivCoeffs (h + 1) j 2 u * ∏ i, ttnVecWeight (u i) (p i))) *
        pauliExpect ρ p ^ 2 =
      (k₁ ^ 2 + k₃ ^ 2) * (∑ u, ttnTreeDerivCoeffs (h + 1) j 1 u *
          ((∏ i, ttnVecWeight (u i) (p i)) * pauliExpect ρ p ^ 2)) +
      k₂ ^ 2 * (∑ u, ttnTreeDerivCoeffs (h + 1) j 2 u *
          ((∏ i, ttnVecWeight (u i) (p i)) * pauliExpect ρ p ^ 2)) := by
    intro p
    rw [add_mul, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun u _ => by ring)
  rw [Finset.sum_congr rfl fun p _ => hsplit p]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [tildeI_TTN_eq, Finset.mul_sum]
  · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [tildeI_TTN_eq, Finset.mul_sum]

/-! ### Part 6: Coefficient Bounds, Disproofs of Literal Theorem 6, and Sharp Repaired Theorem 6 -/

/-- Nonnegativity and vanishing at `u = 0` of `ttnTreeExpectCoeffs` and `ttnTreeDerivCoeffs`. -/
private theorem ttnTreeCoeffs_basic :
    ∀ h : ℕ,
      (∀ x u, 0 ≤ ttnTreeExpectCoeffs h x u) ∧
      (∀ u, ttnTreeExpectCoeffs h 1 u = 0 ∨ u ≠ 0) ∧
      (∀ u, ttnTreeExpectCoeffs h 2 u = 0 ∨ u ≠ 0) ∧
      (∀ pos x u, 0 ≤ ttnTreeDerivCoeffs h pos x u) ∧
      (∀ pos x, ttnTreeDerivCoeffs h pos x 0 = 0) := by
  intro h
  induction h with
  | zero =>
    refine ⟨fun x u => by rw [ttnTreeExpectCoeffs_zero]; split_ifs <;> norm_num,
      fun u => by
        by_cases hu : u = 0
        · left; subst hu; simp [ttnTreeExpectCoeffs_zero]
        · exact Or.inr hu,
      fun u => by
        by_cases hu : u = 0
        · left; subst hu; simp [ttnTreeExpectCoeffs_zero]
        · exact Or.inr hu,
      fun pos x u => by rw [ttnTreeDerivCoeffs_zero]; split_ifs <;> norm_num,
      fun pos x => by simp [ttnTreeDerivCoeffs_zero]⟩
  | succ h ih =>
    rcases ih with ⟨he_nn, he1_0, he2_0, hd_nn, hd_0⟩
    have hsplit0 : (splitHalfEquiv h (0 : Fin (2 ^ (h + 1)) → Fin 3)) = (0, 0) := by
      apply Prod.ext <;> funext i <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x u; rw [ttnTreeExpectCoeffs_succ]
      fin_cases x
      · exact mul_nonneg (he_nn 0 _) (he_nn 0 _)
      · exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (he_nn 0 _) (he_nn 1 _)))
          (he_nn 1 _)
      · exact mul_nonneg (he_nn 1 _) (he_nn 2 _)
    · intro u; by_cases hu : u = 0
      · left; subst hu; rw [ttnTreeExpectCoeffs_succ]; rw [hsplit0]
        rcases he1_0 0 with h0 | hne
        · simp [h0]
        · exact absurd rfl hne
      · exact Or.inr hu
    · intro u; by_cases hu : u = 0
      · left; subst hu; rw [ttnTreeExpectCoeffs_succ]; rw [hsplit0]
        rcases he2_0 0 with h0 | hne
        · simp [h0]
        · exact absurd rfl hne
      · exact Or.inr hu
    · intro pos x u; rw [ttnTreeDerivCoeffs_succ]
      split_ifs
      · fin_cases x
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (by norm_num) (hd_nn _ 1 _)) (he_nn 1 _)
        · exact mul_nonneg (hd_nn _ 1 _) (he_nn 2 _)
      · fin_cases x
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (he_nn 0 _) (he_nn 1 _)))
            (hd_nn _ 1 _)
        · exact mul_nonneg (he_nn 1 _) (hd_nn _ 2 _)
      · fin_cases x
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (he_nn 0 _) (he_nn 1 _)))
            (he_nn 1 _)
        · exact le_rfl
    · intro pos x; rw [ttnTreeDerivCoeffs_succ]; rw [hsplit0]
      split_ifs
      · fin_cases x <;> simp [hd_0]
      · fin_cases x <;> simp [hd_0]
      · fin_cases x
        · rfl
        · rcases he1_0 0 with h0 | hne
          · simp [h0]
          · exact absurd rfl hne
        · rfl

/-- Upper bounds on the TTN coefficients: `ttnTreeExpectCoeffs h 0 u ≤ 1`,
`ttnTreeExpectCoeffs h 1 u ≤ 2⁻¹ ^ h`, and at the leftmost leaf `pos = 0`,
`ttnTreeDerivCoeffs h ⟨0, _⟩ 1 u ≤ 2⁻¹ ^ (h * (h + 1) / 2)`. -/
private theorem ttnTreeCoeffs_upper :
    ∀ h : ℕ,
      (∀ u, ttnTreeExpectCoeffs h 0 u ≤ 1) ∧
      (∀ u, ttnTreeExpectCoeffs h 1 u ≤ (2 : ℝ)⁻¹ ^ h) ∧
      (∀ u, ttnTreeDerivCoeffs h ⟨0, two_pow_sub_one_pos h⟩ 1 u ≤
        (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2)) := by
  intro h
  induction h with
  | zero =>
    refine ⟨fun u => by rw [ttnTreeExpectCoeffs_zero]; split_ifs <;> norm_num,
      fun u => by rw [ttnTreeExpectCoeffs_zero]; split_ifs <;> norm_num,
      fun u => by rw [ttnTreeDerivCoeffs_zero]; split_ifs <;> norm_num⟩
  | succ h ih =>
    rcases ih with ⟨h0le, h1le, hdle⟩
    rcases ttnTreeCoeffs_basic h with ⟨he_nn, he1_0, _, hd_nn, _⟩
    -- Notice `ttnTreeExpectCoeffs h 0 u` is supported ONLY on `u = 0`, whereas
    -- `ttnTreeExpectCoeffs h 1 u` vanishes at `u = 0`! So their sum is `≤ 1`!
    have h0_supp : ∀ (k : ℕ) (u : Fin (2 ^ k) → Fin 3), u ≠ 0 → ttnTreeExpectCoeffs k 0 u = 0 := by
      intro k
      induction k with
      | zero =>
        intro u hu
        have hne : u 0 ≠ 0 := fun h0 => hu (funext fun i => by
          have : i = 0 := Fin.ext (by omega); subst this; exact h0)
        simp [ttnTreeExpectCoeffs_zero, hne]
      | succ k ihk =>
        intro u hu
        rw [ttnTreeExpectCoeffs_succ]; dsimp only
        by_cases hL : (splitHalfEquiv k u).1 = 0
        · have hR : (splitHalfEquiv k u).2 ≠ 0 := by
            intro hR; apply hu
            have hinv := (splitHalfEquiv k).symm_apply_apply u
            have hpair : splitHalfEquiv k u = (0, 0) := Prod.ext hL hR
            rw [← hinv, hpair]; funext i; simp
          rw [ihk _ hR, mul_zero]
        · rw [ihk _ hL, zero_mul]
    have hsum_le1 : ∀ u, ttnTreeExpectCoeffs h 0 u + ttnTreeExpectCoeffs h 1 u ≤ 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        rcases he1_0 0 with h10 | hne
        · rw [h10, add_zero]; exact h0le 0
        · exact absurd rfl hne
      · rw [h0_supp h u hu, zero_add]
        exact (h1le u).trans (pow_le_one₀ (by positivity) (by norm_num))
    refine ⟨?_, ?_, ?_⟩
    · intro u; rw [ttnTreeExpectCoeffs_succ]
      calc ttnTreeExpectCoeffs h 0 _ * ttnTreeExpectCoeffs h 0 _
          ≤ 1 * 1 := mul_le_mul (h0le _) (h0le _) (he_nn 0 _) (by norm_num)
        _ = 1 := one_mul 1
    · intro u; rw [ttnTreeExpectCoeffs_succ]
      calc (1 / 2 : ℝ) * (ttnTreeExpectCoeffs h 0 _ + ttnTreeExpectCoeffs h 1 _) *
            ttnTreeExpectCoeffs h 1 _
          ≤ (1 / 2 : ℝ) * 1 * (2 : ℝ)⁻¹ ^ h := by
            refine mul_le_mul ?_ (h1le _) (he_nn 1 _) (by positivity)
            exact mul_le_mul_of_nonneg_left (hsum_le1 _) (by norm_num)
        _ = (2 : ℝ)⁻¹ ^ (h + 1) := by rw [pow_succ']; ring
    · intro u; rw [ttnTreeDerivCoeffs_succ]
      have hL : (0 : ℕ) < 2 ^ (h + 1) - 1 := two_pow_sub_one_pos h
      simp only [iff_true_intro hL, ↓reduceDIte]
      have htri : (h + 1) * (h + 1 + 1) / 2 = h * (h + 1) / 2 + h + 1 := by
        have h2d : 2 ∣ h * (h + 1) := Nat.even_mul_succ_self h |>.two_dvd
        rcases h2d with ⟨k, hk⟩
        have h1 : (h + 1) * (h + 1 + 1) = 2 * (k + h + 1) := by nlinarith
        omega
      conv_rhs => rw [htri, pow_add, pow_add, pow_one]
      calc (1 / 2 : ℝ) * ttnTreeDerivCoeffs h ⟨0, two_pow_sub_one_pos h⟩ 1 _ *
            ttnTreeExpectCoeffs h 1 _
          ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) * (2 : ℝ)⁻¹ ^ h := by
            refine mul_le_mul ?_ (h1le _) (he_nn 1 _) (by positivity)
            exact mul_le_mul_of_nonneg_left (hdle _) (by norm_num)
        _ = (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) * (2 : ℝ)⁻¹ ^ h * (2 : ℝ)⁻¹ := by ring

/-- **Disproof 1 of Literal Theorem 6 (`main.tex:627`)**:
For every depth `d ≥ 1` (`n = 2^d` qubits), at the root `R_Y` parameter `j = 2^(d+1) - 2`
and observable `H = Y` on the root wire (`k₀ = k₁ = k₃ = 0, k₂ = 1`), the gradient variance
is identically `0` for every density matrix `ρ`, whereas for every tuple `w : Fin (2^d) → Fin 3`
and every `c > 0`, there exists a valid density matrix `ρ` with `c * tildeI_TTN ρ w > 0`.
Hence the literal `k₂² / n² · tildeI(w)` lower bound of Eq. (19) fails for every `w`! -/
theorem ttn_literal_lower_bound_false_pauliY (d : ℕ) (hd : 1 ≤ d) (c : ℝ) (hc : 0 < c) :
    ¬∃ w : Fin (2 ^ d) → Fin 3,
      ∀ ρ : Matrix (Fin (2 ^ d) → Bool) (Fin (2 ^ d) → Bool) ℂ, IsDensityMatrix ρ →
        uniformVariance (2 ^ (d + 1) - 1)
          (fun θ => partialDeriv
            (fun φ => realCostExpectation ρ
              (singleQubitObs ⟨2 ^ d - 1, by
                have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩ 0 0 1 0)
              ((ttnPQC d).unitary φ : Matrix _ _ ℂ))
            ⟨2 ^ (d + 1) - 2, by have := two_pow_sub_one_pos d; omega⟩ θ) ≥
          c * tildeI_TTN ρ w := by
  rintro ⟨w, hw⟩
  rcases tildeI_TTN_pos_exists w with ⟨ρ, hρ, hpos⟩
  have hge := hw ρ hρ
  rw [ttn_variance_eq_sum_tildeI d hd _ ρ 0 0 1 0] at hge
  obtain ⟨h, rfl⟩ : ∃ h, d = h + 1 := ⟨d - 1, by omega⟩
  have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
    have := two_pow_sub_one_pos h
    have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
    omega
  have ha2_zero : ∀ u : Fin (2 ^ (h + 1)) → Fin 3,
      ttnTreeDerivCoeffs (h + 1)
        ⟨2 ^ (h + 2) - 2, by have := two_pow_sub_one_pos (h + 1); omega⟩ 2 u = 0 := by
    intro u; rw [ttnTreeDerivCoeffs_succ]
    have hnotL : ¬(2 ^ (h + 2) - 2 < 2 ^ (h + 1) - 1) := by
      have := two_pow_sub_one_pos h; omega
    have hnotR : ¬(2 ^ (h + 2) - 2 < 2 ^ (h + 2) - 2) := lt_irrefl _
    simp only [iff_false_intro hnotL, iff_false_intro hnotR, ↓reduceDIte]
  have hsum0 : (∑ u : Fin (2 ^ (h + 1)) → Fin 3,
      ttnTreeDerivCoeffs (h + 1)
        ⟨2 ^ (h + 2) - 2, by have := two_pow_sub_one_pos (h + 1); omega⟩ 2 u *
        tildeI_TTN ρ u) = 0 :=
    Finset.sum_eq_zero fun u _ => by rw [ha2_zero u, zero_mul]
  rw [hsum0] at hge
  simp only [sq, mul_zero, zero_mul, add_zero] at hge
  linarith [mul_pos hc hpos]

/-- **Disproof 2 of Literal Theorem 6 (`main.tex:627, 1072`)**:
At depth `d = 4` (`n = 16` qubits), leftmost leaf parameter `θ₀` (`j = 0`), and observable
`H = X` on the root wire (`k₁ = 1, k₀ = k₂ = k₃ = 0`), every basis tuple `u : Fin 16 → Fin 3`
has exact coefficient `a₁(4, 0, u) ≤ 2⁻¹⁰ = 1 / 1024 < 1 / 256 = 1 / 16²`, because the exact
number of `v₂` contractions is `d(d+1)/2 = 10` rather than `2d - 1 = 7`. Testing on the valid
density matrix `ρ = pauliState 16 (ttnRep ∘ u)` (or `I / 2¹⁶` when `u = 0`) refutes the literal
`1 / n²` bound for every `u : Fin 16 → Fin 3`! -/
theorem ttn_literal_lower_bound_false_n16 :
    ¬∃ u : Fin (2 ^ 4) → Fin 3,
      ∀ ρ : Matrix (Fin (2 ^ 4) → Bool) (Fin (2 ^ 4) → Bool) ℂ, IsDensityMatrix ρ →
        uniformVariance (2 ^ (4 + 1) - 1)
          (fun θ => partialDeriv
            (fun φ => realCostExpectation ρ
              (singleQubitObs ⟨2 ^ 4 - 1, by norm_num⟩ 0 1 0 0)
              ((ttnPQC 4).unitary φ : Matrix _ _ ℂ))
            ⟨0, by norm_num⟩ θ) ≥
          (1 / ((2 ^ 4 : ℝ) ^ 2)) * tildeI_TTN ρ u := by
  rintro ⟨u, hu⟩
  by_cases hu0 : u = 0
  · subst hu0
    have hge := hu (pauliState (2 ^ 4) 0) (pauliState_isDensityMatrix (2 ^ 4) 0)
    rw [ttn_variance_eq_sum_tildeI 4 (by norm_num) ⟨0, by norm_num⟩ _ 0 1 0 0] at hge
    have hvar0 : (∑ v : Fin (2 ^ 4) → Fin 3,
        ttnTreeDerivCoeffs 4 ⟨0, by norm_num⟩ 1 v * tildeI_TTN (pauliState (2 ^ 4) 0) v) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv0 : v = 0
      · subst hv0; rw [(ttnTreeCoeffs_basic 4).2.2.2.2 ⟨0, by norm_num⟩ 1, zero_mul]
      · have ht0 : tildeI_TTN (pauliState (2 ^ 4) 0) v = 0 := by
          rw [tildeI_TTN_eq]
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [pauliExpect_pauliState]
          by_cases hq0 : q = 0
          · subst hq0
            have hex : ∃ i : Fin (2 ^ 4), v i ≠ 0 := by
              by_contra hall; push Not at hall; exact hv0 (funext hall)
            rcases hex with ⟨i, hi⟩
            have hprod0 : (∏ k : Fin (2 ^ 4), ttnVecWeight (v k) (0 : Fin 4)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by
                generalize v i = a at hi; fin_cases a <;> simp at hi ⊢)
            simp only [Pi.zero_apply]
            rw [hprod0, zero_mul]
          · simp [hq0]
        rw [ht0, mul_zero]
    have hI0 : tildeI_TTN (pauliState (2 ^ 4) 0) 0 = 1 := by
      rw [tildeI_TTN_eq]
      rw [Finset.sum_eq_single (0 : Fin (2 ^ 4) → Fin 4)]
      · simp [pauliExpect_pauliState]
      · intro q _ hq0; simp [pauliExpect_pauliState, hq0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hvar0, hI0] at hge
    norm_num at hge
  · let ρ := pauliState (2 ^ 4) (fun i => ttnRep (u i))
    have hge := hu ρ (pauliState_isDensityMatrix (2 ^ 4) _)
    rw [ttn_variance_eq_sum_tildeI 4 (by norm_num) ⟨0, by norm_num⟩ ρ 0 1 0 0] at hge
    have hsum_eq : (∑ v : Fin (2 ^ 4) → Fin 3,
        ttnTreeDerivCoeffs 4 ⟨0, by norm_num⟩ 1 v * tildeI_TTN ρ v) =
        ttnTreeDerivCoeffs 4 ⟨0, by norm_num⟩ 1 u * tildeI_TTN ρ u := by
      rw [Finset.sum_eq_single u]
      · intro v _ hvu
        by_cases hv0 : v = 0
        · subst hv0; rw [(ttnTreeCoeffs_basic 4).2.2.2.2 ⟨0, by norm_num⟩ 1, zero_mul]
        · rw [tildeI_TTN_pauliState u hu0 v hv0]
          simp only [iff_false_intro hvu, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq] at hge
    have hIpos : 0 < tildeI_TTN ρ u := by
      rw [tildeI_TTN_pauliState u hu0 u hu0]
      simp only [↓reduceIte]
      exact Finset.prod_pos fun i _ => by split_ifs <;> norm_num
    have hup := (ttnTreeCoeffs_upper 4).2.2 u
    have hlt : (2 : ℝ)⁻¹ ^ (4 * (4 + 1) / 2) < 1 / ((2 ^ 4 : ℝ) ^ 2) := by norm_num
    have hcoef : ttnTreeDerivCoeffs 4 ⟨0, by norm_num⟩ 1 u < 1 / ((2 ^ 4 : ℝ) ^ 2) :=
      lt_of_le_of_lt hup hlt
    nlinarith

/-- Lower bounds achieving the sharp TTN expansion coefficients:
- `ttnTreeExpectCoeffs h 0 0 = 1`;
- `∃ u ≠ 0, 2⁻¹ ^ h ≤ ttnTreeExpectCoeffs h 1 u`;
- for every `pos`, `∃ u ≠ 0, 2⁻¹ ^ (h * (h + 1) / 2) ≤ ttnTreeDerivCoeffs h pos 1 u`. -/
private theorem ttnTreeCoeffs_lower :
    ∀ h : ℕ,
      ttnTreeExpectCoeffs h 0 0 = 1 ∧
      (∃ u : Fin (2 ^ h) → Fin 3, u ≠ 0 ∧ (2 : ℝ)⁻¹ ^ h ≤ ttnTreeExpectCoeffs h 1 u) ∧
      (∀ pos : Fin (2 ^ (h + 1) - 1),
        ∃ u : Fin (2 ^ h) → Fin 3, u ≠ 0 ∧
          (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) ≤ ttnTreeDerivCoeffs h pos 1 u) := by
  intro h
  induction h with
  | zero =>
    refine ⟨by simp [ttnTreeExpectCoeffs_zero],
      ⟨fun _ => 1, fun h0 => by have := congrFun h0 0; exact absurd this (by decide),
        by simp [ttnTreeExpectCoeffs_zero]⟩,
      fun pos => ⟨fun _ => 1, fun h0 => by have := congrFun h0 0; exact absurd this (by decide),
        by simp [ttnTreeDerivCoeffs_zero]⟩⟩
  | succ h ih =>
    rcases ih with ⟨h00, ⟨u1, hu1_ne, hu1_ge⟩, hpos_ex⟩
    have hsplit0 : (splitHalfEquiv h (0 : Fin (2 ^ (h + 1)) → Fin 3)) = (0, 0) := by
      apply Prod.ext <;> funext i <;> rfl
    have hjoin_neR : ∀ (uL uR : Fin (2 ^ h) → Fin 3), uR ≠ 0 →
        (splitHalfEquiv h).symm (uL, uR) ≠ 0 := by
      intro uL uR huR h0; apply huR
      have := congrArg (fun u => (splitHalfEquiv h u).2) h0
      simpa [hsplit0] using this
    have hjoin_neL : ∀ (uL uR : Fin (2 ^ h) → Fin 3), uL ≠ 0 →
        (splitHalfEquiv h).symm (uL, uR) ≠ 0 := by
      intro uL uR huL h0; apply huL
      have := congrArg (fun u => (splitHalfEquiv h u).1) h0
      simpa [hsplit0] using this
    have htri : (h + 1) * (h + 1 + 1) / 2 = h * (h + 1) / 2 + h + 1 := by
      have h2d : 2 ∣ h * (h + 1) := Nat.even_mul_succ_self h |>.two_dvd
      rcases h2d with ⟨k, hk⟩
      have h1 : (h + 1) * (h + 1 + 1) = 2 * (k + h + 1) := by nlinarith
      omega
    have he_nn := (ttnTreeCoeffs_basic h).1
    refine ⟨?_, ?_, ?_⟩
    · rw [ttnTreeExpectCoeffs_succ, hsplit0]; dsimp only; rw [h00, mul_one]
    · refine ⟨(splitHalfEquiv h).symm (0, u1), hjoin_neR 0 u1 hu1_ne, ?_⟩
      rw [ttnTreeExpectCoeffs_succ]
      simp only [(splitHalfEquiv h).apply_symm_apply, h00]
      have h1nn := he_nn 1 0
      rw [pow_succ']
      calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ h
          = (1 / 2 : ℝ) * 1 * (2 : ℝ)⁻¹ ^ h := by ring
        _ ≤ (1 / 2 : ℝ) * (1 + ttnTreeExpectCoeffs h 1 0) * ttnTreeExpectCoeffs h 1 u1 := by
            refine mul_le_mul ?_ hu1_ge (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    · intro pos
      have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
        have := two_pow_sub_one_pos h
        have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
        omega
      by_cases hL : pos.1 < 2 ^ (h + 1) - 1
      · rcases hpos_ex ⟨pos.1, hL⟩ with ⟨uL, huL_ne, huL_ge⟩
        refine ⟨(splitHalfEquiv h).symm (uL, u1), hjoin_neL uL u1 huL_ne, ?_⟩
        rw [ttnTreeDerivCoeffs_succ]
        simp only [iff_true_intro hL, ↓reduceDIte, (splitHalfEquiv h).apply_symm_apply]
        rw [htri, pow_add, pow_add, pow_one]
        calc (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) * (2 : ℝ)⁻¹ ^ h * (2 : ℝ)⁻¹
            = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) * (2 : ℝ)⁻¹ ^ h := by ring
          _ ≤ (1 / 2 : ℝ) * ttnTreeDerivCoeffs h ⟨pos.1, hL⟩ 1 uL *
                ttnTreeExpectCoeffs h 1 u1 := by
              refine mul_le_mul ?_ hu1_ge (by positivity)
                (mul_nonneg (by norm_num) ((ttnTreeCoeffs_basic h).2.2.2.1 _ _ _))
              exact mul_le_mul_of_nonneg_left huL_ge (by norm_num)
      · by_cases hR : pos.1 < 2 ^ (h + 2) - 2
        · rcases hpos_ex ⟨pos.1 - (2 ^ (h + 1) - 1), by omega⟩ with ⟨uR, huR_ne, huR_ge⟩
          refine ⟨(splitHalfEquiv h).symm (0, uR), hjoin_neR 0 uR huR_ne, ?_⟩
          rw [ttnTreeDerivCoeffs_succ]
          simp only [iff_false_intro hL, iff_true_intro hR, ↓reduceDIte,
            (splitHalfEquiv h).apply_symm_apply, h00]
          have h1nn := he_nn 1 0
          rw [htri, pow_add, pow_add, pow_one]
          calc (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) * (2 : ℝ)⁻¹ ^ h * (2 : ℝ)⁻¹
              ≤ (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) * 1 * (2 : ℝ)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left
                  (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
            _ = (1 / 2 : ℝ) * 1 * (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) := by ring
            _ ≤ (1 / 2 : ℝ) * (1 + ttnTreeExpectCoeffs h 1 0) *
                  ttnTreeDerivCoeffs h ⟨pos.1 - (2 ^ (h + 1) - 1), by omega⟩ 1 uR := by
                refine mul_le_mul ?_ huR_ge (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        · refine ⟨(splitHalfEquiv h).symm (0, u1), hjoin_neR 0 u1 hu1_ne, ?_⟩
          rw [ttnTreeDerivCoeffs_succ]
          simp only [iff_false_intro hL, iff_false_intro hR, ↓reduceDIte,
            (splitHalfEquiv h).apply_symm_apply, h00]
          have h1nn := he_nn 1 0
          rw [htri, pow_add, pow_add, pow_one]
          calc (2 : ℝ)⁻¹ ^ (h * (h + 1) / 2) * (2 : ℝ)⁻¹ ^ h * (2 : ℝ)⁻¹
              ≤ 1 * (2 : ℝ)⁻¹ ^ h * (2 : ℝ)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right
                  (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
            _ = (1 / 2 : ℝ) * 1 * (2 : ℝ)⁻¹ ^ h := by ring
            _ ≤ (1 / 2 : ℝ) * (1 + ttnTreeExpectCoeffs h 1 0) * ttnTreeExpectCoeffs h 1 u1 := by
                refine mul_le_mul ?_ hu1_ge (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

/-- **Sharp Repaired Theorem 6 (Tree Tensor Network Lower Bound, `main.tex:620-631`)**:
For every depth `d ≥ 1` (`n = 2^d` qubits) and every parameter `j : Fin (2^(d+1) - 1)` of
`ttnPQC d`, there exists an explicit non-trivial basis tuple `u : Fin (2^d) → Fin 3` (`u ≠ 0`)
such that for EVERY state `ρ` and EVERY 1-qubit Hermitian observable
`H = k₀ I + k₁ X + k₂ Y + k₃ Z` on the root wire `2^d - 1`:
`Var(∂_j ⟨H⟩) ≥ ((k₁² + k₃²) / 2 ^ (d * (d + 1) / 2)) * tildeI_TTN ρ u`.
(See `ttn_variance_lower_bound_small_depth` for the `1 / n²` rate when `1 ≤ d ≤ 3`.) -/
theorem ttn_variance_lower_bound_repaired (d : ℕ) (hd : 1 ≤ d) (j : Fin (2 ^ (d + 1) - 1)) :
    ∃ u : Fin (2 ^ d) → Fin 3, u ≠ 0 ∧
      ∀ (ρ : Matrix (Fin (2 ^ d) → Bool) (Fin (2 ^ d) → Bool) ℂ) (k₀ k₁ k₂ k₃ : ℝ),
        uniformVariance (2 ^ (d + 1) - 1)
          (fun θ => partialDeriv
            (fun φ => realCostExpectation ρ
              (singleQubitObs ⟨2 ^ d - 1, by
                have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩ k₀ k₁ k₂ k₃)
              ((ttnPQC d).unitary φ : Matrix _ _ ℂ)) j θ) ≥
          ((k₁ ^ 2 + k₃ ^ 2) / (2 : ℝ) ^ (d * (d + 1) / 2)) * tildeI_TTN ρ u := by
  rcases (ttnTreeCoeffs_lower d).2.2 j with ⟨u, hu_ne, hu_ge⟩
  refine ⟨u, hu_ne, fun ρ k₀ k₁ k₂ k₃ => ?_⟩
  rw [ttn_variance_eq_sum_tildeI d hd j ρ k₀ k₁ k₂ k₃]
  have hd_nn := (ttnTreeCoeffs_basic d).2.2.2.1
  have hterm1 :
      ttnTreeDerivCoeffs d j 1 u * tildeI_TTN ρ u ≤
        ∑ v : Fin (2 ^ d) → Fin 3, ttnTreeDerivCoeffs d j 1 v * tildeI_TTN ρ v :=
    Finset.single_le_sum (fun v _ => mul_nonneg (hd_nn j 1 v) (tildeI_TTN_nonneg ρ v))
      (Finset.mem_univ u)
  have hterm2 :
      0 ≤ k₂ ^ 2 * ∑ v : Fin (2 ^ d) → Fin 3, ttnTreeDerivCoeffs d j 2 v * tildeI_TTN ρ v :=
    mul_nonneg (sq_nonneg k₂)
      (Finset.sum_nonneg fun v _ => mul_nonneg (hd_nn j 2 v) (tildeI_TTN_nonneg ρ v))
  have hpow : ((k₁ ^ 2 + k₃ ^ 2) / (2 : ℝ) ^ (d * (d + 1) / 2)) * tildeI_TTN ρ u =
      (k₁ ^ 2 + k₃ ^ 2) * ((2 : ℝ)⁻¹ ^ (d * (d + 1) / 2) * tildeI_TTN ρ u) := by
    rw [inv_pow, div_eq_mul_inv]; ring
  rw [ge_iff_le, hpow]
  have hmid : (2 : ℝ)⁻¹ ^ (d * (d + 1) / 2) * tildeI_TTN ρ u ≤
      ∑ v : Fin (2 ^ d) → Fin 3, ttnTreeDerivCoeffs d j 1 v * tildeI_TTN ρ v :=
    (mul_le_mul_of_nonneg_right hu_ge (tildeI_TTN_nonneg ρ u)).trans hterm1
  linarith [mul_le_mul_of_nonneg_left hmid (add_nonneg (sq_nonneg k₁) (sq_nonneg k₃))]

/-- For `d ∈ {1, 2, 3}` (`n ∈ {2, 4, 8}`), the sharp bound `2^{-d(d+1)/2}` satisfies
`2^{-d(d+1)/2} ≥ 1 / n²`, recovering the paper's `1 / n²` rate on `k₁² + k₃²`. -/
theorem ttn_variance_lower_bound_small_depth (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (j : Fin (2 ^ (d + 1) - 1)) :
    ∃ u : Fin (2 ^ d) → Fin 3, u ≠ 0 ∧
      ∀ (ρ : Matrix (Fin (2 ^ d) → Bool) (Fin (2 ^ d) → Bool) ℂ) (k₀ k₁ k₂ k₃ : ℝ),
        uniformVariance (2 ^ (d + 1) - 1)
          (fun θ => partialDeriv
            (fun φ => realCostExpectation ρ
              (singleQubitObs ⟨2 ^ d - 1, by
                have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩ k₀ k₁ k₂ k₃)
              ((ttnPQC d).unitary φ : Matrix _ _ ℂ)) j θ) ≥
          ((k₁ ^ 2 + k₃ ^ 2) / ((2 ^ d : ℝ) ^ 2)) * tildeI_TTN ρ u := by
  rcases ttn_variance_lower_bound_repaired d hd1 j with ⟨u, hu_ne, hbd⟩
  refine ⟨u, hu_ne, fun ρ k₀ k₁ k₂ k₃ => ?_⟩
  have h1 := hbd ρ k₀ k₁ k₂ k₃
  have hexp : d * (d + 1) / 2 ≤ 2 * d := by interval_cases d <;> norm_num
  have hpow : (2 : ℝ) ^ (d * (d + 1) / 2) ≤ (2 ^ d : ℝ) ^ 2 := by
    rw [← pow_mul, mul_comm d 2]
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hdiv : (k₁ ^ 2 + k₃ ^ 2) / ((2 ^ d : ℝ) ^ 2) ≤
      (k₁ ^ 2 + k₃ ^ 2) / (2 : ℝ) ^ (d * (d + 1) / 2) :=
    div_le_div_of_nonneg_left (add_nonneg (sq_nonneg k₁) (sq_nonneg k₃)) (by positivity) hpow
  exact (mul_le_mul_of_nonneg_right hdiv (tildeI_TTN_nonneg ρ u)).trans h1

end Papers.arxiv_2102_01828

end
