module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Gheorghiu, Michele Mosca, Priyanka
   Mukhopadhyay, "T-count and T-depth of any multi-qubit unitary", arXiv:2110.10292,
   https://arxiv.org/abs/2110.10292, DOI: https://doi.org/10.1038/s41534-022-00651-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2110_10292.Clifford
public import Papers.arxiv_2110_10292.Pauli

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clifford Amplitude Uniformity (Fact 2.1) and the Clifford Normalizer Theorem

This module proves two structural theorems about the $n$-qubit Clifford group $\mathcal{C}_n$
from Gheorghiu, Mosca, and Mukhopadhyay, *"T-count and T-depth of any multi-qubit unitary"*
(`arXiv:2110.10292`):

* **Fact 2.1** (`\label{fact:cliffCoeff}`, `main.tex` L333–336) and Equation (`\label{eqn:Mr2}`,
  `main.tex` L361–364): all nonzero Pauli coefficients of $C \in \mathcal{C}_n$ share a common
  modulus $r = 1 / \sqrt{M} \ge 1 / 2^n$.
* **Clifford normalizer theorem**: $Q \in \mathcal{U}_n$ lies in $U(1) \cdot \mathcal{C}_n$ if and
  only if $Q$ normalizes $\pm \mathcal{P}_n$ under conjugation.

## Main definitions

* `Papers.arxiv_2110_10292.pauliSupport`: finite set of Paulis with nonzero expansion coefficient.

## Main results

* `Papers.arxiv_2110_10292.fact_cliffCoeff`: Fact 2.1.
* `Papers.arxiv_2110_10292.clifford_pauliCoeff_norm_eq_inv_sqrt`: Equation.
* `Papers.arxiv_2110_10292.mem_u1_mul_cliffordGroup_iff_normalizes_pauli`: exact characterization
  of $U(1) \cdot \mathcal{C}_n$ as the unitary normalizer of $\pm \mathcal{P}_n$.
-/

public section

namespace Papers.arxiv_2110_10292

open Matrix Finset Cslib.Quantum

/-! ### Fact 2.1: Equal-modulus Pauli coefficients of Cliffords -/

private def sympBilin (n : ℕ) :
    LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2 × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2)
    (fun u v ↦ ∑ k : Fin n, ((u k).1 * (v k).2 + (u k).2 * (v k).1))
    (fun u v w ↦ by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun c u v ↦ by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun u v w ↦ by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun c u v ↦ by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma sympBilin_apply_pauliSympVec {n : ℕ} (p q : PauliLabel n) :
    sympBilin n (pauliSympVec p) (pauliSympVec q) = pauliSympInner p q := by
  rw [pauliSympInner_eq_sum]
  simp only [sympBilin, LinearMap.mk₂_apply, pauliSympVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ (SinglePauli.sympInner_eq_pairing (p k) (q k)).symm

private lemma sympBilin_nondegenerate (n : ℕ) : (sympBilin n).Nondegenerate := by
  have hleft : ∀ u : Fin n → ZMod 2 × ZMod 2, (∀ v, sympBilin n u v = 0) → u = 0 := by
    intro u hu
    funext k₀
    have h1 := hu (Pi.single k₀ (0, 1))
    have h2 := hu (Pi.single k₀ (1, 0))
    simp only [sympBilin, LinearMap.mk₂_apply] at h1 h2
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [Pi.single_eq_of_ne hne])
      (fun h ↦ (h (mem_univ k₀)).elim)] at h1 h2
    simp only [Pi.single_eq_same, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  refine ⟨hleft, fun v hv ↦ hleft v fun u ↦ ?_⟩
  have hcomm : sympBilin n u v = sympBilin n v u := by
    simp only [sympBilin, LinearMap.mk₂_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hcomm]
  exact hv u

/-- Fact 2.1 (`\label{fact:cliffCoeff}`, `main.tex` L333–336): in the Pauli-basis expansion
$C = \sum_{P \in \mathcal{P}_n} r_P P$ of any Clifford $C \in \mathcal{C}_n$, all nonzero
coefficients have equal modulus: if $r_P \neq 0$ and $r_{P'} \neq 0$, then $|r_P| = |r_{P'}|$. -/
theorem fact_cliffCoeff {n : ℕ} {C : Gate n} (hC : C ∈ cliffordGroup n)
    {P₁ P₂ : PauliLabel n}
    (h₁ : pauliCoeff C.val P₁ ≠ 0) (h₂ : pauliCoeff C.val P₂ ≠ 0) :
    ‖pauliCoeff C.val P₁‖ = ‖pauliCoeff C.val P₂‖ := by
  classical
  choose sgnB φ hφ using fun Q : PauliLabel n ↦ clifford_conj_pauli hC Q
  let sgn : PauliLabel n → ℂ := fun Q ↦ if sgnB Q then (-1 : ℂ) else 1
  have hsgn_norm : ∀ Q, ‖sgn Q‖ = 1 := fun Q ↦ by dsimp only [sgn]; cases sgnB Q <;> simp
  have hC1 : C.valᴴ * C.val = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2
  have hC_mul : ∀ Q : PauliLabel n,
      C.val * pauliMat Q = sgn Q • (pauliMat (φ Q) * C.val) := fun Q ↦ by
    have h1 := hφ Q
    have h2 := congrArg (fun M ↦ M * C.val) h1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hC1, Matrix.mul_one, Matrix.smul_mul] at h2
    exact h2
  -- Step 1: Shift invariance |r_{R · Q · φ(Q)}| = |r_R|
  have hshift : ∀ R Q : PauliLabel n,
      ‖pauliCoeff C.val (pauliMul R (pauliMul Q (φ Q)))‖ = ‖pauliCoeff C.val R‖ := by
    intro R Q
    set T := pauliMul R Q
    have hQT : pauliMul Q T = R := by
      rw [show T = pauliMul R Q from rfl, pauliMul_comm R Q, ← pauliMul_assoc, pauliMul_self,
        pauliMul_id_left]
    have hcomm : pauliMulPhase Q T = pauliMulPhase R Q := by
      have h1 : pauliMat Q * pauliMat T = pauliMulPhase Q T • pauliMat R := by
        rw [pauliMat_mul, hQT]
      have h3 : pauliMat R * pauliMat Q = pauliMulPhase R Q • pauliMat T := pauliMat_mul R Q
      have h4 : (pauliMat R * pauliMat Q * pauliMat T).trace =
          pauliMulPhase R Q * (2 ^ n : ℂ) := by
        rw [h3, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_pauliMat_mul]
        simp
      have h5 : (pauliMat R * (pauliMat Q * pauliMat T)).trace =
          pauliMulPhase Q T * (2 ^ n : ℂ) := by
        rw [h1, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_pauliMat_mul]
        simp
      rw [Matrix.mul_assoc] at h4
      rw [h4] at h5
      exact mul_right_cancel₀ (pow_ne_zero n (by norm_num)) h5.symm
    have hlhs : pauliCoeff (C.val * pauliMat Q) T =
        pauliCoeff C.val R * pauliMulPhase R Q := by
      rw [pauliCoeff_eq_trace_div, Matrix.mul_assoc, pauliMat_mul, Matrix.mul_smul, trace_smul,
        smul_eq_mul, mul_div_assoc, hQT, ← pauliCoeff_eq_trace_div, hcomm, mul_comm]
    have hrhs : pauliCoeff (sgn Q • (pauliMat (φ Q) * C.val)) T =
        sgn Q * pauliMulPhase T (φ Q) * pauliCoeff C.val (pauliMul T (φ Q)) := by
      rw [pauliCoeff_smul, pauliCoeff_eq_trace_div, Matrix.mul_assoc (pauliMat (φ Q)),
        Matrix.trace_mul_comm (pauliMat (φ Q)), Matrix.mul_assoc, pauliMat_mul, Matrix.mul_smul,
        trace_smul, smul_eq_mul, mul_div_assoc, ← pauliCoeff_eq_trace_div, mul_assoc]
    have heq := congrArg (fun M ↦ pauliCoeff M T) (hC_mul Q)
    rw [hlhs, hrhs] at heq
    have hnorm := congrArg (‖·‖) heq
    simp only [norm_mul, norm_pauliMulPhase, hsgn_norm, mul_one, one_mul] at hnorm
    have hT : pauliMul T (φ Q) = pauliMul R (pauliMul Q (φ Q)) := pauliMul_assoc R Q (φ Q)
    rw [hT] at hnorm
    exact hnorm.symm
  -- Step 2: Fixed points φ(Q) = Q are symplectically orthogonal to P₁ · P₂
  have hfix : ∀ Q : PauliLabel n, φ Q = Q → pauliSympInner Q (pauliMul P₁ P₂) = 0 := by
    intro Q hQ
    have hcomm_eq : ∀ R : PauliLabel n,
        pauliCoeff C.val R =
          sgn Q * ((-1 : ℂ) ^ (pauliSympInner Q R).val) * pauliCoeff C.val R := by
      intro R
      set T := pauliMul R Q
      have heq := congrArg (fun M ↦ pauliCoeff M T) (hC_mul Q)
      rw [hQ] at heq
      have hcommQT : pauliMat Q * pauliMat T =
          ((-1 : ℂ) ^ (pauliSympInner Q T).val) • (pauliMat T * pauliMat Q) :=
        pauliMat_comm Q T
      have hlhs : (C.val * pauliMat Q * pauliMat T).trace =
          ((-1 : ℂ) ^ (pauliSympInner Q T).val) * (C.val * pauliMat T * pauliMat Q).trace := by
        rw [Matrix.mul_assoc C.val, hcommQT, Matrix.mul_smul, trace_smul, smul_eq_mul,
          Matrix.mul_assoc]
      have hsymp : pauliSympInner Q T = pauliSympInner Q R := by
        have h1 : pauliSympVec T = pauliSympVec R + pauliSympVec Q := pauliSympVec_pauliMul R Q
        rw [← sympBilin_apply_pauliSympVec, ← sympBilin_apply_pauliSympVec, h1, map_add]
        have hself : sympBilin n (pauliSympVec Q) (pauliSympVec Q) = 0 := by
          simp only [sympBilin, LinearMap.mk₂_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
          rw [mul_comm ((pauliSympVec Q k).2), h2]
        rw [hself, add_zero]
      rw [pauliCoeff_eq_trace_div, pauliCoeff_smul, pauliCoeff_eq_trace_div,
        Matrix.mul_assoc (pauliMat Q), Matrix.trace_mul_comm (pauliMat Q), Matrix.mul_assoc C.val]
        at heq
      have hTQ : pauliMat T * pauliMat Q = pauliMulPhase T Q • pauliMat R := by
        rw [pauliMat_mul, show pauliMul T Q = R by simp [T, pauliMul_assoc]]
      rw [← Matrix.mul_assoc C.val, hlhs, hsymp] at heq
      rw [Matrix.mul_assoc C.val, hTQ, Matrix.mul_smul, trace_smul,
        smul_eq_mul, mul_div_assoc, mul_div_assoc, ← pauliCoeff_eq_trace_div] at heq
      have hph_ne : pauliMulPhase T Q ≠ 0 := by
        intro h0
        have := norm_pauliMulPhase T Q
        rw [h0, norm_zero] at this
        norm_num at this
      have hmul_cancel :
          ((-1 : ℂ) ^ (pauliSympInner Q R).val) * pauliCoeff C.val R =
            sgn Q * pauliCoeff C.val R := by
        apply mul_left_cancel₀ hph_ne
        linear_combination heq
      have hsq : ((-1 : ℂ) ^ (pauliSympInner Q R).val) *
          ((-1 : ℂ) ^ (pauliSympInner Q R).val) = 1 := by
        rw [← mul_pow]; norm_num
      calc pauliCoeff C.val R
          = ((-1 : ℂ) ^ (pauliSympInner Q R).val) *
              (((-1 : ℂ) ^ (pauliSympInner Q R).val) * pauliCoeff C.val R) := by
                rw [← mul_assoc, hsq, one_mul]
        _ = ((-1 : ℂ) ^ (pauliSympInner Q R).val) * (sgn Q * pauliCoeff C.val R) := by
              rw [hmul_cancel]
        _ = sgn Q * ((-1 : ℂ) ^ (pauliSympInner Q R).val) * pauliCoeff C.val R := by ring
    have heq1 : sgn Q * ((-1 : ℂ) ^ (pauliSympInner Q P₁).val) = 1 := by
      have h := hcomm_eq P₁
      have h' : (sgn Q * ((-1 : ℂ) ^ (pauliSympInner Q P₁).val) - 1) * pauliCoeff C.val P₁ = 0 := by
        linear_combination h.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right h₁)
    have heq2 : sgn Q * ((-1 : ℂ) ^ (pauliSympInner Q P₂).val) = 1 := by
      have h := hcomm_eq P₂
      have h' : (sgn Q * ((-1 : ℂ) ^ (pauliSympInner Q P₂).val) - 1) * pauliCoeff C.val P₂ = 0 := by
        linear_combination h.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right h₂)
    have hpow_eq : ((-1 : ℂ) ^ (pauliSympInner Q P₁).val) =
        ((-1 : ℂ) ^ (pauliSympInner Q P₂).val) := by
      have hsgn_ne : sgn Q ≠ 0 := by dsimp only [sgn]; cases sgnB Q <;> norm_num
      exact mul_left_cancel₀ hsgn_ne (heq1.trans heq2.symm)
    have hinner_eq : pauliSympInner Q P₁ = pauliSympInner Q P₂ := by
      have h1 : (1 : ZMod 2).val = 1 := rfl
      have h0 : (0 : ZMod 2).val = 0 := rfl
      have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hcases (pauliSympInner Q P₁) with ha | ha <;>
        rcases hcases (pauliSympInner Q P₂) with hb | hb <;>
        simp [ha, hb, h0, h1] at hpow_eq ⊢ <;> norm_num at hpow_eq
    rw [← sympBilin_apply_pauliSympVec, pauliSympVec_pauliMul, map_add,
      sympBilin_apply_pauliSympVec, sympBilin_apply_pauliSympVec, hinner_eq]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  -- Step 3: φ induces a symplectic automorphism Φ of V := Fin n → ZMod 2 × ZMod 2
  have hφ_mul : ∀ A B : PauliLabel n, φ (pauliMul A B) = pauliMul (φ A) (φ B) := by
    intro A B
    have h1 : C.val * (pauliMat A * pauliMat B) * C.valᴴ =
        (C.val * pauliMat A * C.valᴴ) * (C.val * pauliMat B * C.valᴴ) := by
      calc C.val * (pauliMat A * pauliMat B) * C.valᴴ
          = C.val * pauliMat A * (C.valᴴ * C.val) * pauliMat B * C.valᴴ := by
              simp only [hC1, Matrix.mul_one, Matrix.mul_assoc]
        _ = (C.val * pauliMat A * C.valᴴ) * (C.val * pauliMat B * C.valᴴ) := by
              simp only [Matrix.mul_assoc]
    rw [pauliMat_mul, Matrix.mul_smul, Matrix.smul_mul, hφ (pauliMul A B), hφ A, hφ B,
      Matrix.smul_mul, Matrix.mul_smul, pauliMat_mul, smul_smul, smul_smul, smul_smul] at h1
    have htr := congrArg (fun M ↦ (M * pauliMat (pauliMul (φ A) (φ B))).trace) h1
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_pauliMat_mul, ↓reduceIte] at htr
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero] at htr
    have hph_ne : pauliMulPhase (φ A) (φ B) ≠ 0 := by
      intro h0
      have := norm_pauliMulPhase (φ A) (φ B)
      rw [h0, norm_zero] at this
      norm_num at this
    have hnz : ((sgn A * sgn B) * pauliMulPhase (φ A) (φ B)) * (2 ^ n : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hph_ne) (pow_ne_zero n (by norm_num))
      · dsimp only [sgn]; cases sgnB A <;> norm_num
      · dsimp only [sgn]; cases sgnB B <;> norm_num
    exact hnz htr.symm
  have hφ_symp : ∀ A B : PauliLabel n, pauliSympInner (φ A) (φ B) = pauliSympInner A B := by
    intro A B
    have hcomm1 : (C.val * pauliMat A * C.valᴴ) * (C.val * pauliMat B * C.valᴴ) =
        ((-1 : ℂ) ^ (pauliSympInner A B).val) •
          ((C.val * pauliMat B * C.valᴴ) * (C.val * pauliMat A * C.valᴴ)) := by
      have hL : (C.val * pauliMat A * C.valᴴ) * (C.val * pauliMat B * C.valᴴ) =
          C.val * (pauliMat A * pauliMat B) * C.valᴴ := by
        calc _ = C.val * pauliMat A * (C.valᴴ * C.val) * pauliMat B * C.valᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by simp only [hC1, Matrix.mul_one, Matrix.mul_assoc]
      have hR : (C.val * pauliMat B * C.valᴴ) * (C.val * pauliMat A * C.valᴴ) =
          C.val * (pauliMat B * pauliMat A) * C.valᴴ := by
        calc _ = C.val * pauliMat B * (C.valᴴ * C.val) * pauliMat A * C.valᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by simp only [hC1, Matrix.mul_one, Matrix.mul_assoc]
      rw [hL, hR, pauliMat_comm A B, Matrix.mul_smul, Matrix.smul_mul]
    rw [hφ A, hφ B] at hcomm1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hcomm1
    rw [pauliMat_comm (φ A) (φ B), smul_smul] at hcomm1
    have htr := congrArg (fun M ↦ (M * (pauliMat (φ B) * pauliMat (φ A))ᴴ).trace) hcomm1
    have hU : (pauliMat (φ B) * pauliMat (φ A)) * (pauliMat (φ B) * pauliMat (φ A))ᴴ = 1 := by
      rw [conjTranspose_mul, conjTranspose_pauliMat, conjTranspose_pauliMat]
      calc pauliMat (φ B) * pauliMat (φ A) * (pauliMat (φ A) * pauliMat (φ B))
          = pauliMat (φ B) * (pauliMat (φ A) * pauliMat (φ A)) * pauliMat (φ B) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [pauliMat_mul_self, Matrix.mul_one, pauliMat_mul_self]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, hU, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at htr
    have hnz : sgn A * sgn B ≠ 0 := by
      refine mul_ne_zero ?_ ?_ <;> (dsimp only [sgn]; split_ifs <;> norm_num)
    have hpow : ((-1 : ℂ) ^ (pauliSympInner (φ A) (φ B)).val) =
        ((-1 : ℂ) ^ (pauliSympInner A B).val) := by
      have hcast : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))
      have h1 := mul_right_cancel₀ hcast htr
      apply mul_left_cancel₀ hnz
      linear_combination h1
    have h1 : (1 : ZMod 2).val = 1 := rfl
    have h0 : (0 : ZMod 2).val = 0 := rfl
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases (pauliSympInner (φ A) (φ B)) with ha | ha <;>
      rcases hcases (pauliSympInner A B) with hb | hb <;>
      simp [ha, hb, h0, h1] at hpow ⊢ <;> norm_num at hpow
  -- Step 4: Double-orthogonal theorem over ZMod 2: range (Φ + id) = (ker (Φ + id))⊥
  let V := Fin n → ZMod 2 × ZMod 2
  have hsymp_symm : ∀ u : V, pauliSympVec ((pauliSympEquiv n).symm u) = u := fun u ↦ by
    rw [← pauliSympEquiv_apply, Equiv.apply_symm_apply]
  let Φfun : V → V := fun u ↦ pauliSympVec (φ ((pauliSympEquiv n).symm u))
  have hΦ_add : ∀ u v : V, Φfun (u + v) = Φfun u + Φfun v := by
    intro u v
    have hsym : (pauliSympEquiv n).symm (u + v) =
        pauliMul ((pauliSympEquiv n).symm u) ((pauliSympEquiv n).symm v) := by
      apply (pauliSympEquiv n).injective
      simp [pauliSympVec_pauliMul, hsymp_symm]
    simp only [Φfun, hsym, hφ_mul, pauliSympVec_pauliMul]
  let Φ : V →ₗ[ZMod 2] V :=
    { toFun := Φfun
      map_add' := hΦ_add
      map_smul' := fun c u ↦ by
        have hcases : c = 0 ∨ c = 1 := by revert c; decide
        rcases hcases with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          have h0 : Φfun 0 = Φfun (0 + 0) := by rw [add_zero]
          rw [hΦ_add] at h0
          exact (add_left_cancel (a := Φfun 0) (by simpa using h0.symm)).symm
        · simp }
  have hΦ_symp : ∀ u v : V, sympBilin n (Φ u) (Φ v) = sympBilin n u v := by
    intro u v
    have h1 := hφ_symp ((pauliSympEquiv n).symm u) ((pauliSympEquiv n).symm v)
    rw [← sympBilin_apply_pauliSympVec, ← sympBilin_apply_pauliSympVec, hsymp_symm, hsymp_symm]
      at h1
    exact h1
  have hΦ_inj : Function.Injective Φ := by
    intro u v huv
    have h0 : sympBilin n (u - v) = 0 := by
      apply LinearMap.ext; intro w
      have h1 : sympBilin n (Φ (u - v)) (Φ w) = sympBilin n (u - v) w := hΦ_symp (u - v) w
      rw [map_sub, huv, sub_self, map_zero, LinearMap.zero_apply] at h1
      simpa using h1.symm
    exact sub_eq_zero.mp ((sympBilin_nondegenerate n).1 (u - v) fun w ↦ by
      simpa using congrArg (fun f ↦ f w) h0)
  have hΦ_bij : Function.Bijective Φ := ⟨hΦ_inj, Finite.injective_iff_surjective.mp hΦ_inj⟩
  let T : V →ₗ[ZMod 2] V := Φ + LinearMap.id
  have horth_eq_ker : (sympBilin n).orthogonal (LinearMap.range T) = LinearMap.ker T := by
    ext u
    rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker]
    constructor
    · intro hu
      have hzero : ∀ w : V, sympBilin n (T u) (Φ w) = 0 := by
        intro w
        have h1 := hu (T w) ⟨w, rfl⟩
        have hcomm : ∀ a b : V, sympBilin n a b = sympBilin n b a := fun a b ↦ by
          simp only [sympBilin, LinearMap.mk₂_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        calc sympBilin n (T u) (Φ w)
            = sympBilin n (Φ u) (Φ w) + sympBilin n u (Φ w) := by simp [T, map_add]
          _ = sympBilin n u w + sympBilin n u (Φ w) := by rw [hΦ_symp]
          _ = sympBilin n w u + sympBilin n (Φ w) u := by rw [hcomm u w, hcomm u (Φ w)]
          _ = sympBilin n (T w) u := by simp [T, map_add, add_comm]
          _ = 0 := h1
      exact (sympBilin_nondegenerate n).1 (T u) fun v ↦ by
        obtain ⟨w, rfl⟩ := hΦ_bij.2 v
        exact hzero w
    · intro hu x hx
      obtain ⟨w, rfl⟩ := hx
      have hΦu : Φ u = u := by
        have hadd : Φ u + u = 0 := hu
        have h2 : ∀ z : V, z + z = 0 := fun z ↦ by
          funext k; ext <;> exact (by decide : ∀ a : ZMod 2, a + a = 0) _
        calc Φ u = Φ u + (u + u) := by rw [h2 u, add_zero]
          _ = (Φ u + u) + u := by rw [add_assoc]
          _ = u := by rw [hadd, zero_add]
      calc sympBilin n (T w) u
          = sympBilin n (Φ w) u + sympBilin n w u := by simp [T, map_add]
        _ = sympBilin n (Φ w) (Φ u) + sympBilin n w u := by rw [hΦu]
        _ = sympBilin n w u + sympBilin n w u := by rw [hΦ_symp]
        _ = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) _
  have hrange_le : LinearMap.range T ≤ (sympBilin n).orthogonal (LinearMap.ker T) := by
    intro v hv
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    rw [← horth_eq_ker, LinearMap.BilinForm.mem_orthogonal_iff] at hu
    have hcomm : sympBilin n u v = sympBilin n v u := by
      simp only [sympBilin, LinearMap.mk₂_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcomm]
    exact hu v hv
  have hfinrank_orth : ∀ W : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) ((sympBilin n).orthogonal W) =
        Module.finrank (ZMod 2) V := by
    intro W
    let ψ : V →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
      { toFun := fun v ↦
          { toFun := fun w ↦ sympBilin n w.1 v
            map_add' := fun w₁ w₂ ↦ by simp
            map_smul' := fun c w ↦ by simp }
        map_add' := fun v₁ v₂ ↦ by ext w; simp
        map_smul' := fun c v ↦ by ext w; simp }
    have hker : LinearMap.ker ψ = (sympBilin n).orthogonal W := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.ext_iff,
        LinearMap.zero_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk, Subtype.forall]
    have hsurj : Function.Surjective ψ := by
      intro f
      obtain ⟨F, hF⟩ := LinearMap.exists_extend f
      have hlin_inj : Function.Injective (sympBilin n).flip := fun v₁ v₂ hv ↦ by
        have hsub : sympBilin n (v₁ - v₂) = 0 := by
          apply LinearMap.ext; intro w
          have h1 : sympBilin n w v₁ = sympBilin n w v₂ := congrArg (fun g ↦ g w) hv
          have hcomm : ∀ a b : V, sympBilin n a b = sympBilin n b a := fun a b ↦ by
            simp only [sympBilin, LinearMap.mk₂_apply]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [map_sub, LinearMap.sub_apply, hcomm v₁ w, hcomm v₂ w, h1, sub_self]
          rfl
        exact sub_eq_zero.mp ((sympBilin_nondegenerate n).1 (v₁ - v₂) fun w ↦ by
          simpa using congrArg (fun g ↦ g w) hsub)
      have hlin_surj : Function.Surjective (sympBilin n).flip :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq (K := ZMod 2) (V := V)).symm).mp hlin_inj
      obtain ⟨v, hv⟩ := hlin_surj F
      refine ⟨v, ?_⟩
      ext ⟨w, hw⟩
      have hv' := congrArg (fun g ↦ g w) hv
      have hFw := congrArg (fun g ↦ g ⟨w, hw⟩) hF
      simpa [ψ] using hv'.trans hFw
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrk
    exact hrk
  have hrange_eq : LinearMap.range T = (sympBilin n).orthogonal (LinearMap.ker T) := by
    apply Submodule.eq_of_le_of_finrank_eq hrange_le
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := hfinrank_orth (LinearMap.ker T)
    linarith
  have hmem_orth : pauliSympVec (pauliMul P₁ P₂) ∈ (sympBilin n).orthogonal (LinearMap.ker T) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    let Q := (pauliSympEquiv n).symm u
    have hQ : φ Q = Q := by
      apply (pauliSympEquiv n).injective
      have hadd : Φ u + u = 0 := hu
      have h2 : ∀ z : V, z + z = 0 := fun z ↦ by
        funext k; ext <;> exact (by decide : ∀ a : ZMod 2, a + a = 0) _
      have hΦu : Φ u = u := by
        calc Φ u = Φ u + (u + u) := by rw [h2 u, add_zero]
          _ = (Φ u + u) + u := by rw [add_assoc]
          _ = u := by rw [hadd, zero_add]
      simpa [Q, Φ, Φfun] using hΦu
    have huQ : u = pauliSympVec Q := (hsymp_symm u).symm
    rw [huQ, sympBilin_apply_pauliSympVec]
    exact hfix Q hQ
  rw [← hrange_eq] at hmem_orth
  obtain ⟨w, hw⟩ := hmem_orth
  let Q := (pauliSympEquiv n).symm w
  have hP2_eq : P₂ = pauliMul P₁ (pauliMul Q (φ Q)) := by
    apply (pauliSympEquiv n).injective
    have hw' : pauliSympVec (pauliMul Q (φ Q)) = pauliSympVec (pauliMul P₁ P₂) := by
      rw [pauliSympVec_pauliMul, add_comm]
      have hQw : pauliSympVec Q = w := hsymp_symm w
      rw [hQw]
      simpa [T, Φ, Φfun, Q] using hw
    have h2 : ∀ z : V, z + z = 0 := fun z ↦ by
      funext k; ext <;> exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    simp only [pauliSympEquiv_apply, pauliSympVec_pauliMul, hw']
    rw [← add_assoc, h2, zero_add]
  rw [hP2_eq, hshift P₁ Q]

/-- The support `{P ∈ 𝒫_n | pauliCoeff C P ≠ 0}` of a matrix's Pauli expansion. -/
noncomputable def pauliSupport {n : ℕ} (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Finset (PauliLabel n) := by
  classical
  exact univ.filter fun P ↦ pauliCoeff C P ≠ 0

theorem mem_pauliSupport_iff {n : ℕ} {C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {P : PauliLabel n} : P ∈ pauliSupport C ↔ pauliCoeff C P ≠ 0 := by
  classical
  simp [pauliSupport]

/-- Equation (`\label{eqn:Mr2}`, `main.tex` L361–364): if $C \in \mathcal{C}_n$ has $M$ nonzero
Pauli coefficients, then $1 \le M \le (2^n)^2$, $M r^2 = 1$, and every nonzero coefficient has
modulus $r = 1 / \sqrt{M} \ge 1 / 2^n$. -/
theorem clifford_pauliCoeff_norm_eq_inv_sqrt {n : ℕ} {C : Gate n} (hC : C ∈ cliffordGroup n) :
    let M := (pauliSupport C.val).card
    1 ≤ M ∧ M ≤ (2 ^ n) ^ 2 ∧
      ∀ P : PauliLabel n, pauliCoeff C.val P ≠ 0 →
        (M : ℝ) * ‖pauliCoeff C.val P‖ ^ 2 = 1 ∧
        ‖pauliCoeff C.val P‖ = 1 / Real.sqrt M ∧
        1 / (2 ^ n : ℝ) ≤ ‖pauliCoeff C.val P‖ := by
  intro M
  have hM_le : M ≤ (2 ^ n) ^ 2 := by
    calc M ≤ Fintype.card (PauliLabel n) := Finset.card_le_univ _
      _ = 4 ^ n := card_pauliLabel n
      _ = (2 ^ n) ^ 2 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hsum : ∑ P ∈ pauliSupport C.val, ‖pauliCoeff C.val P‖ ^ 2 = 1 := by
    rw [← sum_norm_sq_pauliCoeff_eq_one C]
    refine Finset.sum_subset (Finset.subset_univ _) fun P _ hP ↦ ?_
    rw [mem_pauliSupport_iff, not_not] at hP
    simp [hP]
  have hM_pos : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    have hemp : pauliSupport C.val = ∅ := Finset.card_eq_zero.mp hM0
    rw [hemp, Finset.sum_empty] at hsum
    norm_num at hsum
  refine ⟨hM_pos, hM_le, fun P hP ↦ ?_⟩
  have hconst : ∑ Q ∈ pauliSupport C.val, ‖pauliCoeff C.val Q‖ ^ 2 =
      (M : ℝ) * ‖pauliCoeff C.val P‖ ^ 2 := by
    have hcongr : ∑ Q ∈ pauliSupport C.val, ‖pauliCoeff C.val Q‖ ^ 2 =
        ∑ _Q ∈ pauliSupport C.val, ‖pauliCoeff C.val P‖ ^ 2 := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      rw [fact_cliffCoeff hC (mem_pauliSupport_iff.mp hQ) hP]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hMr2 : (M : ℝ) * ‖pauliCoeff C.val P‖ ^ 2 = 1 := hconst.symm.trans hsum
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hreq : ‖pauliCoeff C.val P‖ = 1 / Real.sqrt M := by
    have hsq : ‖pauliCoeff C.val P‖ ^ 2 = (1 / Real.sqrt M) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hM_real_pos)]
      exact eq_one_div_of_mul_eq_one_right hMr2
    have h1 := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hrge : 1 / (2 ^ n : ℝ) ≤ ‖pauliCoeff C.val P‖ := by
    rw [hreq]
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ (2 ^ n : ℝ) := by
      have hle : (M : ℝ) ≤ ((2 ^ n : ℝ)) ^ 2 := by exact_mod_cast hM_le
      calc Real.sqrt (M : ℝ) ≤ Real.sqrt (((2 ^ n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
        _ = (2 ^ n : ℝ) := Real.sqrt_sq (by positivity)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hM_real_pos) hsqrt_le
  exact ⟨hMr2, hreq, hrge⟩

/-! ### Clifford Normalizer Theorem -/

/-- Composition of `place` along two embeddings `A : Fin k ↪ Fin n`, `B : Fin n ↪ Fin m`. -/
private lemma place_place {k n m : ℕ} (A : Fin k ↪ Fin n) (B : Fin n ↪ Fin m) (G : Gate k) :
    place B (place A G) = place (A.trans B) G := by
  apply Subtype.ext; ext u v
  rw [place_apply, place_apply]
  have hiff : (∀ j : Fin m, (¬∃ i : Fin n, B i = j) → u j = v j) →
      ((∀ j : Fin n, (¬∃ i : Fin k, A i = j) → u (B j) = v (B j)) ↔
        (∀ j : Fin m, (¬∃ i : Fin k, (A.trans B) i = j) → u j = v j)) := by
    intro hB
    constructor
    · intro hA j hj
      by_cases hBj : ∃ r : Fin n, B r = j
      · obtain ⟨r, rfl⟩ := hBj
        exact hA r (fun ⟨i, hi⟩ ↦ hj ⟨i, congrArg B hi⟩)
      · exact hB j hBj
    · intro hAB j hj
      exact hAB (B j) (fun ⟨i, hi⟩ ↦ hj ⟨i, B.injective hi⟩)
  by_cases hB : ∀ j : Fin m, (¬∃ i : Fin n, B i = j) → u j = v j
  · have hAiff := hiff hB
    by_cases hAB : ∀ j : Fin m, (¬∃ i : Fin k, (A.trans B) i = j) → u j = v j
    · have hA : ∀ j : Fin n, (¬∃ i : Fin k, A i = j) → (u ∘ B) j = (v ∘ B) j := hAiff.mpr hAB
      split_ifs
      rw [place_apply]
      split_ifs
      rfl
    · have hnA : ¬∀ j : Fin n, (¬∃ i : Fin k, A i = j) → (u ∘ B) j = (v ∘ B) j :=
        fun h ↦ hAB (hAiff.mp h)
      split_ifs
      rw [place_apply]
      split_ifs
      rfl
  · have hnAB : ¬∀ j : Fin m, (¬∃ i : Fin k, (A.trans B) i = j) → u j = v j := fun h ↦
      hB fun j hj ↦ h j fun ⟨i, hi⟩ ↦ hj ⟨A i, hi⟩
    conv_rhs => rw [place_apply]
    split_ifs
    rfl

/-- Embedding an $n$-qubit Clifford into `(n + 1)` qubits on wires `1, ..., n` (`Fin.succEmb`). -/
theorem place_succEmb_mem_cliffordGroup {n : ℕ} {C : Gate n} (hC : C ∈ cliffordGroup n) :
    place (Fin.succEmb n) C ∈ cliffordGroup (n + 1) := by
  induction hC using cliffordGroup_induction with
  | hH q =>
    rw [placedH_eq_place, place_place]
    have hw : (wire1 q).trans (Fin.succEmb n) = wire1 q.succ := by ext i; simp
    rw [hw, ← placedH_eq_place]; exact placedH_mem_cliffordGroup q.succ
  | hS q =>
    rw [placedS_eq_place, place_place]
    have hw : (wire1 q).trans (Fin.succEmb n) = wire1 q.succ := by ext i; simp
    rw [hw, ← placedS_eq_place]; exact placedS_mem_cliffordGroup q.succ
  | hCNOT c t hct =>
    have hne : c.succ ≠ t.succ := fun h ↦ hct (Fin.succ_injective _ h)
    rw [placedCNOT_eq_place, place_place]
    have hw : (wire2 c t hct).trans (Fin.succEmb n) = wire2 c.succ t.succ hne := by
      ext i; fin_cases i <;> simp
    rw [hw, ← placedCNOT_eq_place]; exact placedCNOT_mem_cliffordGroup c.succ t.succ hne
  | one => rw [map_one]; exact (cliffordGroup (n + 1)).one_mem
  | mul A B _ _ ihA ihB => rw [map_mul]; exact (cliffordGroup (n + 1)).mul_mem ihA ihB
  | inv A _ ihA => rw [map_inv]; exact (cliffordGroup (n + 1)).inv_mem ihA

private lemma exists_place_succEmb_of_comm_Z0_X0 {n : ℕ} (Q : Gate (n + 1))
    (hZ : Q.val * pauliMat (singleZ 0) * Q.valᴴ = pauliMat (singleZ 0))
    (hX : Q.val * pauliMat (singleX 0) * Q.valᴴ = pauliMat (singleX 0)) :
    ∃ Q' : Gate n, Q = place (Fin.succEmb n) Q' := by
  have hQ1 : Q.valᴴ * Q.val = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQ_Z : Q.val * pauliMat (singleZ 0) = pauliMat (singleZ 0) * Q.val := by
    have h1 := congrArg (fun M ↦ M * Q.val) hZ
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ1, Matrix.mul_one] at h1
    exact h1
  have hQ_X : Q.val * pauliMat (singleX 0) = pauliMat (singleX 0) * Q.val := by
    have h1 := congrArg (fun M ↦ M * Q.val) hX
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ1, Matrix.mul_one] at h1
    exact h1
  have hZ_ent : ∀ y x : Fin (n + 1) → Bool,
      pauliMat (singleZ 0) y x = if y = x then (if y 0 then -1 else 1) else 0 := by
    intro y x
    rw [← place_pauliZ_eq_pauliMat, place_apply, Gate.pauliZ_apply]
    have hiff : ((∀ j : Fin (n + 1), (¬∃ i : Fin 1, wire1 0 i = j) → y j = x j) ∧
        y 0 = x 0) ↔ y = x := by
      constructor
      · rintro ⟨hoff, h0⟩
        funext j
        by_cases hj : j = 0
        · subst hj; exact h0
        · exact hoff j (fun ⟨_, hi⟩ ↦ hj (by simpa using hi.symm))
      · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
    by_cases h : y = x
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs with h1 h2
      · exact (h (hiff.mp ⟨h1, by simpa using h2⟩)).elim
      · exact (h (hiff.mp ⟨h1, by simpa using h2⟩)).elim
      · rfl
      · rfl
  have hX_ent : ∀ y x : Fin (n + 1) → Bool,
      pauliMat (singleX 0) y x = if y = Function.update x 0 (!x 0) then 1 else 0 := by
    intro y x
    rw [pauliMat_apply, Fin.prod_univ_succ]
    simp only [singleX_self, SinglePauli.toMatrix_X, Cslib.Quantum.pauliX_apply]
    have hrest : ∀ k : Fin n,
        SinglePauli.toMatrix (singleX (0 : Fin (n + 1)) k.succ) (y k.succ) (x k.succ) =
          if y k.succ = x k.succ then 1 else 0 := fun k ↦ by
      rw [singleX_ne (Fin.succ_ne_zero k), SinglePauli.toMatrix_I, Matrix.one_apply]
    simp_rw [hrest]
    by_cases h : y = Function.update x 0 (!x 0)
    · subst h
      simp only [↓reduceIte, Function.update_self]
      have hprod : (∏ k : Fin n,
          (if Function.update x 0 (!x 0) k.succ = x k.succ then (1 : ℂ) else 0)) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by simp
      rw [hprod, mul_one]
    · simp only [h, ↓reduceIte]
      by_cases h0 : y 0 = !x 0
      · have hex : ∃ k : Fin n, y k.succ ≠ x k.succ := by
          by_contra hall; push Not at hall
          apply h; funext j
          cases j using Fin.cases with
          | zero => simpa using h0
          | succ k => simp [hall k]
        obtain ⟨k, hk⟩ := hex
        have hp0 : (∏ i : Fin n, (if y i.succ = x i.succ then (1 : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero (mem_univ k) (by simp [hk])
        rw [hp0, mul_zero]
      · simp only [h0, ↓reduceIte, zero_mul]
  have hdiag : ∀ y x : Fin (n + 1) → Bool, y 0 ≠ x 0 → Q.val y x = 0 := by
    intro y x hne
    have hent := congrFun₂ hQ_Z y x
    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
    simp_rw [hZ_ent] at hent
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (by simp),
      Finset.sum_eq_single y (fun z _ hzy ↦ by simp [Ne.symm hzy]) (by simp)] at hent
    simp only [↓reduceIte] at hent
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hy, hx] at hne hent
    · linear_combination -(1 / 2 : ℂ) * hent
    · linear_combination (1 / 2 : ℂ) * hent
  have hsame : ∀ y x : Fin (n + 1) → Bool,
      Q.val (Function.update y 0 (!y 0)) (Function.update x 0 (!x 0)) = Q.val y x := by
    intro y x
    have hent := congrFun₂ hQ_X (Function.update y 0 (!y 0)) x
    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
    simp_rw [hX_ent] at hent
    rw [Finset.sum_eq_single (Function.update x 0 (!x 0)) (fun z _ hz ↦ by simp [hz]) (by simp)]
      at hent
    have hf : Function.update (Function.update y 0 (!y 0)) 0
        (!(Function.update y 0 (!y 0) 0)) = y := by
      funext j; by_cases hj : j = 0 <;> simp [hj]
    rw [Finset.sum_eq_single y
      (fun z _ hz ↦ by
        have hne : Function.update y 0 (!y 0) ≠ Function.update z 0 (!z 0) := by
          intro heq
          apply hz
          funext j
          by_cases hj : j = 0
          · subst hj; have := congrFun heq 0; simp at this; exact this.symm
          · have := congrFun heq j; simp [Function.update_of_ne hj] at this; exact this.symm
        simp [hne])
      (by simp)] at hent
    simpa [hf] using hent
  let M' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.of fun y x ↦ Q.val (Fin.cons false y) (Fin.cons false x)
  have hQ_eq : ∀ y x : Fin (n + 1) → Bool,
      Q.val y x = if y 0 = x 0 then M' (y ∘ Fin.succ) (x ∘ Fin.succ) else 0 := by
    intro y x
    by_cases h0 : y 0 = x 0
    · simp only [h0, ↓reduceIte, M', Matrix.of_apply]
      cases hx : x 0
      · have hy : y 0 = false := h0.trans hx
        have hy_eq : Fin.cons false (y ∘ Fin.succ) = y := by
          funext j; cases j using Fin.cases <;> simp [hy]
        have hx_eq : Fin.cons false (x ∘ Fin.succ) = x := by
          funext j; cases j using Fin.cases <;> simp [hx]
        rw [hy_eq, hx_eq]
      · have hy : y 0 = true := h0.trans hx
        rw [← hsame y x]
        have hy_eq : Function.update y 0 (!y 0) = Fin.cons false (y ∘ Fin.succ) := by
          funext j; cases j using Fin.cases <;> simp [hy]
        have hx_eq : Function.update x 0 (!x 0) = Fin.cons false (x ∘ Fin.succ) := by
          funext j; cases j using Fin.cases <;> simp [hx]
        rw [hy_eq, hx_eq]
    · simp [h0, hdiag y x h0]
  have hM'_unit : M' ∈ unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hQU := Matrix.mem_unitaryGroup_iff.mp Q.2
    ext y x
    have h1 := congrFun₂ hQU (Fin.cons false y) (Fin.cons false x)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1 ⊢
    simp only [star_eq_conjTranspose, conjTranspose_apply] at h1 ⊢
    let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm
    rw [Fintype.sum_equiv eqv _ (fun p : Bool × (Fin n → Bool) ↦
      Q.val (Fin.cons false y) (Fin.cons p.1 p.2) *
        star (Q.val (Fin.cons false x) (Fin.cons p.1 p.2)))
      (fun z ↦ by
        have hcons : Fin.cons (eqv z).1 (eqv z).2 = z := by
          simp [eqv]
        simp [hcons])] at h1
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at h1
    have htrue : ∑ z : Fin n → Bool,
        Q.val (Fin.cons false y) (Fin.cons true z) *
          star (Q.val (Fin.cons false x) (Fin.cons true z)) = 0 :=
      Finset.sum_eq_zero fun z _ ↦ by rw [hdiag _ _ (by simp), zero_mul]
    rw [htrue, zero_add] at h1
    have hiff : (Fin.cons (α := fun _ ↦ Bool) false y =
        Fin.cons (α := fun _ ↦ Bool) false x) ↔ y = x :=
      ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h i.succ, fun h ↦ by rw [h]⟩
    rw [if_congr hiff rfl rfl] at h1
    simpa [M', Matrix.mul_apply] using h1
  refine ⟨⟨M', hM'_unit⟩, Subtype.ext ?_⟩
  ext y x
  rw [place_apply, hQ_eq y x]
  have hiff : (∀ j : Fin (n + 1), (¬∃ i : Fin n, Fin.succEmb n i = j) → y j = x j) ↔
      y 0 = x 0 := by
    constructor
    · intro h; exact h 0 (fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i hi)
    · intro h0 j hj
      cases j using Fin.cases with
      | zero => exact h0
      | succ m => exact (hj ⟨m, rfl⟩).elim
  rw [if_congr hiff rfl rfl]
  split_ifs <;> rfl

private lemma normalizes_pauli_mul_left {n : ℕ} {C M : Gate n}
    (hC : C ∈ cliffordGroup n)
    (hM : ∀ P : PauliLabel n, ∃ (b : Bool) (P' : PauliLabel n),
      M.val * pauliMat P * M.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P') :
    ∀ P : PauliLabel n, ∃ (b : Bool) (P' : PauliLabel n),
      (C * M).val * pauliMat P * (C * M).valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P' := by
  intro P
  obtain ⟨b₁, P₁, h₁⟩ := hM P
  obtain ⟨b₂, P₂, h₂⟩ := clifford_conj_pauli hC P₁
  refine ⟨xor b₂ b₁, P₂, ?_⟩
  calc (C * M).val * pauliMat P * (C * M).valᴴ
      = C.val * (M.val * pauliMat P * M.valᴴ) * C.valᴴ := by
          simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = (if b₁ then (-1 : ℂ) else 1) • (C.val * pauliMat P₁ * C.valᴴ) := by
          rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
    _ = (if xor b₂ b₁ then (-1 : ℂ) else 1) • pauliMat P₂ := by
          rw [h₂, smul_smul]; congr 1; cases b₁ <;> cases b₂ <;> simp

private lemma exists_clifford_fix_Z0 {n : ℕ} (Q : Gate (n + 1))
    (hQ : ∀ P : PauliLabel (n + 1), ∃ (b : Bool) (P' : PauliLabel (n + 1)),
      Q.val * pauliMat P * Q.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P') :
    ∃ C1 : Gate (n + 1), C1 ∈ cliffordGroup (n + 1) ∧
      (C1 * Q).val * pauliMat (singleZ 0) * (C1 * Q).valᴴ = pauliMat (singleZ 0) := by
  obtain ⟨bZ, PZ, hPZ⟩ := hQ (singleZ 0)
  have hPZ_ne : PZ ≠ pauliId (n + 1) := by
    intro h
    rw [h, pauliMat_id] at hPZ
    have htr := congrArg Matrix.trace hPZ
    have hQ1 : Q.valᴴ * Q.val = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
    have htrL : (Q.val * pauliMat (singleZ 0) * Q.valᴴ).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ1, Matrix.one_mul, trace_pauliMat]
      simp [singleZ_ne_pauliId 0]
    rw [htrL, trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htr
    have hnz : (if bZ then (-1 : ℂ) else 1) * ((2 ^ (n + 1) : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (by cases bZ <;> norm_num)
        (Nat.cast_ne_zero.mpr (pow_ne_zero (n + 1) (by norm_num)))
    exact hnz htr.symm
  obtain ⟨C1a, hC1a_mem, hC1a_conj⟩ := fact_cliffConj hPZ_ne (singleZ_ne_pauliId 0)
  let C1 : Gate (n + 1) := (if bZ then pauliGate (singleX 0) else 1) * C1a
  have hC1_mem : C1 ∈ cliffordGroup (n + 1) := by
    refine (cliffordGroup (n + 1)).mul_mem ?_ hC1a_mem
    split_ifs
    · exact pauliGate_singleX_mem_cliffordGroup 0
    · exact (cliffordGroup (n + 1)).one_mem
  refine ⟨C1, hC1_mem, ?_⟩
  let M : Gate (n + 1) := C1a * Q
  have hstep1 : M.val * pauliMat (singleZ 0) * M.valᴴ =
      (if bZ then (-1 : ℂ) else 1) • pauliMat (singleZ 0) := by
    calc M.val * pauliMat (singleZ 0) * M.valᴴ
        = C1a.val * (Q.val * pauliMat (singleZ 0) * Q.valᴴ) * C1a.valᴴ := by
            simp only [M, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = (if bZ then (-1 : ℂ) else 1) • (C1a.val * pauliMat PZ * C1a.valᴴ) := by
            rw [hPZ, Matrix.mul_smul, Matrix.smul_mul]
      _ = (if bZ then (-1 : ℂ) else 1) • pauliMat (singleZ 0) := by rw [hC1a_conj]
  have hQ1_eq : C1 * Q = (if bZ then pauliGate (singleX 0) else 1) * M := by
    simp [C1, M, mul_assoc]
  rw [hQ1_eq]
  cases bZ
  · simpa only [Bool.false_eq_true, ↓reduceIte, one_mul, one_smul] using hstep1
  · simp only [↓reduceIte] at hstep1 ⊢
    have hsplit : (pauliGate (singleX (0 : Fin (n + 1))) * M).val * pauliMat (singleZ 0) *
        (pauliGate (singleX 0) * M).valᴴ =
        pauliMat (singleX 0) * (M.val * pauliMat (singleZ 0) * M.valᴴ) *
          pauliMat (singleX 0) := by
      rw [Submonoid.coe_mul, conjTranspose_mul, coe_pauliGate, conjTranspose_pauliMat]
      simp only [Matrix.mul_assoc]
    rw [hsplit, hstep1, Matrix.mul_smul, Matrix.smul_mul, pauliMat_conj_pauliMat,
      pauliSympInner_singleX_singleZ]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hv1, pow_one, smul_smul, neg_mul_neg, one_mul, one_smul]

private lemma exists_clifford_fix_X0_fixing_Z0 {n : ℕ} (bX : Bool) (PX : PauliLabel (n + 1))
    (hPX0 : PX 0 = SinglePauli.X ∨ PX 0 = SinglePauli.Y) :
    ∃ C2 : Gate (n + 1), C2 ∈ cliffordGroup (n + 1) ∧
      C2.val * pauliMat (singleZ 0) * C2.valᴴ = pauliMat (singleZ 0) ∧
      C2.val * ((if bX then (-1 : ℂ) else 1) • pauliMat PX) * C2.valᴴ = pauliMat (singleX 0) := by
  have hstepA : ∃ (CA : Gate (n + 1)) (bA : Bool) (PA : PauliLabel (n + 1)),
      CA ∈ cliffordGroup (n + 1) ∧
      CA.val * pauliMat (singleZ 0) * CA.valᴴ = pauliMat (singleZ 0) ∧
      CA.val * ((if bX then (-1 : ℂ) else 1) • pauliMat PX) * CA.valᴴ =
        (if bA then (-1 : ℂ) else 1) • pauliMat PA ∧
      PA 0 = SinglePauli.X := by
    rcases hPX0 with hX0 | hY0
    · exact ⟨1, bX, PX, (cliffordGroup _).one_mem, by simp, by simp, hX0⟩
    · refine ⟨placedS 0, !bX, Function.update PX 0 SinglePauli.X,
        placedS_mem_cliffordGroup 0, ?_, ?_, by simp⟩
      · have h := placedS_conj_pauliMat (0 : Fin (n + 1)) (singleZ 0)
        simp only [singleZ_self, phaseSSign_Z, phaseSPauli_Z, Bool.false_eq_true, ↓reduceIte,
          one_smul] at h
        rw [h]
        exact congrArg pauliMat (Function.update_eq_self_iff.mpr (singleZ_self 0).symm)
      · rw [Matrix.mul_smul, Matrix.smul_mul, placedS_conj_pauliMat, hY0]
        simp only [phaseSSign_Y, phaseSPauli_Y, ↓reduceIte, smul_smul]
        congr 1; cases bX <;> simp
  obtain ⟨CA, bA, PA, hCAmem, hCAZ, hCAX, hPA0⟩ := hstepA
  have hclear : ∀ l : List (Fin n), l.Nodup →
      ∃ (CB : Gate (n + 1)) (bB : Bool),
        CB ∈ cliffordGroup (n + 1) ∧
        CB.val * pauliMat (singleZ 0) * CB.valᴴ = pauliMat (singleZ 0) ∧
        CB.val * pauliMat PA * CB.valᴴ =
          (if bB then (-1 : ℂ) else 1) •
            pauliMat (Fin.cases SinglePauli.X
              (fun k : Fin n ↦ if k ∈ l then SinglePauli.I else PA k.succ)) := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨1, false, (cliffordGroup _).one_mem, by simp, ?_⟩
      simp only [Submonoid.coe_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        Bool.false_eq_true, ↓reduceIte, one_smul]
      congr 1; funext j
      cases j using Fin.cases with
      | zero => exact hPA0
      | succ k => simp
    | cons k ks ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨C₀, b₀, hC₀mem, hC₀Z, hC₀X⟩ := ih hl.2
      let P₀ : PauliLabel (n + 1) :=
        Fin.cases SinglePauli.X (fun m : Fin n ↦ if m ∈ ks then SinglePauli.I else PA m.succ)
      have hP₀0 : P₀ 0 = SinglePauli.X := by simp [P₀]
      have h0k : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      have hstep : ∃ (D : Gate (n + 1)) (bD : Bool),
          D ∈ cliffordGroup (n + 1) ∧
          D.val * pauliMat (singleZ 0) * D.valᴴ = pauliMat (singleZ 0) ∧
          D.val * pauliMat P₀ * D.valᴴ =
            (if bD then (-1 : ℂ) else 1) •
              pauliMat (Function.update P₀ k.succ SinglePauli.I) := by
        have hH_Z : (placedH k.succ).val * pauliMat (singleZ 0) * (placedH k.succ).valᴴ =
            pauliMat (singleZ 0) := by
          have h := placedH_conj_pauliMat k.succ (singleZ 0)
          have hne : singleZ (0 : Fin (n + 1)) k.succ = SinglePauli.I :=
            singleZ_ne h0k.symm
          rw [hne] at h
          simp only [hadamardSign_I, hadamardPauli_I, Bool.false_eq_true, ↓reduceIte, one_smul] at h
          rw [h]
          exact congrArg pauliMat (Function.update_eq_self_iff.mpr hne.symm)
        have hS_Z : (placedS k.succ).val * pauliMat (singleZ 0) * (placedS k.succ).valᴴ =
            pauliMat (singleZ 0) := by
          have h := placedS_conj_pauliMat k.succ (singleZ 0)
          have hne : singleZ (0 : Fin (n + 1)) k.succ = SinglePauli.I :=
            singleZ_ne h0k.symm
          rw [hne] at h
          simp only [phaseSSign_I, phaseSPauli_I, Bool.false_eq_true, ↓reduceIte, one_smul] at h
          rw [h]
          exact congrArg pauliMat (Function.update_eq_self_iff.mpr hne.symm)
        have hCN_Z : (placedCNOT 0 k.succ h0k).val * pauliMat (singleZ 0) *
            (placedCNOT 0 k.succ h0k).valᴴ = pauliMat (singleZ 0) := by
          have h := placedCNOT_conj_pauliMat 0 k.succ h0k (singleZ 0)
          have h0 : singleZ (0 : Fin (n + 1)) 0 = SinglePauli.Z := singleZ_self 0
          have hk : singleZ (0 : Fin (n + 1)) k.succ = SinglePauli.I :=
            singleZ_ne h0k.symm
          rw [h0, hk] at h
          simp only [cnotSign_Z_I, cnotPauli_Z_I, Bool.false_eq_true, ↓reduceIte, one_smul] at h
          rw [h]; congr 1; funext j
          by_cases hjk : j = k.succ
          · subst hjk; simp
          · by_cases hj0 : j = 0
            · subst hj0; simp [Function.update_of_ne hjk]
            · simp [Function.update_of_ne hjk, Function.update_of_ne hj0]
        have hCN_clear : ∀ Q₀ : PauliLabel (n + 1),
            Q₀ 0 = SinglePauli.X → Q₀ k.succ = SinglePauli.X →
            (placedCNOT 0 k.succ h0k).val * pauliMat Q₀ *
              (placedCNOT 0 k.succ h0k).valᴴ =
              pauliMat (Function.update Q₀ k.succ SinglePauli.I) := by
          intro Q₀ hq0 hqk
          have h := placedCNOT_conj_pauliMat 0 k.succ h0k Q₀
          rw [hq0, hqk] at h
          simp only [cnotSign_X_X, cnotPauli_X_X, Bool.false_eq_true, ↓reduceIte, one_smul] at h
          rw [h]; congr 1; funext j
          by_cases hjk : j = k.succ
          · subst hjk; simp
          · by_cases hj0 : j = 0
            · subst hj0; simp [Function.update_of_ne hjk, hq0]
            · simp [Function.update_of_ne hjk, Function.update_of_ne hj0]
        cases hkval : P₀ k.succ
        · refine ⟨1, false, (cliffordGroup _).one_mem, by simp, ?_⟩
          simp only [Submonoid.coe_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
            Bool.false_eq_true, ↓reduceIte, one_smul]
          exact congrArg pauliMat (Function.update_eq_self_iff.mpr hkval.symm).symm
        · refine ⟨placedCNOT 0 k.succ h0k, false,
            placedCNOT_mem_cliffordGroup 0 k.succ h0k, hCN_Z, ?_⟩
          simpa using hCN_clear P₀ hP₀0 hkval
        · refine ⟨placedCNOT 0 k.succ h0k * placedS k.succ, true,
            (cliffordGroup _).mul_mem (placedCNOT_mem_cliffordGroup 0 k.succ h0k)
              (placedS_mem_cliffordGroup k.succ), ?_, ?_⟩
          · calc (placedCNOT 0 k.succ h0k * placedS k.succ).val * pauliMat (singleZ 0) *
                  (placedCNOT 0 k.succ h0k * placedS k.succ).valᴴ
                = (placedCNOT 0 k.succ h0k).val *
                    ((placedS k.succ).val * pauliMat (singleZ 0) * (placedS k.succ).valᴴ) *
                    (placedCNOT 0 k.succ h0k).valᴴ := by
                      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
              _ = pauliMat (singleZ 0) := by rw [hS_Z, hCN_Z]
          · have hS1 : (placedS k.succ).val * pauliMat P₀ * (placedS k.succ).valᴴ =
                (-1 : ℂ) • pauliMat (Function.update P₀ k.succ SinglePauli.X) := by
              simpa [hkval] using placedS_conj_pauliMat k.succ P₀
            calc (placedCNOT 0 k.succ h0k * placedS k.succ).val * pauliMat P₀ *
                  (placedCNOT 0 k.succ h0k * placedS k.succ).valᴴ
                = (placedCNOT 0 k.succ h0k).val *
                    ((placedS k.succ).val * pauliMat P₀ * (placedS k.succ).valᴴ) *
                    (placedCNOT 0 k.succ h0k).valᴴ := by
                      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
              _ = (-1 : ℂ) • ((placedCNOT 0 k.succ h0k).val *
                    pauliMat (Function.update P₀ k.succ SinglePauli.X) *
                    (placedCNOT 0 k.succ h0k).valᴴ) := by
                      rw [hS1, Matrix.mul_smul, Matrix.smul_mul]
              _ = (if true then (-1 : ℂ) else 1) •
                    pauliMat (Function.update P₀ k.succ SinglePauli.I) := by
                      rw [hCN_clear _ (by simp [Function.update_of_ne h0k, hP₀0]) (by simp),
                        Function.update_idem]
                      simp
        · refine ⟨placedCNOT 0 k.succ h0k * placedH k.succ, false,
            (cliffordGroup _).mul_mem (placedCNOT_mem_cliffordGroup 0 k.succ h0k)
              (placedH_mem_cliffordGroup k.succ), ?_, ?_⟩
          · calc (placedCNOT 0 k.succ h0k * placedH k.succ).val * pauliMat (singleZ 0) *
                  (placedCNOT 0 k.succ h0k * placedH k.succ).valᴴ
                = (placedCNOT 0 k.succ h0k).val *
                    ((placedH k.succ).val * pauliMat (singleZ 0) * (placedH k.succ).valᴴ) *
                    (placedCNOT 0 k.succ h0k).valᴴ := by
                      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
              _ = pauliMat (singleZ 0) := by rw [hH_Z, hCN_Z]
          · have hH1 : (placedH k.succ).val * pauliMat P₀ * (placedH k.succ).valᴴ =
                pauliMat (Function.update P₀ k.succ SinglePauli.X) := by
              simpa [hkval] using placedH_conj_pauliMat k.succ P₀
            calc (placedCNOT 0 k.succ h0k * placedH k.succ).val * pauliMat P₀ *
                  (placedCNOT 0 k.succ h0k * placedH k.succ).valᴴ
                = (placedCNOT 0 k.succ h0k).val *
                    ((placedH k.succ).val * pauliMat P₀ * (placedH k.succ).valᴴ) *
                    (placedCNOT 0 k.succ h0k).valᴴ := by
                      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
              _ = pauliMat (Function.update P₀ k.succ SinglePauli.I) := by
                    rw [hH1,
                      hCN_clear _ (by simp [Function.update_of_ne h0k, hP₀0]) (by simp),
                      Function.update_idem]
              _ = (if false then (-1 : ℂ) else 1) •
                    pauliMat (Function.update P₀ k.succ SinglePauli.I) := by simp
      obtain ⟨D, bD, hDmem, hDZ, hDX⟩ := hstep
      refine ⟨D * C₀, xor bD b₀, (cliffordGroup _).mul_mem hDmem hC₀mem, ?_, ?_⟩
      · calc (D * C₀).val * pauliMat (singleZ 0) * (D * C₀).valᴴ
            = D.val * (C₀.val * pauliMat (singleZ 0) * C₀.valᴴ) * D.valᴴ := by
                simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliMat (singleZ 0) := by rw [hC₀Z, hDZ]
      · calc (D * C₀).val * pauliMat PA * (D * C₀).valᴴ
            = D.val * (C₀.val * pauliMat PA * C₀.valᴴ) * D.valᴴ := by
                simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
          _ = (if b₀ then (-1 : ℂ) else 1) • (D.val * pauliMat P₀ * D.valᴴ) := by
                rw [hC₀X, Matrix.mul_smul, Matrix.smul_mul]
          _ = (if xor bD b₀ then (-1 : ℂ) else 1) •
                pauliMat (Function.update P₀ k.succ SinglePauli.I) := by
                rw [hDX, smul_smul]; congr 1; cases bD <;> cases b₀ <;> simp
          _ = _ := by
                congr 2; funext j
                cases j using Fin.cases with
                | zero => simp [Function.update_of_ne h0k, hP₀0]
                | succ m =>
                  by_cases hmk : m = k
                  · subst hmk; simp
                  · simp [P₀, hmk]
  obtain ⟨CB, bB, hCBmem, hCBZ, hCBX⟩ := hclear (List.finRange n) (List.nodup_finRange n)
  have hPB_eq :
      Fin.cases SinglePauli.X
        (fun k : Fin n ↦ if k ∈ List.finRange n then SinglePauli.I else PA k.succ) =
      singleX 0 := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ k => simp [List.mem_finRange, Fin.succ_ne_zero k]
  rw [hPB_eq] at hCBX
  let bTot := xor bB bA
  let CZ : Gate (n + 1) := if bTot then pauliGate (singleZ 0) else 1
  have hCZmem : CZ ∈ cliffordGroup (n + 1) := by
    dsimp only [CZ]; split_ifs
    · exact pauliGate_singleZ_mem_cliffordGroup 0
    · exact (cliffordGroup _).one_mem
  refine ⟨CZ * (CB * CA),
    (cliffordGroup _).mul_mem hCZmem ((cliffordGroup _).mul_mem hCBmem hCAmem), ?_, ?_⟩
  · have hCZZ : CZ.val * pauliMat (singleZ 0) * CZ.valᴴ = pauliMat (singleZ 0) := by
      dsimp only [CZ]; cases bTot
      · simp
      · simp only [↓reduceIte, coe_pauliGate, conjTranspose_pauliMat,
          pauliMat_mul_self, Matrix.one_mul]
    calc (CZ * (CB * CA)).val * pauliMat (singleZ 0) * (CZ * (CB * CA)).valᴴ
        = CZ.val * (CB.val * (CA.val * pauliMat (singleZ 0) * CA.valᴴ) * CB.valᴴ) *
            CZ.valᴴ := by
            simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = pauliMat (singleZ 0) := by rw [hCAZ, hCBZ, hCZZ]
  · have hCBCA : (CB * CA).val * ((if bX then (-1 : ℂ) else 1) • pauliMat PX) *
        (CB * CA).valᴴ = (if bTot then (-1 : ℂ) else 1) • pauliMat (singleX 0) := by
      calc (CB * CA).val * ((if bX then (-1 : ℂ) else 1) • pauliMat PX) * (CB * CA).valᴴ
          = CB.val * (CA.val * ((if bX then (-1 : ℂ) else 1) • pauliMat PX) * CA.valᴴ) *
              CB.valᴴ := by
                simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
        _ = (if bA then (-1 : ℂ) else 1) • (CB.val * pauliMat PA * CB.valᴴ) := by
              rw [hCAX, Matrix.mul_smul, Matrix.smul_mul]
        _ = (if bTot then (-1 : ℂ) else 1) • pauliMat (singleX 0) := by
              rw [hCBX, smul_smul]; congr 1; dsimp only [bTot]; cases bA <;> cases bB <;> simp
    calc (CZ * (CB * CA)).val * ((if bX then (-1 : ℂ) else 1) • pauliMat PX) *
          (CZ * (CB * CA)).valᴴ
        = CZ.val * ((CB * CA).val * ((if bX then (-1 : ℂ) else 1) • pauliMat PX) *
            (CB * CA).valᴴ) * CZ.valᴴ := by
              simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = (if bTot then (-1 : ℂ) else 1) •
            (CZ.val * pauliMat (singleX 0) * CZ.valᴴ) := by
              rw [hCBCA, Matrix.mul_smul, Matrix.smul_mul]
      _ = pauliMat (singleX 0) := by
            dsimp only [CZ]
            cases bTot
            · simp
            · simp only [↓reduceIte, coe_pauliGate, conjTranspose_pauliMat]
              rw [pauliMat_conj_pauliMat, pauliSympInner_singleZ_singleX, ZMod.val_one,
                pow_one, smul_smul, neg_mul_neg, one_mul, one_smul]

private lemma normalizes_pauli_of_place_succEmb {n : ℕ} {Q2 : Gate (n + 1)} {Q' : Gate n}
    (hQ' : Q2 = place (Fin.succEmb n) Q')
    (hQ2_norm : ∀ P : PauliLabel (n + 1), ∃ (b : Bool) (P' : PauliLabel (n + 1)),
      Q2.val * pauliMat P * Q2.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P') :
    ∀ P : PauliLabel n, ∃ (b : Bool) (P' : PauliLabel n),
      Q'.val * pauliMat P * Q'.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P' := by
  intro P
  let Plift : PauliLabel (n + 1) := Fin.cons SinglePauli.I P
  obtain ⟨b, P', hP'⟩ := hQ2_norm Plift
  have hblock : ∀ y x : Fin n → Bool,
      (Q2.val * pauliMat Plift * Q2.valᴴ) (Fin.cons false y) (Fin.cons false x) =
        (Q'.val * pauliMat P * Q'.valᴴ) y x := by
    intro y x
    rw [hQ']
    have hpl : ∀ u v : Fin (n + 1) → Bool,
        (place (Fin.succEmb n) Q').val u v =
          if u 0 = v 0 then Q'.val (u ∘ Fin.succ) (v ∘ Fin.succ) else 0 := by
      intro u v
      rw [place_apply]
      have hiff : (∀ j : Fin (n + 1), (¬∃ i : Fin n, Fin.succEmb n i = j) → u j = v j) ↔
          u 0 = v 0 := by
        constructor
        · intro h; exact h 0 (fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i hi)
        · intro h0 j hj
          cases j using Fin.cases with
          | zero => exact h0
          | succ m => exact (hj ⟨m, rfl⟩).elim
      rw [if_congr hiff rfl rfl]
      split_ifs <;> rfl
    have hPlift : ∀ u v : Fin (n + 1) → Bool,
        pauliMat Plift u v =
          if u 0 = v 0 then pauliMat P (u ∘ Fin.succ) (v ∘ Fin.succ) else 0 := by
      intro u v
      rw [pauliMat_apply, pauliMat_apply, Fin.prod_univ_succ]
      simp only [Plift, Fin.cons_zero, Fin.cons_succ, SinglePauli.toMatrix_I, Matrix.one_apply]
      split_ifs <;> simp
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, conjTranspose_apply, hpl, hPlift]
    let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm
    have hcomp : ∀ (b : Bool) (v : Fin n → Bool),
        Fin.cons (α := fun _ ↦ Bool) b v ∘ Fin.succ = v := fun b v ↦
      funext fun i ↦ by simp
    rw [Fintype.sum_equiv eqv _ (fun p : Bool × (Fin n → Bool) ↦
      (∑ q : Bool × (Fin n → Bool),
        (if false = q.1 then Q'.val y q.2 else 0) *
          (if q.1 = p.1 then pauliMat P q.2 p.2 else 0)) *
        star (if false = p.1 then Q'.val x p.2 else 0))
      (fun z ↦ by
        obtain ⟨pz, hpz⟩ : ∃ pz, eqv z = pz := ⟨eqv z, rfl⟩
        have hz : z = Fin.cons pz.1 pz.2 := by
          rw [← hpz]; exact ((Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).apply_symm_apply z).symm
        rw [hpz, hz]
        simp only [Fin.cons_zero, hcomp]
        congr 1
        exact Fintype.sum_equiv eqv _
          (fun q : Bool × (Fin n → Bool) ↦
            (if false = q.1 then Q'.val y q.2 else 0) *
              (if q.1 = pz.1 then pauliMat P q.2 pz.2 else 0))
          (fun w ↦ by
            obtain ⟨pw, hpw⟩ : ∃ pw, eqv w = pw := ⟨eqv w, rfl⟩
            have hw : w = Fin.cons pw.1 pw.2 := by
              rw [← hpw]
              exact ((Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).apply_symm_apply w).symm
            rw [hpw, hw]
            simp only [Fin.cons_zero, hcomp]))]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, star_zero, mul_zero, sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp
  have hP'0 : P' 0 = SinglePauli.I ∨ P' 0 = SinglePauli.Z := by
    by_contra h
    push Not at h
    have h00 : SinglePauli.toMatrix (P' 0) false false = 0 := by
      cases h0 : P' 0 <;> simp_all [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply]
    have hzero : Q'.val * pauliMat P * Q'.valᴴ = 0 := by
      ext y x
      rw [← hblock y x, hP', Matrix.smul_apply, smul_eq_mul, pauliMat_apply, Fin.prod_univ_succ]
      simp [h00]
    have hsq : (Q'.val * pauliMat P * Q'.valᴴ) * (Q'.val * pauliMat P * Q'.valᴴ) = 1 := by
      have hQ'1 : Q'.valᴴ * Q'.val = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q'.2
      have hQ'2 : Q'.val * Q'.valᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q'.2
      calc (Q'.val * pauliMat P * Q'.valᴴ) * (Q'.val * pauliMat P * Q'.valᴴ)
          = Q'.val * pauliMat P * (Q'.valᴴ * Q'.val) * pauliMat P * Q'.valᴴ := by
              simp only [Matrix.mul_assoc]
        _ = Q'.val * (pauliMat P * pauliMat P) * Q'.valᴴ := by
              simp only [hQ'1, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [pauliMat_mul_self, Matrix.mul_one, hQ'2]
    rw [hzero, Matrix.zero_mul] at hsq
    have h10 := congrFun₂ hsq (fun _ ↦ false) (fun _ ↦ false)
    simp at h10
  refine ⟨b, P' ∘ Fin.succ, ?_⟩
  ext y x
  rw [← hblock y x, hP', Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    pauliMat_apply, pauliMat_apply, Fin.prod_univ_succ]
  have h1 : SinglePauli.toMatrix (P' 0) false false = 1 := by
    rcases hP'0 with h0 | h0 <;> simp [h0, Cslib.Quantum.pauliZ_apply]
  simp [h1]

/-- **Clifford Normalizer Theorem**: an $n$-qubit unitary $Q \in \mathcal{U}_n$ equals
$e^{i\phi} C$ for some $C \in \mathcal{C}_n$ if and only if $Q$ maps every $P \in \mathcal{P}_n$
to $\pm P'$ under conjugation. -/
theorem mem_u1_mul_cliffordGroup_iff_normalizes_pauli {n : ℕ} (Q : Gate n) :
    (∃ (φ : ℝ) (C : Gate n), C ∈ cliffordGroup n ∧
        Q.val = Complex.exp (Complex.I * φ) • C.val) ↔
      ∀ P : PauliLabel n, ∃ (b : Bool) (P' : PauliLabel n),
        Q.val * pauliMat P * Q.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P' := by
  constructor
  · rintro ⟨φ, C, hC, hQ⟩ P
    obtain ⟨b, P', hP'⟩ := clifford_conj_pauli hC P
    refine ⟨b, P', ?_⟩
    rw [hQ, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have h1 : Complex.exp (Complex.I * φ) * star (Complex.exp (Complex.I * φ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + (starRingEnd ℂ) (Complex.I * (φ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    rw [mul_comm, h1, one_smul, hP']
  · induction n with
    | zero =>
      intro _
      let c : ℂ := Q.val Fin.elim0 Fin.elim0
      have hc : ‖c‖ = 1 := by
        have hU := congrFun₂ (Matrix.mem_unitaryGroup_iff.mp Q.2) Fin.elim0 Fin.elim0
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at hU
        have hsum : (∑ z : Fin 0 → Bool, Q.val Fin.elim0 z * star (Q.val Fin.elim0 z)) =
            c * star c := by
          rw [Finset.sum_eq_single Fin.elim0]
          · intro z _ hz; exact (hz (Subsingleton.elim z Fin.elim0)).elim
          · intro h; exact (h (mem_univ _)).elim
        rw [show (∑ x, Q.val Fin.elim0 x * (star Q.val) x Fin.elim0) = c * star c from by
          simpa [star_eq_conjTranspose, conjTranspose_apply] using hsum] at hU
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hU
        have hsq : ‖c‖ ^ 2 = 1 := by exact_mod_cast hU
        have hsqrt := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsqrt
      refine ⟨Complex.arg c, 1, (cliffordGroup 0).one_mem, ?_⟩
      ext y x
      have hy : y = Fin.elim0 := Subsingleton.elim y Fin.elim0
      have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
      subst hy; subst hx
      have hexp : Complex.exp (Complex.I * (Complex.arg c : ℂ)) = c := by
        have := Complex.norm_mul_exp_arg_mul_I c
        rw [hc, Complex.ofReal_one, one_mul, mul_comm] at this
        exact this
      simp [c, hexp]
    | succ n ih =>
      intro hQ
      obtain ⟨C1, hC1_mem, hQ1_Z⟩ := exists_clifford_fix_Z0 Q hQ
      let Q1 : Gate (n + 1) := C1 * Q
      have hQ1_norm := normalizes_pauli_mul_left hC1_mem hQ
      obtain ⟨bX, PX, hPX⟩ := hQ1_norm (singleX 0)
      have hPX_anti : pauliSympInner (singleZ 0) PX = 1 := by
        have hanti0 : pauliMat (singleZ (0 : Fin (n + 1))) * pauliMat (singleX 0) =
            (-1 : ℂ) • (pauliMat (singleX 0) * pauliMat (singleZ 0)) := by
          rw [pauliMat_comm, pauliSympInner_singleZ_singleX, ZMod.val_one, pow_one]
        have hQ1_u : Q1.valᴴ * Q1.val = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q1.2
        have hconj :
            (Q1.val * pauliMat (singleZ 0) * Q1.valᴴ) * (Q1.val * pauliMat (singleX 0) * Q1.valᴴ) =
            (-1 : ℂ) • ((Q1.val * pauliMat (singleX 0) * Q1.valᴴ) *
              (Q1.val * pauliMat (singleZ 0) * Q1.valᴴ)) := by
          have hL : (Q1.val * pauliMat (singleZ 0) * Q1.valᴴ) *
              (Q1.val * pauliMat (singleX 0) * Q1.valᴴ) =
              Q1.val * (pauliMat (singleZ 0) * pauliMat (singleX 0)) * Q1.valᴴ := by
            calc _ = Q1.val * pauliMat (singleZ 0) * (Q1.valᴴ * Q1.val) *
                  pauliMat (singleX 0) * Q1.valᴴ := by simp only [Matrix.mul_assoc]
              _ = _ := by simp only [hQ1_u, Matrix.mul_one, Matrix.mul_assoc]
          have hR : (Q1.val * pauliMat (singleX 0) * Q1.valᴴ) *
              (Q1.val * pauliMat (singleZ 0) * Q1.valᴴ) =
              Q1.val * (pauliMat (singleX 0) * pauliMat (singleZ 0)) * Q1.valᴴ := by
            calc _ = Q1.val * pauliMat (singleX 0) * (Q1.valᴴ * Q1.val) *
                  pauliMat (singleZ 0) * Q1.valᴴ := by simp only [Matrix.mul_assoc]
              _ = _ := by simp only [hQ1_u, Matrix.mul_one, Matrix.mul_assoc]
          rw [hL, hR, hanti0, Matrix.mul_smul, Matrix.smul_mul]
        rw [hQ1_Z, hPX, Matrix.mul_smul, Matrix.smul_mul, pauliMat_comm (singleZ 0) PX,
          smul_smul, smul_smul] at hconj
        have htr := congrArg (fun M ↦ (M * (pauliMat PX * pauliMat (singleZ 0))ᴴ).trace) hconj
        have hU : (pauliMat PX * pauliMat (singleZ 0)) *
            (pauliMat PX * pauliMat (singleZ 0))ᴴ = 1 := by
          rw [conjTranspose_mul, conjTranspose_pauliMat, conjTranspose_pauliMat]
          calc pauliMat PX * pauliMat (singleZ 0) * (pauliMat (singleZ 0) * pauliMat PX)
              = pauliMat PX * (pauliMat (singleZ 0) * pauliMat (singleZ 0)) * pauliMat PX := by
                  simp only [Matrix.mul_assoc]
            _ = 1 := by rw [pauliMat_mul_self, Matrix.mul_one, pauliMat_mul_self]
        simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, hU, Matrix.trace_one, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin] at htr
        have hpow : ((-1 : ℂ) ^ (pauliSympInner (singleZ 0) PX).val) = -1 := by
          have hcast : ((2 ^ (n + 1) : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (pow_ne_zero (n + 1) (by norm_num))
          have hsb : (if bX then (-1 : ℂ) else 1) ≠ 0 := by cases bX <;> norm_num
          have h1 := mul_right_cancel₀ hcast htr
          apply mul_left_cancel₀ hsb
          linear_combination h1
        have h0 : (0 : ZMod 2).val = 0 := rfl
        have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hcases (pauliSympInner (singleZ 0) PX) with ha | ha
        · simp [ha, h0] at hpow; norm_num at hpow
        · exact ha
      have hPX0 : PX 0 = SinglePauli.X ∨ PX 0 = SinglePauli.Y := by
        rw [pauliSympInner_singleZ_eq] at hPX_anti
        cases h : PX 0 <;> simp [h] at hPX_anti
        · exact Or.inl rfl
        · exact Or.inr rfl
      obtain ⟨C2, hC2_mem, hC2_Z, hC2_X⟩ := exists_clifford_fix_X0_fixing_Z0 bX PX hPX0
      let Q2 : Gate (n + 1) := C2 * Q1
      have hQ2_norm := normalizes_pauli_mul_left hC2_mem hQ1_norm
      have hQ2_Z : Q2.val * pauliMat (singleZ 0) * Q2.valᴴ = pauliMat (singleZ 0) := by
        calc Q2.val * pauliMat (singleZ 0) * Q2.valᴴ
            = C2.val * (Q1.val * pauliMat (singleZ 0) * Q1.valᴴ) * C2.valᴴ := by
                simp only [Q2, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliMat (singleZ 0) := by rw [hQ1_Z, hC2_Z]
      have hQ2_X : Q2.val * pauliMat (singleX 0) * Q2.valᴴ = pauliMat (singleX 0) := by
        calc Q2.val * pauliMat (singleX 0) * Q2.valᴴ
            = C2.val * (Q1.val * pauliMat (singleX 0) * Q1.valᴴ) * C2.valᴴ := by
                simp only [Q2, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliMat (singleX 0) := by rw [hPX, hC2_X]
      obtain ⟨Q', hQ'⟩ := exists_place_succEmb_of_comm_Z0_X0 Q2 hQ2_Z hQ2_X
      have hQ'_norm := normalizes_pauli_of_place_succEmb hQ' hQ2_norm
      obtain ⟨φ, C', hC'mem, hQ'eq⟩ := ih Q' hQ'_norm
      let C_lift : Gate (n + 1) := place (Fin.succEmb n) C'
      have hClift_mem : C_lift ∈ cliffordGroup (n + 1) := place_succEmb_mem_cliffordGroup hC'mem
      have hQ2_eq : Q2.val = Complex.exp (Complex.I * φ) • C_lift.val := by
        rw [hQ']
        ext y x
        rw [place_apply, Matrix.smul_apply, smul_eq_mul, place_apply]
        split_ifs with h
        · rw [hQ'eq, Matrix.smul_apply, smul_eq_mul]
        · simp
      let C_final : Gate (n + 1) := (C2 * C1)⁻¹ * C_lift
      refine ⟨φ, C_final,
        (cliffordGroup _).mul_mem
          ((cliffordGroup _).inv_mem ((cliffordGroup _).mul_mem hC2_mem hC1_mem)) hClift_mem, ?_⟩
      have hQ_eq : Q = (C2 * C1)⁻¹ * Q2 := by
        simp [Q2, Q1, mul_assoc]
      rw [hQ_eq, Submonoid.coe_mul, hQ2_eq, Matrix.mul_smul, ← Submonoid.coe_mul]

end Papers.arxiv_2110_10292
