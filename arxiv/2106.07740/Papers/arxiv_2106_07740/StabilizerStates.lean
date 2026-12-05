module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07740.CliffordGates
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer State Closure, Concrete Stabilizer States, and Pauli Projections

This module proves:

* Closure of `IsStabilizerState` under Clifford unitaries, coordinate reindexing, and tensor
  products.
* Concrete stabilizer state recognitions: computational basis states `ket`, `ket0`, `ket1`,
  `ketPlus`, canonical states `canonicalTwoStabState n a b`, GHZ-phase states
  $2^{-1/2}(|0^n\rangle + i^\alpha |1^n\rangle)$, binary linear-subspace states `subspaceState L`,
  $|E_m\rangle$ (`evenWeightState m`), and $|K_m\rangle$ (`czEvenWeightState m`).
* Closure of stabilizer states (up to scalar) under Hermitian Pauli projections
  `pauliProj P = (1/2)(I + P)` and single-qubit `⟨0|`-contraction.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix Submodule
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_s (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod4_cases_s (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
private lemma zmod2_add_self_s (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma fun_zmod2_add_self_s {α : Type*} (x : α → ZMod 2) : x + x = 0 :=
  funext fun q ↦ zmod2_add_self_s (x q)

private lemma neg_one_pow_zmod2_add_s (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases_s a with rfl | rfl <;> rcases zmod2_cases_s b with rfl | rfl <;>
    simp [zmod2_add_self_s, ZMod.val_one]

private lemma prod_neg_one_pow_val_s {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add_s, ih]

private lemma I_pow_mod_four_s (n : ℕ) : (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod4_add_s (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [← pow_add, I_pow_mod_four_s (a + b).val, I_pow_mod_four_s (a.val + b.val)]
  congr 1; revert a b; decide

/-! ### 1. Closure of stabilizer states under Cliffords, reindexing, and tensor products -/

section StabilizerClosure

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A Clifford unitary maps stabilizer states to stabilizer states. -/
theorem isStabilizerState_toEuclideanLin_of_clifford
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : IsCliffordUnitary U)
    {ψ : QubitHilbert ι} (hψ : IsStabilizerState ψ) :
    IsStabilizerState (Matrix.toEuclideanLin U ψ) := by
  rcases isStabilizerState_iff.mp hψ with ⟨hnorm, C, hC0, hψC⟩
  refine isStabilizerState_iff.mpr
    ⟨by rw [norm_toEuclideanLin_of_mem_unitary hU.mem_unitaryGroup, hnorm], ?_⟩
  choose f hf using hU.conj_pauli
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.mem_unitaryGroup
  have hf_mul : ∀ P Q : PauliOp ι, f (P * Q) = f P * f Q := fun P Q ↦ by
    apply PauliOp.toMatrix_injective
    rw [PauliOp.toMatrix_mul, ← hf P, ← hf Q, ← hf (P * Q), PauliOp.toMatrix_mul]
    calc
      U * (P.toMatrix * Q.toMatrix) * Uᴴ
        = U * P.toMatrix * (Uᴴ * U) * Q.toMatrix * Uᴴ := by
          rw [hUU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = U * P.toMatrix * Uᴴ * (U * Q.toMatrix * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hf_one : f 1 = 1 := by
    apply PauliOp.toMatrix_injective
    rw [← hf 1, PauliOp.toMatrix_one, Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU.mem_unitaryGroup
  have hf_negOne : f PauliOp.negOne = PauliOp.negOne := by
    apply PauliOp.toMatrix_injective
    rw [← hf PauliOp.negOne, PauliOp.toMatrix_negOne, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, ← Matrix.star_eq_conjTranspose]
    exact congrArg Neg.neg (Matrix.mem_unitaryGroup_iff.mp hU.mem_unitaryGroup)
  let φ : PauliOp ι →* PauliOp ι := { toFun := f, map_one' := hf_one, map_mul' := hf_mul }
  have hφ_inj : Function.Injective φ := by
    intro P Q hPQ
    apply PauliOp.toMatrix_injective
    have h1 : U * P.toMatrix * Uᴴ = U * Q.toMatrix * Uᴴ := by
      rw [hf P, hf Q]; exact congrArg PauliOp.toMatrix hPQ
    calc
      P.toMatrix = (Uᴴ * U) * P.toMatrix * (Uᴴ * U) := by
        rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * P.toMatrix * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * Q.toMatrix * Uᴴ) * U := by rw [h1]
      _ = (Uᴴ * U) * Q.toMatrix * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Q.toMatrix := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  let C' : StabilizerCode ι :=
    { stabilizer := C.stabilizer.map φ
      comm_stabilizer := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact (C.comm_stabilizer hP hQ).map φ
      negOne_notMem := by
        rintro ⟨P, hP, hEq⟩
        have hPneg : P = PauliOp.negOne := hφ_inj (hEq.trans hf_negOne.symm)
        exact C.negOne_notMem (hPneg ▸ hP) }
  refine ⟨C', ?_, ?_⟩
  · have hcard : Nat.card C'.stabilizer = Nat.card C.stabilizer :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : C.stabilizer ↦ (⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩ : C'.stabilizer))
        ⟨fun x y h ↦ Subtype.ext (hφ_inj (congrArg Subtype.val h)),
          fun ⟨_, P, hP, rfl⟩ ↦ ⟨⟨P, hP⟩, rfl⟩⟩).symm
    rw [C'.natCard_stabilizer, C.natCard_stabilizer] at hcard
    have hfr := Nat.pow_right_injective (by norm_num) hcard
    rw [StabilizerCode.numLogicalQubits_def, hfr, ← StabilizerCode.numLogicalQubits_def, hC0]
  · rw [StabilizerCode.mem_codeSubspace_iff]
    rintro _ ⟨P, hP, rfl⟩
    rw [PauliOp.toLin_def]
    change Matrix.toEuclideanLin (f P).toMatrix (Matrix.toEuclideanLin U ψ) =
      Matrix.toEuclideanLin U ψ
    rw [← hf P, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc, hUU,
      Matrix.mul_one, toEuclideanLin_mul_apply]
    have hPψ : Matrix.toEuclideanLin P.toMatrix ψ = ψ := by
      rw [← PauliOp.toLin_def]
      exact (StabilizerCode.mem_codeSubspace_iff.mp hψC) P hP
    rw [hPψ]

/-- Reindexing qubits preserves `IsStabilizerState`. -/
theorem isStabilizerState_reindex (e : ι ≃ κ) {ψ : QubitHilbert ι} (hψ : IsStabilizerState ψ) :
    IsStabilizerState (reindexState e ψ) := by
  rcases isStabilizerState_iff.mp hψ with ⟨hnorm, C, hC0, hψC⟩
  refine isStabilizerState_iff.mpr ⟨by rw [norm_reindexState, hnorm], ?_⟩
  let φ : PauliOp ι ≃* PauliOp κ :=
    { toFun P := ⟨P.phase, fun k ↦ P.xVec (e.symm k), fun k ↦ P.zVec (e.symm k)⟩
      invFun Q := ⟨Q.phase, fun i ↦ Q.xVec (e i), fun i ↦ Q.zVec (e i)⟩
      left_inv P := by ext i <;> simp
      right_inv Q := by ext k <;> simp
      map_mul' P Q := by
        ext k
        · simp only [PauliOp.phase_mul]
          congr 3
          exact congrArg ZMod.val (Fintype.sum_equiv e.symm
            (fun k ↦ P.zVec (e.symm k) * Q.xVec (e.symm k))
            (fun i ↦ P.zVec i * Q.xVec i) (fun _ ↦ rfl)).symm
        · rfl
        · rfl }
  let C' : StabilizerCode κ :=
    { stabilizer := C.stabilizer.map φ.toMonoidHom
      comm_stabilizer := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact (C.comm_stabilizer hP hQ).map φ.toMonoidHom
      negOne_notMem := by
        rintro ⟨P, hP, hEq⟩
        have hPneg : P = PauliOp.negOne := by
          apply φ.injective
          change φ.toMonoidHom P = _
          rw [hEq]
          ext k
          · simp [φ, PauliOp.phase_negOne]
          · simp [φ, PauliOp.xVec_negOne]
          · simp [φ, PauliOp.zVec_negOne]
        exact C.negOne_notMem (hPneg ▸ hP) }
  refine ⟨C', ?_, ?_⟩
  · have hcard : Nat.card C'.stabilizer = Nat.card C.stabilizer :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : C.stabilizer ↦ (⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩ : C'.stabilizer))
        ⟨fun x y h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)),
          fun ⟨_, P, hP, rfl⟩ ↦ ⟨⟨P, hP⟩, rfl⟩⟩).symm
    rw [C'.natCard_stabilizer, C.natCard_stabilizer] at hcard
    have hfr := Nat.pow_right_injective (by norm_num) hcard
    rw [StabilizerCode.numLogicalQubits_def, hfr, ← Fintype.card_congr e,
      ← StabilizerCode.numLogicalQubits_def, hC0]
  · rw [StabilizerCode.mem_codeSubspace_iff]
    rintro _ ⟨P, hP, rfl⟩
    ext y
    rw [pauliOp_toLin_apply, reindexState_apply, reindexState_apply]
    have hPψ := congrArg (fun v : QubitHilbert ι ↦ v.ofLp (y ∘ e))
      ((StabilizerCode.mem_codeSubspace_iff.mp hψC) P hP)
    rw [pauliOp_toLin_apply] at hPψ
    have hcomp : (y + (φ.toMonoidHom P).xVec) ∘ e = (y ∘ e) + P.xVec :=
      funext fun i ↦ by simp [φ]
    rw [hcomp]
    have hprod : (∏ k : κ, (-1 : ℂ) ^
          ((φ.toMonoidHom P).zVec k * (y k + (φ.toMonoidHom P).xVec k)).val) =
        ∏ i : ι, (-1 : ℂ) ^ (P.zVec i * ((y ∘ e) i + P.xVec i)).val :=
      Fintype.prod_equiv e.symm _ _ fun k ↦ by simp [φ]
    rw [hprod]
    exact hPψ

/-- Tensor product of two stabilizer states is a stabilizer state. -/
theorem isStabilizerState_tensorProd {ψ : QubitHilbert ι} {φ : QubitHilbert κ}
    (hψ : IsStabilizerState ψ) (hφ : IsStabilizerState φ) :
    IsStabilizerState (tensorProd ψ φ) := by
  rcases isStabilizerState_iff.mp hψ with ⟨hnψ, C₁, hC₁, hψC⟩
  rcases isStabilizerState_iff.mp hφ with ⟨hnφ, C₂, hC₂, hφC⟩
  refine isStabilizerState_iff.mpr ⟨by rw [norm_tensorProd, hnψ, hnφ, mul_one], ?_⟩
  let embed : PauliOp ι × PauliOp κ →* PauliOp (ι ⊕ κ) :=
    { toFun p := ⟨p.1.phase + p.2.phase, Sum.elim p.1.xVec p.2.xVec, Sum.elim p.1.zVec p.2.zVec⟩
      map_one' := by
        refine PauliOp.ext (by simp [PauliOp.phase_one]) (funext fun x ↦ ?_) (funext fun x ↦ ?_)
        · cases x <;> simp [PauliOp.xVec_one]
        · cases x <;> simp [PauliOp.zVec_one]
      map_mul' p q := by
        ext x
        · simp only [PauliOp.phase_mul, Prod.fst_mul, Prod.snd_mul, Fintype.sum_sum_type,
            Sum.elim_inl, Sum.elim_inr]
          have hd : ∀ a b : ZMod 2,
              2 * ((a + b).val : ZMod 4) = 2 * (a.val : ZMod 4) + 2 * (b.val : ZMod 4) := by decide
          rw [hd]; ring
        · cases x <;> rfl
        · cases x <;> rfl }
  let C₁₂ : StabilizerCode (ι ⊕ κ) :=
    { stabilizer := (C₁.stabilizer.prod C₂.stabilizer).map embed
      comm_stabilizer := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact (show Commute p q from
          Prod.ext (C₁.comm_stabilizer hp.1 hq.1) (C₂.comm_stabilizer hp.2 hq.2)).map embed
      negOne_notMem := by
        rintro ⟨⟨P, Q⟩, ⟨hP, hQ⟩, hEq⟩
        have hPx : P.xVec = 0 := funext fun i ↦ by
          simpa [embed, PauliOp.xVec_negOne] using congrFun (congrArg PauliOp.xVec hEq) (Sum.inl i)
        have hPz : P.zVec = 0 := funext fun i ↦ by
          simpa [embed, PauliOp.zVec_negOne] using congrFun (congrArg PauliOp.zVec hEq) (Sum.inl i)
        have hQx : Q.xVec = 0 := funext fun k ↦ by
          simpa [embed, PauliOp.xVec_negOne] using congrFun (congrArg PauliOp.xVec hEq) (Sum.inr k)
        have hQz : Q.zVec = 0 := funext fun k ↦ by
          simpa [embed, PauliOp.zVec_negOne] using congrFun (congrArg PauliOp.zVec hEq) (Sum.inr k)
        have hP1 : P = 1 := C₁.eq_one_of_symplecticVec_eq_zero hP (by
          ext i <;> simp [PauliOp.symplecticVec_apply, hPx, hPz])
        have hQ1 : Q = 1 := C₂.eq_one_of_symplecticVec_eq_zero hQ (by
          ext k <;> simp [PauliOp.symplecticVec_apply, hQx, hQz])
        subst hP1; subst hQ1
        rw [show (1, 1) = (1 : PauliOp ι × PauliOp κ) from rfl, map_one] at hEq
        exact PauliOp.negOne_ne_one hEq.symm }
  refine ⟨C₁₂, ?_, ?_⟩
  · have hinj :
        Set.InjOn embed (C₁.stabilizer.prod C₂.stabilizer : Set (PauliOp ι × PauliOp κ)) := by
      rintro ⟨P₁, Q₁⟩ ⟨hP₁, hQ₁⟩ ⟨P₂, Q₂⟩ ⟨hP₂, hQ₂⟩ hEq
      have hP : P₁ = P₂ := C₁.injOn_symplecticVec_stabilizer hP₁ hP₂ (by
        ext i
        · simp only [PauliOp.symplecticVec_apply]
          exact congrFun (congrArg PauliOp.xVec hEq) (Sum.inl i)
        · simp only [PauliOp.symplecticVec_apply]
          exact congrFun (congrArg PauliOp.zVec hEq) (Sum.inl i))
      have hQ : Q₁ = Q₂ := C₂.injOn_symplecticVec_stabilizer hQ₁ hQ₂ (by
        ext k
        · simp only [PauliOp.symplecticVec_apply]
          exact congrFun (congrArg PauliOp.xVec hEq) (Sum.inr k)
        · simp only [PauliOp.symplecticVec_apply]
          exact congrFun (congrArg PauliOp.zVec hEq) (Sum.inr k))
      exact Prod.ext hP hQ
    have hcard : Nat.card C₁₂.stabilizer = Nat.card C₁.stabilizer * Nat.card C₂.stabilizer := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.ofBijective
        (fun x : C₁.stabilizer × C₂.stabilizer ↦
          (⟨embed (x.1.1, x.2.1), ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩, rfl⟩⟩ : C₁₂.stabilizer))
        ⟨fun x y h ↦ by
          have := hinj ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩ (congrArg Subtype.val h)
          exact Prod.ext (Subtype.ext (congrArg Prod.fst this))
            (Subtype.ext (congrArg Prod.snd this)),
          fun ⟨_, ⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩ ↦ ⟨(⟨P, hP⟩, ⟨Q, hQ⟩), rfl⟩⟩).symm
    rw [C₁₂.natCard_stabilizer, C₁.natCard_stabilizer, C₂.natCard_stabilizer, ← pow_add] at hcard
    have hfr := Nat.pow_right_injective (by norm_num) hcard
    have h1 := C₁.finrank_symplecticSubspace_le_card
    have h2 := C₂.finrank_symplecticSubspace_le_card
    rw [StabilizerCode.numLogicalQubits_def] at hC₁ hC₂ ⊢
    rw [hfr, Fintype.card_sum]; omega
  · rw [StabilizerCode.mem_codeSubspace_iff]
    rintro _ ⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩
    ext x
    rw [pauliOp_toLin_apply, tensorProd_apply, tensorProd_apply]
    have hPx := congrArg (fun v : QubitHilbert ι ↦ v.ofLp (x ∘ Sum.inl))
      ((StabilizerCode.mem_codeSubspace_iff.mp hψC) P hP)
    have hQx := congrArg (fun v : QubitHilbert κ ↦ v.ofLp (x ∘ Sum.inr))
      ((StabilizerCode.mem_codeSubspace_iff.mp hφC) Q hQ)
    rw [pauliOp_toLin_apply] at hPx hQx
    have hI : Complex.I ^ (embed (P, Q)).phase.val =
        Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val := I_pow_zmod4_add_s P.phase Q.phase
    have hprod : (∏ s : ι ⊕ κ, (-1 : ℂ) ^
          ((embed (P, Q)).zVec s * (x s + (embed (P, Q)).xVec s)).val) =
        (∏ i : ι, (-1 : ℂ) ^ (P.zVec i * ((x ∘ Sum.inl) i + P.xVec i)).val) *
          (∏ k : κ, (-1 : ℂ) ^ (Q.zVec k * ((x ∘ Sum.inr) k + Q.xVec k)).val) := by
      rw [Fintype.prod_sum_type]; rfl
    have hL : (x + (embed (P, Q)).xVec) ∘ Sum.inl = (x ∘ Sum.inl) + P.xVec := funext fun _ ↦ rfl
    have hR : (x + (embed (P, Q)).xVec) ∘ Sum.inr = (x ∘ Sum.inr) + Q.xVec := funext fun _ ↦ rfl
    rw [hI, hprod, hL, hR]
    calc
      Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val *
          ((∏ i : ι, (-1 : ℂ) ^ (P.zVec i * ((x ∘ Sum.inl) i + P.xVec i)).val) *
            ∏ k : κ, (-1 : ℂ) ^ (Q.zVec k * ((x ∘ Sum.inr) k + Q.xVec k)).val) *
          (ψ.ofLp (x ∘ Sum.inl + P.xVec) * φ.ofLp (x ∘ Sum.inr + Q.xVec))
        = (Complex.I ^ P.phase.val *
            (∏ i : ι, (-1 : ℂ) ^ (P.zVec i * ((x ∘ Sum.inl) i + P.xVec i)).val) *
            ψ.ofLp (x ∘ Sum.inl + P.xVec)) *
          (Complex.I ^ Q.phase.val *
            (∏ k : κ, (-1 : ℂ) ^ (Q.zVec k * ((x ∘ Sum.inr) k + Q.xVec k)).val) *
            φ.ofLp (x ∘ Sum.inr + Q.xVec)) := by ring
      _ = ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr) := by rw [hPx, hQx]

end StabilizerClosure

/-! ### 2. Concrete stabilizer states -/

section ConcreteStabilizerStates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every computational basis state `|x⟩` is a stabilizer state. -/
theorem isStabilizerState_ket (x : ι → ZMod 2) : IsStabilizerState (ket x) := by
  refine isStabilizerState_iff.mpr ⟨norm_ket x, ?_⟩
  let f : (ι → ZMod 2) → PauliOp ι := fun z ↦ ⟨2 * ((∑ q : ι, z q * x q).val : ZMod 4), 0, z⟩
  have hf_add : ∀ z w : ι → ZMod 2, f (z + w) = f z * f w := fun z w ↦ by
    ext q
    · simp only [f, PauliOp.phase_mul, Pi.zero_apply, mul_zero, sum_const_zero, ZMod.val_zero,
        Nat.cast_zero, add_zero]
      have hsum : ∑ r : ι, (z + w) r * x r = (∑ r : ι, z r * x r) + ∑ r : ι, w r * x r := by
        simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hsum]
      exact (by decide : ∀ a b : ZMod 2,
        2 * ((a + b).val : ZMod 4) = 2 * (a.val : ZMod 4) + 2 * (b.val : ZMod 4)) _ _
    · simp [f]
    · simp [f]
  let S : Subgroup (PauliOp ι) :=
    { carrier := Set.range f
      mul_mem' := by rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩; exact ⟨z + w, hf_add z w⟩
      one_mem' := ⟨0, by ext q <;> simp [f]⟩
      inv_mem' := by
        rintro _ ⟨z, rfl⟩
        refine ⟨z, (inv_eq_of_mul_eq_one_right ?_).symm⟩
        rw [← hf_add, fun_zmod2_add_self_s]; ext q <;> simp [f] }
  let C : StabilizerCode ι :=
    { stabilizer := S
      comm_stabilizer := by
        rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
        rw [commute_iff_eq, ← hf_add, ← hf_add, add_comm]
      negOne_notMem := by
        rintro ⟨z, hz⟩
        have hz0 : z = 0 := by simpa [f, PauliOp.zVec_negOne] using congrArg PauliOp.zVec hz
        subst hz0
        have hph := congrArg PauliOp.phase hz
        simp only [f, Pi.zero_apply, zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero,
          mul_zero, PauliOp.phase_negOne] at hph
        exact (by decide : (0 : ZMod 4) ≠ 2) hph }
  refine ⟨C, ?_, ?_⟩
  · have hcard : Nat.card C.stabilizer = 2 ^ Fintype.card ι := by
      have heq : Nat.card C.stabilizer = Nat.card (ι → ZMod 2) :=
        Nat.card_congr (Equiv.ofBijective (fun z : ι → ZMod 2 ↦ (⟨f z, ⟨z, rfl⟩⟩ : C.stabilizer))
          ⟨fun z w h ↦ congrArg PauliOp.zVec (congrArg Subtype.val h),
            fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩⟩).symm
      rw [heq, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    rw [C.natCard_stabilizer] at hcard
    have hfr := Nat.pow_right_injective (by norm_num) hcard
    rw [StabilizerCode.numLogicalQubits_def, hfr, Nat.sub_self]
  · rw [StabilizerCode.mem_codeSubspace_iff]
    rintro _ ⟨z, rfl⟩
    ext u
    rw [pauliOp_toLin_apply, ket_apply, ket_apply]
    simp only [f, Pi.zero_apply, add_zero]
    by_cases hu : u = x
    · subst hu
      simp only [↓reduceIte, mul_one, prod_neg_one_pow_val_s]
      rcases zmod2_cases_s (∑ q : ι, z q * u q) with h | h
      · simp [h]
      · have h2 : (2 : ZMod 4).val = 2 := by decide
        rw [h]
        simp only [ZMod.val_one, Nat.cast_one, mul_one, h2, Complex.I_sq, pow_one]
        norm_num
    · simp [hu]

/-- `|0⟩` is a stabilizer state. -/
theorem isStabilizerState_ket0 : IsStabilizerState ket0 := by
  rw [ket0_eq_ket]; exact isStabilizerState_ket 0

/-- `|1⟩` is a stabilizer state. -/
theorem isStabilizerState_ket1 : IsStabilizerState ket1 := by
  rw [ket1_eq_ket]; exact isStabilizerState_ket (fun _ ↦ 1)

/-- `|+⟩` is a stabilizer state. -/
theorem isStabilizerState_ketPlus : IsStabilizerState ketPlus := by
  have h : ketPlus = Matrix.toEuclideanLin (singleH (0 : Fin 1)) (ket 0) := by
    ext u
    rw [singleH_apply_ofLp, ketPlus_eq, mkQubit_apply, ket_apply, ket_apply]
    have h0 : Function.update u 0 0 = 0 := funext fun i ↦ by fin_cases i; simp
    have h1 : Function.update u 0 1 ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp at this
    rcases zmod2_cases_s (u 0) with hu | hu <;> simp [h0, h1, hu]
  rw [h]
  exact isStabilizerState_toEuclideanLin_of_clifford (isCliffordUnitary_singleH 0)
    (isStabilizerState_ket 0)

/-- Any tensor power of a single-qubit stabilizer state is a stabilizer state. -/
theorem isStabilizerState_tensorPow {ψ : QubitHilbert (Fin 1)} (hψ : IsStabilizerState ψ) :
    ∀ m : ℕ, IsStabilizerState (tensorPow ψ m)
  | 0 => by
    have h0 : tensorPow ψ 0 = ket 0 := by ext x; simp [Subsingleton.elim x 0]
    rw [h0]; exact isStabilizerState_ket 0
  | m + 1 => by
    rw [← reindexState_tensorPow_sum ψ m 1]
    have h1 : tensorPow ψ 1 = ψ := by
      ext x; simp only [tensorPow_apply, Fin.prod_univ_one]
      have hxeq : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by fin_cases i; rfl
      rw [hxeq]
    rw [h1]
    exact isStabilizerState_reindex _
      (isStabilizerState_tensorProd (isStabilizerState_tensorPow hψ m) hψ)

/-- The canonical two-stabilizer state `|1^a 0^b +^{n-a-b}⟩` is a stabilizer state whenever
`a + b ≤ n`. -/
theorem isStabilizerState_canonicalTwoStabState {n a b : ℕ} (hab : a + b ≤ n) :
    IsStabilizerState (canonicalTwoStabState n a b) := by
  let xVec : Fin n → ZMod 2 := fun i ↦ if i.val < a then 1 else 0
  have hH_on_ket : ∀ (S : Finset (Fin n)) (x : Fin n → ZMod 2),
      (∀ i ∈ S, x i = 0) →
      ∃ ψ : QubitHilbert (Fin n), IsStabilizerState ψ ∧
        ∀ u : Fin n → ZMod 2, ψ.ofLp u =
          if ∀ i ∉ S, u i = x i then ((Real.sqrt ((2 : ℝ) ^ S.card) : ℂ)⁻¹) else 0 := by
    intro S x hx
    induction S using Finset.induction with
    | empty =>
      refine ⟨ket x, isStabilizerState_ket x, fun u ↦ ?_⟩
      simp only [Finset.notMem_empty, not_false_eq_true, forall_true_left, Finset.card_empty,
        pow_zero, Real.sqrt_one, Complex.ofReal_one, inv_one, ket_apply]
      have hiff : (∀ i, u i = x i) ↔ u = x := ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
      simp [hiff]
    | @insert q S hq ih =>
      obtain ⟨ψ, hψ, hψ_val⟩ := ih (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
      refine ⟨Matrix.toEuclideanLin (singleH q) ψ,
        isStabilizerState_toEuclideanLin_of_clifford (isCliffordUnitary_singleH q) hψ, fun u ↦ ?_⟩
      rw [singleH_apply_ofLp, hψ_val, hψ_val]
      have hxq : x q = 0 := hx q (Finset.mem_insert_self q S)
      have hnot_upd1 : ¬ ∀ i ∉ S, Function.update u q 1 i = x i := fun h ↦ by
        have := h q hq; simp [hxq] at this
      have hcond_upd0 : (∀ i ∉ S, Function.update u q 0 i = x i) ↔
          (∀ i ∉ insert q S, u i = x i) := by
        constructor
        · intro h i hi
          have hiq : i ≠ q := fun he ↦ hi (he ▸ Finset.mem_insert_self q S)
          have hiS : i ∉ S := fun hs ↦ hi (Finset.mem_insert_of_mem hs)
          simpa [hiq] using h i hiS
        · intro h i hiS
          by_cases hiq : i = q
          · subst hiq; simp [hxq]
          · simp [hiq, h i (by simp [hiq, hiS])]
      simp only [hnot_upd1, ↓reduceIte, mul_zero, add_zero, hcond_upd0]
      rw [Finset.card_insert_of_notMem hq, pow_succ, Real.sqrt_mul (by positivity)]
      split_ifs
      · push_cast; rw [mul_inv]; ring
      · simp
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a + b ≤ i.val
  have hcardS : S.card = n - a - b := by
    have hcompl : S = (Finset.univ : Finset (Fin n)) \
        Finset.univ.filter (fun i : Fin n ↦ i.val < a + b) := by
      ext i; simp [S, not_lt]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hlt_card : (Finset.univ.filter fun i : Fin n ↦ i.val < a + b).card = a + b := by
      conv_rhs => rw [← Fintype.card_fin (a + b), ← Finset.card_univ]
      refine Finset.card_bij
        (fun (i : Fin n) hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (a + b))) ?_ ?_ ?_
      · intro i _; exact mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := a + b)) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hab⟩,
          Finset.mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩
    rw [hlt_card]; omega
  obtain ⟨ψ, hψ, hψ_val⟩ := hH_on_ket S xVec (fun i hi ↦ by
    have hge : a + b ≤ i.val := (Finset.mem_filter.mp hi).2
    have hnot : ¬ i.val < a := by omega
    simp [xVec, hnot])
  suffices hEq : canonicalTwoStabState n a b = ψ by rw [hEq]; exact hψ
  ext u
  rw [hψ_val, canonicalTwoStabState_apply, hcardS]
  have hiff : ((∀ i : Fin n, i.val < a → u i = 1) ∧
      (∀ i : Fin n, a ≤ i.val → i.val < a + b → u i = 0)) ↔ (∀ i ∉ S, u i = xVec i) := by
    constructor
    · rintro ⟨h1, h0⟩ i hi
      have hlt : i.val < a + b := by
        simp only [S, Finset.mem_filter, mem_univ, true_and, not_le] at hi; exact hi
      by_cases ha : i.val < a
      · simp [xVec, ha, h1 i ha]
      · simp [xVec, ha, h0 i (by omega) hlt]
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i ha hlt ↦ ?_⟩
      · have hiS : i ∉ S := by simp [S]; omega
        simpa [xVec, hi] using h i hiS
      · have hiS : i ∉ S := by simp [S]; omega
        have hnot : ¬ i.val < a := by omega
        simpa [xVec, hnot] using h i hiS
  simp [hiff]

/-- Every GHZ-phase state `2^{-1/2}(|0^n⟩ + i^α |1^n⟩)` (`n ≥ 1`, `α : ZMod 4`) is a stabilizer
state. -/
theorem isStabilizerState_ghzPhase {n : ℕ} (hn : 1 ≤ n) (α : ZMod 4) :
    IsStabilizerState (WithLp.toLp 2 fun x : Fin n → ZMod 2 ↦
      if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
      else if x = fun _ ↦ 1 then Complex.I ^ α.val * ((Real.sqrt 2 : ℂ)⁻¹)
      else 0) := by
  let i0 : Fin n := ⟨0, hn⟩
  let base : QubitHilbert (Fin n) := Matrix.toEuclideanLin (singleH i0) (ket 0)
  have hbase : IsStabilizerState base :=
    isStabilizerState_toEuclideanLin_of_clifford (isCliffordUnitary_singleH i0)
      (isStabilizerState_ket 0)
  let T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun u j := if j = i0 then u i0 else u j + u i0
      invFun u j := if j = i0 then u i0 else u j + u i0
      map_add' u v := funext fun j ↦ by
        by_cases hj : j = i0
        · simp [hj]
        · simp [hj]; ring
      map_smul' c u := funext fun j ↦ by by_cases hj : j = i0 <;> simp [hj, mul_add]
      left_inv u := funext fun j ↦ by
        by_cases hj : j = i0
        · simp [hj]
        · simp [hj, add_assoc, zmod2_add_self_s]
      right_inv u := funext fun j ↦ by
        by_cases hj : j = i0
        · simp [hj]
        · simp [hj, add_assoc, zmod2_add_self_s] }
  let U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    singleS i0 ^ α.val * linearBasisGate T
  have hU : IsCliffordUnitary U :=
    isCliffordUnitary_mul (isCliffordUnitary_pow (isCliffordUnitary_singleS i0) α.val)
      (isCliffordUnitary_linearBasisGate T)
  suffices hEq : (WithLp.toLp 2 fun x : Fin n → ZMod 2 ↦
      if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
      else if x = fun _ ↦ 1 then Complex.I ^ α.val * ((Real.sqrt 2 : ℂ)⁻¹)
      else 0) = Matrix.toEuclideanLin U base by
    rw [hEq]; exact isStabilizerState_toEuclideanLin_of_clifford hU hbase
  ext x
  rw [show U = singleS i0 ^ α.val * linearBasisGate T from rfl, toEuclideanLin_mul_apply,
    singleS_pow_apply_ofLp, linearBasisGate_mulVec]
  dsimp only [base]
  rw [singleH_apply_ofLp, ket_apply, ket_apply]
  have hT0 : Function.update (T.symm x) i0 0 = 0 ↔ x = 0 ∨ x = fun _ ↦ 1 := by
    constructor
    · intro h
      rcases zmod2_cases_s (x i0) with hx0 | hx1
      · left; ext j
        by_cases hj : j = i0
        · subst hj; exact hx0
        · have := congrFun h j; simpa [T, hj, hx0] using this
      · right; ext j
        by_cases hj : j = i0
        · subst hj; exact hx1
        · have := congrFun h j; simp [T, hj, hx1] at this
          rcases zmod2_cases_s (x j) with hxj | hxj
          · simp [hxj] at this
          · exact hxj
    · rintro (rfl | rfl) <;> ext j <;> by_cases hj : j = i0 <;> simp [T, hj, zmod2_add_self_s]
  have hT1 : Function.update (T.symm x) i0 1 ≠ 0 := fun h ↦ by
    have := congrFun h i0; simp at this
  simp only [hT1, ↓reduceIte, mul_zero, add_zero]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hx1 : x = fun _ ↦ 1
    · subst hx1
      simp only [hx0, ↓reduceIte, hT0, or_true, ZMod.val_one, pow_one]
      ring
    · simp [hx0, hx1, hT0]

omit [Fintype ι] [DecidableEq ι] in
/-- Uniform linear-subspace state `2^{-k/2} ∑_{x ∈ L} |x⟩` for a binary linear code `L`. -/
def subspaceState (L : TauCeti.LinearCode (ZMod 2) ι) : QubitHilbert ι :=
  WithLp.toLp 2 fun x : ι → ZMod 2 ↦
    @ite ℂ (x ∈ L) (Classical.propDecidable _)
      ((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) L) : ℂ)⁻¹) 0

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem subspaceState_apply (L : TauCeti.LinearCode (ZMod 2) ι) (x : ι → ZMod 2) :
    (subspaceState L).ofLp x =
      @ite ℂ (x ∈ L) (Classical.propDecidable _)
        ((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) L) : ℂ)⁻¹) 0 := by rfl

/-- Every binary linear-subspace state `subspaceState L` is a stabilizer state. -/
theorem isStabilizerState_subspaceState (L : TauCeti.LinearCode (ZMod 2) ι) :
    IsStabilizerState (subspaceState L) := by
  classical
  have hcardL : (Finset.univ.filter fun x : ι → ZMod 2 ↦ x ∈ L).card =
      2 ^ Module.finrank (ZMod 2) L := by
    have h1 : (Finset.univ.filter fun x : ι → ZMod 2 ↦ x ∈ L).card = Nat.card L := by
      rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype (· ∈ L)).symm
    rw [h1, Nat.card_congr (Module.finBasis (ZMod 2) L).equivFun.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hnorm : ‖subspaceState L‖ = 1 := by
    have hsq : ‖subspaceState L‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ x : ι → ZMod 2, ‖(subspaceState L).ofLp x‖ ^ 2 =
          if x ∈ L then ((2 : ℝ) ^ Module.finrank (ZMod 2) L)⁻¹ else 0 := fun x ↦ by
        rw [subspaceState_apply]
        split_ifs
        · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            inv_pow, Real.sq_sqrt (by positivity)]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_ite]
      simp [hcardL]
    nlinarith [norm_nonneg (subspaceState L)]
  refine isStabilizerState_iff.mpr ⟨hnorm, ?_⟩
  let S : Subgroup (PauliOp ι) :=
    { carrier := {P | P.phase = 0 ∧ P.xVec ∈ L ∧ P.zVec ∈ L.euclideanDual}
      mul_mem' := by
        rintro P Q ⟨hPp, hPx, hPz⟩ ⟨hQp, hQx, hQz⟩
        have hdot : ∑ q : ι, P.zVec q * Q.xVec q = 0 :=
          Submodule.mem_euclideanDual'.mp hPz Q.xVec hQx
        refine ⟨?_, L.add_mem hPx hQx, L.euclideanDual.add_mem hPz hQz⟩
        simp [PauliOp.phase_mul, hPp, hQp, hdot]
      one_mem' := ⟨rfl, L.zero_mem, L.euclideanDual.zero_mem⟩
      inv_mem' := by
        rintro P ⟨hPp, hPx, hPz⟩
        have hdot : ∑ q : ι, P.zVec q * P.xVec q = 0 :=
          Submodule.mem_euclideanDual'.mp hPz P.xVec hPx
        exact ⟨by simp [PauliOp.phase_inv, hPp, hdot], hPx, hPz⟩ }
  let C : StabilizerCode ι :=
    { stabilizer := S
      comm_stabilizer := by
        rintro P Q ⟨_, hPx, hPz⟩ ⟨_, hQx, hQz⟩
        rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
        have h1 : ∑ q : ι, P.xVec q * Q.zVec q = 0 :=
          Submodule.mem_euclideanDual.mp hQz P.xVec hPx
        have h2 : ∑ q : ι, P.zVec q * Q.xVec q = 0 :=
          Submodule.mem_euclideanDual'.mp hPz Q.xVec hQx
        simp only [PauliOp.symplecticVec_apply, Finset.sum_add_distrib, h1, h2, add_zero]
      negOne_notMem := fun ⟨hph, _, _⟩ ↦ by
        rw [PauliOp.phase_negOne] at hph; exact (by decide : (2 : ZMod 4) ≠ 0) hph }
  refine ⟨C, ?_, ?_⟩
  · have hcard : Nat.card C.stabilizer = 2 ^ Fintype.card ι := by
      have heq : Nat.card C.stabilizer = Nat.card L * Nat.card L.euclideanDual := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (Equiv.ofBijective
          (fun p : L × L.euclideanDual ↦
            (⟨⟨0, p.1.1, p.2.1⟩, ⟨rfl, p.1.2, p.2.2⟩⟩ : C.stabilizer))
          ⟨fun p q h ↦ by
            have h1 := congrArg (fun x : C.stabilizer ↦ x.1.xVec) h
            have h2 := congrArg (fun x : C.stabilizer ↦ x.1.zVec) h
            exact Prod.ext (Subtype.ext h1) (Subtype.ext h2),
            fun ⟨P, hPp, hPx, hPz⟩ ↦ ⟨(⟨P.xVec, hPx⟩, ⟨P.zVec, hPz⟩), Subtype.ext (by
              ext q <;> simp [hPp])⟩⟩).symm
      rw [heq, Submodule.natCard_mul_natCard_euclideanDual L, Nat.card_eq_fintype_card, ZMod.card]
    rw [C.natCard_stabilizer] at hcard
    have hfr := Nat.pow_right_injective (by norm_num) hcard
    rw [StabilizerCode.numLogicalQubits_def, hfr, Nat.sub_self]
  · rw [StabilizerCode.mem_codeSubspace_iff]
    rintro P ⟨hPp, hPx, hPz⟩
    ext u
    rw [pauliOp_toLin_apply, subspaceState_apply, subspaceState_apply]
    simp only [hPp, ZMod.val_zero, pow_zero, one_mul]
    have hmem_iff : u + P.xVec ∈ L ↔ u ∈ L :=
      ⟨fun h ↦ by simpa [add_assoc, fun_zmod2_add_self_s] using L.add_mem h hPx,
        fun h ↦ L.add_mem h hPx⟩
    by_cases hu : u ∈ L
    · have hu' : u + P.xVec ∈ L := hmem_iff.mpr hu
      simp only [hu, hu', ↓reduceIte]
      have hdot : ∑ q : ι, P.zVec q * (u q + P.xVec q) = 0 :=
        Submodule.mem_euclideanDual'.mp hPz (u + P.xVec) hu'
      rw [prod_neg_one_pow_val_s, hdot]; simp
    · have hu' : u + P.xVec ∉ L := mt hmem_iff.mp hu
      simp [hu, hu']

/-- The even-weight state `|E_m⟩` is a stabilizer state for all `m ≥ 1`. -/
theorem isStabilizerState_evenWeightState {m : ℕ} (hm : 1 ≤ m) :
    IsStabilizerState (evenWeightState m) := by
  let L : TauCeti.LinearCode (ZMod 2) (Fin m) :=
    (Submodule.span (ZMod 2) ({fun _ : Fin m ↦ (1 : ZMod 2)} : Set (Fin m → ZMod 2))).euclideanDual
  have hmemL : ∀ x : Fin m → ZMod 2, x ∈ L ↔ Even (hammingNorm x) := fun x ↦ by
    rw [Submodule.mem_euclideanDual_span]
    have hsum : (fun _ : Fin m ↦ (1 : ZMod 2)) ⬝ᵥ x = (hammingNorm x : ZMod 2) := by
      simp only [dotProduct, one_mul, hammingNorm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ x i ≠ 0)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ x i ≠ 0), x i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simpa using (Finset.mem_filter.mp hi).2
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ x i ≠ 0), x i =
          (Finset.univ.filter (fun i : Fin m ↦ x i ≠ 0)).card := by
        calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ x i ≠ 0), x i
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ x i ≠ 0), (1 : ZMod 2) :=
              Finset.sum_congr rfl fun i hi ↦
                (zmod2_cases_s (x i)).resolve_left (Finset.mem_filter.mp hi).2
          _ = _ := by simp
      rw [h0, add_zero, h1]
    simp only [Set.mem_singleton_iff, forall_eq, hsum, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  have hfrL : Module.finrank (ZMod 2) L = m - 1 := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual
      (Submodule.span (ZMod 2) ({fun _ : Fin m ↦ (1 : ZMod 2)} : Set (Fin m → ZMod 2)))
    have hne : (fun _ : Fin m ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ by
      have := congrFun h ⟨0, hm⟩; exact (by decide : (1 : ZMod 2) ≠ 0) this
    have h1 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) ({fun _ : Fin m ↦ (1 : ZMod 2)} : Set (Fin m → ZMod 2))) = 1 :=
      finrank_span_singleton hne
    rw [h1, Fintype.card_fin] at hadd
    change 1 + Module.finrank (ZMod 2) L = m at hadd
    omega
  have hEq : evenWeightState m = subspaceState L := by
    classical
    ext x; simp [evenWeightState_apply, subspaceState_apply, hmemL, hfrL]
  rw [hEq]
  exact isStabilizerState_subspaceState L

/-- The state `|K_m⟩ = (∏_{i < j} CZ_{ij}) |E_m⟩` is a stabilizer state for all `m ≥ 1`. -/
theorem isStabilizerState_czEvenWeightState {m : ℕ} (hm : 1 ≤ m) :
    IsStabilizerState (czEvenWeightState m) := by
  let U := diagPhaseGate (n := m) (fun _ ↦ 0) (fun _ _ ↦ 1)
  have hU : IsCliffordUnitary U := isCliffordUnitary_diagPhaseGate _ _
  suffices hEq : czEvenWeightState m = Matrix.toEuclideanLin U (evenWeightState m) by
    rw [hEq]
    exact isStabilizerState_toEuclideanLin_of_clifford hU (isStabilizerState_evenWeightState hm)
  ext x
  rw [diagPhaseGate_apply_ofLp, czEvenWeightState_apply, evenWeightState_apply]
  simp only [zero_mul, ZMod.val_zero, pow_zero, Finset.prod_const_one, one_mul]
  split_ifs
  · congr 1
    let supp := Finset.univ.filter fun j : Fin m ↦ x j ≠ 0
    have hprod_eq : (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (-1 : ℂ) ^ (x j * x k).val) =
        (-1 : ℂ) ^ (supp.card.choose 2) := by
      have hsum_card : (Finset.univ.filter fun p : Fin m × Fin m ↦
            p.1 < p.2 ∧ x p.1 ≠ 0 ∧ x p.2 ≠ 0).card = supp.card.choose 2 := by
        rw [← Finset.card_powersetCard 2 supp]
        refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, hlt, h1, h2⟩
          rw [Finset.mem_powersetCard]
          refine ⟨fun a ha ↦ ?_, Finset.card_pair (ne_of_lt hlt)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨mem_univ _, ‹_›⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          have h1 := (Finset.mem_filter.mp hp₁).2.1
          have h2 := (Finset.mem_filter.mp hp₂).2.1
          have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := hEq ▸ Finset.mem_insert_self _ _
          have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
          rcases hmem1 with e1 | e1 <;> rcases hmem2 with e2 | e2
          · exact absurd (e1.trans e2.symm) (ne_of_lt h1)
          · exact Prod.ext e1 e2
          · exfalso; rw [e1, e2] at h1; exact not_lt_of_gt h2 h1
          · exact absurd (e1.trans e2.symm) (ne_of_lt h1)
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
          have ha : x a ≠ 0 := (Finset.mem_filter.mp (hs.1 (Finset.mem_insert_self _ _))).2
          have hb : x b ≠ 0 := (Finset.mem_filter.mp
            (hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨mem_univ _, hlt, ha, hb⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨mem_univ _, hgt, hb, ha⟩, Finset.pair_comm b a⟩
      rw [← hsum_card]
      have hpairs : (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (-1 : ℂ) ^ (x j * x k).val) =
          ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
            (-1 : ℂ) ^ (x p.1 * x p.2).val := by
        have hs : Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) =
            (Finset.univ.sigma fun j : Fin m ↦ Finset.Ioi j).map
              ⟨fun s ↦ (s.1, s.2), fun a b h ↦ by cases a; cases b; simp at h; simp [h]⟩ := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_sigma, Finset.mem_Ioi]
          exact ⟨fun h ↦ ⟨⟨j, k⟩, h, rfl⟩, fun ⟨⟨a, b⟩, h, he⟩ ↦ by cases he; exact h⟩
        rw [hs, Finset.prod_map, Finset.prod_sigma]; rfl
      rw [hpairs, ← Finset.prod_filter_mul_prod_filter_not _
        (fun p : Fin m × Fin m ↦ x p.1 ≠ 0 ∧ x p.2 ≠ 0)]
      have h1 : (∏ p ∈ (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).filter
            (fun p ↦ x p.1 ≠ 0 ∧ x p.2 ≠ 0), (-1 : ℂ) ^ (x p.1 * x p.2).val) =
          (-1 : ℂ) ^ (Finset.univ.filter fun p : Fin m × Fin m ↦
            p.1 < p.2 ∧ x p.1 ≠ 0 ∧ x p.2 ≠ 0).card := by
        rw [Finset.filter_filter]
        calc
          _ = ∏ _p ∈ Finset.univ.filter
                (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ x p.1 ≠ 0 ∧ x p.2 ≠ 0), (-1 : ℂ) :=
              Finset.prod_congr rfl fun p hp ↦ by
                have hx1 := (zmod2_cases_s (x p.1)).resolve_left (Finset.mem_filter.mp hp).2.2.1
                have hx2 := (zmod2_cases_s (x p.2)).resolve_left (Finset.mem_filter.mp hp).2.2.2
                simp [hx1, hx2, ZMod.val_one]
          _ = _ := Finset.prod_const _
      have h0 : (∏ p ∈ (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).filter
            (fun p ↦ ¬ (x p.1 ≠ 0 ∧ x p.2 ≠ 0)), (-1 : ℂ) ^ (x p.1 * x p.2).val) = 1 := by
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hnot := (Finset.mem_filter.mp hp).2
        by_cases hx1 : x p.1 = 0
        · simp [hx1]
        · have hx2 : x p.2 = 0 := by tauto
          simp [hx2]
      rw [h1, h0, mul_one]
    rw [hprod_eq, Nat.choose_two_right]; rfl
  · simp

end ConcreteStabilizerStates

/-! ### 3. Pauli projections and single-qubit `⟨0|`-contraction on stabilizer states -/

section PauliProjectionAndContraction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Hermitian Pauli projector `Π_P = (1/2)(I + P)` on `QubitHilbert ι`. -/
def pauliProj (P : PauliOp ι) : QubitHilbert ι →ₗ[ℂ] QubitHilbert ι :=
  ((2 : ℂ)⁻¹) • (LinearMap.id + P.toLin)

/-- Equation lemma for `pauliProj`. -/
theorem pauliProj_apply (P : PauliOp ι) (ψ : QubitHilbert ι) :
    pauliProj P ψ = ((2 : ℂ)⁻¹) • (ψ + P.toLin ψ) := by rfl

private lemma pauli_mul_self_conjTranspose {α : Type*} [Fintype α] {P : PauliOp α}
    (hP : P * P = 1) : P.toMatrixᴴ = P.toMatrix := by
  classical
  have h1 : P.toMatrix * P.toMatrix = 1 := by rw [← PauliOp.toMatrix_mul, hP, PauliOp.toMatrix_one]
  calc
    P.toMatrixᴴ = P.toMatrixᴴ * (P.toMatrix * P.toMatrix) := by rw [h1, Matrix.mul_one]
    _ = (P.toMatrixᴴ * P.toMatrix) * P.toMatrix := by rw [Matrix.mul_assoc]
    _ = P.toMatrix := by rw [P.toMatrix_conjTranspose_mul_self, Matrix.one_mul]

private lemma pauli_anticomm_of_not_comm {α : Type*} [Fintype α] {P Q : PauliOp α}
    (hnc : ¬ Commute P Q) : P * Q = PauliOp.negOne * (Q * P) := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero] at hnc
  have h1 : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 :=
    (zmod2_cases_s _).resolve_left hnc
  ext r
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
      zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
    have hsum : (∑ q : α, P.zVec q * Q.xVec q) + (∑ q : α, Q.zVec q * P.xVec q) = 1 := by
      rw [← Finset.sum_add_distrib]
      have heq : (∑ q : α, (P.zVec q * Q.xVec q + Q.zVec q * P.xVec q)) =
          PauliOp.symplecticInner P.symplecticVec Q.symplecticVec := by
        rw [PauliOp.symplecticInner_def]
        exact Finset.sum_congr rfl fun q _ ↦ by simp; ring
      rw [heq, h1]
    have hstep : ∀ a b : ZMod 2, a + b = 1 →
        2 * (a.val : ZMod 4) = 2 + 2 * (b.val : ZMod 4) := by decide
    rw [hstep _ _ hsum]; ring
  · simp [add_comm]
  · simp [add_comm]

/-- Applying a Pauli projector `(1/2)(I + P)` (`P^2 = 1`) to a stabilizer state yields a scalar
multiple of a stabilizer state (possibly zero). -/
theorem exists_smul_isStabilizerState_pauliProj {P : PauliOp ι} (hP : P * P = 1)
    {ψ : QubitHilbert ι} (hψ : IsStabilizerState ψ) :
    ∃ (c : ℂ) (φ : QubitHilbert ι), IsStabilizerState φ ∧ pauliProj P ψ = c • φ := by
  rcases isStabilizerState_iff.mp hψ with ⟨hnorm, C, hC0, hψC⟩
  have hψ_stab : IsStabilizerState ψ := isStabilizerState_iff.mpr ⟨hnorm, C, hC0, hψC⟩
  by_cases hPin : P ∈ C.stabilizer
  · refine ⟨1, ψ, hψ_stab, ?_⟩
    rw [pauliProj_apply, (StabilizerCode.mem_codeSubspace_iff.mp hψC) P hPin, one_smul]
    ext u; simp; ring
  · by_cases hnegPin : PauliOp.negOne * P ∈ C.stabilizer
    · refine ⟨0, ψ, hψ_stab, ?_⟩
      have hact := (StabilizerCode.mem_codeSubspace_iff.mp hψC) _ hnegPin
      rw [PauliOp.toLin_mul, LinearMap.comp_apply, PauliOp.toLin_def, PauliOp.toMatrix_negOne,
        map_neg, LinearMap.neg_apply, toEuclideanLin_one_apply] at hact
      have hPψ : P.toLin ψ = -ψ := by have := congrArg Neg.neg hact; simpa using this
      rw [pauliProj_apply, hPψ, add_neg_cancel, smul_zero, zero_smul]
    · have hP_not_symp : P.symplecticVec ∉ C.symplecticSubspace := by
        intro hmem
        rcases C.mem_symplecticSubspace_iff.mp hmem with ⟨Q, hQ, hPQ⟩
        set D := P * Q⁻¹
        have hsymp0 : D.symplecticVec = 0 := by
          rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_inv, ← hPQ]
          ext q <;> exact zmod2_add_self_s _
        have hx0 : D.xVec = 0 := funext fun q ↦ by
          simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hsymp0 q)
        have hz0 : D.zVec = 0 := funext fun q ↦ by
          simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hsymp0 q)
        have hcommPQ : Commute P Q := by
          rw [PauliOp.commute_iff_symplecticInner_eq_zero, ← hPQ]
          exact (PauliOp.commute_iff_symplecticInner_eq_zero Q Q).mp (Commute.refl Q)
        have hsq : D * D = 1 := by
          change P * Q⁻¹ * (P * Q⁻¹) = 1
          rw [C.inv_eq_self hQ]
          calc
            P * Q * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
            _ = P * (P * Q) * Q := by rw [hcommPQ.symm.eq]
            _ = (P * P) * (Q * Q) := by simp only [mul_assoc]
            _ = 1 := by rw [hP, C.mul_self_eq_one hQ, mul_one]
        have hph := congrArg PauliOp.phase hsq
        simp only [PauliOp.phase_mul, hx0, hz0, Pi.zero_apply, mul_zero, sum_const_zero,
          ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one] at hph
        rcases zmod4_cases_s D.phase with h0 | h1 | h2 | h3
        · have h1' : P * Q⁻¹ = 1 := by
            refine PauliOp.ext ?_ hx0 hz0
            rw [PauliOp.phase_one]; exact h0
          exact hPin (eq_of_mul_inv_eq_one h1' ▸ hQ)
        · rw [h1] at hph; exact (by decide : (1 + 1 : ZMod 4) ≠ 0) hph
        · have h2' : P * Q⁻¹ = PauliOp.negOne := by
            refine PauliOp.ext ?_ ?_ ?_
            · rw [PauliOp.phase_negOne]; exact h2
            · rw [PauliOp.xVec_negOne]; exact hx0
            · rw [PauliOp.zVec_negOne]; exact hz0
          have hPeq : PauliOp.negOne * P = Q := by
            have := congrArg (· * Q) h2'
            simp only [inv_mul_cancel_right] at this
            rw [this, ← mul_assoc]
            have hneg2 : (PauliOp.negOne : PauliOp ι) * PauliOp.negOne = 1 := by
              ext q
              · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
                  Pi.zero_apply, PauliOp.xVec_negOne, mul_zero, sum_const_zero, ZMod.val_zero,
                  Nat.cast_zero, add_zero, PauliOp.phase_one]
                decide
              · simp [PauliOp.xVec_negOne, PauliOp.xVec_one]
              · simp [PauliOp.zVec_negOne, PauliOp.zVec_one]
            rw [hneg2, one_mul]
          exact hnegPin (hPeq.symm ▸ hQ)
        · rw [h3] at hph; exact (by decide : (3 + 3 : ZMod 4) ≠ 0) hph
      have horth_eq : PauliOp.symplecticBilin.orthogonal C.symplecticSubspace =
          C.symplecticSubspace := by
        refine (Submodule.eq_of_le_of_finrank_eq C.symplecticSubspace_le_orthogonal ?_).symm
        have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Module.finrank_prod, Module.finrank_self]; omega
        rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin, hV]
        have hle := C.finrank_symplecticSubspace_le_card
        rw [StabilizerCode.numLogicalQubits_def] at hC0; omega
      have hnot_cent : P ∉ C.centralizer := by
        rw [StabilizerCode.mem_centralizer_iff_mem_orthogonal, horth_eq]; exact hP_not_symp
      have hex_anti : ∃ Q ∈ C.stabilizer, ¬ Commute Q P := by
        by_contra hall; push Not at hall
        apply hnot_cent
        rw [StabilizerCode.centralizer_def]
        exact Subgroup.mem_centralizer_iff.mpr fun Q hQ ↦ (hall Q hQ).eq
      obtain ⟨Q₀, hQ₀, hnc₀⟩ := hex_anti
      let S₀ : Subgroup (PauliOp ι) :=
        { carrier := {g | g ∈ C.stabilizer ∧ Commute g P}
          mul_mem' := fun ⟨hg, hgc⟩ ⟨hh, hhc⟩ ↦
            ⟨C.stabilizer.mul_mem hg hh, hgc.mul_left hhc⟩
          one_mem' := ⟨C.stabilizer.one_mem, Commute.one_left P⟩
          inv_mem' := fun ⟨hg, hgc⟩ ↦ ⟨C.stabilizer.inv_mem hg, hgc.inv_left⟩ }
      let S' : Subgroup (PauliOp ι) :=
        { carrier := {h | h ∈ S₀ ∨ ∃ g ∈ S₀, h = g * P}
          mul_mem' := by
            rintro a b (ha | ⟨g, hg, rfl⟩) (hb | ⟨g', hg', rfl⟩)
            · exact .inl (S₀.mul_mem ha hb)
            · exact .inr ⟨a * g', S₀.mul_mem ha hg', (mul_assoc _ _ _).symm⟩
            · exact .inr ⟨g * b, S₀.mul_mem hg hb, by
                rw [mul_assoc, hb.2.symm.eq, ← mul_assoc]⟩
            · exact .inl (by
                have heq : g * P * (g' * P) = g * g' := by
                  calc
                    g * P * (g' * P) = g * (P * g') * P := by simp only [mul_assoc]
                    _ = g * (g' * P) * P := by rw [hg'.2.symm.eq]
                    _ = g * g' * (P * P) := by simp only [mul_assoc]
                    _ = g * g' := by rw [hP, mul_one]
                rw [heq]; exact S₀.mul_mem hg hg')
          one_mem' := .inl S₀.one_mem
          inv_mem' := by
            rintro a (ha | ⟨g, hg, rfl⟩)
            · exact .inl (S₀.inv_mem ha)
            · refine .inr ⟨g⁻¹, S₀.inv_mem hg, ?_⟩
              have hPinv : P⁻¹ = P := inv_eq_of_mul_eq_one_right hP
              rw [_root_.mul_inv_rev, hPinv, (S₀.inv_mem hg).2.symm.eq] }
      let C' : StabilizerCode ι :=
        { stabilizer := S'
          comm_stabilizer := by
            rintro a b (ha | ⟨g, hg, rfl⟩) (hb | ⟨g', hg', rfl⟩)
            · exact C.comm_stabilizer ha.1 hb.1
            · exact (C.comm_stabilizer ha.1 hg'.1).mul_right ha.2
            · exact (C.comm_stabilizer hg.1 hb.1).mul_left hb.2.symm
            · exact ((C.comm_stabilizer hg.1 hg'.1).mul_right hg.2).mul_left
                (hg'.2.symm.mul_right (Commute.refl P))
          negOne_notMem := by
            rintro (h | ⟨g, hg, hEq⟩)
            · exact C.negOne_notMem h.1
            · have hmul : PauliOp.negOne * P = g := by rw [hEq, mul_assoc, hP, mul_one]
              exact hnegPin (hmul ▸ hg.1) }
      have hcard_S' : Nat.card C'.stabilizer = Nat.card C.stabilizer := by
        classical
        let e1 : S₀ × Bool ≃ C.stabilizer :=
          { toFun p := if p.2 then ⟨p.1.1 * Q₀, C.stabilizer.mul_mem p.1.2.1 hQ₀⟩
              else ⟨p.1.1, p.1.2.1⟩
            invFun x :=
              if h : Commute x.1 P then (⟨x.1, ⟨x.2, h⟩⟩, false)
              else (⟨x.1 * Q₀, ⟨C.stabilizer.mul_mem x.2 hQ₀, by
                rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticVec_mul,
                  ← PauliOp.symplecticBilin_apply, map_add, LinearMap.add_apply,
                  PauliOp.symplecticBilin_apply, PauliOp.symplecticBilin_apply]
                have h1 : PauliOp.symplecticInner x.1.symplecticVec P.symplecticVec = 1 :=
                  (zmod2_cases_s _).resolve_left
                    ((PauliOp.commute_iff_symplecticInner_eq_zero _ _).not.mp h)
                have h2 : PauliOp.symplecticInner Q₀.symplecticVec P.symplecticVec = 1 :=
                  (zmod2_cases_s _).resolve_left
                    ((PauliOp.commute_iff_symplecticInner_eq_zero _ _).not.mp hnc₀)
                rw [h1, h2]; decide⟩⟩, true)
            left_inv := by
              rintro ⟨⟨g, hg, hgc⟩, b⟩
              cases b
              · simp [hgc]
              · have hnc : ¬ Commute (g * Q₀) P := fun hc ↦ by
                  have hq : Commute Q₀ P := by
                    have hinv : g⁻¹ * (g * Q₀) = Q₀ := by simp
                    rw [← hinv]; exact hgc.inv_left.mul_left hc
                  exact hnc₀ hq
                simp only [↓reduceIte, hnc, dite_false]
                exact Prod.ext (Subtype.ext (by simp [mul_assoc, C.mul_self_eq_one hQ₀])) rfl
            right_inv := by
              rintro ⟨x, hx⟩
              by_cases hc : Commute x P
              · simp [hc]
              · simp [hc, mul_assoc, C.mul_self_eq_one hQ₀] }
        let e2 : S₀ × Bool ≃ C'.stabilizer :=
          { toFun p := if p.2 then ⟨p.1.1 * P, .inr ⟨p.1.1, p.1.2, rfl⟩⟩
              else ⟨p.1.1, .inl p.1.2⟩
            invFun x :=
              if h : x.1 ∈ S₀ then (⟨x.1, h⟩, false)
              else (⟨x.1 * P, by
                rcases x.2 with h0 | ⟨g, hg, hEq⟩
                · exact (h h0).elim
                · rw [hEq, mul_assoc, hP, mul_one]; exact hg⟩, true)
            left_inv := by
              rintro ⟨⟨g, hg⟩, b⟩
              cases b
              · simp [hg]
              · have hnot : g * P ∉ S₀ := fun hmem ↦ by
                  have : P ∈ C.stabilizer := by
                    have h1 := C.stabilizer.mul_mem (C.stabilizer.inv_mem hg.1) hmem.1
                    simpa [mul_assoc] using h1
                  exact hPin this
                simp [hnot, mul_assoc, hP]
            right_inv := by
              rintro ⟨x, hx⟩
              by_cases h0 : x ∈ S₀
              · simp [h0]
              · simp [h0, mul_assoc, hP] }
        exact (Nat.card_congr e2).symm.trans (Nat.card_congr e1)
      have hC'0 : C'.numLogicalQubits = 0 := by
        rw [C'.natCard_stabilizer, C.natCard_stabilizer] at hcard_S'
        have hfr := Nat.pow_right_injective (by norm_num) hcard_S'
        rw [StabilizerCode.numLogicalQubits_def, hfr, ← StabilizerCode.numLogicalQubits_def, hC0]
      have hinner0 : ⟪ψ, P.toLin ψ⟫_ℂ = 0 := by
        have hQψ : Q₀.toLin ψ = ψ := (StabilizerCode.mem_codeSubspace_iff.mp hψC) Q₀ hQ₀
        have hanti : Q₀ * P = PauliOp.negOne * (P * Q₀) := pauli_anticomm_of_not_comm hnc₀
        have hstep : ⟪ψ, P.toLin ψ⟫_ℂ = -⟪ψ, P.toLin ψ⟫_ℂ := by
          calc
            ⟪ψ, P.toLin ψ⟫_ℂ
              = ⟪Q₀.toLin ψ, P.toLin (Q₀.toLin ψ)⟫_ℂ := by rw [hQψ]
            _ = ⟪ψ, (Q₀ * (P * Q₀)).toLin ψ⟫_ℂ := by
                rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, PauliOp.toLin_def,
                  inner_toEuclideanLin_left,
                  pauli_mul_self_conjTranspose (C.mul_self_eq_one hQ₀),
                  ← PauliOp.toLin_def, ← LinearMap.comp_apply, ← PauliOp.toLin_mul]
            _ = ⟪ψ, (PauliOp.negOne * P).toLin ψ⟫_ℂ := by
                have hmul : Q₀ * (P * Q₀) = PauliOp.negOne * P := by
                  rw [← mul_assoc, hanti, mul_assoc, mul_assoc, C.mul_self_eq_one hQ₀, mul_one]
                rw [hmul]
            _ = -⟪ψ, P.toLin ψ⟫_ℂ := by
                rw [PauliOp.toLin_mul, LinearMap.comp_apply, PauliOp.toLin_def,
                  PauliOp.toMatrix_negOne, map_neg, LinearMap.neg_apply,
                  toEuclideanLin_one_apply, inner_neg_right]
        linear_combination (1 / 2 : ℂ) * hstep
      have hnorm_proj : ‖pauliProj P ψ‖ = (Real.sqrt 2)⁻¹ := by
        have hPnorm : ‖P.toLin ψ‖ = 1 := by
          rw [PauliOp.toLin_def,
            norm_toEuclideanLin_of_mem_unitary (pauliOp_toMatrix_mem_unitaryGroup P), hnorm]
        have hsq : ‖ψ + P.toLin ψ‖ ^ 2 = 2 := by
          rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner0,
            ← sq, ← sq, hnorm, hPnorm]
          norm_num
        have hadd : ‖ψ + P.toLin ψ‖ = Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        rw [pauliProj_apply, norm_smul, hadd, norm_inv, norm_ofNat]
        have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
        have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        calc
          (2 : ℝ)⁻¹ * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2)⁻¹ * Real.sqrt 2 := by rw [← h2]
          _ = (Real.sqrt 2)⁻¹ := by field_simp [hs]
      let φ : QubitHilbert ι := (Real.sqrt 2 : ℂ) • pauliProj P ψ
      refine ⟨((Real.sqrt 2 : ℂ)⁻¹), φ, isStabilizerState_iff.mpr ⟨?_, C', hC'0, ?_⟩, ?_⟩
      · rw [norm_smul, hnorm_proj, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
      · rw [StabilizerCode.mem_codeSubspace_iff]
        have hPfix : P.toLin (pauliProj P ψ) = pauliProj P ψ := by
          rw [pauliProj_apply, map_smul, map_add, ← LinearMap.comp_apply, ← PauliOp.toLin_mul,
            hP, PauliOp.toLin_one, LinearMap.id_apply, add_comm]
        have hS0fix : ∀ g ∈ S₀, g.toLin (pauliProj P ψ) = pauliProj P ψ := fun g hg ↦ by
          rw [pauliProj_apply, map_smul, map_add]
          have hgψ : g.toLin ψ = ψ := (StabilizerCode.mem_codeSubspace_iff.mp hψC) g hg.1
          have hgp : g.toLin (P.toLin ψ) = P.toLin ψ := by
            rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, hg.2.eq, PauliOp.toLin_mul,
              LinearMap.comp_apply, hgψ]
          rw [hgψ, hgp]
        rintro h (hh | ⟨g, hg, rfl⟩)
        · simp only [φ, map_smul, hS0fix h hh]
        · simp only [φ, map_smul, PauliOp.toLin_mul, LinearMap.comp_apply, hPfix, hS0fix g hg]
      · simp only [φ, smul_smul]
        rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))),
          one_smul]

/-- Single-qubit `⟨0|`-contraction of a stabilizer state on `Fin 1 ⊕ κ` is a scalar multiple of a
stabilizer state on `κ`. -/
theorem exists_smul_isStabilizerState_contractLeft_ket0 {ψ : QubitHilbert (Fin 1 ⊕ κ)}
    (hψ : IsStabilizerState ψ) :
    ∃ (c : ℂ) (φ : QubitHilbert κ), IsStabilizerState φ ∧ contractLeft ket0 ψ = c • φ := by
  let Z0 : PauliOp (Fin 1 ⊕ κ) := PauliOp.pauliZ (Pi.single (Sum.inl 0) 1)
  have hZ0x : Z0.xVec = 0 := PauliOp.xVec_pauliZ _
  have hZ0ph : Z0.phase = 0 := PauliOp.phase_pauliZ _
  have hZ0z : Z0.zVec = Pi.single (Sum.inl 0) 1 := PauliOp.zVec_pauliZ _
  have hZ0sq : Z0 * Z0 = 1 := by
    rw [show Z0 = PauliOp.pauliZ (Pi.single (Sum.inl 0) 1) from rfl, PauliOp.pauliZ_mul_pauliZ,
      fun_zmod2_add_self_s, PauliOp.pauliZ_zero]
  obtain ⟨c, ψ', hψ', hproj⟩ := exists_smul_isStabilizerState_pauliProj hZ0sq hψ
  have hctr_proj : contractLeft ket0 (pauliProj Z0 ψ) = contractLeft ket0 ψ := by
    ext y
    rw [contractLeft_apply, contractLeft_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = 0
    · subst hx
      rw [pauliProj_apply, PiLp.smul_apply, PiLp.add_apply, pauliOp_toLin_apply]
      have hZ0prod : (∏ q : Fin 1 ⊕ κ,
          (-1 : ℂ) ^ (Z0.zVec q * (Sum.elim (0 : Fin 1 → ZMod 2) y q + Z0.xVec q)).val) = 1 := by
        refine Finset.prod_eq_one fun q _ ↦ ?_
        cases q with
        | inl i => fin_cases i; simp [hZ0z, hZ0x]
        | inr k => simp [hZ0z, hZ0x]
      rw [hZ0prod]
      simp only [hZ0ph, ZMod.val_zero, pow_zero, one_mul, hZ0x, add_zero, smul_eq_mul]
      ring
    · have h0 : ket0.ofLp x = 0 := by rw [ket0_eq_ket, ket_apply]; simp [hx]
      simp [h0]
  rw [← hctr_proj, hproj, contractLeft_smul_right]
  by_cases hc : c = 0
  · subst hc
    exact ⟨0, ket 0, isStabilizerState_ket 0, by simp⟩
  · have hZ0ψ' : Z0.toLin ψ' = ψ' := by
      have hfix : Z0.toLin (pauliProj Z0 ψ) = pauliProj Z0 ψ := by
        rw [pauliProj_apply, map_smul, map_add, ← LinearMap.comp_apply, ← PauliOp.toLin_mul,
          hZ0sq, PauliOp.toLin_one, LinearMap.id_apply, add_comm]
      rw [hproj, map_smul] at hfix
      exact smul_right_injective _ hc hfix
    let φ : QubitHilbert κ := contractLeft ket0 ψ'
    have hψ'_vanish : ∀ x : Fin 1 ⊕ κ → ZMod 2, x (Sum.inl 0) = 1 → ψ'.ofLp x = 0 := fun x hx ↦ by
      have hval := congrArg (fun v : QubitHilbert (Fin 1 ⊕ κ) ↦ v.ofLp x) hZ0ψ'
      rw [pauliOp_toLin_apply] at hval
      have hprod : (∏ q : Fin 1 ⊕ κ, (-1 : ℂ) ^ (Z0.zVec q * (x q + Z0.xVec q)).val) = -1 := by
        rw [Finset.prod_eq_single (Sum.inl 0)]
        · simp [hZ0z, hZ0x, hx, ZMod.val_one]
        · intro q _ hq; simp [hZ0z, hq]
        · intro h; exact (h (mem_univ _)).elim
      rw [hprod] at hval
      simp only [hZ0ph, ZMod.val_zero, pow_zero, one_mul, hZ0x, add_zero] at hval
      linear_combination (1 / 2 : ℂ) * hval.symm
    have hφ_apply : ∀ y : κ → ZMod 2, φ.ofLp y = ψ'.ofLp (Sum.elim 0 y) := fun y ↦ by
      rw [contractLeft_apply, Finset.sum_eq_single (0 : Fin 1 → ZMod 2)]
      · rw [ket0_eq_ket, ket_apply]; simp
      · intro x _ hx; rw [ket0_eq_ket, ket_apply]; simp [hx]
      · intro h; exact (h (mem_univ _)).elim
    have hψ'_eq : ψ' = tensorProd ket0 φ := by
      ext x
      rw [tensorProd_apply, hφ_apply]
      rcases zmod2_cases_s (x (Sum.inl 0)) with h0 | h1
      · have hxl : x ∘ Sum.inl = 0 := funext fun i ↦ by fin_cases i; exact h0
        have hxs : Sum.elim (0 : Fin 1 → ZMod 2) (x ∘ Sum.inr) = x := funext fun s ↦ by
          cases s with
          | inl i => fin_cases i; exact h0.symm
          | inr k => rfl
        rw [hxl, ket0_eq_ket, ket_apply, hxs]; simp
      · have hxl : x ∘ Sum.inl ≠ 0 := fun h ↦ by
          have := congrFun h 0; simp [h1] at this
        rw [ket0_eq_ket, ket_apply, hψ'_vanish x h1]; simp [hxl]
    rcases isStabilizerState_iff.mp hψ' with ⟨hnorm', C', hC'0, hψ'C'⟩
    have hnormφ : ‖φ‖ = 1 := by
      rw [hψ'_eq, norm_tensorProd, norm_ket0, one_mul] at hnorm'; exact hnorm'
    have hZ0_comm : ∀ P ∈ C'.stabilizer, Commute P Z0 := by
      intro P hP; by_contra hnc
      have hanti := pauli_anticomm_of_not_comm hnc
      have h1 : (P * Z0).toLin ψ' = ψ' := by
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, hZ0ψ',
          (StabilizerCode.mem_codeSubspace_iff.mp hψ'C') P hP]
      have h2 : (P * Z0).toLin ψ' = -ψ' := by
        rw [hanti, PauliOp.toLin_mul, PauliOp.toLin_mul, LinearMap.comp_apply,
          LinearMap.comp_apply, (StabilizerCode.mem_codeSubspace_iff.mp hψ'C') P hP, hZ0ψ',
          PauliOp.toLin_def, PauliOp.toMatrix_negOne, map_neg, LinearMap.neg_apply,
          toEuclideanLin_one_apply]
      have h0 : ψ' = 0 := by
        have hneg : ψ' = -ψ' := h1.symm.trans h2
        have hsum : ψ' + ψ' = 0 := by
          conv_lhs => rhs; rw [hneg]
          exact add_neg_cancel _
        have := congrArg (((2 : ℂ)⁻¹) • ·) hsum
        rw [smul_zero, ← two_smul ℂ ψ', smul_smul] at this; simpa using this
      rw [h0, norm_zero] at hnorm'; norm_num at hnorm'
    have hZ0_mem : Z0 ∈ C'.stabilizer := by
      have horth_eq : PauliOp.symplecticBilin.orthogonal C'.symplecticSubspace =
          C'.symplecticSubspace := by
        refine (Submodule.eq_of_le_of_finrank_eq C'.symplecticSubspace_le_orthogonal ?_).symm
        have hV : Module.finrank (ZMod 2) (Fin 1 ⊕ κ → ZMod 2 × ZMod 2) =
            2 * Fintype.card (Fin 1 ⊕ κ) := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Module.finrank_prod, Module.finrank_self]; omega
        rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin, hV]
        have hle := C'.finrank_symplecticSubspace_le_card
        rw [StabilizerCode.numLogicalQubits_def] at hC'0; omega
      have hcent : Z0 ∈ C'.centralizer := by
        rw [StabilizerCode.centralizer_def]
        exact Subgroup.mem_centralizer_iff.mpr fun P hP ↦ (hZ0_comm P hP).eq
      have hsymp : Z0.symplecticVec ∈ C'.symplecticSubspace := by
        rw [← horth_eq]; exact StabilizerCode.mem_centralizer_iff_mem_orthogonal.mp hcent
      rcases C'.mem_symplecticSubspace_iff.mp hsymp with ⟨Q, hQ, hQZ⟩
      set D := Z0 * Q⁻¹
      have hdiff0 : D.symplecticVec = 0 := by
        rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_inv, hQZ]
        ext q <;> exact zmod2_add_self_s _
      have hx0 : D.xVec = 0 := funext fun q ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hdiff0 q)
      have hz0 : D.zVec = 0 := funext fun q ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hdiff0 q)
      have hsq : D * D = 1 := by
        change Z0 * Q⁻¹ * (Z0 * Q⁻¹) = 1
        rw [C'.inv_eq_self hQ]
        calc
          Z0 * Q * (Z0 * Q) = Z0 * (Q * Z0) * Q := by simp only [mul_assoc]
          _ = Z0 * (Z0 * Q) * Q := by rw [(hZ0_comm Q hQ).eq]
          _ = (Z0 * Z0) * (Q * Q) := by simp only [mul_assoc]
          _ = 1 := by rw [hZ0sq, C'.mul_self_eq_one hQ, mul_one]
      have hph := congrArg PauliOp.phase hsq
      simp only [PauliOp.phase_mul, hx0, hz0, Pi.zero_apply, mul_zero, sum_const_zero,
        ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one] at hph
      rcases zmod4_cases_s D.phase with h0 | h1 | h2 | h3
      · have h1' : Z0 * Q⁻¹ = 1 := by
          refine PauliOp.ext ?_ hx0 hz0
          rw [PauliOp.phase_one]; exact h0
        exact eq_of_mul_inv_eq_one h1' ▸ hQ
      · rw [h1] at hph; exact absurd hph (by decide)
      · have h2' : Z0 * Q⁻¹ = PauliOp.negOne := by
          refine PauliOp.ext ?_ ?_ ?_
          · rw [PauliOp.phase_negOne]; exact h2
          · rw [PauliOp.xVec_negOne]; exact hx0
          · rw [PauliOp.zVec_negOne]; exact hz0
        have hQeq : Z0 = PauliOp.negOne * Q := by
          have := congrArg (· * Q) h2'; simpa [inv_mul_cancel_right] using this
        have hact := hZ0ψ'
        rw [hQeq, PauliOp.toLin_mul, LinearMap.comp_apply,
          (StabilizerCode.mem_codeSubspace_iff.mp hψ'C') Q hQ,
          PauliOp.toLin_def, PauliOp.toMatrix_negOne, map_neg, LinearMap.neg_apply,
          toEuclideanLin_one_apply] at hact
        have h0 : ψ' = 0 := by
          have hsum : ψ' + ψ' = 0 := by nth_rw 1 [← hact]; exact neg_add_cancel _
          have := congrArg (((2 : ℂ)⁻¹) • ·) hsum
          rw [smul_zero, ← two_smul ℂ ψ', smul_smul] at this; simpa using this
        rw [h0, norm_zero] at hnorm'; norm_num at hnorm'
      · rw [h3] at hph; exact absurd hph (by decide)
    have hx_inl : ∀ P ∈ C'.stabilizer, P.xVec (Sum.inl 0) = 0 := fun P hP ↦ by
      have hc := (PauliOp.commute_iff_symplecticInner_eq_zero P Z0).mp (hZ0_comm P hP)
      rw [PauliOp.symplecticInner_def, Finset.sum_eq_single (Sum.inl 0)] at hc
      · simpa [PauliOp.symplecticVec_apply, hZ0z, hZ0x] using hc
      · intro q _ hq; simp [PauliOp.symplecticVec_apply, hZ0z, hZ0x, hq]
      · intro h; exact (h (mem_univ _)).elim
    let res : PauliOp (Fin 1 ⊕ κ) → PauliOp κ := fun P ↦
      ⟨P.phase, P.xVec ∘ Sum.inr, P.zVec ∘ Sum.inr⟩
    let S_res : Subgroup (PauliOp κ) :=
      { carrier := {Q | ∃ P ∈ C'.stabilizer, P.zVec (Sum.inl 0) = 0 ∧ res P = Q}
        mul_mem' := by
          rintro _ _ ⟨P, hP, hPz, rfl⟩ ⟨Q, hQ, hQz, rfl⟩
          refine ⟨P * Q, C'.stabilizer.mul_mem hP hQ, by simp [hPz, hQz], ?_⟩
          ext k
          · simp only [res, PauliOp.phase_mul, Fintype.sum_sum_type, Fin.sum_univ_one, hPz,
              zero_mul, zero_add]; rfl
          · rfl
          · rfl
        one_mem' := ⟨1, C'.stabilizer.one_mem, by simp [PauliOp.zVec_one],
          by ext k <;> simp [res, PauliOp.phase_one, PauliOp.xVec_one, PauliOp.zVec_one]⟩
        inv_mem' := by
          rintro _ ⟨P, hP, hPz, rfl⟩
          refine ⟨P⁻¹, C'.stabilizer.inv_mem hP, hPz, ?_⟩
          ext k
          · simp only [res, PauliOp.phase_inv, Fintype.sum_sum_type, Fin.sum_univ_one, hPz,
              zero_mul, zero_add]; rfl
          · rfl
          · rfl }
    let C_res : StabilizerCode κ :=
      { stabilizer := S_res
        comm_stabilizer := by
          rintro _ _ ⟨P, hP, hPz, rfl⟩ ⟨Q, hQ, hQz, rfl⟩
          rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
          have hc := (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mp (C'.comm_stabilizer hP hQ)
          rw [PauliOp.symplecticInner_def, Fintype.sum_sum_type, Fin.sum_univ_one] at hc
          simp only [PauliOp.symplecticVec_apply, hPz, hQz, mul_zero, zero_mul, add_zero,
            zero_add] at hc
          simpa [PauliOp.symplecticVec_apply, res] using hc
        negOne_notMem := by
          rintro ⟨P, hP, hPz, hEq⟩
          have hPneg : P = PauliOp.negOne := by
            ext q
            · rw [PauliOp.phase_negOne]
              simpa [res, PauliOp.phase_negOne] using congrArg PauliOp.phase hEq
            · rw [PauliOp.xVec_negOne]
              cases q with
              | inl i => fin_cases i; exact hx_inl P hP
              | inr k =>
                simpa [res, PauliOp.xVec_negOne] using congrFun (congrArg PauliOp.xVec hEq) k
            · rw [PauliOp.zVec_negOne]
              cases q with
              | inl i => fin_cases i; exact hPz
              | inr k =>
                simpa [res, PauliOp.zVec_negOne] using congrFun (congrArg PauliOp.zVec hEq) k
          exact C'.negOne_notMem (hPneg ▸ hP) }
    refine ⟨c, φ, isStabilizerState_iff.mpr ⟨hnormφ, C_res, ?_, ?_⟩, rfl⟩
    · have hcard_mul : 2 * Nat.card C_res.stabilizer = Nat.card C'.stabilizer := by
        let e : C_res.stabilizer × Bool ≃ C'.stabilizer :=
          { toFun p :=
              let P : PauliOp (Fin 1 ⊕ κ) :=
                ⟨p.1.1.phase, Sum.elim 0 p.1.1.xVec,
                  Sum.elim (fun _ ↦ if p.2 then 1 else 0) p.1.1.zVec⟩
              ⟨P, by
                rcases p.1.2 with ⟨Q, hQ, hQz, hQeq⟩
                have hQeq' : Q = ⟨p.1.1.phase, Sum.elim 0 p.1.1.xVec, Sum.elim 0 p.1.1.zVec⟩ := by
                  ext s
                  · exact congrArg (PauliOp.phase (ι := κ)) hQeq
                  · cases s with
                    | inl i => fin_cases i; exact hx_inl Q hQ
                    | inr k => exact congrFun (congrArg (PauliOp.xVec (ι := κ)) hQeq) k
                  · cases s with
                    | inl i => fin_cases i; exact hQz
                    | inr k => exact congrFun (congrArg (PauliOp.zVec (ι := κ)) hQeq) k
                cases hb : p.2
                · have hPeq : P = Q := by
                    rw [hQeq']; ext s
                    · rfl
                    · cases s <;> rfl
                    · cases s <;> simp [P, hb]
                  rw [hPeq]; exact hQ
                · have hPeq : P = Q * Z0 := by
                    ext s
                    · simp [P, hQeq', hZ0ph, hZ0x]
                    · cases s with
                      | inl i => fin_cases i; simp [P, hQeq', hZ0x]
                      | inr k => simp [P, hQeq', hZ0x]
                    · cases s with
                      | inl i => fin_cases i; simp [P, hb, hQeq', hZ0z]
                      | inr k => simp [P, hQeq', hZ0z]
                  rw [hPeq]; exact C'.stabilizer.mul_mem hQ hZ0_mem⟩
            invFun x :=
              if h : x.1.zVec (Sum.inl 0) = 0 then
                (⟨res x.1, ⟨x.1, x.2, h, rfl⟩⟩, false)
              else
                (⟨res (x.1 * Z0), ⟨x.1 * Z0, C'.stabilizer.mul_mem x.2 hZ0_mem, by
                  have h1 : x.1.zVec (Sum.inl 0) = 1 := (zmod2_cases_s _).resolve_left h
                  simp [hZ0z, h1, zmod2_add_self_s], rfl⟩⟩, true)
            left_inv := by
              rintro ⟨⟨Q, hQ⟩, b⟩
              cases b
              · simp [res]
              · dsimp only [↓reduceIte, Sum.elim_inl]
                ext
                · simp [res, hZ0ph, hZ0x]
                · simp [res, hZ0x]
                · simp [res, hZ0z]
                · rfl
            right_inv := by
              rintro ⟨P, hP⟩
              by_cases h0 : P.zVec (Sum.inl 0) = 0
              · simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                ext s
                · rfl
                · cases s with
                  | inl i => fin_cases i; exact (hx_inl P hP).symm
                  | inr k => rfl
                · cases s with
                  | inl i => fin_cases i; exact h0.symm
                  | inr k => rfl
              · have h1 : P.zVec (Sum.inl 0) = 1 := (zmod2_cases_s _).resolve_left h0
                simp only [h0, ↓reduceDIte, ↓reduceIte]
                ext s
                · simp [res, hZ0ph, hZ0x]
                · cases s with
                  | inl i => fin_cases i; exact (hx_inl P hP).symm
                  | inr k => simp [res, hZ0x]
                · cases s with
                  | inl i => fin_cases i; exact h1.symm
                  | inr k => simp [res, hZ0z] }
        have := Nat.card_congr e
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
          mul_comm] at this
        exact this
      rw [C_res.natCard_stabilizer, C'.natCard_stabilizer] at hcard_mul
      have hC'fr : Module.finrank (ZMod 2) C'.symplecticSubspace = Fintype.card (Fin 1 ⊕ κ) := by
        have hle := C'.finrank_symplecticSubspace_le_card
        rw [StabilizerCode.numLogicalQubits_def] at hC'0; omega
      rw [hC'fr, Fintype.card_sum, Fintype.card_fin, pow_add, pow_one] at hcard_mul
      have hpow : 2 ^ Module.finrank (ZMod 2) C_res.symplecticSubspace = 2 ^ Fintype.card κ :=
        Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hcard_mul
      have hfr := Nat.pow_right_injective (by norm_num) hpow
      rw [StabilizerCode.numLogicalQubits_def, hfr, Nat.sub_self]
    · rw [StabilizerCode.mem_codeSubspace_iff]
      rintro _ ⟨P, hP, hPz, rfl⟩
      ext y
      rw [pauliOp_toLin_apply, hφ_apply, hφ_apply]
      have hPψ' := congrArg (fun v : QubitHilbert (Fin 1 ⊕ κ) ↦ v.ofLp (Sum.elim 0 y))
        ((StabilizerCode.mem_codeSubspace_iff.mp hψ'C') P hP)
      rw [pauliOp_toLin_apply] at hPψ'
      have hsum_eq : Sum.elim (0 : Fin 1 → ZMod 2) y + P.xVec =
          Sum.elim (0 : Fin 1 → ZMod 2) (y + (res P).xVec) := funext fun s ↦ by
        cases s with
        | inl i => fin_cases i; simp [hx_inl P hP]
        | inr k => rfl
      rw [hsum_eq] at hPψ'
      have hprod : (∏ q : Fin 1 ⊕ κ,
            (-1 : ℂ) ^ (P.zVec q * (Sum.elim (0 : Fin 1 → ZMod 2) y q + P.xVec q)).val) =
          ∏ k : κ, (-1 : ℂ) ^ ((res P).zVec k * (y k + (res P).xVec k)).val := by
        rw [Fintype.prod_sum_type, Fin.prod_univ_one]
        simp [hPz, res]
      rw [hprod] at hPψ'
      exact hPψ'

end PauliProjectionAndContraction

end Papers.arxiv_2106_07740
