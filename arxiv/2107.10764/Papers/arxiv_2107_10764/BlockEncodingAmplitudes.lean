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

public import Papers.arxiv_2107_10764.BcaGates
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Block-Encoding of Amplitudes (Theorem 2, `\label{BCA}`)

This module constructs the exact `(1, 1, 0)`-block-encodings `Gtilde` and `Gtilde'` of
`-(G + G†) / 2` and `-(G' + G'†) / 2`, proves their multi-controlled `2`-call circuit
compilation (`multiCtrlBcaGtildeCircuit` for arbitrary `c` extra control wires, reused in
Theorem 4), and establishes **Theorem 2 (`\label{BCA}`, `main.tex:166-169`)**.

## Main results

* `Papers.«arxiv-2107.10764».blockExtract_bcaGtildeGate`: `Gtilde`/`Gtilde'` exact
  `(1, 1, 0)`-block-encoding of `bcaHermOp`.
* `Papers.«arxiv-2107.10764».implements_multiCtrlBcaGtildeCircuit`: multi-controlled `Gtilde` /
  `Gtilde'` compiled using exact `2` `ctrl-U`/`ctrl-U†` calls, `0` direct `U` calls, and
  `O(n + c)` elementary 1- and 2-qubit gates.
* `Papers.«arxiv-2107.10764».theorem_bca`: **Theorem 2 (`\label{BCA}`, `main.tex:166-169`)**.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### Left-Controlled Unitary on `1 + m` Qubits -/

private theorem splitBitsEquiv_one_fst_eq {m : ℕ} (y x : Fin (1 + m) → Bool) :
    (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1 ↔ y 0 = x 0 := by
  constructor
  · intro h; exact congrFun h 0
  · intro h0; ext i; rw [Subsingleton.elim i 0]; exact h0

/-- Left-controlled unitary on `1 + m` qubits: applies `V` on the last `m` wires iff wire `0`
equals `b`. Defined directly on `Fin (1 + m)` to align definitionally with `IsBlockEncoding 1`. -/
private noncomputable def ctrlLeftGate {m : ℕ} (b : Bool) (V : Gate m) : Gate (1 + m) :=
  let M : Matrix (Fin (1 + m) → Bool) (Fin (1 + m) → Bool) ℂ :=
    Matrix.of fun y x ↦
      if (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1 then
        if x 0 = b then (V : Matrix _ _ ℂ) (splitBitsEquiv 1 m y).2 (splitBitsEquiv 1 m x).2
        else if (splitBitsEquiv 1 m y).2 = (splitBitsEquiv 1 m x).2 then 1 else 0
      else 0
  ⟨M, by
    change M ∈ Matrix.unitaryGroup (Fin (1 + m) → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [← (splitBitsEquiv 1 m).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    by_cases hp : (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1
    · rw [Finset.sum_eq_single (splitBitsEquiv 1 m x).1]
      · simp only [hp, ↓reduceIte]
        have hx0 : ((splitBitsEquiv 1 m).symm ((splitBitsEquiv 1 m x).1,
            (splitBitsEquiv 1 m x).2)) 0 = x 0 := by rw [Equiv.symm_apply_apply]
        have h0_eq : ∀ r, ((splitBitsEquiv 1 m).symm ((splitBitsEquiv 1 m x).1, r)) 0 = x 0 := by
          intro r
          have h1 := congrFun (congrArg Prod.fst ((splitBitsEquiv 1 m).apply_symm_apply
            ((splitBitsEquiv 1 m x).1, r))) 0
          exact h1
        simp_rw [h0_eq]
        by_cases hxb : x 0 = b
        · simp only [hxb, ↓reduceIte]
          have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2)
            (splitBitsEquiv 1 m y).2) (splitBitsEquiv 1 m x).2
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply] at hV
          rw [hV]
          refine if_congr ⟨fun h2 ↦ (splitBitsEquiv 1 m).injective (Prod.ext hp h2),
            fun h ↦ by rw [h]⟩ rfl rfl
        · simp only [hxb, ↓reduceIte]
          by_cases h2 : (splitBitsEquiv 1 m y).2 = (splitBitsEquiv 1 m x).2
          · have hyx : y = x := (splitBitsEquiv 1 m).injective (Prod.ext hp h2)
            simp only [hyx, ↓reduceIte]
            rw [Finset.sum_eq_single (splitBitsEquiv 1 m x).2]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · simp
          · have hyx : y ≠ x := fun h ↦ h2 (by rw [h])
            simp only [hyx, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            by_cases ha : (splitBitsEquiv 1 m y).2 = r
            · have hb : (splitBitsEquiv 1 m x).2 ≠ r := fun h ↦ h2 (ha.trans h.symm)
              simp [ha, hb]
            · simp [ha]
      · intro p _ hpx
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [Ne.symm hpx]
      · simp
    · have hyx : y ≠ x := fun h ↦ hp (by rw [h])
      simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : (splitBitsEquiv 1 m y).1 = p
      · have h2 : (splitBitsEquiv 1 m x).1 ≠ p := fun h ↦ hp (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]⟩

private theorem ctrlLeftGate_apply {m : ℕ} (b : Bool) (V : Gate m)
    (y x : Fin (1 + m) → Bool) :
    (ctrlLeftGate b V : Matrix _ _ ℂ) y x =
      if (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1 then
        if x 0 = b then (V : Matrix _ _ ℂ) (splitBitsEquiv 1 m y).2 (splitBitsEquiv 1 m x).2
        else if (splitBitsEquiv 1 m y).2 = (splitBitsEquiv 1 m x).2 then 1 else 0
      else 0 :=
  rfl

private theorem ctrlLeftGate_mul {m : ℕ} (b : Bool) (V₁ V₂ : Gate m) :
    ctrlLeftGate b V₁ * ctrlLeftGate b V₂ = ctrlLeftGate b (V₁ * V₂) := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, ctrlLeftGate_apply]
  rw [← (splitBitsEquiv 1 m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases hp : (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single (splitBitsEquiv 1 m x).1]
    · simp only [↓reduceIte]
      have h0_eq : ∀ r, ((splitBitsEquiv 1 m).symm ((splitBitsEquiv 1 m x).1, r)) 0 = x 0 :=
        fun r ↦ congrFun (congrArg Prod.fst ((splitBitsEquiv 1 m).apply_symm_apply
          ((splitBitsEquiv 1 m x).1, r))) 0
      simp_rw [h0_eq]
      by_cases hxb : x 0 = b
      · simp [hxb]
      · simp only [hxb, ↓reduceIte]
        by_cases h2 : (splitBitsEquiv 1 m y).2 = (splitBitsEquiv 1 m x).2
        · simp only [h2, ↓reduceIte]
          rw [Finset.sum_eq_single (splitBitsEquiv 1 m x).2]
          · simp
          · intro r _ hr; simp [hr]
          · simp
        · simp only [h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases ha : (splitBitsEquiv 1 m y).2 = r
          · have hb : r ≠ (splitBitsEquiv 1 m x).2 := fun h ↦ h2 (ha.trans h)
            simp [ha, hb]
          · simp [ha]
    · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hpx]
    · simp
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : (splitBitsEquiv 1 m y).1 = p
    · have h2 : p ≠ (splitBitsEquiv 1 m x).1 := fun h ↦ hp (h1.trans h)
      simp [h1, h2]
    · simp [h1]

private theorem place_natAdd1_eq_ctrlLeftGate {m : ℕ} (Q : Gate m) :
    place (Fin.natAddEmb 1) Q = ctrlLeftGate true Q * ctrlLeftGate false Q := by
  apply Subtype.ext; ext y x
  simp only [place_apply, Submonoid.coe_mul, Matrix.mul_apply, ctrlLeftGate_apply]
  rw [← (splitBitsEquiv 1 m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  have hiff : (∀ j : Fin (1 + m), (¬∃ i : Fin m, Fin.natAddEmb 1 i = j) → y j = x j) ↔
      (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1 := by
    rw [splitBitsEquiv_one_fst_eq]
    constructor
    · intro h; exact h 0 (by rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this)
    · intro h0 j hj
      by_cases hj0 : j.1 = 0
      · have : j = 0 := Fin.ext hj0; rwa [this]
      · exact absurd ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩ hj
  have hcomp : ∀ z : Fin (1 + m) → Bool, z ∘ Fin.natAddEmb 1 = (splitBitsEquiv 1 m z).2 :=
    fun _ ↦ rfl
  rw [hcomp y, hcomp x]
  by_cases hp : (splitBitsEquiv 1 m y).1 = (splitBitsEquiv 1 m x).1
  · simp only [eq_true (hiff.mpr hp), ↓reduceIte]
    rw [Finset.sum_eq_single (splitBitsEquiv 1 m x).1]
    · simp only [hp, ↓reduceIte]
      have h0_eq : ∀ r, ((splitBitsEquiv 1 m).symm ((splitBitsEquiv 1 m x).1, r)) 0 = x 0 :=
        fun r ↦ congrFun (congrArg Prod.fst ((splitBitsEquiv 1 m).apply_symm_apply
          ((splitBitsEquiv 1 m x).1, r))) 0
      simp_rw [h0_eq]
      cases hx0 : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single (splitBitsEquiv 1 m y).2]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · simp
      · simp only [Bool.true_eq_false, ↓reduceIte]
        rw [Finset.sum_eq_single (splitBitsEquiv 1 m x).2]
        · simp
        · intro r _ hr; simp [hr]
        · simp
    · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hpx]
    · simp
  · simp only [eq_false (hiff.not.mpr hp), ↓reduceIte]
    symm; refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : (splitBitsEquiv 1 m y).1 = p
    · have h2 : p ≠ (splitBitsEquiv 1 m x).1 := fun h ↦ hp (h1.trans h)
      simp [h1, h2]
    · simp [h1]

/-! ### Exact Block-Encoding `Gtilde` / `Gtilde'` and Multi-Controlled `2`-Call Circuit -/

/-- Exact `(1, 1, 0)`-block-encoding `Gtilde` (`withS = false`) or `Gtilde'` (`withS = true`) of
`-(G + G†) / 2` on `1 + (2 * n + 1)` qubits (Fig. 3, `main.tex:221-229`). -/
noncomputable def bcaGtildeGate (n : ℕ) (U : Gate n) (withS : Bool) : Gate (1 + (2 * n + 1)) :=
  let hA : Gate (1 + (2 * n + 1)) := place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard
  let negI : Gate (1 + (2 * n + 1)) := place (wire1 (0 : Fin (1 + (2 * n + 1)))) gateNegId
  let selG : Gate (1 + (2 * n + 1)) :=
    ctrlLeftGate true (star (bcaGGate n U withS)) * ctrlLeftGate false (bcaGGate n U withS)
  hA * negI * selG * hA

/-- `bcaGtildeGate` is an exact `(1, 1, 0)`-block-encoding of `bcaHermOp`. -/
theorem blockExtract_bcaGtildeGate (n : ℕ) (U : Gate n) (withS : Bool) :
    blockExtract 1 (2 * n + 1) (bcaGtildeGate n U withS : Matrix _ _ ℂ) =
      bcaHermOp n U withS := by
  have hentry : ∀ (M : Gate (1 + (2 * n + 1))) (z₁ z₂ : Fin (1 + (2 * n + 1)) → Bool),
      (M : Matrix _ _ ℂ) z₁ z₂ = inner ℂ (ket z₁) (unitaryEquiv M (ket z₂)) := fun M z₁ z₂ ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply,
      unitaryEquiv_apply, mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [Finset.sum_eq_single z₁]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  ext y x
  simp only [blockExtract_apply, bcaGtildeGate, hentry, mul_assoc, unitaryEquiv_mul]
  have hHstar : star (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) =
      place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard := by
    have hHsq1 : Gate.hadamard * Gate.hadamard = 1 := by
      apply Subtype.ext; ext r s
      simp only [Submonoid.coe_mul, Matrix.mul_apply, Gate.hadamard_apply,
        OneMemClass.coe_one, Matrix.one_apply]
      have hfin : (Finset.univ : Finset (Fin 1 → Bool)) =
          {fun _ ↦ false, fun _ ↦ true} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hf : f 0
        · left; ext i; rw [Subsingleton.elim i 0]; exact hf
        · right; ext i; rw [Subsingleton.elim i 0]; exact hf
      rw [hfin, Finset.sum_pair (by intro h; have := congrFun h 0; simp at this)]
      have hr : r = (fun _ ↦ r 0) := by ext i; rw [Subsingleton.elim i 0]
      have hs : s = (fun _ ↦ s 0) := by ext i; rw [Subsingleton.elim i 0]
      rw [hr, hs]
      have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * 2 = 1 := by
        rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
        push_cast; ring
      have hne_ft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
        have := congrFun h 0; simp at this
      cases r 0 <;> cases s 0
      · simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul]
        linear_combination hsq2
      · simp only [hne_ft, Bool.and_false, Bool.and_true, Bool.false_eq_true,
          ↓reduceIte, one_mul, neg_mul]
        ring
      · simp only [hne_ft.symm, Bool.and_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, one_mul]
        ring
      · simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul,
          neg_mul, mul_neg, neg_neg]
        linear_combination hsq2
    have hsq : place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard *
        place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard = 1 := by
      rw [← map_mul, hHsq1, map_one]
    calc star (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard)
        = star (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) * 1 := (mul_one _).symm
      _ = star (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) *
            (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard *
              place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) := by rw [hsq]
      _ = place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard := by
            rw [← mul_assoc, Unitary.star_mul_self, one_mul]
  have hadj : ∀ ψ φ : Qubits (1 + (2 * n + 1)),
      inner ℂ ψ (unitaryEquiv (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) φ) =
      inner ℂ (unitaryEquiv (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) ψ) φ := by
    intro ψ φ
    have h1 := (unitaryEquiv
      (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard)).inner_map_map
      (unitaryEquiv (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) ψ) φ
    have hsq : place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard *
        place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard = 1 := by
      conv_lhs => arg 1; rw [← hHstar]
      exact Unitary.star_mul_self _
    rw [← unitaryEquiv_mul, hsq, unitaryEquiv_one] at h1
    exact h1
  rw [hadj, eval_place_hadamard_ket, eval_place_hadamard_ket]
  have hzero0 : ∀ v : Fin (2 * n + 1) → Bool, zeroAncEmbed 1 (2 * n + 1) v 0 = false := fun v ↦ by
    change zeroAncEmbed 1 (2 * n + 1) v (Fin.castAdd (2 * n + 1) 0) = false
    simp
  simp only [hzero0, Bool.false_eq_true, ↓reduceIte, one_mul]
  have hneg : ∀ ψ : Qubits (1 + (2 * n + 1)),
      unitaryEquiv (place (wire1 (0 : Fin (1 + (2 * n + 1)))) gateNegId) ψ = (-1 : ℂ) • ψ := by
    intro ψ; rw [← sum_smul_ket ψ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, eval_place_gateNegId_ket, smul_comm]
  rw [hneg, inner_smul_right, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  have hsel_entry : ∀ (b₁ b₂ : Bool),
      inner ℂ (ket (Function.update (zeroAncEmbed 1 (2 * n + 1) y) 0 b₁))
        (unitaryEquiv
          (ctrlLeftGate true (star (bcaGGate n U withS)) * ctrlLeftGate false (bcaGGate n U withS))
          (ket (Function.update (zeroAncEmbed 1 (2 * n + 1) x) 0 b₂))) =
      if b₁ = b₂ then
        if b₁ = false then (bcaGGate n U withS : Matrix _ _ ℂ) y x
        else ((bcaGGate n U withS : Matrix _ _ ℂ)ᴴ) y x
      else 0 := by
    intro b₁ b₂
    rw [← hentry]
    simp only [Submonoid.coe_mul, Matrix.mul_apply, ctrlLeftGate_apply]
    have hfst : ∀ (v : Fin (2 * n + 1) → Bool) (b : Bool),
        (splitBitsEquiv 1 (2 * n + 1) (Function.update (zeroAncEmbed 1 (2 * n + 1) v) 0 b)).1 =
          fun _ ↦ b := fun v b ↦ by
      ext i; rw [Subsingleton.elim i 0]
      have h0 : Fin.castAdd (2 * n + 1) (0 : Fin 1) = 0 := rfl
      simp [h0]
    have hsnd : ∀ (v : Fin (2 * n + 1) → Bool) (b : Bool),
        (splitBitsEquiv 1 (2 * n + 1) (Function.update (zeroAncEmbed 1 (2 * n + 1) v) 0 b)).2 =
          v := fun v b ↦ by
      ext i
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + (2 * n + 1))) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Function.update, hne]
    rw [← (splitBitsEquiv 1 (2 * n + 1)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, hfst, hsnd, Function.update_self]
    have h0_eq : ∀ p r, ((splitBitsEquiv 1 (2 * n + 1)).symm (p, r)) 0 = p 0 := fun p r ↦
      congrFun (congrArg Prod.fst ((splitBitsEquiv 1 (2 * n + 1)).apply_symm_apply (p, r))) 0
    simp_rw [h0_eq]
    have hconst_eq : ∀ a b : Bool, ((fun _ : Fin 1 ↦ a) = fun _ ↦ b) ↔ a = b := fun a b ↦
      ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩
    cases b₁ <;> cases b₂
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single y]
        · simp
        · intro r _ hry; simp [Ne.symm hry]
        · simp
      · intro p _ hp
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [hp]
      · simp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : (fun _ : Fin 1 ↦ false) = p
      · have h2 : p ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
          have := congrFun (h1.trans h) 0; simp at this
        simp [h1, h2]
      · simp [h1]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : (fun _ : Fin 1 ↦ true) = p
      · have h2 : p ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
          have := congrFun (h1.trans h) 0; simp at this
        simp [h1, h2]
      · simp [h1]
    · simp only [↓reduceIte, Bool.true_eq_false]
      rw [Finset.sum_eq_single (fun _ ↦ true)]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single x]
        · simp [Unitary.coe_star]
        · intro r _ hrx; simp [hrx]
        · simp
      · intro p _ hp
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [hp]
      · simp
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right]
  simp_rw [← unitaryEquiv_mul, hsel_entry]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, add_zero, zero_add,
    map_inv₀, Complex.conj_ofReal, bcaHermOp_eq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hsq2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  linear_combination
    (-((bcaGGate n U withS : Matrix _ _ ℂ) y x +
      ((bcaGGate n U withS : Matrix _ _ ℂ)ᴴ) y x)) * hsq2

/-- `bcaGtildeGate` satisfies `IsBlockEncoding 1 1 0`. -/
theorem isBlockEncoding_bcaGtildeGate (n : ℕ) (U : Gate n) (withS : Bool) :
    IsBlockEncoding 1 1 0 (bcaGtildeGate n U withS) (bcaHermOp n U withS) :=
  isBlockEncoding_one_zero_iff.mpr (blockExtract_bcaGtildeGate n U withS)

/-- Multi-controlled `Gtilde` / `Gtilde'` unitary on `c + (1 + (2 * n + 1))` qubits: applies
`bcaGtildeGate n U withS` on the last `1 + (2 * n + 1)` qubits iff the first `c` control qubits
equal `pat`. -/
noncomputable def multiCtrlBcaGtildeGate (c n : ℕ) (pat : Fin c → Bool) (U : Gate n)
    (withS : Bool) : Gate (c + (1 + (2 * n + 1))) :=
  let m := 1 + (2 * n + 1)
  let M : Matrix (Fin (c + m) → Bool) (Fin (c + m) → Bool) ℂ :=
    Matrix.of fun y x ↦
      if (splitBitsEquiv c m y).1 = (splitBitsEquiv c m x).1 then
        if (splitBitsEquiv c m x).1 = pat then
          (bcaGtildeGate n U withS : Matrix _ _ ℂ)
            (splitBitsEquiv c m y).2 (splitBitsEquiv c m x).2
        else if (splitBitsEquiv c m y).2 = (splitBitsEquiv c m x).2 then 1 else 0
      else 0
  ⟨M, by
    change M ∈ Matrix.unitaryGroup (Fin (c + m) → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [← (splitBitsEquiv c m).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    by_cases hp : (splitBitsEquiv c m y).1 = (splitBitsEquiv c m x).1
    · rw [Finset.sum_eq_single (splitBitsEquiv c m x).1]
      · simp only [hp, ↓reduceIte]
        by_cases hpat : (splitBitsEquiv c m x).1 = pat
        · simp only [hpat, ↓reduceIte]
          have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
            (bcaGtildeGate n U withS).2) (splitBitsEquiv c m y).2) (splitBitsEquiv c m x).2
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply] at hU
          rw [hU]
          refine if_congr ⟨fun h2 ↦ (splitBitsEquiv c m).injective (Prod.ext hp h2),
            fun h ↦ by rw [h]⟩ rfl rfl
        · simp only [hpat, ↓reduceIte]
          by_cases h2 : (splitBitsEquiv c m y).2 = (splitBitsEquiv c m x).2
          · have hyx : y = x := (splitBitsEquiv c m).injective (Prod.ext hp h2)
            simp only [hyx, ↓reduceIte]
            rw [Finset.sum_eq_single (splitBitsEquiv c m x).2]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · simp
          · have hyx : y ≠ x := fun h ↦ h2 (by rw [h])
            simp only [hyx, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            by_cases ha : (splitBitsEquiv c m y).2 = r
            · have hb : (splitBitsEquiv c m x).2 ≠ r := fun h ↦ h2 (ha.trans h.symm)
              simp [ha, hb]
            · simp [ha]
      · intro p _ hpx
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [Ne.symm hpx]
      · simp
    · have hyx : y ≠ x := fun h ↦ hp (by rw [h])
      simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : (splitBitsEquiv c m y).1 = p
      · have h2 : (splitBitsEquiv c m x).1 ≠ p := fun h ↦ hp (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]⟩

/-- Entry formula for `multiCtrlBcaGtildeGate`. -/
theorem multiCtrlBcaGtildeGate_apply (c n : ℕ) (pat : Fin c → Bool) (U : Gate n) (withS : Bool)
    (y x : Fin (c + (1 + (2 * n + 1))) → Bool) :
    (multiCtrlBcaGtildeGate c n pat U withS : Matrix _ _ ℂ) y x =
      if (splitBitsEquiv c (1 + (2 * n + 1)) y).1 = (splitBitsEquiv c (1 + (2 * n + 1)) x).1 then
        if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat then
          (bcaGtildeGate n U withS : Matrix _ _ ℂ)
            (splitBitsEquiv c (1 + (2 * n + 1)) y).2 (splitBitsEquiv c (1 + (2 * n + 1)) x).2
        else if (splitBitsEquiv c (1 + (2 * n + 1)) y).2 =
            (splitBitsEquiv c (1 + (2 * n + 1)) x).2 then 1 else 0
      else 0 := by
  rfl

/-- Explicit `OracleCircuit` implementing `multiCtrlBcaGtildeGate c n pat U withS` using exact
**`2`** (hence `≤ 4`) calls to `ctrl-U`/`ctrl-U†`, **`0`** direct oracle calls, `O(n + c)`
elementary 1- and 2-qubit gates, and `c + n + 3` clean work ancillas!
The trick is sharing `W† → (ctrl-S_0) → W` across both `A = 0` (`G`) and `A = 1` (`G†`) as well
as inactive control branches (where `W · I · W† = I`). -/
noncomputable def multiCtrlBcaGtildeCircuit (c n : ℕ) (pat : Fin c → Bool) (withS : Bool) :
    OracleCircuit n ((c + (1 + (2 * n + 1))) + (c + n + 3)) :=
  let m := c + (1 + (2 * n + 1))
  let s := c + n + 3
  let aW : Fin m := Fin.natAdd c (0 : Fin (1 + (2 * n + 1)))
  let bcaEmb : Fin (2 * n + 1) ↪ Fin m :=
    (Fin.natAddEmb 1).trans (Fin.natAddEmb c)
  let cList : List (Fin m × Bool) := List.ofFn fun i : Fin c ↦ (Fin.castAdd _ i, pat i)
  let s0List : List (Fin m × Bool) :=
    cList ++ (List.ofFn fun r : Fin n ↦ (bcaEmb (daWire n r), false)) ++
      [(bcaEmb (bWire n), false)]
  let z0List : List (Fin m × Bool) := cList ++ [(aW, false), (bcaEmb (bWire n), true)]
  let z1List : List (Fin m × Bool) := cList ++ [(aW, true), (bcaEmb (bWire n), true)]
  let pad1 {r : ℕ} (hr : r ≤ s) : Fin (m + r) ↪ Fin (m + s) :=
    Fin.castLEEmb (Nat.add_le_add_left hr m)
  let stepH := OracleCircuit.mapWires (pad1 (by simp only [cList, List.length_ofFn]; omega))
    (multiCtrlGate1OracleCircuit (k := n) cList aW Gate.hadamard)
  let stepNeg := OracleCircuit.mapWires (pad1 (by simp only [cList, List.length_ofFn]; omega))
    (multiCtrlPhaseOracleCircuit (k := n) cList Real.pi)
  let stepZ0 := OracleCircuit.mapWires (pad1 (by simp only [z0List, cList, List.length_append,
    List.length_ofFn, List.length_cons, List.length_nil]; omega))
    (multiCtrlPhaseOracleCircuit (k := n) z0List Real.pi)
  let stepWdag := OracleCircuit.mapWires (bcaEmb.trans (Fin.castAddEmb s))
    (OracleCircuit.adjoint (bcaWCircuit n withS))
  let stepS0 := OracleCircuit.mapWires (pad1 (by simp only [s0List, cList, List.length_append,
    List.length_ofFn, List.length_cons, List.length_nil]; omega))
    (multiCtrlPhaseOracleCircuit (k := n) s0List Real.pi)
  let stepW := OracleCircuit.mapWires (bcaEmb.trans (Fin.castAddEmb s)) (bcaWCircuit n withS)
  let stepZ1 := OracleCircuit.mapWires (pad1 (by simp only [z1List, cList, List.length_append,
    List.length_ofFn, List.length_cons, List.length_nil]; omega))
    (multiCtrlPhaseOracleCircuit (k := n) z1List Real.pi)
  stepH ++ stepZ0 ++ stepWdag ++ stepS0 ++ stepW ++ stepZ1 ++ stepNeg ++ stepH

/-- `multiCtrlBcaGtildeCircuit` uses zero direct oracle calls. -/
@[simp] theorem oracleCount_multiCtrlBcaGtildeCircuit (c n : ℕ) (pat : Fin c → Bool)
    (withS : Bool) :
    OracleCircuit.oracleCount (multiCtrlBcaGtildeCircuit c n pat withS) = 0 := by
  unfold multiCtrlBcaGtildeCircuit
  simp only [OracleCircuit.oracleCount_append, OracleCircuit.oracleCount_mapWires,
    OracleCircuit.oracleCount_adjoint, oracleCount_multiCtrlGate1OracleCircuit,
    oracleCount_multiCtrlPhaseOracleCircuit, oracleCount_bcaWCircuit]

/-- `multiCtrlBcaGtildeCircuit` uses exact `2` controlled oracle calls (`ctrl-U` and `ctrl-U†`). -/
@[simp] theorem ctrlOracleCount_multiCtrlBcaGtildeCircuit (c n : ℕ) (pat : Fin c → Bool)
    (withS : Bool) :
    OracleCircuit.ctrlOracleCount (multiCtrlBcaGtildeCircuit c n pat withS) = 2 := by
  unfold multiCtrlBcaGtildeCircuit
  simp only [OracleCircuit.ctrlOracleCount_append, OracleCircuit.ctrlOracleCount_mapWires,
    OracleCircuit.ctrlOracleCount_adjoint, ctrlOracleCount_multiCtrlGate1OracleCircuit,
    ctrlOracleCount_multiCtrlPhaseOracleCircuit, ctrlOracleCount_bcaWCircuit]

/-- Elementary gate count bound for `multiCtrlBcaGtildeCircuit`: `O(n + c)`. -/
theorem elemCount_multiCtrlBcaGtildeCircuit (c n : ℕ) (pat : Fin c → Bool) (withS : Bool) :
    OracleCircuit.elemCount (multiCtrlBcaGtildeCircuit c n pat withS) ≤
      204 * c + 64 * n + 208 := by
  unfold multiCtrlBcaGtildeCircuit
  simp only [OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
    OracleCircuit.elemCount_adjoint]
  have hH := elemCount_multiCtrlGate1OracleCircuit (k := n)
    (List.ofFn fun i : Fin c ↦ (Fin.castAdd (1 + (2 * n + 1)) i, pat i))
    (Fin.natAdd c (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard
  have hNeg := elemCount_multiCtrlPhaseOracleCircuit (k := n)
    (List.ofFn fun i : Fin c ↦ (Fin.castAdd (1 + (2 * n + 1)) i, pat i)) Real.pi
  have hZ0 := elemCount_multiCtrlPhaseOracleCircuit (k := n)
    ((List.ofFn fun i : Fin c ↦ (Fin.castAdd (1 + (2 * n + 1)) i, pat i)) ++
      [(Fin.natAdd c (0 : Fin (1 + (2 * n + 1))), false),
       (((Fin.natAddEmb 1).trans (Fin.natAddEmb c)) (bWire n), true)]) Real.pi
  have hZ1 := elemCount_multiCtrlPhaseOracleCircuit (k := n)
    ((List.ofFn fun i : Fin c ↦ (Fin.castAdd (1 + (2 * n + 1)) i, pat i)) ++
      [(Fin.natAdd c (0 : Fin (1 + (2 * n + 1))), true),
       (((Fin.natAddEmb 1).trans (Fin.natAddEmb c)) (bWire n), true)]) Real.pi
  have hS0 := elemCount_multiCtrlPhaseOracleCircuit (k := n)
    ((List.ofFn fun i : Fin c ↦ (Fin.castAdd (1 + (2 * n + 1)) i, pat i)) ++
      (List.ofFn fun r : Fin n ↦
        (((Fin.natAddEmb 1).trans (Fin.natAddEmb c)) (daWire n r), false)) ++
      [(((Fin.natAddEmb 1).trans (Fin.natAddEmb c)) (bWire n), false)]) Real.pi
  have hW := elemCount_bcaWCircuit n withS
  simp only [List.length_append, List.length_ofFn, List.length_cons,
    List.length_nil] at hH hNeg hZ0 hZ1 hS0
  omega

/-- Correctness of `multiCtrlBcaGtildeCircuit`: cleanly implements `multiCtrlBcaGtildeGate` with
`c + n + 3` clean work ancillas. -/
theorem implements_multiCtrlBcaGtildeCircuit (c n : ℕ) (pat : Fin c → Bool) (U : Gate n)
    (withS : Bool) :
    ImplementsWithAncillas
      (OracleCircuit.toCircuit U (multiCtrlBcaGtildeCircuit c n pat withS))
      (multiCtrlBcaGtildeGate c n pat U withS) := by
  set m := c + (1 + (2 * n + 1))
  set s := c + n + 3
  set aW : Fin m := Fin.natAdd c (0 : Fin (1 + (2 * n + 1)))
  set bcaEmb : Fin (2 * n + 1) ↪ Fin m := (Fin.natAddEmb 1).trans (Fin.natAddEmb c)
  set cList : List (Fin m × Bool) := List.ofFn fun i : Fin c ↦ (Fin.castAdd _ i, pat i)
  set s0List : List (Fin m × Bool) :=
    cList ++ (List.ofFn fun r : Fin n ↦ (bcaEmb (daWire n r), false)) ++
      [(bcaEmb (bWire n), false)]
  set z0List : List (Fin m × Bool) := cList ++ [(aW, false), (bcaEmb (bWire n), true)]
  set z1List : List (Fin m × Bool) := cList ++ [(aW, true), (bcaEmb (bWire n), true)]
  have haW_not : ∀ p ∈ cList, p.1 ≠ aW := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    intro h; have := congrArg Fin.val h; simp [aW] at this; omega
  have hH := (implements_multiCtrlGate1OracleCircuit U cList aW haW_not Gate.hadamard).padAncillas
    (s' := s) (by simp only [cList, List.length_ofFn, s]; omega)
  have hNeg := (implements_multiCtrlPhaseOracleCircuit U cList Real.pi).padAncillas
    (s' := s) (by simp only [cList, List.length_ofFn, s]; omega)
  have hZ0 := (implements_multiCtrlPhaseOracleCircuit U z0List Real.pi).padAncillas
    (s' := s) (by simp only [z0List, cList, List.length_append, List.length_ofFn, List.length_cons,
      List.length_nil, s]; omega)
  have hZ1 := (implements_multiCtrlPhaseOracleCircuit U z1List Real.pi).padAncillas
    (s' := s) (by simp only [z1List, cList, List.length_append, List.length_ofFn, List.length_cons,
      List.length_nil, s]; omega)
  have hS0 := (implements_multiCtrlPhaseOracleCircuit U s0List Real.pi).padAncillas
    (s' := s) (by simp only [s0List, cList, List.length_append, List.length_ofFn, List.length_cons,
      List.length_nil, s]; omega)
  have hW_base : ImplementsWithAncillas (s := s)
      (OracleCircuit.toCircuit U (OracleCircuit.mapWires (bcaEmb.trans (Fin.castAddEmb s))
        (bcaWCircuit n withS)))
      (place bcaEmb (bcaWGate n U withS)) := by
    have h0 : ImplementsWithAncillas (s := 0)
        (OracleCircuit.toCircuit U (bcaWCircuit n withS)) (bcaWGate n U withS) :=
      implementsWithAncillas_zero (matrix_bcaWCircuit n U withS)
    have h1 := (h0.placeLift bcaEmb).padAncillas (s' := s) (Nat.zero_le s)
    rw [OracleCircuit.toCircuit_mapWires]
    have hcomp : Circuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left (Nat.zero_le s) m))
        (Circuit.mapWires (liftWorkAncEmb (s := 0) bcaEmb)
          (OracleCircuit.toCircuit U (bcaWCircuit n withS))) =
        Circuit.mapWires (bcaEmb.trans (Fin.castAddEmb s))
          (OracleCircuit.toCircuit U (bcaWCircuit n withS)) := by
      simp only [Circuit.mapWires, List.map_map]
      refine List.map_congr_left fun g _ ↦ ?_
      simp only [Function.comp_apply, PlacedGate.mapWires]
      congr 1; ext i
      simp only [Function.Embedding.trans_apply]
      have hcast0 : g.wires i = Fin.castAdd 0 (g.wires i) := rfl
      rw [hcast0, liftWorkAncEmb_castAdd]
      rfl
    rwa [← hcomp]
  have hWdag_base : ImplementsWithAncillas (s := s)
      (OracleCircuit.toCircuit U (OracleCircuit.mapWires (bcaEmb.trans (Fin.castAddEmb s))
        (OracleCircuit.adjoint (bcaWCircuit n withS))))
      (place bcaEmb (star (bcaWGate n U withS))) := by
    have h0 : ImplementsWithAncillas (s := 0)
        (OracleCircuit.toCircuit U (OracleCircuit.adjoint (bcaWCircuit n withS)))
        (star (bcaWGate n U withS)) :=
      implementsWithAncillas_zero ((OracleCircuit.matrix_toCircuit_adjoint U
        (bcaWCircuit n withS)).trans (congrArg star (matrix_bcaWCircuit n U withS)))
    have h1 := (h0.placeLift bcaEmb).padAncillas (s' := s) (Nat.zero_le s)
    rw [OracleCircuit.toCircuit_mapWires]
    have hcomp : Circuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left (Nat.zero_le s) m))
        (Circuit.mapWires (liftWorkAncEmb (s := 0) bcaEmb)
          (OracleCircuit.toCircuit U (OracleCircuit.adjoint (bcaWCircuit n withS)))) =
        Circuit.mapWires (bcaEmb.trans (Fin.castAddEmb s))
          (OracleCircuit.toCircuit U (OracleCircuit.adjoint (bcaWCircuit n withS))) := by
      simp only [Circuit.mapWires, List.map_map]
      refine List.map_congr_left fun g _ ↦ ?_
      simp only [Function.comp_apply, PlacedGate.mapWires]
      congr 1; ext i
      simp only [Function.Embedding.trans_apply]
      have hcast0 : g.wires i = Fin.castAdd 0 (g.wires i) := rfl
      rw [hcast0, liftWorkAncEmb_castAdd]
      rfl
    rwa [← hcomp]
  have hcomp_all := ((((((hH.append hZ0).append hWdag_base).append hS0).append
    hW_base).append hZ1).append hNeg).append hH
  have hgate_eq :
      multiCtrlGate1 m cList aW haW_not Gate.hadamard *
      multiCtrlPhaseGate m cList Real.pi *
      multiCtrlPhaseGate m z1List Real.pi *
      place bcaEmb (bcaWGate n U withS) *
      multiCtrlPhaseGate m s0List Real.pi *
      place bcaEmb (star (bcaWGate n U withS)) *
      multiCtrlPhaseGate m z0List Real.pi *
      multiCtrlGate1 m cList aW haW_not Gate.hadamard =
      multiCtrlBcaGtildeGate c n pat U withS := by
    have hmc_all : ∀ (x : Fin m → Bool),
        cList.all (fun p ↦ x p.1 == p.2) =
          decide ((splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat) := by
      intro x
      by_cases h : (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat
      · simp only [h, decide_true, cList, List.all_eq_true, List.mem_ofFn, forall_exists_index,
          forall_apply_eq_imp_iff]
        intro i; have := congrFun h i; simpa using this
      · simp only [h, decide_false]
        by_contra hne
        have ht : cList.all (fun p ↦ x p.1 == p.2) = true := by
          cases h' : cList.all (fun p ↦ x p.1 == p.2) <;> simp_all
        rw [List.all_eq_true] at ht
        apply h; ext i
        have := ht (Fin.castAdd _ i, pat i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
        simpa using this
    let liftCtrl (V : Gate (1 + (2 * n + 1))) : Gate m :=
      ⟨Matrix.of fun y x ↦
        if (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
            (splitBitsEquiv c (1 + (2 * n + 1)) x).1 then
          if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat then
            (V : Matrix _ _ ℂ) (splitBitsEquiv c (1 + (2 * n + 1)) y).2
              (splitBitsEquiv c (1 + (2 * n + 1)) x).2
          else if (splitBitsEquiv c (1 + (2 * n + 1)) y).2 =
            (splitBitsEquiv c (1 + (2 * n + 1)) x).2 then 1 else 0
        else 0, by
        change _ ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ
        rw [Matrix.mem_unitaryGroup_iff]
        ext y x
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.one_apply]
        rw [← (splitBitsEquiv c (1 + (2 * n + 1))).symm.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
        by_cases hp : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
            (splitBitsEquiv c (1 + (2 * n + 1)) x).1
        · rw [Finset.sum_eq_single (splitBitsEquiv c (1 + (2 * n + 1)) x).1]
          · simp only [hp, ↓reduceIte]
            by_cases hpat : (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat
            · simp only [hpat, ↓reduceIte]
              have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2)
                (splitBitsEquiv c (1 + (2 * n + 1)) y).2)
                (splitBitsEquiv c (1 + (2 * n + 1)) x).2
              simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
                Matrix.one_apply] at hV
              rw [hV]
              refine if_congr ⟨fun h2 ↦ (splitBitsEquiv c (1 + (2 * n + 1))).injective
                (Prod.ext hp h2), fun h ↦ by rw [h]⟩ rfl rfl
            · simp only [hpat, ↓reduceIte]
              by_cases h2 : (splitBitsEquiv c (1 + (2 * n + 1)) y).2 =
                  (splitBitsEquiv c (1 + (2 * n + 1)) x).2
              · have hyx : y = x :=
                  (splitBitsEquiv c (1 + (2 * n + 1))).injective (Prod.ext hp h2)
                simp only [hyx, ↓reduceIte]
                rw [Finset.sum_eq_single (splitBitsEquiv c (1 + (2 * n + 1)) x).2]
                · simp
                · intro r _ hr; simp [Ne.symm hr]
                · simp
              · have hyx : y ≠ x := fun h ↦ h2 (by rw [h])
                simp only [hyx, ↓reduceIte]
                refine Finset.sum_eq_zero fun r _ ↦ ?_
                by_cases ha : (splitBitsEquiv c (1 + (2 * n + 1)) y).2 = r
                · have hb : (splitBitsEquiv c (1 + (2 * n + 1)) x).2 ≠ r :=
                    fun h ↦ h2 (ha.trans h.symm)
                  simp [ha, hb]
                · simp [ha]
          · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [Ne.symm hpx]
          · simp
        · have hyx : y ≠ x := fun h ↦ hp (by rw [h])
          simp only [hyx, ↓reduceIte]
          refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases h1 : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 = p
          · have h2 : (splitBitsEquiv c (1 + (2 * n + 1)) x).1 ≠ p := fun h ↦ hp (h1.trans h.symm)
            simp [h1, h2]
          · simp [h1]⟩
    have hlift_mul : ∀ V₁ V₂, liftCtrl V₁ * liftCtrl V₂ = liftCtrl (V₁ * V₂) := by
      intro V₁ V₂
      apply Subtype.ext; ext y x
      simp only [Submonoid.coe_mul, Matrix.mul_apply, liftCtrl, Matrix.of_apply]
      rw [← (splitBitsEquiv c (1 + (2 * n + 1))).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      by_cases hp : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
          (splitBitsEquiv c (1 + (2 * n + 1)) x).1
      · simp only [hp, ↓reduceIte]
        rw [Finset.sum_eq_single (splitBitsEquiv c (1 + (2 * n + 1)) x).1]
        · simp only [↓reduceIte]
          by_cases hpat : (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat
          · simp [hpat]
          · simp only [hpat, ↓reduceIte]
            by_cases h2 : (splitBitsEquiv c (1 + (2 * n + 1)) y).2 =
                (splitBitsEquiv c (1 + (2 * n + 1)) x).2
            · simp only [h2, ↓reduceIte]
              rw [Finset.sum_eq_single (splitBitsEquiv c (1 + (2 * n + 1)) x).2]
              · simp
              · intro r _ hr; simp [hr]
              · simp
            · simp only [h2, ↓reduceIte]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              by_cases ha : (splitBitsEquiv c (1 + (2 * n + 1)) y).2 = r
              · have hb : r ≠ (splitBitsEquiv c (1 + (2 * n + 1)) x).2 :=
                  fun h ↦ h2 (ha.trans h)
                simp [ha, hb]
              · simp [ha]
        · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hpx]
        · simp
      · simp only [hp, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases h1 : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 = p
        · have h2 : p ≠ (splitBitsEquiv c (1 + (2 * n + 1)) x).1 := fun h ↦ hp (h1.trans h)
          simp [h1, h2]
        · simp [h1]
    have hgate_of_ket : ∀ (A B : Gate m),
        (∀ x : Fin m → Bool, unitaryEquiv A (ket x) = unitaryEquiv B (ket x)) → A = B := by
      intro A B hket; apply Subtype.ext; ext y x
      have h := congrFun (congrArg WithLp.ofLp (hket x)) y
      simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h
    have hconj_lift : ∀ (W : Gate (2 * n + 1)) (V : Gate (1 + (2 * n + 1))),
        place bcaEmb W * liftCtrl V * place bcaEmb (star W) =
          liftCtrl (place (Fin.natAddEmb 1) W * V * place (Fin.natAddEmb 1) (star W)) := by
      intro W V
      have hW_mat : ∀ (Q : Gate (2 * n + 1)) (y x : Fin m → Bool),
          (place bcaEmb Q : Matrix _ _ ℂ) y x =
            if (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
                (splitBitsEquiv c (1 + (2 * n + 1)) x).1 then
              (place (Fin.natAddEmb 1) Q : Matrix _ _ ℂ)
                (splitBitsEquiv c (1 + (2 * n + 1)) y).2
                (splitBitsEquiv c (1 + (2 * n + 1)) x).2
            else 0 := by
        intro Q y x
        simp only [place_apply]
        have hiff : (∀ j : Fin m, (¬∃ i : Fin (2 * n + 1), bcaEmb i = j) → y j = x j) ↔
            (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
              (splitBitsEquiv c (1 + (2 * n + 1)) x).1 ∧
            (∀ j : Fin (1 + (2 * n + 1)), (¬∃ i : Fin (2 * n + 1), Fin.natAddEmb 1 i = j) →
              (splitBitsEquiv c (1 + (2 * n + 1)) y).2 j =
              (splitBitsEquiv c (1 + (2 * n + 1)) x).2 j) := by
          constructor
          · intro h
            refine ⟨funext fun i ↦ ?_, fun j hj ↦ ?_⟩
            · refine h (Fin.castAdd _ i) ?_
              rintro ⟨r, hr⟩
              have hv := congrArg Fin.val hr
              simp only [m, bcaEmb, Function.Embedding.trans_apply, Fin.natAddEmb_apply] at hv
              simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
              omega
            · refine h (Fin.natAdd c j) ?_
              rintro ⟨r, hr⟩; exact hj ⟨r, Fin.natAdd_injective _ _ hr⟩
          · rintro ⟨h1, h2⟩ j hj
            revert hj
            refine Fin.addCases (fun i _ ↦ congrFun h1 i) (fun r hr ↦ h2 r ?_) j
            rintro ⟨k, hk⟩; exact hr ⟨k, by simp [bcaEmb, hk]; rfl⟩
        by_cases hc : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
            (splitBitsEquiv c (1 + (2 * n + 1)) x).1
        · by_cases ha : ∀ j : Fin (1 + (2 * n + 1)),
              (¬∃ i : Fin (2 * n + 1), Fin.natAddEmb 1 i = j) →
              (splitBitsEquiv c (1 + (2 * n + 1)) y).2 j =
              (splitBitsEquiv c (1 + (2 * n + 1)) x).2 j
          · simp only [eq_true (hiff.mpr ⟨hc, ha⟩), hc, eq_true ha, ↓reduceIte]
            rfl
          · have hnot : ¬∀ j, (¬∃ i, bcaEmb i = j) → y j = x j := fun h ↦ ha (hiff.mp h).2
            simp only [eq_false hnot, hc, eq_false ha, ↓reduceIte]
        · have hnot : ¬∀ j, (¬∃ i, bcaEmb i = j) → y j = x j := fun h ↦ hc (hiff.mp h).1
          simp only [eq_false hnot, hc, ↓reduceIte]
      apply Subtype.ext; ext y x
      simp only [Submonoid.coe_mul, Matrix.mul_apply, hW_mat, liftCtrl, Matrix.of_apply]
      rw [← (splitBitsEquiv c (1 + (2 * n + 1))).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      by_cases hp : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
          (splitBitsEquiv c (1 + (2 * n + 1)) x).1
      · simp only [hp, ↓reduceIte]
        rw [Finset.sum_eq_single (splitBitsEquiv c (1 + (2 * n + 1)) x).1]
        · simp only [↓reduceIte]
          have hinner_sum : ∀ r : Fin (1 + (2 * n + 1)) → Bool,
              (∑ z : Fin m → Bool,
                (if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 =
                    (splitBitsEquiv c (1 + (2 * n + 1)) z).1 then
                  (place (Fin.natAddEmb 1) W : Matrix _ _ ℂ)
                    (splitBitsEquiv c (1 + (2 * n + 1)) y).2
                    (splitBitsEquiv c (1 + (2 * n + 1)) z).2 else 0) *
                (if (splitBitsEquiv c (1 + (2 * n + 1)) z).1 =
                    (splitBitsEquiv c (1 + (2 * n + 1)) x).1 then
                  if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat then
                    (V : Matrix _ _ ℂ) (splitBitsEquiv c (1 + (2 * n + 1)) z).2 r
                  else if (splitBitsEquiv c (1 + (2 * n + 1)) z).2 = r then 1 else 0
                else 0)) =
              if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat then
                ((place (Fin.natAddEmb 1) W * V : Gate (1 + (2 * n + 1))) : Matrix _ _ ℂ)
                  (splitBitsEquiv c (1 + (2 * n + 1)) y).2 r
              else (place (Fin.natAddEmb 1) W : Matrix _ _ ℂ)
                (splitBitsEquiv c (1 + (2 * n + 1)) y).2 r := by
            intro r
            rw [← (splitBitsEquiv c (1 + (2 * n + 1))).symm.sum_comp, Fintype.sum_prod_type]
            simp only [Equiv.apply_symm_apply]
            rw [Finset.sum_eq_single (splitBitsEquiv c (1 + (2 * n + 1)) x).1]
            · simp only [↓reduceIte]
              by_cases hpat : (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat
              · simp [hpat, Submonoid.coe_mul, Matrix.mul_apply]
              · simp only [hpat, ↓reduceIte]
                rw [Finset.sum_eq_single r]
                · simp
                · intro t _ htr; simp [htr]
                · simp
            · intro p _ hpx; refine Finset.sum_eq_zero fun t _ ↦ ?_; simp [hpx]
            · simp
          have hsum_eq : (∑ r : Fin (1 + (2 * n + 1)) → Bool,
              (∑ z : Fin m → Bool,
                (if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 =
                    (splitBitsEquiv c (1 + (2 * n + 1)) z).1 then
                  (place (Fin.natAddEmb 1) W : Matrix _ _ ℂ)
                    (splitBitsEquiv c (1 + (2 * n + 1)) y).2
                    (splitBitsEquiv c (1 + (2 * n + 1)) z).2 else 0) *
                (if (splitBitsEquiv c (1 + (2 * n + 1)) z).1 =
                    (splitBitsEquiv c (1 + (2 * n + 1)) x).1 then
                  if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat then
                    (V : Matrix _ _ ℂ) (splitBitsEquiv c (1 + (2 * n + 1)) z).2 r
                  else if (splitBitsEquiv c (1 + (2 * n + 1)) z).2 = r then 1 else 0
                else 0)) *
              (place (Fin.natAddEmb 1) (star W) : Matrix _ _ ℂ) r
                (splitBitsEquiv c (1 + (2 * n + 1)) x).2) =
              ∑ r : Fin (1 + (2 * n + 1)) → Bool,
                (if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat then
                  ((place (Fin.natAddEmb 1) W * V : Gate (1 + (2 * n + 1))) : Matrix _ _ ℂ)
                    (splitBitsEquiv c (1 + (2 * n + 1)) y).2 r
                else (place (Fin.natAddEmb 1) W : Matrix _ _ ℂ)
                  (splitBitsEquiv c (1 + (2 * n + 1)) y).2 r) *
                (place (Fin.natAddEmb 1) (star W) : Matrix _ _ ℂ) r
                  (splitBitsEquiv c (1 + (2 * n + 1)) x).2 :=
            Finset.sum_congr rfl fun r _ ↦ congrArg (· * _) (hinner_sum r)
          rw [hsum_eq]
          by_cases hpat : (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat
          · simp only [hpat, ↓reduceIte, Submonoid.coe_mul, Matrix.mul_apply]
          · simp only [hpat, ↓reduceIte]
            have hWcancel : (place (Fin.natAddEmb 1) W).1 *
                (place (Fin.natAddEmb 1) (star W)).1 = 1 := by
              have h1 : place (Fin.natAddEmb 1) W * place (Fin.natAddEmb 1) (star W) = 1 := by
                rw [← map_mul, Unitary.mul_star_self, map_one]
              exact congrArg Subtype.val h1
            have hent := congrFun (congrFun hWcancel (splitBitsEquiv c (1 + (2 * n + 1)) y).2)
              (splitBitsEquiv c (1 + (2 * n + 1)) x).2
            simpa [Matrix.mul_apply, Matrix.one_apply] using hent
        · intro p _ hpx; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hpx]
        · simp
      · simp only [hp, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hpx : p = (splitBitsEquiv c (1 + (2 * n + 1)) x).1
        · subst hpx
          have hz : (∑ z : Fin m → Bool,
              (if (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
                  (splitBitsEquiv c (1 + (2 * n + 1)) z).1 then
                (place (Fin.natAddEmb 1) W : Matrix _ _ ℂ)
                  (splitBitsEquiv c (1 + (2 * n + 1)) y).2
                  (splitBitsEquiv c (1 + (2 * n + 1)) z).2 else 0) *
              (if (splitBitsEquiv c (1 + (2 * n + 1)) z).1 =
                  (splitBitsEquiv c (1 + (2 * n + 1)) x).1 then
                if (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat then
                  (V : Matrix _ _ ℂ) (splitBitsEquiv c (1 + (2 * n + 1)) z).2 r
                else if (splitBitsEquiv c (1 + (2 * n + 1)) z).2 = r then 1 else 0
              else 0)) = 0 := by
            refine Finset.sum_eq_zero fun z _ ↦ ?_
            by_cases h1 : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
                (splitBitsEquiv c (1 + (2 * n + 1)) z).1
            · have h2 : (splitBitsEquiv c (1 + (2 * n + 1)) z).1 ≠
                  (splitBitsEquiv c (1 + (2 * n + 1)) x).1 := fun h ↦ hp (h1.trans h)
              simp [h1, h2]
            · simp [h1]
          rw [hz, zero_mul]
        · simp [hpx]
    have hH_lift : multiCtrlGate1 m cList aW haW_not Gate.hadamard =
        liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) := by
      refine hgate_of_ket _ _ fun x ↦ ?_
      rw [eval_multiCtrlGate1_ket, hmc_all]
      ext y
      by_cases hpat : (splitBitsEquiv c (1 + (2 * n + 1)) x).1 = pat
      · simp only [hpat, decide_true, ↓reduceIte, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, liftCtrl,
          Matrix.of_apply, place_apply]
        have hiff : (∀ j : Fin m, (¬∃ i : Fin 1, wire1 aW i = j) → y j = x j) ↔
            (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
              (splitBitsEquiv c (1 + (2 * n + 1)) x).1 ∧
            (∀ j : Fin (1 + (2 * n + 1)),
              (¬∃ i : Fin 1, wire1 (0 : Fin (1 + (2 * n + 1))) i = j) →
              (splitBitsEquiv c (1 + (2 * n + 1)) y).2 j =
              (splitBitsEquiv c (1 + (2 * n + 1)) x).2 j) := by
          constructor
          · intro h
            refine ⟨funext fun i ↦ h (Fin.castAdd _ i) (by
              rintro ⟨_, hr⟩; rw [wire1_apply] at hr
              have hv := congrArg Fin.val hr; simp [aW] at hv; omega),
              fun j hj ↦ h (Fin.natAdd c j) (by
                rintro ⟨_, hr⟩; rw [wire1_apply] at hr
                exact hj ⟨0, by rw [wire1_apply]; exact Fin.natAdd_injective _ _ hr⟩)⟩
          · rintro ⟨h1, h2⟩ j hj
            revert hj
            refine Fin.addCases (fun i _ ↦ congrFun h1 i) (fun r hr ↦ h2 r ?_) j
            rintro ⟨_, h0⟩; rw [wire1_apply] at h0
            exact hr ⟨0, by rw [wire1_apply]; exact congrArg (Fin.natAdd c) h0⟩
        have hcomp_y : y ∘ wire1 aW = (splitBitsEquiv c (1 + (2 * n + 1)) y).2 ∘ wire1 0 := by
          ext i; simp [wire1_apply, aW]
        have hcomp_x : x ∘ wire1 aW = (splitBitsEquiv c (1 + (2 * n + 1)) x).2 ∘ wire1 0 := by
          ext i; simp [wire1_apply, aW]
        by_cases h1 : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
            (splitBitsEquiv c (1 + (2 * n + 1)) x).1
        · by_cases h2 : ∀ j : Fin (1 + (2 * n + 1)),
              (¬∃ i : Fin 1, wire1 (0 : Fin (1 + (2 * n + 1))) i = j) →
              (splitBitsEquiv c (1 + (2 * n + 1)) y).2 j =
              (splitBitsEquiv c (1 + (2 * n + 1)) x).2 j
          · simp only [eq_true (hiff.mpr ⟨h1, h2⟩), h1, hpat, eq_true h2, ↓reduceIte, hcomp_y,
              hcomp_x]
          · have hnot : ¬∀ j, (¬∃ i : Fin 1, wire1 aW i = j) → y j = x j :=
              fun h ↦ h2 (hiff.mp h).2
            simp only [eq_false hnot, h1, hpat, eq_false h2, ↓reduceIte]
        · have hnot : ¬∀ j, (¬∃ i : Fin 1, wire1 aW i = j) → y j = x j :=
            fun h ↦ h1 (hiff.mp h).1
          have hy_ne : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 ≠ pat :=
            fun hy ↦ h1 (hy.trans hpat.symm)
          simp only [eq_false hnot, hy_ne, ↓reduceIte]
      · simp only [hpat, decide_false, Bool.false_eq_true, ↓reduceIte, unitaryEquiv_apply, mulVec,
          dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          liftCtrl, Matrix.of_apply]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [hyx, ↓reduceIte]
          by_cases h1 : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
              (splitBitsEquiv c (1 + (2 * n + 1)) x).1
          · have h2 : (splitBitsEquiv c (1 + (2 * n + 1)) y).2 ≠
                (splitBitsEquiv c (1 + (2 * n + 1)) x).2 :=
              fun h ↦ hyx ((splitBitsEquiv c (1 + (2 * n + 1))).injective (Prod.ext h1 h))
            simp only [h1, h2, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
    have hphase_lift : ∀ (extra : List (Fin (1 + (2 * n + 1)) × Bool)) (V : Gate (1 + (2 * n + 1))),
        (∀ z : Fin (1 + (2 * n + 1)) → Bool,
          unitaryEquiv V (ket z) =
            (if extra.all (fun p ↦ z p.1 == p.2) then (-1 : ℂ) else 1) • ket z) →
        multiCtrlPhaseGate m (cList ++ extra.map fun p ↦ (Fin.natAdd c p.1, p.2)) Real.pi =
          liftCtrl V := by
      intro extra V hV
      refine hgate_of_ket _ _ fun x ↦ ?_
      rw [eval_multiCtrlPhaseGate_ket, List.all_append, hmc_all]
      have hextra : (extra.map fun p ↦ (Fin.natAdd c p.1, p.2)).all (fun p ↦ x p.1 == p.2) =
          extra.all (fun p ↦ (splitBitsEquiv c (1 + (2 * n + 1)) x).2 p.1 == p.2) := by
        simp [List.all_map, Function.comp_def]
      rw [hextra]
      have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, liftCtrl, Matrix.of_apply, PiLp.smul_apply,
        smul_eq_mul, hpi]
      have hVentry : ∀ z₁ z₂ : Fin (1 + (2 * n + 1)) → Bool, (V : Matrix _ _ ℂ) z₁ z₂ =
          if z₁ = z₂ then if extra.all (fun p ↦ z₂ p.1 == p.2) then (-1 : ℂ) else 1 else 0 := by
        intro z₁ z₂
        have h := congrFun (congrArg WithLp.ofLp (hV z₂)) z₁
        simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at h
        exact h
      rw [hVentry]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        by_cases hpat : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 = pat <;>
          cases hex : extra.all (fun p ↦ (splitBitsEquiv c (1 + (2 * n + 1)) y).2 p.1 == p.2) <;>
          simp [hpat]
      · simp only [hyx, ↓reduceIte]
        by_cases h1 : (splitBitsEquiv c (1 + (2 * n + 1)) y).1 =
            (splitBitsEquiv c (1 + (2 * n + 1)) x).1
        · have h2 : (splitBitsEquiv c (1 + (2 * n + 1)) y).2 ≠
              (splitBitsEquiv c (1 + (2 * n + 1)) x).2 :=
            fun h ↦ hyx ((splitBitsEquiv c (1 + (2 * n + 1))).injective (Prod.ext h1 h))
          simp only [h1, h2, ↓reduceIte, ite_self]
        · simp only [h1, ↓reduceIte]
    have hNeg_lift : multiCtrlPhaseGate m cList Real.pi =
        liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) gateNegId) := by
      have h := hphase_lift [] (place (wire1 (0 : Fin (1 + (2 * n + 1)))) gateNegId)
        (fun z ↦ by simp [eval_place_gateNegId_ket])
      simpa using h
    have hZ_ket : ∀ (b : Bool) (z : Fin (1 + (2 * n + 1)) → Bool),
        unitaryEquiv (ctrlLeftGate b (place (wire1 (bWire n)) Gate.pauliZ)) (ket z) =
          (if ([(0, b), (Fin.natAdd 1 (bWire n), true)].all fun p ↦ z p.1 == p.2) then (-1 : ℂ)
            else 1) • ket z := by
      intro b z
      have hZ_ent : ∀ u v : Fin (2 * n + 1) → Bool,
          (place (wire1 (bWire n)) Gate.pauliZ : Matrix _ _ ℂ) u v =
            if u = v then if v (bWire n) then (-1 : ℂ) else 1 else 0 := by
        intro u v
        have h := congrFun (congrArg WithLp.ofLp (eval_place_pauliZ_ket (bWire n) v)) u
        simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at h
        exact h
      ext w
      simp only [List.all_cons, List.all_nil, Bool.and_true, unitaryEquiv_apply, mulVec, dotProduct,
        ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ctrlLeftGate_apply, hZ_ent, PiLp.smul_apply, smul_eq_mul]
      by_cases hwz : w = z
      · subst hwz
        simp only [↓reduceIte]
        have hbw : (splitBitsEquiv 1 (2 * n + 1) w).2 (bWire n) = w (Fin.natAdd 1 (bWire n)) := rfl
        rw [hbw]
        cases hw0 : w 0 <;> cases hb : b <;> cases hwb : w (Fin.natAdd 1 (bWire n)) <;> simp
      · simp only [hwz, ↓reduceIte]
        by_cases h1 : (splitBitsEquiv 1 (2 * n + 1) w).1 = (splitBitsEquiv 1 (2 * n + 1) z).1
        · have h2 : (splitBitsEquiv 1 (2 * n + 1) w).2 ≠ (splitBitsEquiv 1 (2 * n + 1) z).2 :=
            fun h ↦ hwz ((splitBitsEquiv 1 (2 * n + 1)).injective (Prod.ext h1 h))
          simp only [h1, h2, ↓reduceIte, ite_self]
        · simp only [h1, ↓reduceIte]
    have hZ0_lift : multiCtrlPhaseGate m z0List Real.pi =
        liftCtrl (ctrlLeftGate false (place (wire1 (bWire n)) Gate.pauliZ)) := by
      have h := hphase_lift [(0, false), (Fin.natAdd 1 (bWire n), true)]
        (ctrlLeftGate false (place (wire1 (bWire n)) Gate.pauliZ)) (hZ_ket false)
      have hz0 : cList ++ [(0, false), (Fin.natAdd 1 (bWire n), true)].map
          (fun p ↦ (Fin.natAdd c p.1, p.2)) = z0List := rfl
      rwa [hz0] at h
    have hZ1_lift : multiCtrlPhaseGate m z1List Real.pi =
        liftCtrl (ctrlLeftGate true (place (wire1 (bWire n)) Gate.pauliZ)) := by
      have h := hphase_lift [(0, true), (Fin.natAdd 1 (bWire n), true)]
        (ctrlLeftGate true (place (wire1 (bWire n)) Gate.pauliZ)) (hZ_ket true)
      have hz1 : cList ++ [(0, true), (Fin.natAdd 1 (bWire n), true)].map
          (fun p ↦ (Fin.natAdd c p.1, p.2)) = z1List := rfl
      rwa [hz1] at h
    have hS0_lift : multiCtrlPhaseGate m s0List Real.pi =
        liftCtrl (place (Fin.natAddEmb 1) (bcaS0Gate n)) := by
      have h := hphase_lift
        ((List.ofFn fun r : Fin n ↦ (Fin.natAdd 1 (daWire n r), false)) ++
          [(Fin.natAdd 1 (bWire n), false)])
        (place (Fin.natAddEmb 1) (bcaS0Gate n)) (fun z ↦ by
          have hS0_ent : ∀ u v : Fin (2 * n + 1) → Bool, (bcaS0Gate n : Matrix _ _ ℂ) u v =
              if u = v then
                if ((List.ofFn fun i : Fin n ↦ (daWire n i, false)) ++ [(bWire n, false)]).all
                  (fun p ↦ v p.1 == p.2) then (-1 : ℂ) else 1 else 0 := by
            intro u v
            have h1 := congrFun (congrArg WithLp.ofLp (eval_multiCtrlReflectGate_ket (2 * n + 1)
              ((List.ofFn fun i : Fin n ↦ (daWire n i, false)) ++ [(bWire n, false)]) v)) u
            rw [bcaS0Gate_eq]
            simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply,
              smul_eq_mul] at h1
            exact h1
          have hall_eq : (((List.ofFn fun r : Fin n ↦ (Fin.natAdd 1 (daWire n r), false)) ++
              [(Fin.natAdd 1 (bWire n), false)]).all fun p ↦ z p.1 == p.2) =
              (((List.ofFn fun i : Fin n ↦ (daWire n i, false)) ++
              [(bWire n, false)]).all fun p ↦ (splitBitsEquiv 1 (2 * n + 1) z).2 p.1 == p.2) := by
            simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
            congr 1
            have hmap : (List.ofFn fun r : Fin n ↦ (Fin.natAdd 1 (daWire n r), false)) =
                (List.ofFn fun i : Fin n ↦ (daWire n i, false)).map
                  fun p ↦ (Fin.natAdd 1 p.1, p.2) := by rw [List.map_ofFn]; rfl
            rw [hmap, List.all_map]
            rfl
          ext w
          simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, place_apply, hS0_ent, PiLp.smul_apply,
            smul_eq_mul, hall_eq]
          have hcomp : ∀ u : Fin (1 + (2 * n + 1)) → Bool,
              u ∘ Fin.natAddEmb 1 = (splitBitsEquiv 1 (2 * n + 1) u).2 := fun _ ↦ rfl
          rw [hcomp w, hcomp z]
          by_cases hwz : w = z
          · subst hwz
            simp only [↓reduceIte, implies_true]
          · simp only [hwz, ↓reduceIte]
            by_cases hoff : ∀ j : Fin (1 + (2 * n + 1)),
                (¬∃ i : Fin (2 * n + 1), Fin.natAddEmb 1 i = j) → w j = z j
            · have h2 : (splitBitsEquiv 1 (2 * n + 1) w).2 ≠
                  (splitBitsEquiv 1 (2 * n + 1) z).2 := by
                intro heq; apply hwz
                apply (splitBitsEquiv 1 (2 * n + 1)).injective
                refine Prod.ext ((splitBitsEquiv_one_fst_eq w z).mpr ?_) heq
                exact hoff 0 (by rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this)
              simp only [eq_true hoff, h2, ↓reduceIte]
            · simp only [eq_false hoff, ↓reduceIte])
      have hlist : cList ++ ((List.ofFn fun r : Fin n ↦ (Fin.natAdd 1 (daWire n r), false)) ++
            [(Fin.natAdd 1 (bWire n), false)]).map (fun p ↦ (Fin.natAdd c p.1, p.2)) = s0List := by
        simp only [s0List, List.map_append, List.map_ofFn, List.map_cons, List.map_nil,
          List.append_assoc]
        rfl
      rwa [hlist] at h
    rw [hH_lift, hNeg_lift, hZ1_lift, hS0_lift, hZ0_lift]
    have hW_conj : place bcaEmb (bcaWGate n U withS) *
        liftCtrl (place (Fin.natAddEmb 1) (bcaS0Gate n)) *
        place bcaEmb (star (bcaWGate n U withS)) =
        liftCtrl (place (Fin.natAddEmb 1)
          (bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS))) := by
      rw [hconj_lift, ← map_mul, ← map_mul]
    calc liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) *
          liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) gateNegId) *
          liftCtrl (ctrlLeftGate true (place (wire1 (bWire n)) Gate.pauliZ)) *
          place bcaEmb (bcaWGate n U withS) *
          liftCtrl (place (Fin.natAddEmb 1) (bcaS0Gate n)) *
          place bcaEmb (star (bcaWGate n U withS)) *
          liftCtrl (ctrlLeftGate false (place (wire1 (bWire n)) Gate.pauliZ)) *
          liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard)
        = liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) *
          liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) gateNegId) *
          liftCtrl (ctrlLeftGate true (place (wire1 (bWire n)) Gate.pauliZ)) *
          (place bcaEmb (bcaWGate n U withS) *
            liftCtrl (place (Fin.natAddEmb 1) (bcaS0Gate n)) *
            place bcaEmb (star (bcaWGate n U withS))) *
          liftCtrl (ctrlLeftGate false (place (wire1 (bWire n)) Gate.pauliZ)) *
          liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) := by
          simp only [mul_assoc]
      _ = liftCtrl (place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard *
            place (wire1 (0 : Fin (1 + (2 * n + 1)))) gateNegId *
            (ctrlLeftGate true (place (wire1 (bWire n)) Gate.pauliZ) *
              place (Fin.natAddEmb 1)
                (bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS)) *
              ctrlLeftGate false (place (wire1 (bWire n)) Gate.pauliZ)) *
            place (wire1 (0 : Fin (1 + (2 * n + 1)))) Gate.hadamard) := by
          rw [hW_conj]
          simp only [hlift_mul, mul_assoc]
      _ = multiCtrlBcaGtildeGate c n pat U withS := by
          have hmid_G : ctrlLeftGate true (place (wire1 (bWire n)) Gate.pauliZ) *
              place (Fin.natAddEmb 1)
                (bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS)) *
              ctrlLeftGate false (place (wire1 (bWire n)) Gate.pauliZ) =
              ctrlLeftGate true (star (bcaGGate n U withS)) *
                ctrlLeftGate false (bcaGGate n U withS) := by
            have hGstar : star (bcaGGate n U withS) =
                place (wire1 (bWire n)) Gate.pauliZ *
                  (bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS)) := by
              rw [bcaGGate_eq]
              simp only [star_mul, star_star, star_place_pauliZ, star_bcaS0Gate, mul_assoc]
            calc ctrlLeftGate true (place (wire1 (bWire n)) Gate.pauliZ) *
                  place (Fin.natAddEmb 1)
                    (bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS)) *
                  ctrlLeftGate false (place (wire1 (bWire n)) Gate.pauliZ)
                = (ctrlLeftGate true (place (wire1 (bWire n)) Gate.pauliZ) *
                    ctrlLeftGate true
                      (bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS))) *
                  (ctrlLeftGate false
                      (bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS)) *
                    ctrlLeftGate false (place (wire1 (bWire n)) Gate.pauliZ)) := by
                    rw [place_natAdd1_eq_ctrlLeftGate]; simp only [mul_assoc]
              _ = ctrlLeftGate true (star (bcaGGate n U withS)) *
                    ctrlLeftGate false (bcaGGate n U withS) := by
                    rw [ctrlLeftGate_mul, ctrlLeftGate_mul, ← hGstar, ← bcaGGate_eq]
          rw [hmid_G]
          rfl
  unfold multiCtrlBcaGtildeCircuit
  simp only [OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_mapWires] at hcomp_all ⊢
  rw [← hgate_eq]
  simpa only [mul_assoc] using hcomp_all

private theorem implementsWithAncillas_cast {m₁ m₂ s₁ s₂ : ℕ} (hm : m₁ = m₂) (hs : s₁ = s₂)
    {C : Circuit (m₁ + s₁)} {U : Gate m₁} (h : ImplementsWithAncillas C U) :
    ImplementsWithAncillas
      (Circuit.mapWires (Fin.castOrderIso (by rw [hm, hs])).toEmbedding C)
      (place (Fin.castOrderIso hm).toEmbedding U) := by
  subst hm; subst hs
  have hmap : Circuit.mapWires (Fin.castOrderIso rfl).toEmbedding C = C := by
    clear h
    induction C with
    | nil => rfl
    | cons g gs ih =>
      simp only [Circuit.mapWires, List.map_cons, PlacedGate.mapWires] at ih ⊢
      exact congrArg₂ List.cons (by cases g; congr 1) ih
  have hpl : place (Fin.castOrderIso rfl).toEmbedding U = U := by
    apply Subtype.ext; ext y x
    have hall : ∀ j, (¬∃ i, (Fin.castOrderIso rfl).toEmbedding i = j) → y j = x j :=
      fun j hj ↦ absurd ⟨j, rfl⟩ hj
    simp only [place_apply, eq_true hall, ↓reduceIte]; rfl
  rwa [hmap, hpl]

/-! ### Main Theorem 2 (`\label{BCA}`, `main.tex:166-169`) -/

/-- **Theorem 2 (`\label{BCA}`, `main.tex:166-169`) — Block-Encoding of Amplitudes**:
Given an `n`-qubit state-preparation oracle `U` preparing `∑_k c_k |k⟩` (`x_k = Re(c_k)`,
`y_k = Im(c_k)`), there exist unitaries `Gtilde` and `Gtilde'` on `1 + (2 * n + 1)` qubits
implemented by explicit oracle circuits `C` and `C'` (with `n + 3` clean work ancillas) such that:
1. `Gtilde` is an exact `(1, 1, 0)`-block-encoding of a Hermitian `(2 * n + 1)`-qubit matrix
   `H_re` with orthonormal eigenstates `|Ψ_k⟩` and eigenvalues `x_k = Re(⟨k | U | 0^n⟩)`
   (Eq. `\label{BCFA1}`);
2. `Gtilde'` is an exact `(1, 1, 0)`-block-encoding of a Hermitian `(2 * n + 1)`-qubit matrix
   `H_im` with orthonormal eigenstates `|Ψ'_k⟩` and eigenvalues `y_k = Im(⟨k | U | 0^n⟩)`
   (Eq. `\label{BCFA2}`);
3. Both `C` and `C'` use `0` direct oracle calls, at most `4` (in fact exactly `2`) calls to
   `ctrl-U`/`ctrl-U†`, and at most `64 * n + 208` elementary 1- and 2-qubit gates. -/
theorem theorem_bca (n : ℕ) (U : Gate n) :
    ∃ (Gtilde Gtilde' : Gate (1 + (2 * n + 1)))
      (H_re H_im : Matrix (Fin (2 * n + 1) → Bool) (Fin (2 * n + 1) → Bool) ℂ)
      (C C' : OracleCircuit n ((1 + (2 * n + 1)) + (n + 3))),
      H_re.IsHermitian ∧ H_im.IsHermitian ∧
      IsBlockEncoding 1 1 0 Gtilde H_re ∧
      IsBlockEncoding 1 1 0 Gtilde' H_im ∧
      (∀ k : Fin n → Bool,
        H_re *ᵥ (bcaPsiState n U false k).ofLp =
          (((preparedState U).ofLp k).re : ℂ) • (bcaPsiState n U false k).ofLp) ∧
      (∀ k : Fin n → Bool,
        H_im *ᵥ (bcaPsiState n U true k).ofLp =
          (((preparedState U).ofLp k).im : ℂ) • (bcaPsiState n U true k).ofLp) ∧
      Orthonormal ℂ (bcaPsiState n U false) ∧
      Orthonormal ℂ (bcaPsiState n U true) ∧
      ImplementsWithAncillas (OracleCircuit.toCircuit U C) Gtilde ∧
      ImplementsWithAncillas (OracleCircuit.toCircuit U C') Gtilde' ∧
      OracleCircuit.oracleCount C = 0 ∧ OracleCircuit.oracleCount C' = 0 ∧
      OracleCircuit.ctrlOracleCount C ≤ 4 ∧ OracleCircuit.ctrlOracleCount C' ≤ 4 ∧
      OracleCircuit.elemCount C ≤ 64 * n + 208 ∧
      OracleCircuit.elemCount C' ≤ 64 * n + 208 := by
  let pat0 : Fin 0 → Bool := Fin.elim0
  let hm : 0 + (1 + (2 * n + 1)) = 1 + (2 * n + 1) := Nat.zero_add _
  let hs : 0 + n + 3 = n + 3 := by omega
  let e0 : Fin ((0 + (1 + (2 * n + 1))) + (0 + n + 3)) ↪ Fin ((1 + (2 * n + 1)) + (n + 3)) :=
    (Fin.castOrderIso (by rw [hm, hs])).toEmbedding
  let C : OracleCircuit n ((1 + (2 * n + 1)) + (n + 3)) :=
    OracleCircuit.mapWires e0 (multiCtrlBcaGtildeCircuit 0 n pat0 false)
  let C' : OracleCircuit n ((1 + (2 * n + 1)) + (n + 3)) :=
    OracleCircuit.mapWires e0 (multiCtrlBcaGtildeCircuit 0 n pat0 true)
  have hcast : ∀ (withS : Bool),
      ImplementsWithAncillas (OracleCircuit.toCircuit U
        (OracleCircuit.mapWires e0 (multiCtrlBcaGtildeCircuit 0 n pat0 withS)))
        (bcaGtildeGate n U withS) := by
    intro withS
    have h0 := implementsWithAncillas_cast hm hs
      (implements_multiCtrlBcaGtildeCircuit 0 n pat0 U withS)
    rw [OracleCircuit.toCircuit_mapWires]
    have hgate : place (Fin.castOrderIso hm).toEmbedding
        (multiCtrlBcaGtildeGate 0 n pat0 U withS) = bcaGtildeGate n U withS := by
      apply Subtype.ext; ext y x
      have hall : ∀ j, (¬∃ i, (Fin.castOrderIso hm).toEmbedding i = j) → y j = x j := fun j hj ↦
        absurd ⟨(Fin.castOrderIso hm).symm j, (Fin.castOrderIso hm).apply_symm_apply j⟩ hj
      simp only [place_apply, eq_true hall, ↓reduceIte, multiCtrlBcaGtildeGate_apply]
      have h1 : (splitBitsEquiv 0 (1 + (2 * n + 1))
          (y ∘ (Fin.castOrderIso hm).toEmbedding)).1 = pat0 := funext fun i ↦ Fin.elim0 i
      have h2 : (splitBitsEquiv 0 (1 + (2 * n + 1))
          (x ∘ (Fin.castOrderIso hm).toEmbedding)).1 = pat0 := funext fun i ↦ Fin.elim0 i
      have h3 : (splitBitsEquiv 0 (1 + (2 * n + 1))
          (y ∘ (Fin.castOrderIso hm).toEmbedding)).2 = y := by
        ext i; simp [Function.comp_def]
      have h4 : (splitBitsEquiv 0 (1 + (2 * n + 1))
          (x ∘ (Fin.castOrderIso hm).toEmbedding)).2 = x := by
        ext i; simp [Function.comp_def]
      simp only [h1, h2, h3, h4, ↓reduceIte]
    rwa [hgate] at h0
  refine ⟨bcaGtildeGate n U false, bcaGtildeGate n U true,
    bcaHermOp n U false, bcaHermOp n U true, C, C',
    bcaHermOp_isHermitian n U false, bcaHermOp_isHermitian n U true,
    isBlockEncoding_bcaGtildeGate n U false, isBlockEncoding_bcaGtildeGate n U true,
    fun k ↦ by simpa using bcaHermOp_eigenvec n U false k,
    fun k ↦ by simpa using bcaHermOp_eigenvec n U true k,
    orthonormal_bcaPsiState n U false, orthonormal_bcaPsiState n U true,
    hcast false, hcast true,
    by simp [C], by simp [C'],
    by simp [C], by simp [C'],
    by simpa [C] using elemCount_multiCtrlBcaGtildeCircuit 0 n pat0 false,
    by simpa [C'] using elemCount_multiCtrlBcaGtildeCircuit 0 n pat0 true⟩

end Papers.arxiv_2107_10764
