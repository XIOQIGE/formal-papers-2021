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

public import Papers.arxiv_2102_01828.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ZX-Calculus, Scalar Rewriting Rules, and Graph-Like ZX-Diagrams

Formalization of Section 2.3 and Section 3 (Figure 4) of Chen Zhao and Xiao-Shan Gao,
*Analyzing the barren plateau phenomenon in training quantum neural networks with the ZX-calculus*
(`arXiv:2102.01828`, `main.tex:125-186`).

## Main definitions

* `zSpider`, `xSpider`: Z-spider and X-spider linear maps (`eq:def-spider`, `main.tex:131`).
* `hadamardTensor`: `k`-fold tensor product `H^{⊗ k}` of the Hadamard matrix.
* `SpiderColor`, `EdgeKind`, `ZXDiagram`, `ZXDiagram.IsGraphLike`: Definition 1
  (graph-like ZX-diagrams, Duncan et al. 2020, `main.tex:157-165`).
* `GraphLikeZX`, `GraphLikeZX.eval`: canonical graph-like ZX-diagrams with exact tensor
  semantics.

## Main results

* `rotZ_eq_phase_mul_zSpider`, `rotX_eq_phase_mul_xSpider`, `ketZero_eq_inv_sqrt_two_xSpider`,
  `cnot_eq_sqrt_two_zx`, `cz_eq_zx_hadamard_edge`: gate-to-ZX translations (`eq:gates_to_zx`).
* `zSpider_fusion`, `xSpider_fusion`, `hadamard_zSpider_hadamard`, `hadamard_xSpider_hadamard`,
  `zSpider_one_one_zero`, `xSpider_one_one_zero`, `zSpider_pi_copy`, `zSpider_copy_rule`,
  `zx_bialgebra_rule`, `zSpider_hopf_rule`, `zSpider_selfLoop`, `zSpider_hadamard_selfLoop`:
  scalar ZX-calculus rewriting rules (`fig:zx_rules`, `fig:edge-cancel`, `fig:zx_rules_scalar`).
* `GraphLikeZX.toZXDiagram_isGraphLike`: every `GraphLikeZX` satisfies `ZXDiagram.IsGraphLike`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-! ### Z-spiders, X-spiders, and Hadamard tensor products -/

/-- `k`-input, `l`-output **Z-spider** with phase `θ`:
`Z_k^l(θ) = |0⟩^{⊗ l}⟨0|^{⊗ k} + e^{i θ} |1⟩^{⊗ l}⟨1|^{⊗ k}` (`eq:def-spider`, `main.tex:131`). -/
noncomputable def zSpider (k l : ℕ) (θ : ℝ) :
    Matrix (Fin l → Bool) (Fin k → Bool) ℂ :=
  fun y x =>
    (if (∀ i, y i = false) ∧ (∀ j, x j = false) then 1 else 0) +
      Complex.exp (Complex.I * (θ : ℂ)) *
        (if (∀ i, y i = true) ∧ (∀ j, x j = true) then 1 else 0)

/-- Entry formula for `zSpider`. -/
@[simp] theorem zSpider_apply (k l : ℕ) (θ : ℝ) (y : Fin l → Bool) (x : Fin k → Bool) :
    zSpider k l θ y x =
      (if (∀ i, y i = false) ∧ (∀ j, x j = false) then 1 else 0) +
        Complex.exp (Complex.I * (θ : ℂ)) *
          (if (∀ i, y i = true) ∧ (∀ j, x j = true) then 1 else 0) := by
  unfold zSpider; rfl

/-- `k`-fold tensor product `H^{⊗ k}` of `Gate.hadamardMatrix`. -/
noncomputable def hadamardTensor (k : ℕ) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  fun y x => ∏ i : Fin k, Gate.hadamardMatrix (y i) (x i)

/-- Entry formula for `hadamardTensor`. -/
@[simp] theorem hadamardTensor_apply (k : ℕ) (y x : Fin k → Bool) :
    hadamardTensor k y x = ∏ i : Fin k, Gate.hadamardMatrix (y i) (x i) := by
  unfold hadamardTensor; rfl

/-- `hadamardTensor k` is Hermitian. -/
theorem hadamardTensor_isHermitian (k : ℕ) : (hadamardTensor k).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, hadamardTensor_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congr_fun (congr_fun Gate.star_hadamardMatrix (y i)) (x i)
  simpa [Matrix.star_apply] using h

/-- `H^{⊗ k} · H^{⊗ k} = I` (Hadamard cancellation rule `H² = I`). -/
theorem hadamardTensor_mul_self (k : ℕ) : hadamardTensor k * hadamardTensor k = 1 := by
  have h1 : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have h := Gate.hadamardMatrix_mem_unitaryGroup.2
    rw [Gate.star_hadamardMatrix] at h
    exact h
  ext y x
  simp only [Matrix.mul_apply, hadamardTensor_apply, Matrix.one_apply]
  have hfac : ∀ i : Fin k,
      (∑ b : Bool, Gate.hadamardMatrix (y i) b * Gate.hadamardMatrix b (x i)) =
        if y i = x i then 1 else 0 := by
    intro i
    have hi := congr_fun (congr_fun h1 (y i)) (x i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hi
  have hprod : (∑ z : Fin k → Bool,
      (∏ i : Fin k, Gate.hadamardMatrix (y i) (z i)) *
        (∏ i : Fin k, Gate.hadamardMatrix (z i) (x i))) =
      ∏ i : Fin k, ∑ b : Bool, Gate.hadamardMatrix (y i) b * Gate.hadamardMatrix b (x i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [hfac]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ↓reduceIte]
    rcases Function.ne_iff.mp h with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `k`-input, `l`-output **X-spider** with phase `θ`:
`X_k^l(θ) = H^{⊗ l} Z_k^l(θ) H^{⊗ k} = |+⟩^{⊗ l}⟨+|^{⊗ k} + e^{i θ} |-⟩^{⊗ l}⟨-|^{⊗ k}`
(`eq:def-spider`, `main.tex:131`). -/
noncomputable def xSpider (k l : ℕ) (θ : ℝ) :
    Matrix (Fin l → Bool) (Fin k → Bool) ℂ :=
  hadamardTensor l * zSpider k l θ * hadamardTensor k

/-- Explicit entry formula for `xSpider` in the computational basis:
`X_k^l(θ)_{y, x} = (1/√2)^{l+k} (1 + e^{i θ} (-1)^{wt(y) + wt(x)})`. -/
theorem xSpider_apply (k l : ℕ) (θ : ℝ) (y : Fin l → Bool) (x : Fin k → Bool) :
    xSpider k l θ y x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (l + k) *
        (1 + Complex.exp (Complex.I * (θ : ℂ)) *
          (∏ i : Fin l, (if y i then (-1 : ℂ) else 1)) *
          (∏ j : Fin k, (if x j then (-1 : ℂ) else 1))) := by
  unfold xSpider
  simp only [Matrix.mul_apply, zSpider_apply, hadamardTensor_apply]
  have hH_false : ∀ (m : ℕ) (v : Fin m → Bool),
      (∏ i : Fin m, Gate.hadamardMatrix (v i) false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m := by
    intro m v
    simp [Gate.hadamardMatrix]
  have hH_false' : ∀ (m : ℕ) (v : Fin m → Bool),
      (∏ i : Fin m, Gate.hadamardMatrix false (v i)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m := by
    intro m v
    simp [Gate.hadamardMatrix]
  have hH_true : ∀ (m : ℕ) (v : Fin m → Bool),
      (∏ i : Fin m, Gate.hadamardMatrix (v i) true) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * ∏ i : Fin m, (if v i then (-1 : ℂ) else 1) := by
    intro m v
    simp only [Gate.hadamardMatrix, Bool.and_true, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hH_true' : ∀ (m : ℕ) (v : Fin m → Bool),
      (∏ i : Fin m, Gate.hadamardMatrix true (v i)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * ∏ i : Fin m, (if v i then (-1 : ℂ) else 1) := by
    intro m v
    simp only [Gate.hadamardMatrix, Bool.true_and, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hall_f : ∀ (m : ℕ) (z : Fin m → Bool),
      (∀ i, z i = false) ↔ z = fun _ => false := fun _ z =>
    ⟨fun h => funext h, fun h i => by rw [h]⟩
  have hall_t : ∀ (m : ℕ) (z : Fin m → Bool),
      (∀ i, z i = true) ↔ z = fun _ => true := fun _ z =>
    ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp_rw [hall_f, hall_t]
  have hinner : ∀ w : Fin k → Bool,
      (∑ z : Fin l → Bool,
        (∏ i : Fin l, Gate.hadamardMatrix (y i) (z i)) *
          ((if z = (fun _ => false) ∧ w = (fun _ => false) then (1 : ℂ) else 0) +
            Complex.exp (Complex.I * (θ : ℂ)) *
              (if z = (fun _ => true) ∧ w = (fun _ => true) then 1 else 0))) =
      (if w = fun _ => false then ∏ i : Fin l, Gate.hadamardMatrix (y i) false else 0) +
        Complex.exp (Complex.I * (θ : ℂ)) *
          (if w = fun _ => true then ∏ i : Fin l, Gate.hadamardMatrix (y i) true else 0) := by
    intro w
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · by_cases hw : w = fun _ => false
      · simp [hw]
      · simp [hw]
    · by_cases hw : w = fun _ => true
      · subst hw
        rw [Finset.sum_eq_single (fun _ => true)]
        · simp [mul_comm]
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hw]
  simp_rw [hinner, add_mul, Finset.sum_add_distrib]
  have hs1 :
      (∑ w : Fin k → Bool,
        (if w = fun _ => false then ∏ i : Fin l, Gate.hadamardMatrix (y i) false else 0) *
          ∏ j : Fin k, Gate.hadamardMatrix (w j) (x j)) =
      (∏ i : Fin l, Gate.hadamardMatrix (y i) false) *
        (∏ j : Fin k, Gate.hadamardMatrix false (x j)) := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 :
      (∑ w : Fin k → Bool,
        Complex.exp (Complex.I * (θ : ℂ)) *
          (if w = fun _ => true then ∏ i : Fin l, Gate.hadamardMatrix (y i) true else 0) *
          ∏ j : Fin k, Gate.hadamardMatrix (w j) (x j)) =
      Complex.exp (Complex.I * (θ : ℂ)) *
        (∏ i : Fin l, Gate.hadamardMatrix (y i) true) *
        (∏ j : Fin k, Gate.hadamardMatrix true (x j)) := by
    rw [Finset.sum_eq_single (fun _ => true)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2, hH_false, hH_false', hH_true, hH_true', pow_add]
  ring

/-! ### Gate-to-ZX translations (`eq:gates_to_zx`, `main.tex:137`) -/

/-- `R_Z(θ) = e^{-i θ / 2} Z_1^1(θ)` (`eq:gates_to_zx`). -/
theorem rotZ_eq_phase_mul_zSpider (θ : ℝ) :
    (gateRotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zSpider 1 1 θ := by
  ext y x
  simp only [gateRotZ_apply, rotZ_apply, Matrix.smul_apply, zSpider_apply, smul_eq_mul,
    Fin.forall_fin_one]
  cases hy : y 0 <;> cases hx : x 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, and_self, and_false, false_and, mul_zero, mul_one, add_zero, zero_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- `R_X(θ) = e^{-i θ / 2} X_1^1(θ)` (`eq:gates_to_zx`). -/
theorem rotX_eq_phase_mul_xSpider (θ : ℝ) :
    (gateRotX θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • xSpider 1 1 θ := by
  have hrx : (gateRotX θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      hadamardTensor 1 * (gateRotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        hadamardTensor 1 := by
    ext y x
    rw [gateRotX_apply, rotX_eq_hadamard_rotZ_hadamard]
    simp only [Matrix.mul_apply, hadamardTensor_apply, gateRotZ_apply, Fin.prod_univ_one]
    symm
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b₁ =>
      (∑ b₂ : Bool, Gate.hadamardMatrix (y 0) b₂ * rotZ θ b₂ b₁) *
        Gate.hadamardMatrix b₁ (x 0)) (fun w => ?_)
    have hinner : (∑ z : Fin 1 → Bool, Gate.hadamardMatrix (y 0) (z 0) * rotZ θ (z 0) (w 0)) =
        ∑ b₂ : Bool, Gate.hadamardMatrix (y 0) b₂ * rotZ θ b₂ (w 0) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun _ => rfl)
    exact congrArg (· * Gate.hadamardMatrix (w 0) (x 0)) hinner
  rw [hrx, rotZ_eq_phase_mul_zSpider, Matrix.mul_smul, Matrix.smul_mul]
  unfold xSpider; rfl

/-- `|0⟩ = (1/√2) X_0^1(0)` (`eq:gates_to_zx`, `main.tex:137`, `main.tex:209`). -/
theorem ketZero_eq_inv_sqrt_two_xSpider (y : Fin 1 → Bool) (x : Fin 0 → Bool) :
    (ket (fun _ : Fin 1 => false)).ofLp y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * xSpider 0 1 0 y x := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [ket_apply, xSpider_apply]
  have hy_iff : (y = fun _ => false) ↔ y 0 = false :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  simp only [hy_iff, Fin.prod_univ_one, Fin.prod_univ_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, mul_one, add_zero, pow_one]
  cases hy : y 0 <;> simp
  linear_combination -2 * h2

/-- `CNOT = √2 · (Z_1^2(0) ∘ X_2^1(0))` (`eq:gates_to_zx`, `main.tex:137`). -/
theorem cnot_eq_sqrt_two_zx (y x : Fin 2 → Bool) :
    (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        ∑ m : Bool,
          zSpider 1 2 0 ![y 0, m] ![x 0] * xSpider 2 1 0 ![y 1] ![m, x 1] := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
    norm_num
  have hp3 : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 = 1 / 2 := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3
        = (((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
      _ = 1 * (1 / 2) := by rw [hsq, h2]
      _ = 1 / 2 := one_mul _
  rw [Gate.cnot_apply]
  have heq : y = Function.update x 1 (x 1 ^^ x 0) ↔ y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0) := by
    constructor
    · intro h; subst h; simp [Function.update]
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [Function.update, h0, h1]
  simp only [heq, Fintype.sum_bool, zSpider_apply, xSpider_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, Fin.forall_fin_one, Fin.forall_fin_two, Fin.prod_univ_one,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.bne_false, Bool.bne_true,
      Bool.not_false, Bool.not_true, ↓reduceIte, and_self, and_false,
      and_true, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, mul_neg, neg_neg]
  all_goals
    rw [show (1 : ℕ) + 2 = 3 from rfl, ← mul_assoc, hp3]
    norm_num

/-- `CZ = √2 · (Z_1^2(0) —H— Z_1^2(0))` (two Z-spiders connected by a Hadamard edge). -/
theorem cz_eq_zx_hadamard_edge (y x : Fin 2 → Bool) :
    (gateCZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        ∑ m₁ : Bool, ∑ m₂ : Bool,
          zSpider 1 2 0 ![y 0, m₁] ![x 0] *
            Gate.hadamardMatrix m₁ m₂ *
            zSpider 1 2 0 ![y 1, m₂] ![x 1] := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
    norm_num
  rw [gateCZ_apply]
  have heq : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
  simp only [heq, Fintype.sum_bool, zSpider_apply, Gate.hadamardMatrix, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul, Fin.forall_fin_one, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_self, Bool.and_false,
      Bool.false_and, ↓reduceIte, and_self, and_false, and_true,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg]
  all_goals
    first | (rw [hsq]) | simp

/-! ### Scalar ZX-calculus rewriting rules (`fig:zx_rules`, `fig:edge-cancel`) -/

/-- **Identity rule (`Id`)**: `Z_1^1(0) = I`. -/
theorem zSpider_one_one_zero : zSpider 1 1 0 = 1 := by
  ext y x
  have heq : y = x ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  simp only [zSpider_apply, Matrix.one_apply, heq, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, Fin.forall_fin_one]
  cases y 0 <;> cases x 0 <;> simp

/-- **Identity rule (`Id'`)**: `X_1^1(0) = I`. -/
theorem xSpider_one_one_zero : xSpider 1 1 0 = 1 := by
  unfold xSpider
  rw [zSpider_one_one_zero, Matrix.mul_one, hadamardTensor_mul_self]

/-- **Hadamard color changing (`H`)**: `H^{⊗ l} Z_k^l(θ) H^{⊗ k} = X_k^l(θ)`. -/
theorem hadamard_zSpider_hadamard (k l : ℕ) (θ : ℝ) :
    hadamardTensor l * zSpider k l θ * hadamardTensor k = xSpider k l θ := by
  unfold xSpider; rfl

/-- **Hadamard color changing (`H'`)**: `H^{⊗ l} X_k^l(θ) H^{⊗ k} = Z_k^l(θ)`. -/
theorem hadamard_xSpider_hadamard (k l : ℕ) (θ : ℝ) :
    hadamardTensor l * xSpider k l θ * hadamardTensor k = zSpider k l θ := by
  unfold xSpider
  calc hadamardTensor l * (hadamardTensor l * zSpider k l θ * hadamardTensor k) * hadamardTensor k
      = (hadamardTensor l * hadamardTensor l) * zSpider k l θ *
          (hadamardTensor k * hadamardTensor k) := by simp only [Matrix.mul_assoc]
    _ = zSpider k l θ := by rw [hadamardTensor_mul_self, hadamardTensor_mul_self, Matrix.one_mul,
        Matrix.mul_one]

/-- **Z-spider fusion rule (`f`)**: composing `Z_m^l(β)` and `Z_k^m(α)` along `m ≥ 1` connecting
wires fuses them into `Z_k^l(α + β)`. -/
theorem zSpider_fusion {k m l : ℕ} (hm : 1 ≤ m) (α β : ℝ) :
    zSpider m l β * zSpider k m α = zSpider k l (α + β) := by
  have hne : (fun _ : Fin m => false) ≠ (fun _ : Fin m => true) := by
    intro h
    have := congrFun h ⟨0, hm⟩
    exact Bool.false_ne_true this
  ext y x
  simp only [Matrix.mul_apply, zSpider_apply]
  have hall_f : ∀ z : Fin m → Bool, (∀ i, z i = false) ↔ z = fun _ => false := fun z =>
    ⟨fun h => funext h, fun h i => by rw [h]⟩
  have hall_t : ∀ z : Fin m → Bool, (∀ i, z i = true) ↔ z = fun _ => true := fun z =>
    ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp_rw [hall_f, hall_t]
  have hsplit :
      (∑ z : Fin m → Bool,
        ((if (∀ i, y i = false) ∧ z = fun _ => false then (1 : ℂ) else 0) +
          Complex.exp (Complex.I * (β : ℂ)) *
            (if (∀ i, y i = true) ∧ z = fun _ => true then 1 else 0)) *
        ((if z = (fun _ => false) ∧ ∀ j, x j = false then 1 else 0) +
          Complex.exp (Complex.I * (α : ℂ)) *
            (if z = (fun _ => true) ∧ ∀ j, x j = true then 1 else 0))) =
      (if (∀ i, y i = false) ∧ ∀ j, x j = false then 1 else 0) +
        Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) *
          (if (∀ i, y i = true) ∧ ∀ j, x j = true then 1 else 0) := by
    have hterm : ∀ z : Fin m → Bool,
        ((if (∀ i, y i = false) ∧ z = fun _ => false then (1 : ℂ) else 0) +
          Complex.exp (Complex.I * (β : ℂ)) *
            (if (∀ i, y i = true) ∧ z = fun _ => true then 1 else 0)) *
        ((if z = (fun _ => false) ∧ ∀ j, x j = false then 1 else 0) +
          Complex.exp (Complex.I * (α : ℂ)) *
            (if z = (fun _ => true) ∧ ∀ j, x j = true then 1 else 0)) =
        (if z = fun _ => false then
            (if (∀ i, y i = false) ∧ ∀ j, x j = false then (1 : ℂ) else 0) else 0) +
        (if z = fun _ => true then
            Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) *
              (if (∀ i, y i = true) ∧ ∀ j, x j = true then 1 else 0) else 0) := by
      intro z
      by_cases hzf : z = fun _ => false
      · subst hzf
        have hzt : (fun _ : Fin m => false) ≠ (fun _ => true) := hne
        by_cases hyf : ∀ i, y i = false <;> by_cases hxf : ∀ j, x j = false <;>
          simp [hzt, hyf, hxf]
      · by_cases hzt : z = fun _ => true
        · subst hzt
          by_cases hyt : ∀ i, y i = true <;> by_cases hxt : ∀ j, x j = true <;>
            simp [hzf, hyt, hxt]
        · simp [hzf, hzt]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsplit, ← Complex.exp_add]
  have hadd : Complex.I * (β : ℂ) + Complex.I * (α : ℂ) = Complex.I * ((α + β : ℝ) : ℂ) := by
    push_cast; ring
  rw [hadd]

/-- **X-spider fusion rule (`f'`)**: composing `X_m^l(β)` and `X_k^m(α)` along `m ≥ 1` wires
fuses them into `X_k^l(α + β)`. -/
theorem xSpider_fusion {k m l : ℕ} (hm : 1 ≤ m) (α β : ℝ) :
    xSpider m l β * xSpider k m α = xSpider k l (α + β) := by
  unfold xSpider
  calc (hadamardTensor l * zSpider m l β * hadamardTensor m) *
        (hadamardTensor m * zSpider k m α * hadamardTensor k)
      = hadamardTensor l * (zSpider m l β * (hadamardTensor m * hadamardTensor m) *
          zSpider k m α) * hadamardTensor k := by simp only [Matrix.mul_assoc]
    _ = hadamardTensor l * (zSpider m l β * zSpider k m α) * hadamardTensor k := by
          rw [hadamardTensor_mul_self, Matrix.mul_one]
    _ = hadamardTensor l * zSpider k l (α + β) * hadamardTensor k := by
          rw [zSpider_fusion hm]

/-- `X_1^1(π)` equals the Pauli-`X` gate (on `Fin 1 → Bool`). -/
theorem xSpider_one_one_pi (y x : Fin 1 → Bool) :
    xSpider 1 1 Real.pi y x = pauliX (y 0) (x 0) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [xSpider_apply, pauliX_apply]
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  rw [hexp, show (1 : ℕ) + 1 = 2 from rfl, h2]
  simp only [Fin.prod_univ_one]
  cases y 0 <;> cases x 0 <;> norm_num

/-- **π-copy rule (`π`) with exact scalar**: pushing `X_1^1(π)` through `Z_1^l(θ)` flips the phase
to `-θ` and yields scalar `e^{i θ}`. -/
theorem zSpider_pi_copy (l : ℕ) (θ : ℝ) (y : Fin l → Bool) (x : Fin 1 → Bool) :
    (zSpider 1 l θ * xSpider 1 1 Real.pi) y x =
      Complex.exp (Complex.I * (θ : ℂ)) *
        zSpider 1 l (-θ) (fun i => !(y i)) x := by
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b =>
      zSpider 1 l θ y (fun _ => b) * xSpider 1 1 Real.pi (fun _ => b) x)
      (fun z => by
        have hz : z = fun _ => z 0 := funext fun i => by rw [Fin.eq_zero i]
        conv_lhs => rw [hz]
        rfl)]
  rw [Fintype.sum_bool]
  simp only [xSpider_one_one_pi, pauliX_apply, zSpider_apply, Fin.forall_fin_one]
  have hf_not : (∀ i : Fin l, (!y i) = false) ↔ ∀ i : Fin l, y i = true := by
    constructor <;> intro h i <;> have hi := h i <;> cases hy : y i <;> simp_all
  have ht_not : (∀ i : Fin l, (!y i) = true) ↔ ∀ i : Fin l, y i = false := by
    constructor <;> intro h i <;> have hi := h i <;> cases hy : y i <;> simp_all
  simp_rw [hf_not, ht_not]
  have hexp_mul : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) =
      1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  cases hx : x 0 <;>
    by_cases hyf : ∀ i, y i = false <;> by_cases hyt : ∀ i, y i = true <;>
    simp [hyf, hyt, hexp_mul]

/-- **Copy rule (`c`) with exact scalar**: pushing `X_0^1(0)` into `Z_1^2(θ)` copies it into two
`X_0^1(0)` spiders with scalar `1 / √2`. -/
theorem zSpider_copy_rule (θ : ℝ) (y : Fin 2 → Bool) (x : Fin 0 → Bool) :
    (zSpider 1 2 θ * xSpider 0 1 0) y x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (xSpider 0 1 0 (fun _ => y 0) x * xSpider 0 1 0 (fun _ => y 1) x) := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b =>
      zSpider 1 2 θ y (fun _ => b) * xSpider 0 1 0 (fun _ => b) x)
      (fun z => by
        have hz : z = fun _ => z 0 := funext fun i => by rw [Fin.eq_zero i]
        conv_lhs => rw [hz]
        rfl)]
  rw [Fintype.sum_bool]
  simp only [zSpider_apply, xSpider_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, Fin.forall_fin_one, Fin.forall_fin_two, Fin.prod_univ_one, Fin.prod_univ_zero,
    add_zero, pow_one]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp
  linear_combination -4 * h2

/-- **Bialgebra rule (`b`) with exact scalar**: on two inputs and two outputs,
`(X_2^1(0) ⊗ X_2^1(0)) ∘ (I ⊗ SWAP ⊗ I) ∘ (Z_1^2(0) ⊗ Z_1^2(0)) = (1/√2) (Z_1^2(0) ∘ X_2^1(0))`. -/
theorem zx_bialgebra_rule (y x : Fin 2 → Bool) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
      xSpider 2 1 0 ![y 0] ![a, c] * xSpider 2 1 0 ![y 1] ![b, d] *
        zSpider 1 2 0 ![a, b] ![x 0] * zSpider 1 2 0 ![c, d] ![x 1]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (∑ m : Bool, zSpider 1 2 0 y ![m] * xSpider 2 1 0 ![m] x) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hp6 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 = 1 / 8 := by
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 3 := by ring
      _ = (1 / 2) ^ 3 := by rw [h2]
      _ = 1 / 8 := by norm_num
  have hp4 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 = 1 / 4 := by
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 := by ring
      _ = (1 / 2) ^ 2 := by rw [h2]
      _ = 1 / 4 := by norm_num
  simp only [Fintype.sum_bool, zSpider_apply, xSpider_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, Fin.forall_fin_one, Fin.forall_fin_two, Fin.prod_univ_one,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false,
      and_true, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, mul_neg, neg_neg]
  all_goals
    first
    | (rw [show (1 : ℕ) + 2 = 3 from rfl]; ring_nf; rw [hp6, hp4]; norm_num)
    | ring

/-- **Hopf / parallel Hadamard edge cancellation rule (`fig:edge-cancel`)**:
two parallel Hadamard edges between `Z`-spiders cancel with exact scalar `1 / 2`. -/
theorem zSpider_hopf_rule (b₁ b₂ : Bool) :
    Gate.hadamardMatrix b₁ b₂ * Gate.hadamardMatrix b₁ b₂ = 1 / 2 := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases b₁ <;> cases b₂ <;> simp [Gate.hadamardMatrix, h2]

/-- **Self-loop canceling rule (`fig:edge-cancel`)**: contracting two legs of a `Z`-spider with a
normal edge leaves the `Z`-spider unchanged. -/
theorem zSpider_selfLoop (k l : ℕ) (θ : ℝ) (y : Fin l → Bool) (x : Fin k → Bool) :
    (∑ b : Bool, zSpider (k + 1) (l + 1) θ (Fin.cons b y) (Fin.cons b x)) =
      zSpider k l θ y x := by
  rw [Fintype.sum_bool]
  simp only [zSpider_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
    Bool.true_eq_false, true_and, false_and, and_false, ↓reduceIte, mul_zero, add_zero, zero_add]
  ring

/-- **Hadamard self-loop canceling rule (`fig:edge-cancel`)**: contracting two legs of a `Z`-spider
with a Hadamard edge adds `π` to the phase and multiplies by `1 / √2`. -/
theorem zSpider_hadamard_selfLoop (k l : ℕ) (θ : ℝ) (y : Fin l → Bool) (x : Fin k → Bool) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
        Gate.hadamardMatrix b₁ b₂ * zSpider (k + 1) (l + 1) θ (Fin.cons b₁ y) (Fin.cons b₂ x)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * zSpider k l (θ + Real.pi) y x := by
  simp only [Fintype.sum_bool, zSpider_apply, Gate.hadamardMatrix, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, Bool.true_eq_false, Bool.and_self,
    Bool.and_false, Bool.false_and, true_and, false_and, and_false, ↓reduceIte,
    mul_zero, add_zero, zero_add, one_mul, neg_mul]
  have hexp : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    have h : Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hexp]
  ring

/-! ### Definition 1: Graph-like ZX-diagrams (`main.tex:157-165`, Duncan et al. 2020) -/

/-- Spider color in a ZX-diagram: green (`Z`) or red (`X`). -/
inductive SpiderColor : Type
  | Z
  | X
  deriving DecidableEq

/-- Edge type in a ZX-diagram: normal wire or Hadamard edge. -/
inductive EdgeKind : Type
  | normal
  | hadamard
  deriving DecidableEq

/-- A ZX-diagram consisting of colored phased spiders, typed edges, and boundary inputs/outputs
(`main.tex:129-165`). -/
structure ZXDiagram where
  /-- Finite set of spider vertices. -/
  Vertex : Type
  /-- Finiteness of vertices. -/
  [fintype : Fintype Vertex]
  /-- Decidable equality on vertices. -/
  [decEq : DecidableEq Vertex]
  /-- Color (`Z` or `X`) of each spider. -/
  color : Vertex → SpiderColor
  /-- Phase angle `θ ∈ ℝ` of each spider. -/
  phase : Vertex → ℝ
  /-- List of edges `(u, v, kind)` between spiders. -/
  edges : List (Vertex × Vertex × EdgeKind)
  /-- Number of input wires. -/
  numIn : ℕ
  /-- Number of output wires. -/
  numOut : ℕ
  /-- Spider connected to each input wire. -/
  inSpider : Fin numIn → Vertex
  /-- Spider connected to each output wire. -/
  outSpider : Fin numOut → Vertex

attribute [scoped instance] ZXDiagram.fintype ZXDiagram.decEq

/-- **Definition 1 (`main.tex:157-165`, Duncan et al. 2020)**:
A ZX-diagram `D` is **graph-like** if:
1. All spiders are `Z`-spiders.
2. `Z`-spiders are only connected via Hadamard edges.
3. There exist no parallel Hadamard edges or self-loops.
4. Every input or output is connected to a `Z`-spider, and every `Z`-spider is connected to at
   most one input or output. -/
def ZXDiagram.IsGraphLike (D : ZXDiagram) : Prop :=
  (∀ v : D.Vertex, D.color v = .Z) ∧
  (∀ e ∈ D.edges, e.2.2 = .hadamard) ∧
  (∀ e ∈ D.edges, e.1 ≠ e.2.1) ∧
  D.edges.Nodup ∧
  (∀ u v, (u, v, .hadamard) ∈ D.edges → (v, u, .hadamard) ∉ D.edges) ∧
  Function.Injective (Sum.elim D.inSpider D.outSpider)

/-- A canonical **graph-like ZX-diagram** on `nIn` inputs and `nOut` outputs (`main.tex:157-165`),
carrying a finite vertex type `V`, a loopless symmetric adjacency relation `adj` (Hadamard edges),
phases `phase : V → ℝ`, and an injection `boundary : Fin nIn ⊕ Fin nOut ↪ V` assigning distinct
boundary spiders to each input and output wire. -/
structure GraphLikeZX (nIn nOut : ℕ) where
  /-- Finite vertex type of Z-spiders. -/
  Vertex : Type
  /-- Finiteness of vertices. -/
  [fintype : Fintype Vertex]
  /-- Decidable equality on vertices. -/
  [decEq : DecidableEq Vertex]
  /-- Hadamard-edge adjacency relation between Z-spiders. -/
  adj : Vertex → Vertex → Prop
  /-- Decidability of adjacency. -/
  [decAdj : DecidableRel adj]
  /-- Symmetry of Hadamard edges. -/
  adj_symm : ∀ u v, adj u v → adj v u
  /-- No self-loops. -/
  adj_loopless : ∀ v, ¬adj v v
  /-- Phase of each Z-spider. -/
  phase : Vertex → ℝ
  /-- Distinct Z-spider attached to each input or output wire. -/
  boundary : Fin nIn ⊕ Fin nOut ↪ Vertex

attribute [scoped instance] GraphLikeZX.fintype GraphLikeZX.decEq GraphLikeZX.decAdj

/-- Canonical oriented set of undirected Hadamard edges of a `GraphLikeZX`. -/
noncomputable def GraphLikeZX.edgeSet {nIn nOut : ℕ} (G : GraphLikeZX nIn nOut) :
    Finset (G.Vertex × G.Vertex) :=
  Finset.univ.filter fun p =>
    G.adj p.1 p.2 ∧ Fintype.equivFin G.Vertex p.1 < Fintype.equivFin G.Vertex p.2

/-- Membership characterization for `GraphLikeZX.edgeSet`. -/
theorem GraphLikeZX.mem_edgeSet {nIn nOut : ℕ} (G : GraphLikeZX nIn nOut)
    (p : G.Vertex × G.Vertex) :
    p ∈ G.edgeSet ↔
      G.adj p.1 p.2 ∧ Fintype.equivFin G.Vertex p.1 < Fintype.equivFin G.Vertex p.2 := by
  unfold edgeSet
  simp

/-- Forget a `GraphLikeZX` to a general `ZXDiagram` (picking one orientation per unordered edge
using a chosen linear order on the finite vertex set). -/
noncomputable def GraphLikeZX.toZXDiagram {nIn nOut : ℕ} (G : GraphLikeZX nIn nOut) : ZXDiagram :=
  { Vertex := G.Vertex
    color := fun _ => .Z
    phase := G.phase
    edges := G.edgeSet.toList.map fun p => (p.1, p.2, .hadamard)
    numIn := nIn
    numOut := nOut
    inSpider := fun i => G.boundary (Sum.inl i)
    outSpider := fun o => G.boundary (Sum.inr o) }

/-- Every canonical `GraphLikeZX` satisfies all conditions of Definition 1
(`ZXDiagram.IsGraphLike`). -/
theorem GraphLikeZX.toZXDiagram_isGraphLike {nIn nOut : ℕ} (G : GraphLikeZX nIn nOut) :
    G.toZXDiagram.IsGraphLike := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' : e ∈ G.edgeSet.toList.map (fun p => (p.1, p.2, EdgeKind.hadamard)) := he
    rw [List.mem_map] at he'
    rcases he' with ⟨_, _, rfl⟩; rfl
  · intro e he
    have he' : e ∈ G.edgeSet.toList.map (fun p => (p.1, p.2, EdgeKind.hadamard)) := he
    rw [List.mem_map] at he'
    rcases he' with ⟨p, hp, rfl⟩
    rw [Finset.mem_toList, mem_edgeSet] at hp
    intro h; exact G.adj_loopless p.1 (h ▸ hp.1)
  · change (G.edgeSet.toList.map fun p => (p.1, p.2, EdgeKind.hadamard)).Nodup
    refine (Finset.nodup_toList _).map ?_
    intro p q h
    cases p; cases q
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · intro u v huv hvu
    have huv' : (u, v, EdgeKind.hadamard) ∈
        G.edgeSet.toList.map (fun p => (p.1, p.2, EdgeKind.hadamard)) := huv
    have hvu' : (v, u, EdgeKind.hadamard) ∈
        G.edgeSet.toList.map (fun p => (p.1, p.2, EdgeKind.hadamard)) := hvu
    rw [List.mem_map] at huv' hvu'
    rcases huv' with ⟨⟨a, b⟩, hab, h1⟩
    rcases hvu' with ⟨⟨c, d⟩, hcd, h2⟩
    rw [Finset.mem_toList, mem_edgeSet] at hab hcd
    cases h1; cases h2
    exact lt_asymm hab.2 hcd.2
  · intro a b hab
    apply G.boundary.injective
    cases a <;> cases b <;> exact hab

/-- Exact matrix semantics `[G]` of a graph-like ZX-diagram `G : GraphLikeZX nIn nOut`:
summing over all computational-basis assignments `b : G.Vertex → Bool` matching the input `x` and
output `y` on boundary spiders, weighting each Z-spider `v` by `e^{i α_v b(v)}` and each undirected
Hadamard edge `{u, v}` by `Gate.hadamardMatrix (b u) (b v)`. -/
noncomputable def GraphLikeZX.eval {nIn nOut : ℕ} (G : GraphLikeZX nIn nOut) :
    Matrix (Fin nOut → Bool) (Fin nIn → Bool) ℂ :=
  fun y x =>
    ∑ b : G.Vertex → Bool,
      if (∀ i : Fin nIn, b (G.boundary (Sum.inl i)) = x i) ∧
         (∀ o : Fin nOut, b (G.boundary (Sum.inr o)) = y o) then
        (∏ v : G.Vertex, if b v then Complex.exp (Complex.I * (G.phase v : ℂ)) else 1) *
          (∏ e ∈ G.edgeSet, Gate.hadamardMatrix (b e.1) (b e.2))
      else 0

/-- Entry formula for `GraphLikeZX.eval`. -/
theorem GraphLikeZX.eval_apply {nIn nOut : ℕ} (G : GraphLikeZX nIn nOut)
    (y : Fin nOut → Bool) (x : Fin nIn → Bool) :
    G.eval y x =
      ∑ b : G.Vertex → Bool,
        if (∀ i : Fin nIn, b (G.boundary (Sum.inl i)) = x i) ∧
           (∀ o : Fin nOut, b (G.boundary (Sum.inr o)) = y o) then
          (∏ v : G.Vertex, if b v then Complex.exp (Complex.I * (G.phase v : ℂ)) else 1) *
            (∏ e ∈ G.edgeSet, Gate.hadamardMatrix (b e.1) (b e.2))
        else 0 := by
  unfold eval; rfl

/-- A parameterized graph-like ZX-diagram `G(θ_1, ..., θ_m)` where `m` distinguished vertices carry
parameter phases `θ_1, ..., θ_m` and remaining vertices carry fixed phases (`main.tex:206`). -/
structure ParamGraphLikeZX (nIn nOut m : ℕ) where
  /-- Underlying graph-like ZX-diagram (with base phases on unparameterized vertices). -/
  base : GraphLikeZX nIn nOut
  /-- Distinct vertices carrying parameters `θ_1, ..., θ_m`. -/
  paramVertex : Fin m ↪ base.Vertex

/-- Instantiate a `ParamGraphLikeZX` at parameter vector `θ : Fin m → ℝ`. -/
@[expose] noncomputable def ParamGraphLikeZX.instantiate {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (θ : Fin m → ℝ) : GraphLikeZX nIn nOut :=
  { G.base with
    phase := fun v =>
      if h : ∃ j : Fin m, G.paramVertex j = v then
        θ (Classical.choose h)
      else G.base.phase v }

/-- The edge set of `G.instantiate θ` equals `G.base.edgeSet`. -/
@[simp] theorem ParamGraphLikeZX.instantiate_edgeSet {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (θ : Fin m → ℝ) :
    (G.instantiate θ).edgeSet = G.base.edgeSet := by
  unfold GraphLikeZX.edgeSet
  rfl

/-- Matrix `[G(θ)]` of a parameterized graph-like ZX-diagram at parameter vector `θ`. -/
noncomputable def ParamGraphLikeZX.eval {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (θ : Fin m → ℝ) :
    Matrix (Fin nOut → Bool) (Fin nIn → Bool) ℂ :=
  (G.instantiate θ).eval

/-- Unfolding lemma for `ParamGraphLikeZX.eval`. -/
theorem ParamGraphLikeZX.eval_eq {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (θ : Fin m → ℝ) :
    G.eval θ = (G.instantiate θ).eval := by
  unfold eval; rfl

/-- The phase of parameter vertex `G.paramVertex j` in `G.instantiate θ` equals `θ j`. -/
@[simp] theorem ParamGraphLikeZX.instantiate_phase_param {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (θ : Fin m → ℝ) (j : Fin m) :
    (G.instantiate θ).phase (G.paramVertex j) = θ j := by
  have hex : ∃ k : Fin m, G.paramVertex k = G.paramVertex j := ⟨j, rfl⟩
  simp only [instantiate, hex, ↓reduceDIte]
  congr 1
  exact G.paramVertex.injective (Classical.choose_spec hex)

/-- The phase of any non-parameter vertex `v` in `G.instantiate θ` equals `G.base.phase v`. -/
theorem ParamGraphLikeZX.instantiate_phase_nonparam {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (θ : Fin m → ℝ) {v : G.base.Vertex}
    (hv : ∀ j : Fin m, G.paramVertex j ≠ v) :
    (G.instantiate θ).phase v = G.base.phase v := by
  have hnex : ¬∃ j : Fin m, G.paramVertex j = v := fun ⟨j, hj⟩ => hv j hj
  simp only [instantiate, hnex, ↓reduceDIte]

/-- Entry formula for `ParamGraphLikeZX.eval` directly over `G.base.Vertex`. -/
theorem ParamGraphLikeZX.eval_apply {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (θ : Fin m → ℝ)
    (y : Fin nOut → Bool) (x : Fin nIn → Bool) :
    G.eval θ y x =
      ∑ b : G.base.Vertex → Bool,
        if (∀ i : Fin nIn, b (G.base.boundary (Sum.inl i)) = x i) ∧
           (∀ o : Fin nOut, b (G.base.boundary (Sum.inr o)) = y o) then
          (∏ v : G.base.Vertex,
            if b v then
              Complex.exp (Complex.I *
                (((if h : ∃ j : Fin m, G.paramVertex j = v then
                    θ (Classical.choose h)
                  else G.base.phase v) : ℝ) : ℂ))
            else 1) *
            (∏ e ∈ G.base.edgeSet, Gate.hadamardMatrix (b e.1) (b e.2))
        else 0 := by
  rw [eval_eq, GraphLikeZX.eval_apply, instantiate_edgeSet]
  dsimp only [instantiate]
  rfl

end Papers.arxiv_2102_01828
