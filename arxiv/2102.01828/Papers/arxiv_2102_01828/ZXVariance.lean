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

public import Papers.arxiv_2102_01828.ZXGradient

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ZX-Calculus 4-Copy Integration, Variance Formula, and Tensor-Network Reductions

Formalization of Section 3.3 (Lemma 2, Theorem 4, Lemma 3) and Section 4.1 Lemma 4 of Chen Zhao and
Xiao-Shan Gao, *Analyzing the barren plateau phenomenon in training quantum neural networks with
the ZX-calculus* (`arXiv:2102.01828`, `main.tex:311-472, 832-922`).

## Main definitions

* `tensorT`: the three 4-copy integration tensors `T₁, T₂, T₃` (`eq:T1-T2-T3`, `main.tex:342`).
* `zxVarianceTerm`: the tensor-network contraction `V_U^{a_1, ..., a_m}` (`eq:V-def`,
  `main.tex:347-354`).
* `hadamardMatrixM`, `twoM`, `vecV13`, `vecV2`, `vecV13m`, `vecV12`: the `3 × 3` Hadamard
  integration matrix `M` (`thm:integration-hadamard`, `main.tex:389-393`) and canonical basis
  vectors (`main.tex:709, 954, 1003`).
* `entanglerTensorET`, `cnotFourMatrix`: the `3 × 3 × 3` CNOT entangler tensor `ET`
  (`thm:integration-entangler`, `main.tex:459-467`).

## Main results

* `zx_integration_two`, `zx_integration_two_grad_sq`, `sum_tensorT_eq_two`: Lemma 2
  (`thm:integration-2`, `main.tex:323`) and internal copy-tensor scalar `2` (`main.tex:413-416`).
* `zx_variance_paramGraphLike`, `theorem4_literal_c_sq_counterexample`: Theorem 4
  (`thm:var_theta_j`, `main.tex:356-376`) with exact `‖c‖⁴ / 4ⁿ` scaling, plus compiling
  counterexample showing the source `|c|² / 4ⁿ` disagrees when `|c| ≠ 1`.
* `hadamardTensor_four_eq_M`, `hadamardTensor_four_inner_tensorT`, `twoM_mulVec_v13`,
  `twoM_mulVec_v2`, `twoM_mulVec_v13m`: Lemma 3 (`thm:integration-hadamard`, `main.tex:383-399`).
* `cnotFour_inner_tensorT`: Lemma 4 (`thm:integration-entangler`, `main.tex:453-471`).
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

private theorem continuous_fin_cons_zx2 {m : ℕ} :
    Continuous (fun p : ℝ × (Fin m → ℝ) =>
      (Fin.cons (α := fun _ => ℝ) p.1 p.2 : Fin (m + 1) → ℝ)) :=
  continuous_pi fun i => by
    refine Fin.cases ?_ ?_ i
    · exact continuous_fst
    · intro j; exact (continuous_apply j).comp continuous_snd

/-! ### Lemma 2: Four-copy Z-spider integration and `T₁, T₂, T₃` (`main.tex:323-345, 413-416`) -/

/-- The three 4-copy integration tensors `T₁, T₂, T₃` (`eq:T1-T2-T3`, `main.tex:342`), indexed by
`Fin 3`:
* `0 ↦ T₁ = |0000⟩ + |1111⟩`,
* `1 ↦ T₂ = |0110⟩ + |1001⟩`,
* `2 ↦ T₃ = |0011⟩ + |1100⟩`. -/
noncomputable def tensorT : Fin 3 → (Fin 4 → Bool) → ℂ
  | 0, b => if (b 0 = false ∧ b 1 = false ∧ b 2 = false ∧ b 3 = false) ∨
               (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true) then 1 else 0
  | 1, b => if (b 0 = false ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false) ∨
               (b 0 = true ∧ b 1 = false ∧ b 2 = false ∧ b 3 = true) then 1 else 0
  | 2, b => if (b 0 = false ∧ b 1 = false ∧ b 2 = true ∧ b 3 = true) ∨
               (b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = false) then 1 else 0

/-- Evaluation of `tensorT 0` (`T₁`). -/
@[simp] theorem tensorT_zero (b : Fin 4 → Bool) :
    tensorT 0 b = if (b 0 = false ∧ b 1 = false ∧ b 2 = false ∧ b 3 = false) ∨
                     (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true) then 1 else 0 := by
  unfold tensorT; rfl

/-- Evaluation of `tensorT 1` (`T₂`). -/
@[simp] theorem tensorT_one (b : Fin 4 → Bool) :
    tensorT 1 b = if (b 0 = false ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false) ∨
                     (b 0 = true ∧ b 1 = false ∧ b 2 = false ∧ b 3 = true) then 1 else 0 := by
  unfold tensorT; rfl

/-- Evaluation of `tensorT 2` (`T₃`). -/
@[simp] theorem tensorT_two (b : Fin 4 → Bool) :
    tensorT 2 b = if (b 0 = false ∧ b 1 = false ∧ b 2 = true ∧ b 3 = true) ∨
                     (b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = false) then 1 else 0 := by
  unfold tensorT; rfl

private theorem sum_fin4_bool {α : Type*} [AddCommMonoid α] (f : (Fin 4 → Bool) → α) :
    (∑ b : Fin 4 → Bool, f b) =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, f ![b₀, b₁, b₂, b₃] := by
  let e : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun b => (b 0, b 1, b 2, b 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun b => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e f (fun t => f ![t.1, t.2.1, t.2.2.1, t.2.2.2]) (fun b => by
    have hb : b = ![b 0, b 1, b 2, b 3] := funext fun i => by fin_cases i <;> rfl
    exact congrArg f hb)]
  simp only [Fintype.sum_prod_type]

/-- **Copy-tensor scalar (`eq:T1-T2-T3-scalar`, `main.tex:413-416`)**:
contracting all four legs of `T_a` gives scalar `2` for each `a ∈ {T₁, T₂, T₃}`. -/
theorem sum_tensorT_eq_two (a : Fin 3) : ∑ b : Fin 4 → Bool, tensorT a b = 2 := by
  rw [sum_fin4_bool]
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fintype.sum_bool, tensorT_zero,
      tensorT_one, tensorT_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num

/-- Orthogonality of `T₁, T₂, T₃`: `⟨T_a, T_b⟩ = 2 δ_{a, b}`. -/
theorem inner_tensorT (a b : Fin 3) :
    (∑ x : Fin 4 → Bool, tensorT a x * tensorT b x) = if a = b then 2 else 0 := by
  rw [sum_fin4_bool]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Fintype.sum_bool, tensorT_zero, tensorT_one, tensorT_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num

private def boolSign (b : Bool) : ℤ := if b then 1 else 0

/-- **Lemma 2 (Vertex-assignment form, `thm:integration-2`, `main.tex:323-338`, Appendix D)**:
integrating `e^{i α (b₀ - b₁ + b₂ - b₃)}` over `[-π, π]` yields `T₁ + T₂ + T₃`. -/
theorem zx_integration_two_bits (b₀ b₁ b₂ b₃ : Bool) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ α in (-Real.pi)..Real.pi,
        (if b₀ then Complex.exp (Complex.I * (α : ℂ)) else 1) *
        (if b₁ then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1) *
        (if b₂ then Complex.exp (Complex.I * (α : ℂ)) else 1) *
        (if b₃ then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1)) =
      ∑ a : Fin 3, tensorT a ![b₀, b₁, b₂, b₃] := by
  let k : ℤ := boolSign b₀ - boolSign b₁ + boolSign b₂ - boolSign b₃
  have hfn : (fun α : ℝ =>
      (if b₀ then Complex.exp (Complex.I * (α : ℂ)) else 1) *
      (if b₁ then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1) *
      (if b₂ then Complex.exp (Complex.I * (α : ℂ)) else 1) *
      (if b₃ then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1)) =
      fun α : ℝ => Complex.exp ((k : ℂ) * Complex.I * (α : ℂ)) := by
    funext α
    have h1 : ∀ b : Bool, (if b then Complex.exp (Complex.I * (α : ℂ)) else 1) =
        Complex.exp ((boolSign b : ℂ) * Complex.I * (α : ℂ)) := by
      intro b; cases b <;> simp [boolSign]
    have h2 : ∀ b : Bool, (if b then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1) =
        Complex.exp ((-(boolSign b : ℂ)) * Complex.I * (α : ℂ)) := by
      intro b; cases b <;> simp [boolSign]
    rw [h1 b₀, h2 b₁, h1 b₂, h2 b₃, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [k, Int.cast_add, Int.cast_sub]
    ring
  rw [hfn, integral_exp_int_mul_I k, Fin.sum_univ_three]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp [k, boolSign, tensorT_zero, tensorT_one, tensorT_two]

/-- **Lemma 2 (Full 4-spider form, `thm:integration-2`, `main.tex:323`)**:
`(2π)⁻¹ ∫_{-π}^{π} Z(α) ⊗ Z(-α) ⊗ Z(α) ⊗ Z(-α) dα = T₁ + T₂ + T₃`. -/
theorem zx_integration_two (k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ : ℕ)
    (y₁ : Fin l₁ → Bool) (x₁ : Fin k₁ → Bool)
    (y₂ : Fin l₂ → Bool) (x₂ : Fin k₂ → Bool)
    (y₃ : Fin l₃ → Bool) (x₃ : Fin k₃ → Bool)
    (y₄ : Fin l₄ → Bool) (x₄ : Fin k₄ → Bool) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ α in (-Real.pi)..Real.pi,
        zSpider k₁ l₁ α y₁ x₁ * zSpider k₂ l₂ (-α) y₂ x₂ *
          zSpider k₃ l₃ α y₃ x₃ * zSpider k₄ l₄ (-α) y₄ x₄) =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        (if (∀ i, y₁ i = b₀) ∧ (∀ j, x₁ j = b₀) then (1 : ℂ) else 0) *
        (if (∀ i, y₂ i = b₁) ∧ (∀ j, x₂ j = b₁) then 1 else 0) *
        (if (∀ i, y₃ i = b₂) ∧ (∀ j, x₃ j = b₂) then 1 else 0) *
        (if (∀ i, y₄ i = b₃) ∧ (∀ j, x₄ j = b₃) then 1 else 0) *
        (∑ a : Fin 3, tensorT a ![b₀, b₁, b₂, b₃]) := by
  have hz : ∀ (k l : ℕ) (t : ℝ) (y : Fin l → Bool) (x : Fin k → Bool),
      zSpider k l t y x =
        ∑ b : Bool, (if (∀ i, y i = b) ∧ (∀ j, x j = b) then (1 : ℂ) else 0) *
          (if b then Complex.exp (Complex.I * (t : ℂ)) else 1) := by
    intro k l t y x
    rw [Fintype.sum_bool, zSpider_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, add_comm]
    ring
  have hexp : ∀ α : ℝ,
      zSpider k₁ l₁ α y₁ x₁ * zSpider k₂ l₂ (-α) y₂ x₂ *
        zSpider k₃ l₃ α y₃ x₃ * zSpider k₄ l₄ (-α) y₄ x₄ =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        ((if (∀ i, y₁ i = b₀) ∧ (∀ j, x₁ j = b₀) then (1 : ℂ) else 0) *
         (if (∀ i, y₂ i = b₁) ∧ (∀ j, x₂ j = b₁) then 1 else 0) *
         (if (∀ i, y₃ i = b₂) ∧ (∀ j, x₃ j = b₂) then 1 else 0) *
         (if (∀ i, y₄ i = b₃) ∧ (∀ j, x₄ j = b₃) then 1 else 0)) *
        ((if b₀ then Complex.exp (Complex.I * (α : ℂ)) else 1) *
         (if b₁ then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1) *
         (if b₂ then Complex.exp (Complex.I * (α : ℂ)) else 1) *
         (if b₃ then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1)) := by
    intro α
    rw [hz k₁ l₁ α y₁ x₁, hz k₂ l₂ (-α) y₂ x₂, hz k₃ l₃ α y₃ x₃, hz k₄ l₄ (-α) y₄ x₄]
    simp only [Fintype.sum_bool]
    ring
  simp_rw [hexp]
  have hcont : ∀ b₀ b₁ b₂ b₃ : Bool,
      Continuous (fun α : ℝ =>
        ((if (∀ i, y₁ i = b₀) ∧ (∀ j, x₁ j = b₀) then (1 : ℂ) else 0) *
         (if (∀ i, y₂ i = b₁) ∧ (∀ j, x₂ j = b₁) then 1 else 0) *
         (if (∀ i, y₃ i = b₂) ∧ (∀ j, x₃ j = b₂) then 1 else 0) *
         (if (∀ i, y₄ i = b₃) ∧ (∀ j, x₄ j = b₃) then 1 else 0)) *
        ((if b₀ then Complex.exp (Complex.I * (α : ℂ)) else 1) *
         (if b₁ then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1) *
         (if b₂ then Complex.exp (Complex.I * (α : ℂ)) else 1) *
         (if b₃ then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else 1))) := by
    intro b₀ b₁ b₂ b₃
    refine continuous_const.mul ?_
    have hc1 : ∀ b : Bool, Continuous fun α : ℝ =>
        if b then Complex.exp (Complex.I * (α : ℂ)) else (1 : ℂ) := fun b => by
      cases b
      · exact continuous_const
      · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hc2 : ∀ b : Bool, Continuous fun α : ℝ =>
        if b then Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) else (1 : ℂ) := fun b => by
      cases b
      · exact continuous_const
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg))
    exact (((hc1 b₀).mul (hc2 b₁)).mul (hc1 b₂)).mul (hc2 b₃)
  rw [intervalIntegral_finset_sum fun b₀ _ =>
        (continuous_finsetSum _ fun b₁ _ =>
          continuous_finsetSum _ fun b₂ _ =>
            continuous_finsetSum _ fun b₃ _ => hcont b₀ b₁ b₂ b₃).intervalIntegrable _ _,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [intervalIntegral_finset_sum fun b₁ _ =>
        (continuous_finsetSum _ fun b₂ _ =>
          continuous_finsetSum _ fun b₃ _ => hcont b₀ b₁ b₂ b₃).intervalIntegrable _ _,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [intervalIntegral_finset_sum fun b₂ _ =>
        (continuous_finsetSum _ fun b₃ _ => hcont b₀ b₁ b₂ b₃).intervalIntegrable _ _,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [intervalIntegral_finset_sum fun b₃ _ => (hcont b₀ b₁ b₂ b₃).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₃ _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_left_comm, zx_integration_two_bits]

/-- **Differentiated 4-copy integration (`main.tex:364-371`)**:
integrating the squared Theorem-2 `X_0^2(π)` factor at `θ_j` extracts `T₂` alone. -/
theorem zx_integration_two_grad_sq (b₀ b₁ b₂ b₃ : Bool) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ α in (-Real.pi)..Real.pi,
        (xSpider 0 2 Real.pi ![b₀, b₁] Fin.elim0 *
          (if b₀ then Complex.exp (Complex.I * ((α + Real.pi / 2 : ℝ) : ℂ)) else 1) *
          (if b₁ then Complex.exp (Complex.I * ((-(α + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
        (xSpider 0 2 Real.pi ![b₂, b₃] Fin.elim0 *
          (if b₂ then Complex.exp (Complex.I * ((α + Real.pi / 2 : ℝ) : ℂ)) else 1) *
          (if b₃ then Complex.exp (Complex.I * ((-(α + Real.pi / 2) : ℝ) : ℂ)) else 1))) =
      tensorT 1 ![b₀, b₁, b₂, b₃] := by
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have h : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hmpi2 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    have h : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hxsp : ∀ u v : Bool, xSpider 0 2 Real.pi ![u, v] Fin.elim0 =
      if u = v then 0 else 1 := by
    intro u v
    cases u <;> cases v <;>
      simp only [xSpider_apply, hpi, show (2 : ℕ) + 0 = 2 from rfl, h2,
        Fin.prod_univ_two, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      ring
  have hp : ∀ α : ℝ, Complex.exp (Complex.I * ((α + Real.pi / 2 : ℝ) : ℂ)) =
      Complex.I * Complex.exp (Complex.I * (α : ℂ)) := by
    intro α
    have h : Complex.I * ((α + Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * (α : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.exp_add, hpi2]; ring
  have hm : ∀ α : ℝ, Complex.exp (Complex.I * ((-(α + Real.pi / 2) : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) := by
    intro α
    have h : Complex.I * ((-(α + Real.pi / 2) : ℝ) : ℂ) =
        Complex.I * ((-α : ℝ) : ℂ) + Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.exp_add, hmpi2]; ring
  simp_rw [hxsp, hp, hm]
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      zero_mul, mul_zero, one_mul, mul_one, intervalIntegral.integral_zero,
      tensorT_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      and_self, and_false, false_and, or_self, or_false, or_true]
  · -- false, true, false, true: (-I e^{-iα})^2 = - e^{-2iα} -> integral 0
    have hfn : (fun α : ℝ =>
        (-Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))) *
          (-Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)))) =
        fun α : ℝ => (-1 : ℂ) * Complex.exp ((-2 : ℤ) * Complex.I * (α : ℂ)) := by
      funext α
      calc (-Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))) *
              (-Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)))
          = (Complex.I * Complex.I) *
              (Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((-α : ℝ) : ℂ))) := by ring
        _ = (-1) * Complex.exp ((-2 : ℤ) * Complex.I * (α : ℂ)) := by
              rw [hI2, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfn, intervalIntegral.integral_const_mul, mul_left_comm, integral_exp_int_mul_I (-2)]
    simp
  · -- false, true, true, false: (-I e^{-iα})(I e^{iα}) = 1 -> integral 1
    have hfn : (fun α : ℝ =>
        (-Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))) *
          (Complex.I * Complex.exp (Complex.I * (α : ℂ)))) = fun _ => (1 : ℂ) := by
      funext α
      calc (-Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))) *
              (Complex.I * Complex.exp (Complex.I * (α : ℂ)))
          = -(Complex.I * Complex.I) *
              (Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) * Complex.exp (Complex.I * (α : ℂ))) := by
              ring
        _ = 1 := by
              rw [hI2, ← Complex.exp_add]
              have h0 : Complex.I * ((-α : ℝ) : ℂ) + Complex.I * (α : ℂ) = 0 := by push_cast; ring
              rw [h0, Complex.exp_zero]; ring
    rw [hfn, intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have hsub : ((Real.pi - -Real.pi : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, inv_mul_cancel₀ hpi_ne]
  · -- true, false, false, true: (I e^{iα})(-I e^{-iα}) = 1 -> integral 1
    have hfn : (fun α : ℝ =>
        (Complex.I * Complex.exp (Complex.I * (α : ℂ))) *
          (-Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)))) = fun _ => (1 : ℂ) := by
      funext α
      calc (Complex.I * Complex.exp (Complex.I * (α : ℂ))) *
              (-Complex.I * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)))
          = -(Complex.I * Complex.I) *
              (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))) := by
              ring
        _ = 1 := by
              rw [hI2, ← Complex.exp_add]
              have h0 : Complex.I * (α : ℂ) + Complex.I * ((-α : ℝ) : ℂ) = 0 := by push_cast; ring
              rw [h0, Complex.exp_zero]; ring
    rw [hfn, intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have hsub : ((Real.pi - -Real.pi : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, inv_mul_cancel₀ hpi_ne]
  · -- true, false, true, false: (I e^{iα})^2 = - e^{2iα} -> integral 0
    have hfn : (fun α : ℝ =>
        (Complex.I * Complex.exp (Complex.I * (α : ℂ))) *
          (Complex.I * Complex.exp (Complex.I * (α : ℂ)))) =
        fun α : ℝ => (-1 : ℂ) * Complex.exp ((2 : ℤ) * Complex.I * (α : ℂ)) := by
      funext α
      calc (Complex.I * Complex.exp (Complex.I * (α : ℂ))) *
              (Complex.I * Complex.exp (Complex.I * (α : ℂ)))
          = (Complex.I * Complex.I) *
              (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ))) := by ring
        _ = (-1) * Complex.exp ((2 : ℤ) * Complex.I * (α : ℂ)) := by
              rw [hI2, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfn, intervalIntegral.integral_const_mul, mul_left_comm, integral_exp_int_mul_I 2]
    simp

/-! ### Theorem 4: Variance formula `V_U` and `|c|⁴ / 4ⁿ` repair (`main.tex:346-376`) -/

/-- Complex-valued iterated uniform expectation over `[-π, π]^m`. -/
noncomputable def uniformExpectComplex : (m : ℕ) → ((Fin m → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | m + 1, f =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.pi)..Real.pi,
        uniformExpectComplex m (fun θ => f (Fin.cons t θ))

private theorem uniformExpectComplex_ofReal :
    ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ}, Continuous f →
      uniformExpectComplex m (fun θ => (f θ : ℂ)) = ((uniformExpect m f : ℝ) : ℂ)
  | 0, _, _ => by simp only [uniformExpectComplex, uniformExpect_zero_dim]
  | m + 1, f, hf => by
    simp only [uniformExpectComplex, uniformExpect_succ, Complex.ofReal_mul, Complex.ofReal_inv]
    congr 1
    have hcons : ∀ t : ℝ, Continuous fun θ : Fin m → ℝ => f (Fin.cons t θ) := fun t =>
      hf.comp (continuous_fin_cons_zx2.comp (continuous_const.prodMk continuous_id))
    have hstep : ∀ t : ℝ,
        uniformExpectComplex m (fun θ => (f (Fin.cons t θ) : ℂ)) =
          ((uniformExpect m (fun θ => f (Fin.cons t θ)) : ℝ) : ℂ) :=
      fun t => uniformExpectComplex_ofReal (hcons t)
    simp_rw [hstep]
    exact intervalIntegral.integral_ofReal

private theorem uniformExpectComplex_const_mul :
    ∀ (m : ℕ) (c : ℂ) (f : (Fin m → ℝ) → ℂ),
      uniformExpectComplex m (fun θ => c * f θ) = c * uniformExpectComplex m f
  | 0, _, _ => rfl
  | m + 1, c, f => by
    simp only [uniformExpectComplex, uniformExpectComplex_const_mul m c,
      intervalIntegral.integral_const_mul]
    ring

private theorem continuous_uniformExpectComplex {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} {f : X → (Fin m → ℝ) → ℂ}, Continuous (Function.uncurry f) →
      Continuous (fun x => uniformExpectComplex m (f x))
  | 0, _, hf => hf.comp (continuous_id.prodMk continuous_const)
  | m + 1, f, hf => by
    simp only [uniformExpectComplex]
    apply continuous_const.mul
    have hcons : Continuous (fun q : (X × ℝ) × (Fin m → ℝ) =>
        (q.1.1, (Fin.cons (α := fun _ => ℝ) q.1.2 q.2 : Fin (m + 1) → ℝ))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_fin_cons_zx2.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hinner : Continuous (fun p : X × ℝ =>
        uniformExpectComplex m (fun θ => f p.1 (Fin.cons p.2 θ))) :=
      continuous_uniformExpectComplex (hf.comp hcons)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hinner (-Real.pi) Real.pi

private theorem uniformExpectComplex_finset_sum {ι : Type*} (s : Finset ι) :
    ∀ {m : ℕ} {f : ι → (Fin m → ℝ) → ℂ}, (∀ i ∈ s, Continuous (f i)) →
      uniformExpectComplex m (fun θ => ∑ i ∈ s, f i θ) =
        ∑ i ∈ s, uniformExpectComplex m (f i)
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    have hcons : ∀ t : ℝ, Continuous fun θ : Fin m → ℝ =>
        (Fin.cons (α := fun _ => ℝ) t θ : Fin (m + 1) → ℝ) := fun t =>
      continuous_fin_cons_zx2.comp (continuous_const.prodMk continuous_id)
    simp only [uniformExpectComplex]
    have hinner : ∀ t : ℝ,
        uniformExpectComplex m (fun θ => ∑ i ∈ s, f i (Fin.cons t θ)) =
          ∑ i ∈ s, uniformExpectComplex m (fun θ => f i (Fin.cons t θ)) := fun t =>
      uniformExpectComplex_finset_sum s fun i hi => (hf i hi).comp (hcons t)
    simp_rw [hinner]
    rw [intervalIntegral_finset_sum fun i hi =>
      (continuous_uniformExpectComplex (f := fun t θ => f i (Fin.cons t θ))
        ((hf i hi).comp continuous_fin_cons_zx2)).intervalIntegrable _ _,
      Finset.mul_sum]

private theorem uniformExpectComplex_prod :
    ∀ {m : ℕ} (g : Fin m → ℝ → ℂ),
      uniformExpectComplex m (fun θ => ∏ k : Fin m, g k (θ k)) =
        ∏ k : Fin m, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi, g k t
  | 0, _ => rfl
  | m + 1, g => by
    simp only [uniformExpectComplex, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hstep : ∀ t : ℝ,
        uniformExpectComplex m (fun θ => g 0 t * ∏ k : Fin m, g k.succ (θ k)) =
          g 0 t * uniformExpectComplex m (fun θ => ∏ k : Fin m, g k.succ (θ k)) := fun t =>
      uniformExpectComplex_const_mul m (g 0 t) _
    simp_rw [hstep]
    rw [intervalIntegral.integral_mul_const, uniformExpectComplex_prod (fun k => g k.succ)]
    ring

/-- The 4-copy tensor-network term `V_U^{a_1, ..., a_m}` (`eq:V-def`, `main.tex:347-354`),
including the `4^n` factor matching unnormalized `X_0^1(0)` boundary spiders (`main.tex:209, 361`),
valid for any initial state `ρ` and Hamiltonian `H` (`main.tex:213`). -/
noncomputable def zxVarianceTerm {n m : ℕ} (G : ParamGraphLikeZX n n m)
    (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (a : Fin m → Fin 3) : ℂ :=
  (4 : ℂ) ^ n *
    ∑ b₁ : G.base.Vertex → Bool, ∑ b₂ : G.base.Vertex → Bool,
      ∑ b₃ : G.base.Vertex → Bool, ∑ b₄ : G.base.Vertex → Bool,
        G.doubleWeight ρ H b₁ b₂ * G.doubleWeight ρ H b₃ b₄ *
          ∏ k : Fin m,
            tensorT (a k) ![b₁ (G.paramVertex k), b₂ (G.paramVertex k),
              b₃ (G.paramVertex k), b₄ (G.paramVertex k)]

/-- **Theorem 4 (`thm:var_theta_j`, `main.tex:356-376`, with exact `‖c‖⁴ / 4ⁿ` prefactor)**:
for any `G : ParamGraphLikeZX n n m`, scalar `c : ℂ`, and Hermitian `ρ, H`,
`Var(∂⟨H⟩ / ∂θ_j) = (‖c‖⁴ / 4ⁿ) ∑_{a_k ∈ {T₁, T₂, T₃}, a_j = T₂} V_U^a`.
This coincides with the source formula `|c|² / 4ⁿ` whenever `|c| = 1`, and corrects the squaring
of `|c|²` when `|c| ≠ 1` (see `theorem4_literal_c_sq_counterexample`). -/
theorem zx_variance_paramGraphLike {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (c : ℂ)
    {ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ρ.IsHermitian) (hH : H.IsHermitian) (j : Fin m) :
    ((uniformVariance m
        (fun θ => (deriv (fun s => costExpectation ρ H
          (c • G.eval (Function.update θ j s))) (θ j)).re) : ℝ) : ℂ) =
      (((‖c‖ ^ 4 : ℝ) : ℂ) / (4 : ℂ) ^ n) *
        ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin 3 => a j = 1),
          zxVarianceTerm G ρ H a := by
  have hmean := expectation_partialDeriv_paramGraphLike_eq_zero G c ρ H j
  rw [uniformVariance_of_expect_zero hmean]
  have him_zero : ∀ θ : Fin m → ℝ,
      (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) (θ j)).im = 0 := by
    intro θ
    rw [paramGraphLike_parameter_shift_rule G c ρ H j θ]
    have h1 := costExpectation_im_eq_zero hρ hH
      (c • G.eval (Function.update θ j (θ j + Real.pi / 2)))
    have h2 := costExpectation_im_eq_zero hρ hH
      (c • G.eval (Function.update θ j (θ j - Real.pi / 2)))
    simp [h1, h2]
  have hsq_eq : ∀ θ : Fin m → ℝ,
      (((deriv (fun s => costExpectation ρ H
          (c • G.eval (Function.update θ j s))) (θ j)).re ^ 2 : ℝ) : ℂ) =
      (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) (θ j)) ^ 2 := by
    intro θ
    set z := deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) (θ j)
    have hz : ((z.re : ℝ) : ℂ) = z := by
      apply Complex.ext
      · simp
      · simp [z, him_zero θ]
    rw [Complex.ofReal_pow, hz]
  have hcont_re : Continuous fun θ : Fin m → ℝ =>
      (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) (θ j)).re ^ 2 := by
    have hps : ∀ θ : Fin m → ℝ,
        (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) (θ j)).re =
          (1 / 2) * ((costExpectation ρ H
              (c • G.eval (Function.update θ j (θ j + Real.pi / 2)))).re -
            (costExpectation ρ H
              (c • G.eval (Function.update θ j (θ j - Real.pi / 2)))).re) := by
      intro θ; rw [paramGraphLike_parameter_shift_rule G c ρ H j θ]; simp
    have hce : Continuous fun φ : Fin m → ℝ => (costExpectation ρ H (c • G.eval φ)).re :=
      Complex.continuous_re.comp (continuous_costExpectation_paramGraphLike G c ρ H)
    have hupd_cont : ∀ δ : ℝ, Continuous fun θ : Fin m → ℝ => Function.update θ j (θ j + δ) :=
      fun δ => continuous_pi fun i => by
        by_cases hi : i = j
        · subst hi
          simp only [Function.update_self]
          exact (continuous_apply i).add continuous_const
        · simp only [Function.update_of_ne hi]; exact continuous_apply i
    refine Continuous.pow ?_ 2
    rw [show (fun θ => (deriv (fun s => costExpectation ρ H
        (c • G.eval (Function.update θ j s))) (θ j)).re) = _ from funext hps]
    exact continuous_const.mul
      ((hce.comp (hupd_cont (Real.pi / 2))).sub (hce.comp (hupd_cont (-(Real.pi / 2)))))
  rw [← uniformExpectComplex_ofReal hcont_re]
  have hfun : (fun θ : Fin m → ℝ =>
      (((deriv (fun s => costExpectation ρ H
          (c • G.eval (Function.update θ j s))) (θ j)).re ^ 2 : ℝ) : ℂ)) =
      fun θ => (((‖c‖ ^ 4 : ℝ) : ℂ)) *
        ∑ b : (G.base.Vertex → Bool) × (G.base.Vertex → Bool) ×
              (G.base.Vertex → Bool) × (G.base.Vertex → Bool),
          (G.doubleWeight ρ H b.1 b.2.1 * G.doubleWeight ρ H b.2.2.1 b.2.2.2) *
            ∏ k : Fin m,
              if k = j then
                (xSpider 0 2 Real.pi ![b.1 (G.paramVertex k), b.2.1 (G.paramVertex k)] Fin.elim0 *
                  (if b.1 (G.paramVertex k) then
                    Complex.exp (Complex.I * ((θ k + Real.pi / 2 : ℝ) : ℂ)) else 1) *
                  (if b.2.1 (G.paramVertex k) then
                    Complex.exp (Complex.I * ((-(θ k + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
                (xSpider 0 2 Real.pi ![b.2.2.1 (G.paramVertex k), b.2.2.2 (G.paramVertex k)]
                    Fin.elim0 *
                  (if b.2.2.1 (G.paramVertex k) then
                    Complex.exp (Complex.I * ((θ k + Real.pi / 2 : ℝ) : ℂ)) else 1) *
                  (if b.2.2.2 (G.paramVertex k) then
                    Complex.exp (Complex.I * ((-(θ k + Real.pi / 2) : ℝ) : ℂ)) else 1))
              else
                (if b.1 (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
                (if b.2.1 (G.paramVertex k) then
                  Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) *
                (if b.2.2.1 (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
                (if b.2.2.2 (G.paramVertex k) then
                  Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) := by
    funext θ
    rw [hsq_eq θ, zx_gradient_paramGraphLike, sq]
    have hc4 : (((‖c‖ ^ 2 : ℝ) : ℂ)) * (((‖c‖ ^ 2 : ℝ) : ℂ)) = (((‖c‖ ^ 4 : ℝ) : ℂ)) := by
      push_cast; ring
    simp only [Fintype.sum_prod_type]
    rw [mul_mul_mul_comm, hc4]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun b₄ _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have herase :
        (∏ k ∈ Finset.univ.erase j,
          if k = j then
            (xSpider 0 2 Real.pi ![b₁ (G.paramVertex k), b₂ (G.paramVertex k)] Fin.elim0 *
              (if b₁ (G.paramVertex k) then
                Complex.exp (Complex.I * ((θ k + Real.pi / 2 : ℝ) : ℂ)) else 1) *
              (if b₂ (G.paramVertex k) then
                Complex.exp (Complex.I * ((-(θ k + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
            (xSpider 0 2 Real.pi ![b₃ (G.paramVertex k), b₄ (G.paramVertex k)] Fin.elim0 *
              (if b₃ (G.paramVertex k) then
                Complex.exp (Complex.I * ((θ k + Real.pi / 2 : ℝ) : ℂ)) else 1) *
              (if b₄ (G.paramVertex k) then
                Complex.exp (Complex.I * ((-(θ k + Real.pi / 2) : ℝ) : ℂ)) else 1))
          else
            (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
            (if b₂ (G.paramVertex k) then
              Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) *
            (if b₃ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
            (if b₄ (G.paramVertex k) then
              Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1)) =
        (∏ k ∈ Finset.univ.erase j,
          (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
          (if b₂ (G.paramVertex k) then
            Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1)) *
        (∏ k ∈ Finset.univ.erase j,
          (if b₃ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
          (if b₄ (G.paramVertex k) then
            Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      simp only [hne, ↓reduceIte]
      ring
    rw [herase]
    ring
  rw [hfun, uniformExpectComplex_const_mul]
  rw [uniformExpectComplex_finset_sum Finset.univ]
  · have hterm : ∀ b : (G.base.Vertex → Bool) × (G.base.Vertex → Bool) ×
          (G.base.Vertex → Bool) × (G.base.Vertex → Bool),
        uniformExpectComplex m (fun θ =>
          (G.doubleWeight ρ H b.1 b.2.1 * G.doubleWeight ρ H b.2.2.1 b.2.2.2) *
            ∏ k : Fin m,
              if k = j then
                (xSpider 0 2 Real.pi ![b.1 (G.paramVertex k), b.2.1 (G.paramVertex k)] Fin.elim0 *
                  (if b.1 (G.paramVertex k) then
                    Complex.exp (Complex.I * ((θ k + Real.pi / 2 : ℝ) : ℂ)) else 1) *
                  (if b.2.1 (G.paramVertex k) then
                    Complex.exp (Complex.I * ((-(θ k + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
                (xSpider 0 2 Real.pi ![b.2.2.1 (G.paramVertex k), b.2.2.2 (G.paramVertex k)]
                    Fin.elim0 *
                  (if b.2.2.1 (G.paramVertex k) then
                    Complex.exp (Complex.I * ((θ k + Real.pi / 2 : ℝ) : ℂ)) else 1) *
                  (if b.2.2.2 (G.paramVertex k) then
                    Complex.exp (Complex.I * ((-(θ k + Real.pi / 2) : ℝ) : ℂ)) else 1))
              else
                (if b.1 (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
                (if b.2.1 (G.paramVertex k) then
                  Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) *
                (if b.2.2.1 (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
                (if b.2.2.2 (G.paramVertex k) then
                  Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1)) =
        (G.doubleWeight ρ H b.1 b.2.1 * G.doubleWeight ρ H b.2.2.1 b.2.2.2) *
          ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin 3 => a j = 1),
            ∏ k : Fin m,
              tensorT (a k) ![b.1 (G.paramVertex k), b.2.1 (G.paramVertex k),
                b.2.2.1 (G.paramVertex k), b.2.2.2 (G.paramVertex k)] := by
      intro b
      let g : Fin m → ℝ → ℂ := fun k t =>
        if k = j then
          (xSpider 0 2 Real.pi ![b.1 (G.paramVertex k), b.2.1 (G.paramVertex k)] Fin.elim0 *
            (if b.1 (G.paramVertex k) then
              Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ)) else 1) *
            (if b.2.1 (G.paramVertex k) then
              Complex.exp (Complex.I * ((-(t + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
          (xSpider 0 2 Real.pi ![b.2.2.1 (G.paramVertex k), b.2.2.2 (G.paramVertex k)]
              Fin.elim0 *
            (if b.2.2.1 (G.paramVertex k) then
              Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ)) else 1) *
            (if b.2.2.2 (G.paramVertex k) then
              Complex.exp (Complex.I * ((-(t + Real.pi / 2) : ℝ) : ℂ)) else 1))
        else
          (if b.1 (G.paramVertex k) then Complex.exp (Complex.I * (t : ℂ)) else 1) *
          (if b.2.1 (G.paramVertex k) then
            Complex.exp (Complex.I * ((-(t) : ℝ) : ℂ)) else 1) *
          (if b.2.2.1 (G.paramVertex k) then Complex.exp (Complex.I * (t : ℂ)) else 1) *
          (if b.2.2.2 (G.paramVertex k) then
            Complex.exp (Complex.I * ((-(t) : ℝ) : ℂ)) else 1)
      rw [uniformExpectComplex_const_mul, uniformExpectComplex_prod g]
      congr 1
      have hfac : ∀ k : Fin m,
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-Real.pi)..Real.pi, g k t) =
          ∑ x : Fin 3,
            (if k = j → x = 1 then
              tensorT x ![b.1 (G.paramVertex k), b.2.1 (G.paramVertex k),
                b.2.2.1 (G.paramVertex k), b.2.2.2 (G.paramVertex k)]
            else 0) := by
        intro k
        dsimp only [g]
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte, true_implies]
          rw [zx_integration_two_grad_sq]
          rw [Finset.sum_eq_single (1 : Fin 3)]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hkj, ↓reduceIte, false_implies]
          exact zx_integration_two_bits _ _ _ _
      simp_rw [hfac]
      rw [Fintype.prod_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin m → Fin 3 => a j = 1)]
      have hrest :
          (∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin 3 => ¬a j = 1),
            ∏ k : Fin m,
              if k = j → a k = 1 then
                tensorT (a k) ![b.1 (G.paramVertex k), b.2.1 (G.paramVertex k),
                  b.2.2.1 (G.paramVertex k), b.2.2.2 (G.paramVertex k)]
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne : a j ≠ 1 := (Finset.mem_filter.mp ha).2
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hne]
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haj : a j = 1 := (Finset.mem_filter.mp ha).2
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj; simp [haj]
      · simp [hkj]
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h4 : ((4 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
    unfold zxVarianceTerm
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc ((4 : ℂ) ^ n)⁻¹, inv_mul_cancel₀ h4, one_mul]
    simp only [Fintype.sum_prod_type]
  · intro b _
    refine continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
    by_cases hkj : k = j
    · simp only [hkj, ↓reduceIte]
      have hc_p : ∀ u : Bool, Continuous fun θ : Fin m → ℝ =>
          if u then Complex.exp (Complex.I * ((θ j + Real.pi / 2 : ℝ) : ℂ)) else (1 : ℂ) :=
        fun u => by
          cases u
          · exact continuous_const
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_apply j).add continuous_const)))
      have hc_m : ∀ u : Bool, Continuous fun θ : Fin m → ℝ =>
          if u then Complex.exp (Complex.I * ((-(θ j + Real.pi / 2) : ℝ) : ℂ)) else (1 : ℂ) :=
        fun u => by
          cases u
          · exact continuous_const
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (((continuous_apply j).add continuous_const).neg)))
      exact ((continuous_const.mul (hc_p _)).mul (hc_m _)).mul
        ((continuous_const.mul (hc_p _)).mul (hc_m _))
    · simp only [hkj, ↓reduceIte]
      have hc_p : ∀ u : Bool, Continuous fun θ : Fin m → ℝ =>
          if u then Complex.exp (Complex.I * (θ k : ℂ)) else (1 : ℂ) := fun u => by
        cases u
        · exact continuous_const
        · exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k)))
      have hc_m : ∀ u : Bool, Continuous fun θ : Fin m → ℝ =>
          if u then Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else (1 : ℂ) := fun u => by
        cases u
        · exact continuous_const
        · exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply k).neg)))
      exact (((hc_p _).mul (hc_m _)).mul (hc_p _)).mul (hc_m _)

/-- When `‖c‖ = 1`, Theorem 4 coincides literally with `main.tex:361` (`1 / 4ⁿ`). -/
theorem zx_variance_paramGraphLike_unit {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (c : ℂ) (hc : ‖c‖ = 1)
    {ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ρ.IsHermitian) (hH : H.IsHermitian) (j : Fin m) :
    ((uniformVariance m
        (fun θ => (deriv (fun s => costExpectation ρ H
          (c • G.eval (Function.update θ j s))) (θ j)).re) : ℝ) : ℂ) =
      (((‖c‖ ^ 2 : ℝ) : ℂ) / (4 : ℂ) ^ n) *
        ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin 3 => a j = 1),
          zxVarianceTerm G ρ H a := by
  rw [zx_variance_paramGraphLike G c hρ hH j, hc]
  simp

/-- **Counterexample to the literal `|c|² / 4ⁿ` prefactor in Theorem 4 (`main.tex:361`) when
`|c| ≠ 1`**:
constructing a valid 1-qubit `ParamGraphLikeZX 1 1 1` with `c = 1/2` such that
`U(θ) = c • G.eval θ = X_1^1(θ)` is unitary for every `θ`, on `ρ = |0⟩⟨0|` and `H = Z`, the exact
gradient variance is `1/2`, whereas `(|c|² / 4¹) · V_U^{T₂} = 2 ≠ 1/2`. -/
theorem theorem4_literal_c_sq_counterexample :
    ∃ (G : ParamGraphLikeZX 1 1 1) (c : ℂ),
      (∀ θ, c • G.eval θ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ) ∧
      ((uniformVariance 1
          (fun θ => (deriv (fun s => costExpectation (pureStateZero 1)
            (pauliString (fun _ => 3))
            (c • G.eval (Function.update θ 0 s))) (θ 0)).re) : ℝ) : ℂ) ≠
        (((‖c‖ ^ 2 : ℝ) : ℂ) / (4 : ℂ) ^ 1) *
          ∑ a ∈ Finset.univ.filter (fun a : Fin 1 → Fin 3 => a 0 = 1),
            zxVarianceTerm G (pureStateZero 1) (pauliString (fun _ => 3)) a := by
  -- 4-vertex graph-like ZX-diagram:
  -- 0 (input) --H-- 1 (param θ) --H-- 2 (output), plus isolated Z(0) spider 3 (scalar factor 2).
  let baseG : GraphLikeZX 1 1 :=
    { Vertex := Fin 4
      adj := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      adj_symm := by
        intro u v h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      adj_loopless := by
        intro v h
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h
      phase := fun _ => 0
      boundary := ⟨Sum.elim (fun _ => (0 : Fin 4)) (fun _ => (2 : Fin 4)), by
        intro a b hab
        cases a with
        | inl i =>
          cases b with
          | inl j => congr 1; exact Subsingleton.elim i j
          | inr j => simp at hab
        | inr i =>
          cases b with
          | inl j => simp at hab
          | inr j => congr 1; exact Subsingleton.elim i j⟩ }
  let G : ParamGraphLikeZX 1 1 1 :=
    { base := baseG
      paramVertex := ⟨fun _ => (1 : Fin 4), fun a b _ => Subsingleton.elim a b⟩ }
  have hHsymm : ∀ a b : Bool, Gate.hadamardMatrix a b = Gate.hadamardMatrix b a := by
    intro a b; cases a <;> cases b <;> simp [Gate.hadamardMatrix]
  have hEdgeProd : ∀ b : Fin 4 → Bool,
      (∏ e ∈ baseG.edgeSet, Gate.hadamardMatrix (b e.1) (b e.2)) =
        Gate.hadamardMatrix (b 0) (b 1) * Gate.hadamardMatrix (b 1) (b 2) := by
    intro b
    let eqv := Fintype.equivFin (Fin 4)
    let p1 : Fin 4 × Fin 4 := if eqv 0 < eqv 1 then (0, 1) else (1, 0)
    let p2 : Fin 4 × Fin 4 := if eqv 1 < eqv 2 then (1, 2) else (2, 1)
    have hp12 : p1 ≠ p2 := by dsimp only [p1, p2]; split_ifs <;> decide
    have hset : baseG.edgeSet = {p1, p2} := by
      ext ⟨u, v⟩
      rw [GraphLikeZX.mem_edgeSet]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h01 : eqv 0 ≠ eqv 1 := fun h => absurd (eqv.injective h) (by decide)
      have h12 : eqv 1 ≠ eqv 2 := fun h => absurd (eqv.injective h) (by decide)
      change ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∧
        eqv u < eqv v ↔ (u, v) = p1 ∨ (u, v) = p2
      dsimp only [p1, p2]
      split_ifs with hlt1 hlt2 hlt2'
      · constructor
        · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hlt⟩
          · exact Or.inl rfl
          · exact absurd hlt (lt_asymm hlt1)
          · exact Or.inr rfl
          · exact absurd hlt (lt_asymm hlt2)
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨Or.inl ⟨rfl, rfl⟩, hlt1⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hlt2⟩
      · have hgt2 : eqv 2 < eqv 1 := lt_of_le_of_ne (not_lt.mp hlt2) h12.symm
        constructor
        · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hlt⟩
          · exact Or.inl rfl
          · exact absurd hlt (lt_asymm hlt1)
          · exact absurd hlt hlt2
          · exact Or.inr rfl
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨Or.inl ⟨rfl, rfl⟩, hlt1⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hgt2⟩
      · have hgt1 : eqv 1 < eqv 0 := lt_of_le_of_ne (not_lt.mp hlt1) h01.symm
        constructor
        · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hlt⟩
          · exact absurd hlt hlt1
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hlt (lt_asymm hlt2')
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hgt1⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hlt2'⟩
      · have hgt1 : eqv 1 < eqv 0 := lt_of_le_of_ne (not_lt.mp hlt1) h01.symm
        have hgt2 : eqv 2 < eqv 1 := lt_of_le_of_ne (not_lt.mp hlt2') h12.symm
        constructor
        · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hlt⟩
          · exact absurd hlt hlt1
          · exact Or.inl rfl
          · exact absurd hlt hlt2'
          · exact Or.inr rfl
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hgt1⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hgt2⟩
    rw [hset, Finset.prod_pair hp12]
    dsimp only [p1, p2]
    split_ifs <;> simp [hHsymm]
  have heval : ∀ θ : Fin 1 → ℝ, (1 / 2 : ℂ) • G.eval θ = xSpider 1 1 (θ 0) := by
    intro θ
    ext y x
    rw [Matrix.smul_apply, smul_eq_mul, ParamGraphLikeZX.eval_eq, GraphLikeZX.eval_apply]
    have hphase0 : (G.instantiate θ).phase (0 : Fin 4) = 0 :=
      G.instantiate_phase_nonparam θ (v := (0 : Fin 4)) (fun k => by fin_cases k; decide)
    have hphase1 : (G.instantiate θ).phase (1 : Fin 4) = θ 0 := G.instantiate_phase_param θ 0
    have hphase2 : (G.instantiate θ).phase (2 : Fin 4) = 0 :=
      G.instantiate_phase_nonparam θ (v := (2 : Fin 4)) (fun k => by fin_cases k; decide)
    have hphase3 : (G.instantiate θ).phase (3 : Fin 4) = 0 :=
      G.instantiate_phase_nonparam θ (v := (3 : Fin 4)) (fun k => by fin_cases k; decide)
    have hedge : (G.instantiate θ).edgeSet = baseG.edgeSet := G.instantiate_edgeSet θ
    have hsum_eq :
        (∑ b : Fin 4 → Bool,
          if (∀ i : Fin 1, b (baseG.boundary (Sum.inl i)) = x i) ∧
             (∀ o : Fin 1, b (baseG.boundary (Sum.inr o)) = y o) then
            (∏ v : Fin 4,
              if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) *
            (∏ e ∈ (G.instantiate θ).edgeSet, Gate.hadamardMatrix (b e.1) (b e.2))
          else 0) =
        ∑ b : Fin 4 → Bool,
          if (∀ i : Fin 1, b (baseG.boundary (Sum.inl i)) = x i) ∧
             (∀ o : Fin 1, b (baseG.boundary (Sum.inr o)) = y o) then
            (∏ v : Fin 4,
              if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) *
            (Gate.hadamardMatrix (b 0) (b 1) * Gate.hadamardMatrix (b 1) (b 2))
          else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · congr 1
        rw [hedge]
        exact hEdgeProd b
      · rfl
    change (1 / 2 : ℂ) *
      (∑ b : Fin 4 → Bool,
        if (∀ i : Fin 1, b (baseG.boundary (Sum.inl i)) = x i) ∧
           (∀ o : Fin 1, b (baseG.boundary (Sum.inr o)) = y o) then
          (∏ v : Fin 4,
            if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) *
          (∏ e ∈ (G.instantiate θ).edgeSet, Gate.hadamardMatrix (b e.1) (b e.2))
        else 0) = _
    have hb_in : baseG.boundary (Sum.inl 0) = 0 := rfl
    have hb_out : baseG.boundary (Sum.inr 0) = 2 := rfl
    rw [hsum_eq, sum_fin4_bool]
    simp only [Fin.forall_fin_one, Fin.prod_univ_four, hb_in, hb_out,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hphase0, hphase1, hphase2, hphase3,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, ite_self, one_mul, mul_one,
      Fintype.sum_bool]
    rw [xSpider_apply]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
      rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [show (1 : ℕ) + 1 = 2 from rfl, h2]
    simp only [Fin.prod_univ_one]
    have hH2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← sq]; exact h2
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        and_self, and_false, false_and, add_zero, zero_add,
        Gate.hadamardMatrix, Bool.and_self, Bool.and_false, Bool.false_and]
    · linear_combination (1 + Complex.exp (Complex.I * (θ 0 : ℂ))) * hH2
    · linear_combination (1 - Complex.exp (Complex.I * (θ 0 : ℂ))) * hH2
    · linear_combination (1 - Complex.exp (Complex.I * (θ 0 : ℂ))) * hH2
    · linear_combination (1 + Complex.exp (Complex.I * (θ 0 : ℂ))) * hH2
  refine ⟨G, (1 / 2 : ℂ), ?_, ?_⟩
  · intro θ
    rw [heval θ, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hrx := rotX_eq_phase_mul_xSpider (θ 0)
    have hphase : Complex.exp (Complex.I * ((θ 0 / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((θ 0 / 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * ((θ 0 / 2 : ℝ) : ℂ) + -Complex.I * ((θ 0 / 2 : ℝ) : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hx_eq : xSpider 1 1 (θ 0) =
        Complex.exp (Complex.I * ((θ 0 / 2 : ℝ) : ℂ)) •
          (gateRotX (θ 0) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      rw [hrx, smul_smul, hphase, one_smul]
    rw [hx_eq, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hnorm : Complex.exp (Complex.I * ((θ 0 / 2 : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * ((θ 0 / 2 : ℝ) : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * ((θ 0 / 2 : ℝ) : ℂ) +
          (starRingEnd ℂ) (Complex.I * ((θ 0 / 2 : ℝ) : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    have hu := (gateRotX (θ 0)).2
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hu
    rw [mul_comm (star _), hnorm, one_smul, hu]
  · have hcost : ∀ θ : Fin 1 → ℝ,
        costExpectation (pureStateZero 1) (pauliString (fun _ => 3)) ((1 / 2 : ℂ) • G.eval θ) =
          ((Real.cos (θ 0) : ℝ) : ℂ) := by
      intro θ
      rw [heval θ, costExpectation_pureStateZero]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliString_apply, pauliOp_three,
        Fin.prod_univ_one, pauliZ_apply]
      have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ,
          (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := fun f => by
        rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b))
          (fun z => by
            have hz : z = fun _ => z 0 := funext fun i => by rw [Fin.eq_zero i]
            exact congrArg f hz), Fintype.sum_bool, add_comm]
      rw [hsum1]
      simp_rw [hsum1]
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
        rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      simp only [xSpider_apply, show (1 : ℕ) + 1 = 2 from rfl, h2, Fin.prod_univ_one,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_neg, mul_zero, zero_add]
      have hstar : star (Complex.exp (Complex.I * (θ 0 : ℂ))) =
          Complex.exp (-(Complex.I * (θ 0 : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
      simp only [star_mul', star_add, star_one, star_neg, hstar]
      have hcos : ((Real.cos (θ 0) : ℝ) : ℂ) =
          (Complex.exp (Complex.I * (θ 0 : ℂ)) + Complex.exp (-(Complex.I * (θ 0 : ℂ)))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos,
          show (θ 0 : ℂ) * Complex.I = Complex.I * (θ 0 : ℂ) by ring,
          show -(θ 0 : ℂ) * Complex.I = -(Complex.I * (θ 0 : ℂ)) by ring]
      have hsthalf : star ((1 / 2 : ℂ)) = 1 / 2 := by norm_num
      rw [hsthalf, hcos]
      ring
    have hthm4 := zx_variance_paramGraphLike G (1 / 2 : ℂ)
      (isDensityMatrix_pureStateZero 1).1.1 (pauliString_isHermitian (fun _ => 3)) 0
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    intro hbad
    rw [hthm4] at hbad
    have hS0 : (∑ a ∈ Finset.univ.filter (fun a : Fin 1 → Fin 3 => a 0 = 1),
        zxVarianceTerm G (pureStateZero 1) (pauliString (fun _ => 3)) a) = 0 := by
      rw [hnorm] at hbad
      have hdiff : (((((1 / 2 : ℝ) ^ 4 : ℝ) : ℂ) / (4 : ℂ) ^ 1) -
          ((((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) / (4 : ℂ) ^ 1)) *
          (∑ a ∈ Finset.univ.filter (fun a : Fin 1 → Fin 3 => a 0 = 1),
            zxVarianceTerm G (pureStateZero 1) (pauliString (fun _ => 3)) a) = 0 := by
        linear_combination hbad
      have hne : (((((1 / 2 : ℝ) ^ 4 : ℝ) : ℂ) / (4 : ℂ) ^ 1) -
          ((((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) / (4 : ℂ) ^ 1)) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    rw [hS0, mul_zero] at hthm4
    have hvar_half : uniformVariance 1
        (fun θ => (deriv (fun s => costExpectation (pureStateZero 1)
          (pauliString (fun _ => 3))
          ((1 / 2 : ℂ) • G.eval (Function.update θ 0 s))) (θ 0)).re) = 1 / 2 := by
      have hd : ∀ θ : Fin 1 → ℝ,
          (deriv (fun s => costExpectation (pureStateZero 1)
            (pauliString (fun _ => 3))
            ((1 / 2 : ℂ) • G.eval (Function.update θ 0 s))) (θ 0)).re = -Real.sin (θ 0) := by
        intro θ
        have hfn : (fun s => costExpectation (pureStateZero 1)
            (pauliString (fun _ => 3))
            ((1 / 2 : ℂ) • G.eval (Function.update θ 0 s))) =
            fun s => ((Real.cos s : ℝ) : ℂ) := by
          funext s; rw [hcost]; simp
        rw [hfn, ((Real.hasDerivAt_cos (θ 0)).ofReal_comp).deriv]
        simp only [Complex.ofReal_re]
      have hmean := expectation_partialDeriv_paramGraphLike_eq_zero G (1 / 2 : ℂ)
        (pureStateZero 1) (pauliString (fun _ => 3)) 0
      rw [uniformVariance_of_expect_zero hmean]
      simp_rw [hd]
      simp only [uniformExpect_succ, uniformExpect_zero_dim, Fin.cons_zero, neg_sq]
      exact integral_sin_sq_neg_pi_pi
    rw [hvar_half] at hthm4
    norm_num at hthm4

/-! ### Lemma 3: Hadamard-edge integration matrix `M` (`main.tex:383-399`, Appendix E) -/

/-- The `3 × 3` Hadamard integration matrix `M` (`thm:integration-hadamard`, `main.tex:389-393`):
`M = (1 / 4) * [[1, 1, 1], [1, 1, -1], [1, -1, 1]]`. -/
@[expose] noncomputable def hadamardMatrixM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 4, 1 / 4, 1 / 4;
     1 / 4, 1 / 4, -(1 / 4);
     1 / 4, -(1 / 4), 1 / 4]

/-- The scaled transfer matrix `2 M` (`main.tex:709, 933`), acting on `V_T = span{T₁, T₂, T₃}`. -/
@[expose] noncomputable def twoM : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • hadamardMatrixM

/-- Canonical vector `v_{1, 3} = T₁ + T₃ = (1, 0, 1)` (`main.tex:709, 954, 1003`). -/
@[expose] def vecV13 : Fin 3 → ℝ := ![1, 0, 1]

/-- Canonical vector `v₂ = T₂ = (0, 1, 0)` (`main.tex:709, 1003`). -/
@[expose] def vecV2 : Fin 3 → ℝ := ![0, 1, 0]

/-- Canonical vector `v_{1, 3}⁻ = T₁ - T₃ = (1, 0, -1)` (`main.tex:709, 1003`). -/
@[expose] def vecV13m : Fin 3 → ℝ := ![1, 0, -1]

/-- Canonical vector `v_{1, 2} = T₁ + T₂ = (1, 1, 0)` (`main.tex:954`). -/
@[expose] def vecV12 : Fin 3 → ℝ := ![1, 1, 0]

/-- Entry `0` of `vecV13`. -/
@[simp] theorem vecV13_zero : vecV13 0 = 1 := rfl
/-- Entry `1` of `vecV13`. -/
@[simp] theorem vecV13_one : vecV13 1 = 0 := rfl
/-- Entry `2` of `vecV13`. -/
@[simp] theorem vecV13_two : vecV13 2 = 1 := rfl

/-- Entry `0` of `vecV2`. -/
@[simp] theorem vecV2_zero : vecV2 0 = 0 := rfl
/-- Entry `1` of `vecV2`. -/
@[simp] theorem vecV2_one : vecV2 1 = 1 := rfl
/-- Entry `2` of `vecV2`. -/
@[simp] theorem vecV2_two : vecV2 2 = 0 := rfl

/-- Entry `0` of `vecV13m`. -/
@[simp] theorem vecV13m_zero : vecV13m 0 = 1 := rfl
/-- Entry `1` of `vecV13m`. -/
@[simp] theorem vecV13m_one : vecV13m 1 = 0 := rfl
/-- Entry `2` of `vecV13m`. -/
@[simp] theorem vecV13m_two : vecV13m 2 = -1 := rfl

/-- Entry `0` of `vecV12`. -/
@[simp] theorem vecV12_zero : vecV12 0 = 1 := rfl
/-- Entry `1` of `vecV12`. -/
@[simp] theorem vecV12_one : vecV12 1 = 1 := rfl
/-- Entry `2` of `vecV12`. -/
@[simp] theorem vecV12_two : vecV12 2 = 0 := rfl

/-- Exact matrix entries of `(2M)²`. -/
theorem twoM_mul_twoM :
    twoM * twoM =
      !![(3 / 4 : ℝ), 1 / 4, 1 / 4;
         1 / 4, 3 / 4, -(1 / 4);
         1 / 4, -(1 / 4), 3 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoM, hadamardMatrixM, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

private theorem tensorT_eq_one_cases (a : Fin 3) (y : Fin 4 → Bool) (hy : tensorT a y = 1) :
    (a = 0 ∧ (y = ![false, false, false, false] ∨ y = ![true, true, true, true])) ∨
    (a = 1 ∧ (y = ![false, true, true, false] ∨ y = ![true, false, false, true])) ∨
    (a = 2 ∧ (y = ![false, false, true, true] ∨ y = ![true, true, false, false])) := by
  have hy_eq : y = ![y 0, y 1, y 2, y 3] := funext fun i => by fin_cases i <;> rfl
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue] at hy ⊢
    rw [tensorT_zero] at hy
    split_ifs at hy with h
    · left; refine ⟨trivial, ?_⟩
      rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · left; rw [hy_eq, h0, h1, h2, h3]
      · right; rw [hy_eq, h0, h1, h2, h3]
    · exact absurd hy zero_ne_one
  · simp only [Fin.mk_one, Fin.isValue] at hy ⊢
    rw [tensorT_one] at hy
    split_ifs at hy with h
    · right; left; refine ⟨trivial, ?_⟩
      rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · left; rw [hy_eq, h0, h1, h2, h3]
      · right; rw [hy_eq, h0, h1, h2, h3]
    · exact absurd hy zero_ne_one
  · simp only [Fin.reduceFinMk, Fin.isValue] at hy ⊢
    rw [tensorT_two] at hy
    split_ifs at hy with h
    · right; right; refine ⟨trivial, ?_⟩
      rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · left; rw [hy_eq, h0, h1, h2, h3]
      · right; rw [hy_eq, h0, h1, h2, h3]
    · exact absurd hy zero_ne_one

/-- **Lemma 3 (Pointwise `H^{⊗ 4}` constancy on `T_a × T_b`, `thm:integration-hadamard`,
`main.tex:383-399`)**:
for any `y ∈ supp(T_a)` and `x ∈ supp(T_b)`, `(H^{⊗ 4})_{y, x} = M_{a, b}`. -/
theorem hadamardTensor_four_eq_M (a b : Fin 3) (y x : Fin 4 → Bool)
    (hy : tensorT a y = 1) (hx : tensorT b x = 1) :
    hadamardTensor 4 y x = (hadamardMatrixM a b : ℂ) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = 1 / 4 := by
    have h4' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 = 1 / 4 := by
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 := by ring
        _ = (1 / 2) ^ 2 := by rw [h2]
        _ = 1 / 4 := by norm_num
    simpa [Complex.ofReal_inv] using h4'
  rw [hadamardTensor_apply, Fin.prod_univ_four]
  simp only [Gate.hadamardMatrix]
  rcases tensorT_eq_one_cases a y hy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases tensorT_eq_one_cases b x hx with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    simp only [hadamardMatrixM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Bool.false_eq_true, Bool.and_self, Bool.and_false, Bool.and_true,
      ↓reduceIte] <;>
    (push_cast; ring_nf; rw [h4])
  all_goals ring

/-- **Lemma 3 (4-copy operator form, `thm:integration-hadamard`, `main.tex:383-399`)**:
`∑_{y, x} T_a(y) · (H^{⊗ 4})_{y, x} · T_b(x) = 4 M_{a, b}` (on `V_T`,
`P_T H^{⊗ 4} T_b = ∑_a (2 M)_{a, b} T_a`). -/
theorem hadamardTensor_four_inner_tensorT (a b : Fin 3) :
    (∑ y : Fin 4 → Bool, ∑ x : Fin 4 → Bool,
      tensorT a y * hadamardTensor 4 y x * tensorT b x) =
      4 * (hadamardMatrixM a b : ℂ) := by
  have hterm : ∀ y x : Fin 4 → Bool,
      tensorT a y * hadamardTensor 4 y x * tensorT b x =
        tensorT a y * (hadamardMatrixM a b : ℂ) * tensorT b x := by
    intro y x
    have h01 : ∀ (c : Fin 3) (v : Fin 4 → Bool), tensorT c v = 0 ∨ tensorT c v = 1 := by
      intro c v; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        tensorT_zero, tensorT_one, tensorT_two] <;> split_ifs <;> simp
    rcases h01 a y with hy0 | hy1
    · simp [hy0]
    · rcases h01 b x with hx0 | hx1
      · simp [hx0]
      · rw [hadamardTensor_four_eq_M a b y x hy1 hx1]
  simp_rw [hterm]
  calc (∑ y : Fin 4 → Bool, ∑ x : Fin 4 → Bool,
          tensorT a y * (hadamardMatrixM a b : ℂ) * tensorT b x)
      = ∑ y : Fin 4 → Bool, ((hadamardMatrixM a b : ℂ) * tensorT a y) *
          (∑ x : Fin 4 → Bool, tensorT b x) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = ((hadamardMatrixM a b : ℂ) * (∑ y : Fin 4 → Bool, tensorT a y)) *
          (∑ x : Fin 4 → Bool, tensorT b x) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (hadamardMatrixM a b : ℂ) * 2 * 2 := by rw [sum_tensorT_eq_two, sum_tensorT_eq_two]
    _ = 4 * (hadamardMatrixM a b : ℂ) := by ring

/-- `2M · v_{1, 3} = v_{1, 3}` (`main.tex:709`). -/
theorem twoM_mulVec_v13 : twoM.mulVec vecV13 = vecV13 := by
  ext i
  fin_cases i <;>
    simp [twoM, hadamardMatrixM, vecV13, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- `2M · v₂ = (1 / 2) (v₂ + v_{1, 3}⁻)` (`main.tex:709`). -/
theorem twoM_mulVec_v2 : twoM.mulVec vecV2 = (1 / 2 : ℝ) • (vecV2 + vecV13m) := by
  ext i
  fin_cases i <;>
    simp [twoM, hadamardMatrixM, vecV2, vecV13m, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- `2M · v_{1, 3}⁻ = v₂` (`main.tex:709`). -/
theorem twoM_mulVec_v13m : twoM.mulVec vecV13m = vecV2 := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, twoM, hadamardMatrixM, vecV2, vecV13m,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul] <;>
    norm_num

/-! ### Lemma 4: CNOT entangler integration tensor `ET` (`main.tex:453-471`, Appendix E) -/

/-- The `3 × 3 × 3` CNOT entangler tensor `ET` (`thm:integration-entangler`, `main.tex:460-466`). -/
@[expose] noncomputable def entanglerTensorET : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 0, 0, 0 => 1 / 8
  | 0, 1, 1 => 1 / 8
  | 0, 2, 2 => 1 / 8
  | 1, 0, 1 => 1 / 8
  | 1, 1, 0 => 1 / 8
  | 2, 0, 2 => 1 / 8
  | 2, 2, 0 => 1 / 8
  | _, _, _ => 0

/-- Four-copy CNOT operator `CNOT^{⊗ 4}` acting on two 4-copy wires `(y₁, y₂)` and `(x₁, x₂)`. -/
noncomputable def cnotFourMatrix :
    Matrix ((Fin 4 → Bool) × (Fin 4 → Bool)) ((Fin 4 → Bool) × (Fin 4 → Bool)) ℂ :=
  fun y x =>
    if y.1 = x.1 ∧ ∀ r : Fin 4, y.2 r = (x.2 r ^^ x.1 r) then 1 else 0

/-- **Lemma 4 (Exact 4-copy CNOT contraction, `thm:integration-entangler`, `main.tex:453-471`)**:
`⟨T_i ⊗ T_l, CNOT^{⊗ 4} (T_i ⊗ T_j)⟩ = 32 · ET[i, j, l]` (so on `V_T ⊗ V_T`,
`(I ⊗ P_T) CNOT^{⊗ 4} (T_i ⊗ T_j) = ∑_l (8 · ET[i, j, l]) (T_i ⊗ T_l)`). -/
theorem cnotFour_inner_tensorT (i j l : Fin 3) :
    (∑ x₁ : Fin 4 → Bool, ∑ x₂ : Fin 4 → Bool,
      tensorT i x₁ * tensorT j x₂ * tensorT l (fun r => x₂ r ^^ x₁ r)) =
      32 * (entanglerTensorET i j l : ℂ) := by
  rw [sum_fin4_bool]
  simp_rw [sum_fin4_bool]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fintype.sum_bool,
      tensorT_zero, tensorT_one, tensorT_two, entanglerTensorET,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      or_false, false_or, ↓reduceIte] <;>
    norm_num

/-- Slice `i = 0` of `entanglerTensorET`. -/
theorem entanglerTensorET_zero (b c : Fin 3) :
    entanglerTensorET 0 b c = if b = c then 1 / 8 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [entanglerTensorET]

/-- Slice `i = 1` of `entanglerTensorET`. -/
theorem entanglerTensorET_one (b c : Fin 3) :
    entanglerTensorET 1 b c = if (b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0) then 1 / 8 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [entanglerTensorET]

/-- Slice `i = 2` of `entanglerTensorET`. -/
theorem entanglerTensorET_two (b c : Fin 3) :
    entanglerTensorET 2 b c = if (b = 0 ∧ c = 2) ∨ (b = 2 ∧ c = 0) then 1 / 8 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [entanglerTensorET]

end Papers.arxiv_2102_01828

