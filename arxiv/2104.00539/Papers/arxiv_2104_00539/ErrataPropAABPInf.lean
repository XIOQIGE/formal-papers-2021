module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.ErrorRegularityDefs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2104_00539.AugmentationBounds

/-!
# Unbounded-Domain (`ρ = ∞`) Counterexample for Augmented Back-Propagation Reductions

Formalization of the unbounded-domain (`ρ = ∞`, `B_∞^n(0) = ℝ^n`) counterexample to the proof
reductions of `` (`main.tex`, lines 498–546) and ``
(`main.tex`, lines 735–783) in Hao Wu, *A Stochastic Gradient Descent Theorem and the
Back-Propagation Algorithm* (`arXiv:2104.00539v1`), on canonical `FeedForwardNetwork` and
`AcyclicNetwork` carriers.

Both proofs apply `` directly to `f(Λ, x) = E(F(x, Λ), g(x)) + α(Λ)`, whose
Condition (2c) requires `∇_Λ f` to be uniformly Lipschitz in `Λ` on `ball 0 r × ℝ^n`. For
`σ = sin`, `g(x) = (‖x‖^2 + 1)^(-1/2)`, `E = innerError`, and `α(Λ) = ‖Λ‖^4`, all deterministic
hypotheses of `` and `` hold (including `Φ < ∞`), yet
`IsUniformGradLipschitzOn` fails on `Set.univ` for every `r > 0`.

## Main declarations

- `erratum3Act`, `erratum3Net`, `erratum3DigraphNet`, `erratum3Target`, `erratum3Aug`,
  `erratum3Obj`, `erratum3DigraphObj`: Concrete `1`-hidden-layer sinusoidal feed-forward and
  `3`-vertex chain networks, globally bounded target map, quartic augmentation, and objectives.
- `erratum3Act_isTwoSidedC2Bounded`, `erratum3Net_isTwoSidedC2Bounded`,
  `erratum3DigraphNet_isTwoSidedC2Bounded`, `erratum3Target_isGloballyBounded`,
  `erratum3Error_differentiable`, `erratum3Error_isErrorC2BoundedOn`,
  `erratum3Obj_radialCoercive_univ`, `erratum3Aug_isAdequateAugmentation`,
  `erratum3Aug_isAdequateAugmentation_digraph`, `erratum3Obj_bounded_on_ball_univ`,
  `erratum3Obj_grad_bounded_on_ball_univ`: Verification of all deterministic hypotheses at `ρ = ∞`.
- `not_isUniformGradLipschitzOn_erratum3Obj`, `not_isUniformGradLipschitzOn_erratum3DigraphObj`:
  Failure of Condition (2c) (`IsUniformGradLipschitzOn`) on `Set.univ` for every `r > 0`.

## Source correspondence

- `` (`main.tex`, L101–137, Condition (2c) at L113): `IsUniformGradLipschitzOn`.
- `` (`main.tex`, L498–546): `not_isUniformGradLipschitzOn_erratum3Obj`.
- `` (`main.tex`, L735–783):
  `not_isUniformGradLipschitzOn_erratum3DigraphObj`.

## Formalization notes

Documents the unbounded-domain (`ρ = ∞`) proof-reduction gap in `` and
``; see `Papers/arxiv_2104_00539/README.md` (`## Formalization Notes`).
-/

public section

open scoped InnerProductSpace Gradient Topology Matrix
open Metric Set

namespace Papers.arxiv_2104_00539

private lemma abs_coord_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma norm_vec1 (a : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma norm_sq_vec2 (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma hasGradientAt_of_hasFDerivAt_fin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Λ : EuclideanSpace ℝ (Fin n)} {c : Fin n → ℝ}
    (hf : HasFDerivAt f (∑ i : Fin n, c i • EuclideanSpace.proj (𝕜 := ℝ) i) Λ) :
    HasGradientAt f (WithLp.toLp 2 c) Λ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext u
  simp [PiLp.inner_apply, mul_comm]

private lemma norm_pow_four_eq_radialPowerAug {N : ℕ} :
    (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w‖ ^ 4) = radialPowerAug 1 4 := by
  ext w
  rw [radialPowerAug_def, one_mul]
  exact (Real.rpow_ofNat ‖w‖ 4).symm

private lemma hasGradientAt_norm_pow_four {N : ℕ} (Λ : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w‖ ^ 4) ((4 * ‖Λ‖ ^ 2) • Λ) Λ := by
  rw [norm_pow_four_eq_radialPowerAug]
  have hrpow : ‖Λ‖ ^ ((4 : ℝ) - 2) = ‖Λ‖ ^ 2 := by norm_num
  have heq : (1 * 4 * ‖Λ‖ ^ ((4 : ℝ) - 2)) • Λ = (4 * ‖Λ‖ ^ 2) • Λ := by rw [one_mul, hrpow]
  exact heq ▸ hasGradientAt_radialPowerAug 1 (by norm_num : (1 : ℝ) < 4) Λ

private lemma lipschitz_grad_norm_pow_four {N : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin N),
      ‖Λ‖ ≤ r → ‖Λ'‖ ≤ r →
        ‖gradient (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w‖ ^ 4) Λ -
          gradient (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w‖ ^ 4) Λ'‖ ≤ c * ‖Λ - Λ'‖ := by
  rw [norm_pow_four_eq_radialPowerAug]
  exact exists_lipschitz_closedBall_gradient_radialPowerAug 1
    (Or.inl (by norm_num : (2 : ℝ) ≤ 4)) hr

/-- Smooth bounded activation function `σ(t) = sin t`. -/
noncomputable def erratum3Act (t : ℝ) : ℝ := Real.sin t

/-- Definitional unfolding of `erratum3Act`. -/
theorem erratum3Act_def (t : ℝ) : erratum3Act t = Real.sin t := by rfl

/-- `erratum3Act` (`Real.sin`) satisfies two-sided uniform `C^2`-boundedness. -/
theorem erratum3Act_isTwoSidedC2Bounded : IsTwoSidedC2Bounded erratum3Act := by
  have heq : erratum3Act = Real.sin := funext erratum3Act_def
  rw [heq, isTwoSidedC2Bounded_iff]
  refine ⟨Real.contDiff_sin, 1, one_pos, fun t ↦ ?_⟩
  have h2 : iteratedDeriv 2 Real.sin t = -Real.sin t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
  exact ⟨Real.abs_sin_le_one t, Real.deriv_sin ▸ Real.abs_cos_le_one t,
    by rw [h2, abs_neg]; exact Real.abs_sin_le_one t⟩

/-- `1`-hidden-layer single-width feed-forward network with activation `erratum3Act`. -/
noncomputable def erratum3Net : FeedForwardNetwork 1 (fun _ ↦ 1) :=
  FeedForwardNetwork.constAct 1 erratum3Act

/-- Definitional unfolding of `erratum3Net`. -/
theorem erratum3Net_def : erratum3Net = FeedForwardNetwork.constAct 1 erratum3Act := by rfl

/-- Equivalent `3`-vertex acyclic chain network of height `2` realizing `erratum3Net`. -/
noncomputable def erratum3DigraphNet : AcyclicNetwork (Fin 3) 1 1 2 :=
  AcyclicNetwork.ofChain 1 fun _ ↦ erratum3Act

/-- Definitional unfolding of `erratum3DigraphNet`. -/
theorem erratum3DigraphNet_def :
    erratum3DigraphNet = AcyclicNetwork.ofChain 1 fun _ ↦ erratum3Act := by rfl

/-- Globally bounded target map `g(x) = (‖x‖^2 + 1)^(-1/2)` on `ℝ^1`. -/
noncomputable def erratum3Target (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))

/-- Definitional coordinate evaluation of `erratum3Target`. -/
@[simp]
theorem erratum3Target_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    erratum3Target x i = (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Quartic augmentation `α(Λ) = ‖Λ‖^4` on `ℝ^2`. -/
noncomputable def erratum3Aug (Λ : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖Λ‖ ^ 4

/-- Definitional unfolding of `erratum3Aug`. -/
theorem erratum3Aug_def (Λ : EuclideanSpace ℝ (Fin 2)) : erratum3Aug Λ = ‖Λ‖ ^ 4 := by rfl

/-- Augmented objective `f(Λ, x) = innerError (erratum3Net.eval x Λ) (erratum3Target x) + ‖Λ‖^4`.
-/
noncomputable def erratum3Obj (Λ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  innerError (erratum3Net.eval x Λ) (erratum3Target x) + erratum3Aug Λ

/-- Definitional unfolding of `erratum3Obj`. -/
theorem erratum3Obj_def (Λ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)) :
    erratum3Obj Λ x = innerError (erratum3Net.eval x Λ) (erratum3Target x) + erratum3Aug Λ := by
  rfl

/-- Augmented objective `f(Λ, x)` for the acyclic chain network `erratum3DigraphNet`. -/
noncomputable def erratum3DigraphObj (Λ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  innerError (erratum3DigraphNet.eval x Λ) (erratum3Target x) + erratum3Aug Λ

/-- Definitional unfolding of `erratum3DigraphObj`. -/
theorem erratum3DigraphObj_def (Λ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)) :
    erratum3DigraphObj Λ x =
      innerError (erratum3DigraphNet.eval x Λ) (erratum3Target x) + erratum3Aug Λ := by rfl

/-- Forward evaluation of `erratum3DigraphNet` agrees with `erratum3Net`. -/
@[simp]
theorem erratum3DigraphNet_eval (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin 2)) :
    erratum3DigraphNet.eval x Λ = erratum3Net.eval x Λ := by
  rw [erratum3DigraphNet_def, erratum3Net_def, FeedForwardNetwork.constAct_def,
    AcyclicNetwork.ofChain_eval_one]

/-- Pointwise agreement between `erratum3DigraphObj` and `erratum3Obj`. -/
theorem erratum3DigraphObj_eq_erratum3Obj (Λ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 1)) :
    erratum3DigraphObj Λ x = erratum3Obj Λ x := by
  rw [erratum3DigraphObj_def, erratum3Obj_def, erratum3DigraphNet_eval]

/-- `erratum3Net` satisfies two-sided uniform `C^2`-boundedness. -/
theorem erratum3Net_isTwoSidedC2Bounded : erratum3Net.IsTwoSidedC2Bounded := by
  rw [FeedForwardNetwork.isTwoSidedC2Bounded_iff, erratum3Net_def]
  obtain ⟨hcd, M, hM, hb⟩ :=
    (isTwoSidedC2Bounded_iff erratum3Act).mp erratum3Act_isTwoSidedC2Bounded
  exact ⟨fun i j ↦ by rw [FeedForwardNetwork.constAct_act]; exact hcd, M, hM,
    fun i j t ↦ by rw [FeedForwardNetwork.constAct_act]; exact hb t⟩

/-- `erratum3DigraphNet` satisfies two-sided uniform `C^2`-boundedness. -/
theorem erratum3DigraphNet_isTwoSidedC2Bounded : erratum3DigraphNet.IsTwoSidedC2Bounded := by
  rw [AcyclicNetwork.isTwoSidedC2Bounded_iff, erratum3DigraphNet_def]
  obtain ⟨hcd, M, hM, hb⟩ :=
    (isTwoSidedC2Bounded_iff erratum3Act).mp erratum3Act_isTwoSidedC2Bounded
  refine ⟨fun v hv ↦ ?_, M, hM, fun v hv t ↦ ?_⟩
  · have hv' := (AcyclicNetwork.ofChain_hiddenVertices 1 (fun _ ↦ erratum3Act) v).mp hv
    rw [AcyclicNetwork.ofChain_act, dite_eq_left_of_eq_true (eq_true hv')]
    exact hcd
  · have hv' := (AcyclicNetwork.ofChain_hiddenVertices 1 (fun _ ↦ erratum3Act) v).mp hv
    rw [AcyclicNetwork.ofChain_act, dite_eq_left_of_eq_true (eq_true hv')]
    exact hb t

private lemma erratum3Target_scalar_bounds (x : EuclideanSpace ℝ (Fin 1)) :
    0 < (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) ∧
      (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 ∧
      |x 0| * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  have hbase : (1 : ℝ) ≤ ‖x‖ ^ 2 + 1 := by linarith [sq_nonneg ‖x‖]
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by linarith
  have hrpos : 0 < (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hpos _
  have hrle1 : (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hpos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hbase (by norm_num))
  have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hx0_le : |x 0| ≤ (‖x‖ ^ 2 + 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hx_mul : |x 0| * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hpos.le]
    have hrpow_pos : 0 < (‖x‖ ^ 2 + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
    calc |x 0| * ((‖x‖ ^ 2 + 1) ^ (1 / 2 : ℝ))⁻¹
        ≤ (‖x‖ ^ 2 + 1) ^ (1 / 2 : ℝ) * ((‖x‖ ^ 2 + 1) ^ (1 / 2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hx0_le (inv_nonneg.mpr hrpow_pos.le)
      _ = 1 := mul_inv_cancel₀ hrpow_pos.ne'
  exact ⟨hrpos, hrle1, hx_mul⟩

/-- `erratum3Target` is globally bounded with norm bound `1`. -/
theorem erratum3Target_isGloballyBounded : IsGloballyBounded erratum3Target := by
  rw [isGloballyBounded_iff]
  refine ⟨1, one_pos, fun x ↦ ?_⟩
  obtain ⟨hpos, hle1, _⟩ := erratum3Target_scalar_bounds x
  rw [erratum3Target, norm_vec1, abs_of_pos hpos]
  exact hle1

/-- `innerError` is jointly differentiable on `ℝ^1 × ℝ^1`. -/
theorem erratum3Error_differentiable :
    Differentiable ℝ (Function.uncurry (innerError (n := 1))) :=
  differentiable_uncurry_innerError

/-- `innerError` satisfies `IsErrorC2BoundedOn` on `ball 0 1` (`G = 1`). -/
theorem erratum3Error_isErrorC2BoundedOn :
    IsErrorC2BoundedOn (innerError (n := 1)) 1 :=
  innerError_isErrorC2BoundedOn zero_lt_one

private lemma erratum3Obj_hasGradientAt (Λ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 1)) :
    let s : ℝ := (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))
    HasGradientAt (fun w ↦ erratum3Obj w x)
      (WithLp.toLp 2 ![Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s + 4 * ‖Λ‖ ^ 2 * Λ 0,
        Real.sin (Λ 0 * x 0) * s + 4 * ‖Λ‖ ^ 2 * Λ 1])
      Λ := by
  intro s
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ erratum3Obj w x) =
      fun w ↦ w 1 * Real.sin (w 0 * x 0) * s + ‖w‖ ^ 4 := by
    ext w
    rw [erratum3Obj_def, innerError_fin_one, erratum3Net_def, FeedForwardNetwork.constAct_def,
      FeedForwardNetwork.singleWidth_eval_one, erratum3Act_def, erratum3Target_apply,
      erratum3Aug_def]
  rw [hfun]
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) Λ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := Λ)
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Λ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := Λ)
  have hsin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0 * x 0))
      ((Real.cos (Λ 0 * x 0) * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) Λ := by
    refine ((Real.hasDerivAt_sin (Λ 0 * x 0)).comp_hasFDerivAt Λ (hp0.mul_const (x 0))).congr_fderiv
      ?_
    ext u; simp; ring
  have hscaled : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 * Real.sin (w 0 * x 0) * s)
      ((Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (Real.sin (Λ 0 * x 0) * s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Λ := by
    refine ((hp1.mul hsin).mul_const s).congr_fderiv ?_
    ext u; simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]; ring
  have htot := hscaled.add (hasGradientAt_norm_pow_four Λ).hasFDerivAt
  refine hasGradientAt_of_hasFDerivAt_fin (htot.congr_fderiv ?_)
  rw [Fin.sum_univ_two]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.smul_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Uniform radial coercivity of `erratum3Obj` across all `x ∈ ℝ^1` whenever `1 ≤ ‖Λ‖`. -/
theorem erratum3Obj_radialCoercive_univ (x : EuclideanSpace ℝ (Fin 1))
    (Λ : EuclideanSpace ℝ (Fin 2)) (hΛ : 1 ≤ ‖Λ‖) :
    0 ≤ ⟪Λ, gradient (fun w ↦ erratum3Obj w x) Λ⟫_ℝ := by
  rw [(erratum3Obj_hasGradientAt Λ x).gradient, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  let s : ℝ := (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))
  have hs := erratum3Target_scalar_bounds x
  have h0 : |Λ 0| ≤ ‖Λ‖ := abs_coord_le_norm Λ 0
  have h1 : |Λ 1| ≤ ‖Λ‖ := abs_coord_le_norm Λ 1
  have hterm1 : |Λ 0 * (Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s)| ≤ ‖Λ‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hs.1]
    have hA : |Λ 1| * |Real.cos (Λ 0 * x 0)| ≤ ‖Λ‖ * 1 :=
      mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (norm_nonneg _)
    have hB : |Λ 1| * |Real.cos (Λ 0 * x 0)| * (|x 0| * s) ≤ ‖Λ‖ * 1 * 1 :=
      mul_le_mul hA hs.2.2 (by positivity) (by positivity)
    calc |Λ 0| * (|Λ 1| * |Real.cos (Λ 0 * x 0)| * |x 0| * s)
        = |Λ 0| * (|Λ 1| * |Real.cos (Λ 0 * x 0)| * (|x 0| * s)) := by ring
      _ ≤ ‖Λ‖ * (‖Λ‖ * 1 * 1) := mul_le_mul h0 hB (by positivity) (norm_nonneg _)
      _ = ‖Λ‖ ^ 2 := by ring
  have hterm2 : |Λ 1 * (Real.sin (Λ 0 * x 0) * s)| ≤ ‖Λ‖ := by
    rw [abs_mul, abs_mul, abs_of_pos hs.1]
    calc |Λ 1| * (|Real.sin (Λ 0 * x 0)| * s)
        ≤ ‖Λ‖ * (1 * 1) :=
          mul_le_mul h1 (mul_le_mul (Real.abs_sin_le_one _) hs.2.1 hs.1.le zero_le_one)
            (by positivity) (norm_nonneg _)
      _ = ‖Λ‖ := by ring
  have hsum_sq : (Λ 0) ^ 2 + (Λ 1) ^ 2 = ‖Λ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hlb1 : -(‖Λ‖ ^ 2) ≤ Λ 0 * (Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s) := (abs_le.mp hterm1).1
  have hlb2 : -‖Λ‖ ≤ Λ 1 * (Real.sin (Λ 0 * x 0) * s) := (abs_le.mp hterm2).1
  have hpow2 : ‖Λ‖ ^ 2 ≤ ‖Λ‖ ^ 4 := pow_le_pow_right₀ hΛ (by omega)
  have hpow1 : ‖Λ‖ ≤ ‖Λ‖ ^ 4 := by simpa using pow_le_pow_right₀ hΛ (by omega : 1 ≤ 4)
  change 0 ≤ (Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s + 4 * ‖Λ‖ ^ 2 * Λ 0) * Λ 0 +
    (Real.sin (Λ 0 * x 0) * s + 4 * ‖Λ‖ ^ 2 * Λ 1) * Λ 1
  have hid : (Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s + 4 * ‖Λ‖ ^ 2 * Λ 0) * Λ 0 +
      (Real.sin (Λ 0 * x 0) * s + 4 * ‖Λ‖ ^ 2 * Λ 1) * Λ 1 =
      Λ 0 * (Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s) + Λ 1 * (Real.sin (Λ 0 * x 0) * s) +
        4 * ‖Λ‖ ^ 2 * ((Λ 0) ^ 2 + (Λ 1) ^ 2) := by ring
  have h4 : 4 * ‖Λ‖ ^ 2 * ‖Λ‖ ^ 2 = 4 * ‖Λ‖ ^ 4 := by ring
  rw [hid, hsum_sq]
  linarith

/-- `erratum3Aug` is an adequate augmentation for `innerError`, `erratum3Net.eval`, and
`erratum3Target`. -/
theorem erratum3Aug_isAdequateAugmentation :
    IsAdequateAugmentation innerError erratum3Net.eval erratum3Target erratum3Aug := by
  rw [isAdequateAugmentation_iff]
  have hfun : erratum3Aug = fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 4 := funext erratum3Aug_def
  refine ⟨hfun ▸ fun Λ ↦ (hasGradientAt_norm_pow_four Λ).differentiableAt,
    fun r hr ↦ hfun ▸ lipschitz_grad_norm_pow_four hr, fun _ _ ↦ ?_⟩
  exact ⟨1, one_pos, fun x Λ _ hΛ ↦ erratum3Obj_radialCoercive_univ x Λ hΛ⟩

/-- `erratum3Aug` is an adequate augmentation for `erratum3DigraphNet.eval`. -/
theorem erratum3Aug_isAdequateAugmentation_digraph :
    IsAdequateAugmentation innerError erratum3DigraphNet.eval erratum3Target erratum3Aug := by
  have heval : erratum3DigraphNet.eval = erratum3Net.eval := funext₂ erratum3DigraphNet_eval
  rw [heval]
  exact erratum3Aug_isAdequateAugmentation

/-- `erratum3Obj` is uniformly bounded on `ball 0 r × ℝ^1` for every `r > 0`. -/
theorem erratum3Obj_bounded_on_ball_univ {r : ℝ} (hr : 0 < r) :
    ∃ B > 0, ∀ Λ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      ∀ x : EuclideanSpace ℝ (Fin 1), |erratum3Obj Λ x| ≤ B := by
  refine ⟨r + r ^ 4 + 1, by positivity, fun Λ hΛ x ↦ ?_⟩
  rw [mem_ball_zero_iff] at hΛ
  have hs := erratum3Target_scalar_bounds x
  have hval : erratum3Obj Λ x =
      Λ 1 * Real.sin (Λ 0 * x 0) * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) + ‖Λ‖ ^ 4 := by
    rw [erratum3Obj_def, innerError_fin_one, erratum3Net_def, FeedForwardNetwork.constAct_def,
      FeedForwardNetwork.singleWidth_eval_one, erratum3Act_def, erratum3Target_apply,
      erratum3Aug_def]
  rw [hval]
  have hA : |Λ 1| * |Real.sin (Λ 0 * x 0)| ≤ r * 1 :=
    mul_le_mul ((abs_coord_le_norm Λ 1).trans hΛ.le) (Real.abs_sin_le_one _) (abs_nonneg _) hr.le
  have hB : |Λ 1| * |Real.sin (Λ 0 * x 0)| * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) ≤ r * 1 * 1 :=
    mul_le_mul hA hs.2.1 hs.1.le (by positivity)
  have hC : ‖Λ‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hΛ.le 4
  calc |Λ 1 * Real.sin (Λ 0 * x 0) * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) + ‖Λ‖ ^ 4|
      ≤ |Λ 1 * Real.sin (Λ 0 * x 0) * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))| + |‖Λ‖ ^ 4| :=
        abs_add_le _ _
    _ = |Λ 1| * |Real.sin (Λ 0 * x 0)| * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) + ‖Λ‖ ^ 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hs.1, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    _ ≤ r + r ^ 4 + 1 := by linarith

/-- `‖gradient (erratum3Obj · x) Λ‖` is uniformly bounded on `ball 0 r × ℝ^1` for every `r > 0`. -/
theorem erratum3Obj_grad_bounded_on_ball_univ {r : ℝ} (hr : 0 < r) :
    ∃ B > 0, ∀ Λ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      ∀ x : EuclideanSpace ℝ (Fin 1), ‖gradient (fun w ↦ erratum3Obj w x) Λ‖ ≤ B := by
  refine ⟨r + 1 + 8 * r ^ 3, by positivity, fun Λ hΛ x ↦ ?_⟩
  rw [mem_ball_zero_iff] at hΛ
  have hs := erratum3Target_scalar_bounds x
  rw [(erratum3Obj_hasGradientAt Λ x).gradient]
  have h0 : |Λ 0| ≤ r := (abs_coord_le_norm Λ 0).trans hΛ.le
  have h1 : |Λ 1| ≤ r := (abs_coord_le_norm Λ 1).trans hΛ.le
  have hΛ2 : ‖Λ‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΛ.le 2
  let s : ℝ := (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))
  have hc0 : |Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s + 4 * ‖Λ‖ ^ 2 * Λ 0| ≤ r + 4 * r ^ 3 := by
    have hA : |Λ 1| * |Real.cos (Λ 0 * x 0)| * (|x 0| * s) ≤ r * 1 * 1 :=
      mul_le_mul (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) hr.le) hs.2.2
        (by positivity) (by positivity)
    have hB : 4 * ‖Λ‖ ^ 2 * |Λ 0| ≤ 4 * r ^ 2 * r :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΛ2 (by norm_num)) h0 (abs_nonneg _) (by positivity)
    calc |Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s + 4 * ‖Λ‖ ^ 2 * Λ 0|
        ≤ |Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s| + |4 * ‖Λ‖ ^ 2 * Λ 0| := abs_add_le _ _
      _ = |Λ 1| * |Real.cos (Λ 0 * x 0)| * (|x 0| * s) + 4 * ‖Λ‖ ^ 2 * |Λ 0| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs.1, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg ‖Λ‖)]
          ring
      _ ≤ r + 4 * r ^ 3 := by linarith
  have hc1 : |Real.sin (Λ 0 * x 0) * s + 4 * ‖Λ‖ ^ 2 * Λ 1| ≤ 1 + 4 * r ^ 3 := by
    have hA : |Real.sin (Λ 0 * x 0)| * s ≤ 1 * 1 :=
      mul_le_mul (Real.abs_sin_le_one _) hs.2.1 hs.1.le zero_le_one
    have hB : 4 * ‖Λ‖ ^ 2 * |Λ 1| ≤ 4 * r ^ 2 * r :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΛ2 (by norm_num)) h1 (abs_nonneg _) (by positivity)
    calc |Real.sin (Λ 0 * x 0) * s + 4 * ‖Λ‖ ^ 2 * Λ 1|
        ≤ |Real.sin (Λ 0 * x 0) * s| + |4 * ‖Λ‖ ^ 2 * Λ 1| := abs_add_le _ _
      _ = |Real.sin (Λ 0 * x 0)| * s + 4 * ‖Λ‖ ^ 2 * |Λ 1| := by
          rw [abs_mul, abs_of_pos hs.1, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg ‖Λ‖)]
      _ ≤ 1 + 4 * r ^ 3 := by linarith
  have hB0 : (0 : ℝ) ≤ r + 1 + 8 * r ^ 3 := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hB0, norm_sq_vec2]
  have hsq0 : (Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s + 4 * ‖Λ‖ ^ 2 * Λ 0) ^ 2 ≤
      (r + 4 * r ^ 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc0 2
  have hsq1 : (Real.sin (Λ 0 * x 0) * s + 4 * ‖Λ‖ ^ 2 * Λ 1) ^ 2 ≤
      (1 + 4 * r ^ 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
  nlinarith [show 0 ≤ r + 4 * r ^ 3 by positivity, show 0 ≤ 1 + 4 * r ^ 3 by positivity]

/-- Failure of uniform gradient Lipschitzness (`IsUniformGradLipschitzOn`) at `ρ = ∞` for
`erratum3Obj` across every weight radius `r > 0`. -/
theorem not_isUniformGradLipschitzOn_erratum3Obj {r : ℝ} (hr : 0 < r) :
    ¬ IsUniformGradLipschitzOn erratum3Obj r Set.univ := by
  rw [isUniformGradLipschitzOn_iff]
  rintro ⟨M, hM, hLip⟩
  let c : ℝ := r / 2
  let h : ℝ := min 1 (min (r / 4) (min (1 / (16 * r)) (r / (8 * M))))
  have hh_pos : 0 < h :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhr4 : h ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hh16 : h ≤ 1 / (16 * r) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhM : h ≤ r / (8 * M) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let Λ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c]
  let Λ' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![h, c]
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ Real.pi / h
  have hΛ_ball : Λ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sq_vec2]
    nlinarith [show c = r / 2 from rfl]
  have hΛ'_norm_sq : ‖Λ'‖ ^ 2 = h ^ 2 + c ^ 2 := norm_sq_vec2 h c
  have hΛ'_ball : Λ' ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, hΛ'_norm_sq]
    have h1 : h ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left₀ hh_pos.le hhr4 2
    nlinarith [show c = r / 2 from rfl]
  have hdiff_norm : ‖Λ - Λ'‖ = h := by
    have hsub : Λ - Λ' = WithLp.toLp 2 ![-h, 0] := by ext i; fin_cases i <;> simp [Λ, Λ']
    rw [← sq_eq_sq₀ (norm_nonneg _) hh_pos.le, hsub, norm_sq_vec2]
    ring
  have hbound := hLip Λ Λ' x (Set.mem_univ x) hΛ_ball hΛ'_ball
  rw [hdiff_norm] at hbound
  have hx0_ge : 1 ≤ Real.pi / h := by rw [le_div_iff₀ hh_pos]; linarith [Real.pi_gt_three]
  have hxs_gt : (1 / 2 : ℝ) < (Real.pi / h) * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
    have hxnorm_sq : ‖x‖ ^ 2 = (Real.pi / h) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      lt_div_iff₀ (Real.sqrt_pos.mpr hpos)]
    have hpos_x : 0 < 2 * (Real.pi / h) := by linarith
    have hsqrt_lt : √(‖x‖ ^ 2 + 1) < 2 * (Real.pi / h) := by
      rw [← Real.sqrt_sq hpos_x.le]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [hxnorm_sq]; nlinarith)
    linarith
  have hcoord :
      |gradient (fun w ↦ erratum3Obj w x) Λ 0 - gradient (fun w ↦ erratum3Obj w x) Λ' 0| ≤
        M * h := by
    refine le_trans ?_ hbound
    simpa only [PiLp.sub_apply] using
      abs_coord_le_norm (gradient (fun w ↦ erratum3Obj w x) Λ -
        gradient (fun w ↦ erratum3Obj w x) Λ') 0
  rw [(erratum3Obj_hasGradientAt Λ x).gradient, (erratum3Obj_hasGradientAt Λ' x).gradient] at hcoord
  let s : ℝ := (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))
  have hc0_Λ : (WithLp.toLp 2 ![Λ 1 * Real.cos (Λ 0 * x 0) * x 0 * s + 4 * ‖Λ‖ ^ 2 * Λ 0,
      Real.sin (Λ 0 * x 0) * s + 4 * ‖Λ‖ ^ 2 * Λ 1] : EuclideanSpace ℝ (Fin 2)) 0 =
      c * (Real.pi / h) * s := by
    change c * Real.cos (0 * (Real.pi / h)) * (Real.pi / h) * s + 4 * ‖Λ‖ ^ 2 * 0 = _; simp
  have hc0_Λ' : (WithLp.toLp 2 ![Λ' 1 * Real.cos (Λ' 0 * x 0) * x 0 * s + 4 * ‖Λ'‖ ^ 2 * Λ' 0,
      Real.sin (Λ' 0 * x 0) * s + 4 * ‖Λ'‖ ^ 2 * Λ' 1] : EuclideanSpace ℝ (Fin 2)) 0 =
      -(c * (Real.pi / h) * s) + 4 * (h ^ 2 + c ^ 2) * h := by
    change c * Real.cos (h * (Real.pi / h)) * (Real.pi / h) * s + 4 * ‖Λ'‖ ^ 2 * h = _
    rw [mul_div_cancel₀ Real.pi hh_pos.ne', Real.cos_pi, hΛ'_norm_sq]; ring
  rw [hc0_Λ, hc0_Λ'] at hcoord
  have hterm_big : r / 2 < 2 * (c * (Real.pi / h) * s) := by
    have hmul := mul_lt_mul_of_pos_left hxs_gt (by positivity : 0 < 2 * c)
    dsimp [c] at hmul ⊢; linarith
  have hsmall : 4 * (h ^ 2 + c ^ 2) * h ≤ r / 4 := by
    have hnorm_lt : h ^ 2 + c ^ 2 ≤ r ^ 2 := by
      have h1 : h ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left₀ hh_pos.le hhr4 2
      nlinarith [show c = r / 2 from rfl]
    calc 4 * (h ^ 2 + c ^ 2) * h
        ≤ 4 * r ^ 2 * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_lt (by norm_num)) hh_pos.le
      _ ≤ 4 * r ^ 2 * (1 / (16 * r)) := mul_le_mul_of_nonneg_left hh16 (by positivity)
      _ = r / 4 := by field_simp; ring
  have hMh_lt : M * h ≤ r / 8 := by
    calc M * h ≤ M * (r / (8 * M)) := mul_le_mul_of_nonneg_left hhM hM.le
      _ = r / 8 := by field_simp
  have hle_abs := le_abs_self (c * (Real.pi / h) * s -
    (-(c * (Real.pi / h) * s) + 4 * (h ^ 2 + c ^ 2) * h))
  linarith

/-- Failure of uniform gradient Lipschitzness (`IsUniformGradLipschitzOn`) at `ρ = ∞` for
`erratum3DigraphObj` across every weight radius `r > 0`. -/
theorem not_isUniformGradLipschitzOn_erratum3DigraphObj {r : ℝ} (hr : 0 < r) :
    ¬ IsUniformGradLipschitzOn erratum3DigraphObj r Set.univ := by
  have heq : erratum3DigraphObj = erratum3Obj := funext₂ erratum3DigraphObj_eq_erratum3Obj
  rw [heq]
  exact not_isUniformGradLipschitzOn_erratum3Obj hr

end Papers.arxiv_2104_00539
