module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2104_00539.NetworkDefs
public import Papers.arxiv_2104_00539.ErrorRegularityDefs
public import Papers.arxiv_2104_00539.AugmentationDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Counterexamples to Adequacy of Sample Augmentations Under One-Sided Activation Bounds

Counterexamples on canonical `FeedForwardNetwork` and `AcyclicNetwork` carriers showing that under
the literal one-sided uniform `C^1`-boundedness hypothesis (`σ(t) ≤ M` and `σ'(t) ≤ M`) inherited
from `` and ``, all three sample radial
augmentations `radialPowerAug`, `hingePowerAug`, and `expTaylorAug` of `` and
`` in Hao Wu, *A Stochastic Gradient Descent Theorem and the
Back-Propagation Algorithm* (`main.tex`, `arXiv:2104.00539v1`), fail
radial coercivity (``, ``).

## Main declarations

- `Papers.arxiv_2104_00539.erratum2Act`, `erratum2Act_def`, `erratum2Net`, `erratum2DigraphNet`,
  `erratum2Target`, `erratum2Weights`: activation `t ↦ -100 * exp t`, `2`-hidden-layer feed-forward
  network, height-`3` acyclic chain network, zero target map, and weight ray `Λ_R = (-2, -R, 1)`.
- `erratum2Act_isOneSidedC1Bounded`, `erratum2Net_isOneSidedC1Bounded`,
  `erratum2DigraphNet_isOneSidedC1Bounded`, `erratum2Target_isLocallyBounded`: verification of the
  stated one-sided `C^1` and local-boundedness hypotheses.
- `erratum2_radial_error_grad_eq`: exact radial inner product of the squared-error gradient.
- `not_radialCoercive_radialPowerAug`, `not_isAdequateAugmentation_radialPowerAug`,
  `not_isAdequateAugmentation_radialPowerAug_digraph`,
  `not_radialCoercive_hingePowerAug`, `not_isAdequateAugmentation_hingePowerAug`,
  `not_isAdequateAugmentation_hingePowerAug_digraph`,
  `not_radialCoercive_expTaylorAug`, `not_isAdequateAugmentation_expTaylorAug`,
  `not_isAdequateAugmentation_expTaylorAug_digraph`,
  `exists_oneSided_not_adequate_expTaylorAug`: radial-coercivity and adequacy refutations.

## Source correspondence

- `` (`main.tex`, L478–486): `not_isAdequateAugmentation_radialPowerAug`,
  `not_isAdequateAugmentation_hingePowerAug`, `not_isAdequateAugmentation_expTaylorAug`,
  `exists_oneSided_not_adequate_expTaylorAug`.
- `` (`main.tex`, L715–723):
  `not_isAdequateAugmentation_radialPowerAug_digraph`,
  `not_isAdequateAugmentation_hingePowerAug_digraph`,
  `not_isAdequateAugmentation_expTaylorAug_digraph`.

## Formalization notes

Because `` and `` (`main.tex`, L478–486 and L715–723,
`arXiv:2104.00539v1`) inherit the one-sided condition of `` and
``, radial coercivity fails for `σ(t) = -100 * exp t` along
`Λ_R = (-2, -R, 1)`. Repaired proofs under `IsTwoSidedC1Bounded` appear in
`FeedForwardAdequate.lean` and `AcyclicAdequate.lean`; see
`Papers/arxiv_2104_00539/README.md` (`## Formalization Notes`).
-/

public section

open scoped InnerProductSpace Gradient Topology

namespace Papers.arxiv_2104_00539

/-! ### Euclidean vector and exponential helpers -/

private noncomputable def unitInput : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)

private lemma norm_unitInput : ‖unitInput‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [unitInput]

private lemma norm_sq_vec3 (a b c : ℝ) :
    ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c) :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [Fin.ext_iff, add_assoc]

private lemma hasGradientAt_of_hasFDerivAt_fin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Λ : EuclideanSpace ℝ (Fin n)} {c : Fin n → ℝ}
    (hf : HasFDerivAt f (∑ i : Fin n, c i • EuclideanSpace.proj (𝕜 := ℝ) i) Λ) :
    HasGradientAt f (WithLp.toLp 2 c) Λ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hf.congr_fderiv (by ext u; simp [PiLp.inner_apply, mul_comm])

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x :=
  (Finset.single_le_sum (fun i _ ↦ by positivity)
    (Finset.mem_range.2 (Nat.lt_succ_self n))).trans (Real.sum_le_exp_of_nonneg hx (n + 1))

/-! ### Counterexample network, target, and weight-ray definitions -/

/-- Smooth scalar activation `σ(t) = -100 * exp t` satisfying `σ(t) ≤ 1` and `σ'(t) ≤ 1`. -/
noncomputable def erratum2Act (t : ℝ) : ℝ := -100 * Real.exp t

/-- Definitional unfolding of `erratum2Act`. -/
theorem erratum2Act_def (t : ℝ) : erratum2Act t = -100 * Real.exp t := by rfl

/-- Derivative of `erratum2Act` at `t` equals `-100 * exp t`. -/
theorem hasDerivAt_erratum2Act (t : ℝ) : HasDerivAt erratum2Act (-100 * Real.exp t) t := by
  have h : erratum2Act = fun s : ℝ ↦ -100 * Real.exp s := funext erratum2Act_def
  rw [h]; exact (Real.hasDerivAt_exp t).const_mul (-100 : ℝ)

@[simp] theorem deriv_erratum2Act (t : ℝ) : deriv erratum2Act t = -100 * Real.exp t :=
  (hasDerivAt_erratum2Act t).deriv

/-- `2`-hidden-layer single-width feed-forward network with activation `erratum2Act`. -/
noncomputable def erratum2Net : FeedForwardNetwork 2 (fun _ ↦ 1) :=
  FeedForwardNetwork.constAct 2 erratum2Act

/-- Definitional unfolding of `erratum2Net`. -/
theorem erratum2Net_def : erratum2Net = FeedForwardNetwork.constAct 2 erratum2Act := by rfl

@[simp]
theorem erratum2Net_eval_apply (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin 3)) :
    erratum2Net.eval x Λ 0 = Λ 2 * erratum2Act (Λ 1 * erratum2Act (Λ 0 * x 0)) := by
  rw [erratum2Net_def, FeedForwardNetwork.constAct_def, FeedForwardNetwork.singleWidth_eval_two]

/-- `4`-vertex directed chain realization of `erratum2Net` as an acyclic network of height `3`. -/
noncomputable def erratum2DigraphNet : AcyclicNetwork (Fin 4) 1 1 3 :=
  AcyclicNetwork.ofChain 2 fun _ ↦ erratum2Act

/-- Definitional unfolding of `erratum2DigraphNet`. -/
theorem erratum2DigraphNet_def :
    erratum2DigraphNet = AcyclicNetwork.ofChain 2 fun _ ↦ erratum2Act := by rfl

@[simp] theorem erratum2DigraphNet_height : erratum2DigraphNet.height = 3 := by
  rw [erratum2DigraphNet_def, AcyclicNetwork.ofChain_height]

@[simp]
theorem erratum2DigraphNet_eval_eq (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin 3)) :
    erratum2DigraphNet.eval x Λ = erratum2Net.eval x Λ := by
  rw [erratum2DigraphNet_def, AcyclicNetwork.ofChain_eval_two, ← FeedForwardNetwork.constAct_def,
    ← erratum2Net_def]

/-- Constant zero target map `g(x) = 0` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratum2Target : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ 0

/-- Definitional unfolding of `erratum2Target`. -/
theorem erratum2Target_def : erratum2Target = fun _ ↦ 0 := by rfl

@[simp] theorem erratum2Target_apply (x : EuclideanSpace ℝ (Fin 1)) : erratum2Target x = 0 := by rfl

/-- Weight ray `Λ_R = (-2, -R, 1) ∈ EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def erratum2Weights (R : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (-2 : ℝ) else if i = 1 then -R else 1

/-- Definitional unfolding of `erratum2Weights`. -/
theorem erratum2Weights_def (R : ℝ) :
    erratum2Weights R =
      WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (-2 : ℝ) else if i = 1 then -R else 1 := by
  rfl

@[simp] theorem erratum2Weights_apply_zero (R : ℝ) : erratum2Weights R 0 = -2 := by rfl
@[simp] theorem erratum2Weights_apply_one (R : ℝ) : erratum2Weights R 1 = -R := by rfl
@[simp] theorem erratum2Weights_apply_two (R : ℝ) : erratum2Weights R 2 = 1 := by rfl

@[simp] theorem norm_sq_erratum2Weights (R : ℝ) : ‖erratum2Weights R‖ ^ 2 = R ^ 2 + 5 := by
  rw [erratum2Weights_def, norm_sq_vec3]; ring

/-! ### Verification of one-sided and local-boundedness hypotheses -/

/-- `erratum2Act` satisfies `IsOneSidedC1Bounded` with upper bound `M = 1`. -/
theorem erratum2Act_isOneSidedC1Bounded : IsOneSidedC1Bounded erratum2Act := by
  rw [isOneSidedC1Bounded_iff]
  refine ⟨fun t ↦ (hasDerivAt_erratum2Act t).differentiableAt, 1, one_pos, fun t ↦ ?_⟩
  have hexp : 0 ≤ Real.exp t := (Real.exp_pos t).le
  rw [erratum2Act_def, deriv_erratum2Act]; exact ⟨by linarith, by linarith⟩

/-- `erratum2Net` satisfies `FeedForwardNetwork.IsOneSidedC1Bounded`. -/
theorem erratum2Net_isOneSidedC1Bounded : erratum2Net.IsOneSidedC1Bounded := by
  rw [FeedForwardNetwork.isOneSidedC1Bounded_iff]
  obtain ⟨hdiff, M, hM, hb⟩ := (isOneSidedC1Bounded_iff erratum2Act).mp
    erratum2Act_isOneSidedC1Bounded
  exact ⟨fun i j ↦ by rw [erratum2Net_def, FeedForwardNetwork.constAct_act]; exact hdiff,
    M, hM, fun i j t ↦ by rw [erratum2Net_def, FeedForwardNetwork.constAct_act]; exact hb t⟩

/-- `erratum2DigraphNet` satisfies `AcyclicNetwork.IsOneSidedC1Bounded`. -/
theorem erratum2DigraphNet_isOneSidedC1Bounded : erratum2DigraphNet.IsOneSidedC1Bounded := by
  rw [AcyclicNetwork.isOneSidedC1Bounded_iff]
  obtain ⟨hdiff, M, hM, hb⟩ := (isOneSidedC1Bounded_iff erratum2Act).mp
    erratum2Act_isOneSidedC1Bounded
  have hact_eq : ∀ v ∈ erratum2DigraphNet.hiddenVertices,
      erratum2DigraphNet.act v = erratum2Act := fun v hv ↦ by
    rw [erratum2DigraphNet_def] at hv ⊢
    have hv' := (AcyclicNetwork.ofChain_hiddenVertices 2 (fun _ ↦ erratum2Act) v).mp hv
    rw [AcyclicNetwork.ofChain_act, dite_eq_left_of_eq_true (eq_true hv')]
  exact ⟨fun v hv ↦ (hact_eq v hv) ▸ hdiff, M, hM, fun v hv t ↦ (hact_eq v hv) ▸ hb t⟩

/-- `erratum2Target` satisfies `IsLocallyBounded`. -/
theorem erratum2Target_isLocallyBounded : IsLocallyBounded erratum2Target := by
  rw [isLocallyBounded_iff]; exact fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ by simp⟩

/-! ### Radial inner product of the squared-error gradient along `erratum2Weights` -/

private noncomputable def erratum2ErrorGradVec (R : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let z1 : ℝ := -100 * Real.exp (100 * Real.exp (-2) * R)
  WithLp.toLp 2 fun i : Fin 3 ↦
    if i = 0 then 2 * z1 ^ 2 * (100 * Real.exp (-2) * R)
    else if i = 1 then 2 * z1 ^ 2 * (-100 * Real.exp (-2))
    else 2 * z1 ^ 2

private lemma erratum2_hasGradientAt_error (R : ℝ) :
    HasGradientAt
      (fun w : EuclideanSpace ℝ (Fin 3) ↦
        squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput))
      (erratum2ErrorGradVec R) (erratum2Weights R) := by
  let Λ : EuclideanSpace ℝ (Fin 3) := erratum2Weights R
  have hfun : (fun w : EuclideanSpace ℝ (Fin 3) ↦
      squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput)) =
      fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 2 * erratum2Act (w 1 * erratum2Act (w 0))) ^ 2 := by
    ext w
    have hx0 : unitInput 0 = 1 := rfl
    rw [squaredError_fin_one, erratum2Net_eval_apply, erratum2Target_apply, PiLp.zero_apply,
      sub_zero, hx0, mul_one]
  rw [hfun]
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) Λ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) Λ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hp2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) Λ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hact_deriv : ∀ t : ℝ, HasDerivAt erratum2Act (erratum2Act t) t := fun t ↦ by
    rw [erratum2Act_def]; exact hasDerivAt_erratum2Act t
  have hz2_deriv := (hact_deriv (Λ 0)).comp_hasFDerivAt Λ hp0
  have hz1_deriv := (hact_deriv (Λ 1 * erratum2Act (Λ 0))).comp_hasFDerivAt Λ (hp1.mul hz2_deriv)
  have hsq' : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 2 * erratum2Act (w 1 * erratum2Act (w 0))) ^ 2) _ Λ :=
    (hp2.mul hz1_deriv).pow 2
  dsimp only [erratum2ErrorGradVec]
  refine hasGradientAt_of_hasFDerivAt_fin (hsq'.congr_fderiv ?_)
  rw [Fin.sum_univ_three]
  ext u
  have hcomm : R * (100 * Real.exp (-2)) = 100 * Real.exp (-2) * R := mul_comm _ _
  simp only [Fin.isValue, Pi.mul_apply, erratum2Weights_apply_two, Function.comp_apply,
    erratum2Weights_apply_one, erratum2Weights_apply_zero, erratum2Act_def, neg_mul, mul_neg,
    neg_neg, one_mul, Nat.add_one_sub_one, pow_one, smul_neg, nsmul_eq_mul, Nat.cast_ofNat,
    neg_smul, smul_add, one_smul, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
    neg_apply, ↓reduceIte, even_two, Even.neg_pow, one_ne_zero, Fin.reduceEq, Λ]
  rw [hcomm]; ring

/-- Exact formula for the radial inner product of the squared-error weight gradient at `x = (1)`
and `Λ_R = erratum2Weights R`. -/
theorem erratum2_radial_error_grad_eq (R : ℝ) :
    ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) w)
            (erratum2Target (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))))
          (erratum2Weights R)⟫_ℝ =
      2 * (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 * (1 - 100 * Real.exp (-2) * R) := by
  change ⟪erratum2Weights R,
      gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
        squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput))
        (erratum2Weights R)⟫_ℝ = _
  rw [congrArg (inner ℝ (erratum2Weights R)) (erratum2_hasGradientAt_error R).gradient,
    erratum2ErrorGradVec, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [erratum2Weights_apply_zero, erratum2Weights_apply_one, erratum2Weights_apply_two,
    RCLike.inner_apply, conj_trivial]
  change 2 * (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 * (100 * Real.exp (-2) * R) * (-2) +
    2 * (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 * (-100 * Real.exp (-2)) * (-R) +
    2 * (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 * 1 = _
  ring

private lemma erratum2_radial_error_grad_upper (R : ℝ) (hR : 1 ≤ R) :
    ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput))
          (erratum2Weights R)⟫_ℝ ≤
      -200000 * R * Real.exp (22 * R) := by
  have heq : ⟪erratum2Weights R,
      gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
        squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput))
        (erratum2Weights R)⟫_ℝ =
      2 * (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 * (1 - 100 * Real.exp (-2) * R) :=
    erratum2_radial_error_grad_eq R
  rw [heq]
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 9 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have heneg2 : (1 : ℝ) / 9 < Real.exp (-2) := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (Real.exp_pos 2) he2
  have hlin : 1 - 100 * Real.exp (-2) * R ≤ -10 * R := by nlinarith
  have hexp_ge : Real.exp (22 * R) ≤ Real.exp (2 * (100 * Real.exp (-2) * R)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsq_ge : 10000 * Real.exp (22 * R) ≤ (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 := by
    have hsq : (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 =
        10000 * Real.exp (2 * (100 * Real.exp (-2) * R)) := by
      rw [mul_pow, neg_sq, two_mul, Real.exp_add]; ring
    rw [hsq]; nlinarith
  calc
    2 * (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 * (1 - 100 * Real.exp (-2) * R)
        ≤ 2 * (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 * (-10 * R) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (-20 * R) * (-100 * Real.exp (100 * Real.exp (-2) * R)) ^ 2 := by ring
    _ ≤ (-20 * R) * (10000 * Real.exp (22 * R)) :=
          mul_le_mul_of_nonpos_left hsq_ge (by linarith)
    _ = -200000 * R * Real.exp (22 * R) := by ring

private lemma erratum2Weights_ne_zero (R : ℝ) : erratum2Weights R ≠ 0 := fun h ↦ by
  have h0 : erratum2Weights R 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0; simp at h0

private lemma erratum2Weights_norm_bounds (R : ℝ) (hR : 1 ≤ R) :
    R ≤ ‖erratum2Weights R‖ ∧ ‖erratum2Weights R‖ ≤ 4 * R := by
  have hsq : ‖erratum2Weights R‖ ^ 2 = R ^ 2 + 5 := norm_sq_erratum2Weights R
  exact ⟨by rw [← sq_le_sq₀ (by linarith) (norm_nonneg _), hsq]; linarith,
    by rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), hsq]; nlinarith⟩

private lemma erratum2_add_grad_inner {α : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradα : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hα : HasGradientAt α gradα (erratum2Weights R)) :
    ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput) + α w)
          (erratum2Weights R)⟫_ℝ =
      ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput))
          (erratum2Weights R)⟫_ℝ +
      ⟪erratum2Weights R, gradα⟫_ℝ := by
  have hE := erratum2_hasGradientAt_error R
  have hsum : HasGradientAt
      (fun w : EuclideanSpace ℝ (Fin 3) ↦
        squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput) + α w)
      (erratum2ErrorGradVec R + gradα) (erratum2Weights R) := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hE.hasFDerivAt.add hα.hasFDerivAt
  rw [congrArg (inner ℝ (erratum2Weights R)) hsum.gradient, inner_add_right,
    congrArg (inner ℝ (erratum2Weights R)) hE.gradient]

private lemma erratum2_rpow_beat {δ t R : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hR1 : 1 ≤ R)
    (hRC : δ * t * 4 ^ Nat.ceil t * ((Nat.ceil t + 1).factorial : ℝ) + 1 ≤ R) :
    δ * t * ‖erratum2Weights R‖ ^ t < 200000 * R * Real.exp (22 * R) := by
  let n : ℕ := Nat.ceil t
  obtain ⟨_, hnorm_hi⟩ := erratum2Weights_norm_bounds R hR1
  have hα_le : δ * t * ‖erratum2Weights R‖ ^ t ≤ δ * t * (4 * R) ^ n := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hnorm_hi ht.le
    have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4 * R) (Nat.le_ceil t)
    rw [Real.rpow_natCast] at h2
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hexp_lb := pow_div_factorial_le_exp (by linarith : 0 ≤ 22 * R) (n + 1)
  have hpow_lb : R ^ (n + 1) ≤ (22 * R) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (n + 1)
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hstep1 : δ * t * (4 * R) ^ n * ((n + 1).factorial : ℝ) < R ^ (n + 1) := by
    have hC_lt : δ * t * 4 ^ n * ((n + 1).factorial : ℝ) < R := by dsimp [n]; linarith
    calc
      δ * t * (4 * R) ^ n * ((n + 1).factorial : ℝ)
          = (δ * t * 4 ^ n * ((n + 1).factorial : ℝ)) * R ^ n := by rw [mul_pow]; ring
      _ < R * R ^ n := mul_lt_mul_of_pos_right hC_lt (pow_pos (by linarith) n)
      _ = R ^ (n + 1) := by rw [pow_succ']
  have hstep2 := (lt_div_iff₀ hfac_pos).2 hstep1
  have hstep3 := (div_le_div_of_nonneg_right hpow_lb hfac_pos.le).trans hexp_lb
  have hstep4 := le_mul_of_one_le_left (Real.exp_pos (22 * R)).le (by linarith : 1 ≤ 200000 * R)
  linarith

private lemma erratum2_not_adequate_of_neg {α : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ ‖erratum2Weights R‖ ∧
      ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput) + α w)
          (erratum2Weights R)⟫_ℝ < 0) :
    ¬ IsAdequateAugmentation squaredError erratum2Net.eval erratum2Target α := by
  intro hadq
  obtain ⟨_, _, hcoerc⟩ := (isAdequateAugmentation_iff squaredError erratum2Net.eval
    erratum2Target α).mp hadq
  obtain ⟨R₀, _, hge⟩ := hcoerc 1 one_pos
  obtain ⟨R, hnorm, hneg⟩ := h R₀
  exact lt_irrefl _ (hneg.trans_le (hge unitInput (erratum2Weights R) norm_unitInput.le hnorm))

private lemma erratum2_not_adequate_digraph_of_neg {α : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ¬ IsAdequateAugmentation squaredError erratum2Net.eval erratum2Target α) :
    ¬ IsAdequateAugmentation squaredError erratum2DigraphNet.eval erratum2Target α := by
  intro hadq; apply h
  have heval : erratum2DigraphNet.eval = erratum2Net.eval := by
    ext x Λ i; rw [erratum2DigraphNet_eval_eq]
  simpa only [heval] using hadq

private lemma erratum2_rpow_coercive_fail {α : EuclideanSpace ℝ (Fin 3) → ℝ} {δ t r R₀ : ℝ}
    (hδ : 0 < δ) (ht : 4 < t)
    (hα : ∀ R : ℝ, 1 ≤ R → r + 1 ≤ R → ∃ gα : EuclideanSpace ℝ (Fin 3),
      HasGradientAt α gα (erratum2Weights R) ∧
        ⟪erratum2Weights R, gα⟫_ℝ ≤ δ * t * ‖erratum2Weights R‖ ^ t) :
    ∃ R : ℝ, R₀ ≤ ‖erratum2Weights R‖ ∧
      ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) w)
            (erratum2Target (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))) + α w)
          (erratum2Weights R)⟫_ℝ < 0 := by
  let C : ℝ := δ * t * 4 ^ Nat.ceil t * ((Nat.ceil t + 1).factorial : ℝ)
  let R : ℝ := max 1 (max (r + 1) (max R₀ (C + 1)))
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hRr : r + 1 ≤ R := le_trans (le_max_left (r + 1) _) (le_max_right 1 _)
  have hRR0 : R₀ ≤ R :=
    le_trans (le_max_left R₀ _) (le_trans (le_max_right (r + 1) _) (le_max_right 1 _))
  have hRC : C + 1 ≤ R :=
    le_trans (le_max_right R₀ _) (le_trans (le_max_right (r + 1) _) (le_max_right 1 _))
  obtain ⟨hnorm_lo, _⟩ := erratum2Weights_norm_bounds R hR1
  obtain ⟨gα, hgradα, hgα_le⟩ := hα R hR1 hRr
  have hsum_inner := erratum2_add_grad_inner hgradα
  have hE_le := erratum2_radial_error_grad_upper R hR1
  have hbeat := erratum2_rpow_beat hδ (by linarith) hR1 hRC
  exact ⟨R, hRR0.trans hnorm_lo, by
    change ⟪erratum2Weights R,
      gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
        squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput) + α w)
        (erratum2Weights R)⟫_ℝ < 0
    linarith⟩

/-! ### Refutations for `radialPowerAug`, `hingePowerAug`, and `expTaylorAug` -/

/-- Radial coercivity failure for `radialPowerAug δ t` on `erratum2Net` whenever `0 < δ` and
`4 < t`: for every `R₀ : ℝ`, there exists `R` with `R₀ ≤ ‖erratum2Weights R‖` at which the
augmented objective gradient has strictly negative radial inner product. -/
theorem not_radialCoercive_radialPowerAug {δ t R₀ : ℝ} (hδ : 0 < δ) (ht : 4 < t) :
    ∃ R : ℝ, R₀ ≤ ‖erratum2Weights R‖ ∧
      ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) w)
            (erratum2Target (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))) +
          radialPowerAug δ t w) (erratum2Weights R)⟫_ℝ < 0 := by
  refine erratum2_rpow_coercive_fail (r := 0) hδ ht fun R _ _ ↦ ?_
  have ht1 : 1 < t := by linarith
  have hg := hasGradientAt_radialPowerAug δ ht1 (erratum2Weights R)
  exact ⟨_, hg, by rw [← hg.gradient, inner_self_gradient_radialPowerAug δ ht1]⟩

/-- `radialPowerAug δ t` is not an adequate augmentation for `squaredError` on `erratum2Net`
(``, item 1) for any `0 < δ` and `4 < t`. -/
theorem not_isAdequateAugmentation_radialPowerAug {δ t : ℝ} (hδ : 0 < δ) (ht : 4 < t) :
    ¬ IsAdequateAugmentation squaredError erratum2Net.eval erratum2Target (radialPowerAug δ t) :=
  erratum2_not_adequate_of_neg fun _ ↦ not_radialCoercive_radialPowerAug hδ ht

/-- `radialPowerAug δ t` is not an adequate augmentation for `squaredError` on `erratum2DigraphNet`
(``, item 1) for any `0 < δ` and `4 < t`. -/
theorem not_isAdequateAugmentation_radialPowerAug_digraph {δ t : ℝ} (hδ : 0 < δ) (ht : 4 < t) :
    ¬ IsAdequateAugmentation squaredError erratum2DigraphNet.eval erratum2Target
      (radialPowerAug δ t) :=
  erratum2_not_adequate_digraph_of_neg (not_isAdequateAugmentation_radialPowerAug hδ ht)

/-- Radial coercivity failure for `hingePowerAug δ r t` on `erratum2Net` whenever `0 < δ`, `0 < r`,
and `4 < t`. -/
theorem not_radialCoercive_hingePowerAug {δ r t R₀ : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (ht : 4 < t) :
    ∃ R : ℝ, R₀ ≤ ‖erratum2Weights R‖ ∧
      ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) w)
            (erratum2Target (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))) +
          hingePowerAug δ r t w) (erratum2Weights R)⟫_ℝ < 0 := by
  refine erratum2_rpow_coercive_fail (r := r) hδ ht fun R hR1 hRr ↦ ?_
  obtain ⟨hnorm_lo, _⟩ := erratum2Weights_norm_bounds R hR1
  have ht1 : 1 < t := by linarith
  have hg := hasGradientAt_hingePowerAug δ hr ht1 (erratum2Weights R)
  refine ⟨_, hg, ?_⟩
  rw [← hg.gradient, inner_self_gradient_hingePowerAug δ hr ht1 (by linarith)]
  have hnorm_pos : 0 < ‖erratum2Weights R‖ := by linarith
  have hsub_le : (‖erratum2Weights R‖ - r) ^ (t - 1) ≤ ‖erratum2Weights R‖ ^ (t - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hrpow : ‖erratum2Weights R‖ ^ (t - 1) * ‖erratum2Weights R‖ = ‖erratum2Weights R‖ ^ t := by
    conv_rhs => rw [show t = (t - 1) + 1 by ring]
    rw [Real.rpow_add hnorm_pos, Real.rpow_one]
  calc
    δ * t * (‖erratum2Weights R‖ - r) ^ (t - 1) * ‖erratum2Weights R‖
        ≤ δ * t * ‖erratum2Weights R‖ ^ (t - 1) * ‖erratum2Weights R‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsub_le (by positivity)) hnorm_pos.le
    _ = δ * t * ‖erratum2Weights R‖ ^ t := by rw [mul_assoc, hrpow]

/-- `hingePowerAug δ r t` is not an adequate augmentation for `squaredError` on `erratum2Net`
(``, item 2) for any `0 < δ`, `0 < r`, and `4 < t`. -/
theorem not_isAdequateAugmentation_hingePowerAug {δ r t : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (ht : 4 < t) :
    ¬ IsAdequateAugmentation squaredError erratum2Net.eval erratum2Target
      (hingePowerAug δ r t) :=
  erratum2_not_adequate_of_neg fun _ ↦ not_radialCoercive_hingePowerAug hδ hr ht

/-- `hingePowerAug δ r t` is not an adequate augmentation for `squaredError` on
`erratum2DigraphNet` (``, item 2) for any `0 < δ`, `0 < r`, and `4 < t`. -/
theorem not_isAdequateAugmentation_hingePowerAug_digraph {δ r t : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (ht : 4 < t) :
    ¬ IsAdequateAugmentation squaredError erratum2DigraphNet.eval erratum2Target
      (hingePowerAug δ r t) :=
  erratum2_not_adequate_digraph_of_neg (not_isAdequateAugmentation_hingePowerAug hδ hr ht)

private lemma hasGradientAt_expTaylorAug_of_lt {r : ℝ} (q : ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx0 : x ≠ 0) (hrx : r < ‖x‖) :
    HasGradientAt (expTaylorAug r q)
      (((Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ)) / ‖x‖) • x)
      x := by
  let g : ℝ → ℝ := fun s ↦ Real.exp s - ∑ p ∈ Finset.range (q + 1), s ^ p / (p.factorial : ℝ)
  let g' : ℝ := Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ)
  have hev : expTaylorAug r q =ᶠ[𝓝 x] fun w ↦ g (‖w‖ - r) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hrx] with w hw
    exact expTaylorAug_of_le (le_of_lt hw)
  have hg := (hasDerivAt_exp_sub_sum (q + 1) (‖x‖ - r)).congr_deriv (by rfl : _ = g')
  have hshift := (hg.comp ‖x‖ ((hasDerivAt_id ‖x‖).sub_const r)).congr_deriv (mul_one g')
  have hnorm : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (TauCeti.hasFDerivAt_norm_of_ne hx0).congr_fderiv (by ext v; simp)
  have hcomp := (hshift.comp_hasGradientAt hnorm).congr_of_eventuallyEq hev
  have hgrad_eq : g' • (‖x‖⁻¹ • x) =
      ((Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ)) / ‖x‖) • x :=
    by simp [g', smul_smul, div_eq_mul_inv]
  rwa [hgrad_eq] at hcomp

/-- Radial coercivity failure for `expTaylorAug r q` on `erratum2Net` for every `r > 0` and every
polynomial truncation degree `q : ℕ`. -/
theorem not_radialCoercive_expTaylorAug {r R₀ : ℝ} (hr : 0 < r) (q : ℕ) :
    ∃ R : ℝ, R₀ ≤ ‖erratum2Weights R‖ ∧
      ⟪erratum2Weights R,
        gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
          squaredError (erratum2Net.eval (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) w)
            (erratum2Target (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))) +
          expTaylorAug r q w) (erratum2Weights R)⟫_ℝ < 0 := by
  let R : ℝ := max 1 (max (r + 1) R₀)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hRr : r + 1 ≤ R := le_trans (le_max_left (r + 1) _) (le_max_right 1 _)
  have hRR0 : R₀ ≤ R := le_trans (le_max_right (r + 1) _) (le_max_right 1 _)
  obtain ⟨hnorm_lo, hnorm_hi⟩ := erratum2Weights_norm_bounds R hR1
  have hne : erratum2Weights R ≠ 0 := erratum2Weights_ne_zero R
  have hgradα := hasGradientAt_expTaylorAug_of_lt q hne (by linarith : r < ‖erratum2Weights R‖)
  have hsum_inner := erratum2_add_grad_inner hgradα
  let φ' : ℝ := Real.exp (‖erratum2Weights R‖ - r) -
    ∑ p ∈ Finset.range q, (‖erratum2Weights R‖ - r) ^ p / (p.factorial : ℝ)
  have hinnerα : ⟪erratum2Weights R, ((φ' / ‖erratum2Weights R‖) • erratum2Weights R)⟫_ℝ =
      φ' * ‖erratum2Weights R‖ := by
    have hnorm0 : ‖erratum2Weights R‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  change _ = _ + ⟪erratum2Weights R, ((φ' / ‖erratum2Weights R‖) • erratum2Weights R)⟫_ℝ
    at hsum_inner
  rw [hinnerα] at hsum_inner
  have hE_le := erratum2_radial_error_grad_upper R hR1
  have hsub_nn : 0 ≤ ‖erratum2Weights R‖ - r := by linarith
  have hsum_nonneg : 0 ≤ ∑ p ∈ Finset.range q,
      (‖erratum2Weights R‖ - r) ^ p / (p.factorial : ℝ) :=
    Finset.sum_nonneg fun p _ ↦ by positivity
  have hφ'_le : φ' ≤ Real.exp ‖erratum2Weights R‖ := by
    have hexp_le := Real.exp_le_exp.2 (by linarith : ‖erratum2Weights R‖ - r ≤ ‖erratum2Weights R‖)
    dsimp [φ']; linarith
  have hα_le : φ' * ‖erratum2Weights R‖ ≤ 4 * R * Real.exp (22 * R) := by
    have hexp_le : Real.exp ‖erratum2Weights R‖ ≤ Real.exp (22 * R) :=
      Real.exp_le_exp.2 (by linarith)
    calc
      φ' * ‖erratum2Weights R‖ ≤ Real.exp ‖erratum2Weights R‖ * ‖erratum2Weights R‖ :=
        mul_le_mul_of_nonneg_right hφ'_le (norm_nonneg _)
      _ ≤ Real.exp (22 * R) * (4 * R) :=
        mul_le_mul hexp_le hnorm_hi (norm_nonneg _) (Real.exp_pos _).le
      _ = 4 * R * Real.exp (22 * R) := by ring
  have hbeat : 4 * R * Real.exp (22 * R) < 200000 * R * Real.exp (22 * R) := by
    nlinarith [Real.exp_pos (22 * R)]
  exact ⟨R, hRR0.trans hnorm_lo, by
    change ⟪erratum2Weights R,
      gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦
        squaredError (erratum2Net.eval unitInput w) (erratum2Target unitInput) +
          expTaylorAug r q w) (erratum2Weights R)⟫_ℝ < 0
    linarith⟩

/-- `expTaylorAug r q` is not an adequate augmentation for `squaredError` on `erratum2Net`
(``, item 3) for any `0 < r` and any `q : ℕ`. -/
theorem not_isAdequateAugmentation_expTaylorAug {r : ℝ} (hr : 0 < r) (q : ℕ) :
    ¬ IsAdequateAugmentation squaredError erratum2Net.eval erratum2Target (expTaylorAug r q) :=
  erratum2_not_adequate_of_neg fun _ ↦ not_radialCoercive_expTaylorAug hr q

/-- `expTaylorAug r q` is not an adequate augmentation for `squaredError` on `erratum2DigraphNet`
(``, item 3) for any `0 < r` and any `q : ℕ`. -/
theorem not_isAdequateAugmentation_expTaylorAug_digraph {r : ℝ} (hr : 0 < r) (q : ℕ) :
    ¬ IsAdequateAugmentation squaredError erratum2DigraphNet.eval erratum2Target
      (expTaylorAug r q) :=
  erratum2_not_adequate_digraph_of_neg (not_isAdequateAugmentation_expTaylorAug hr q)

/-- Existential refutation of item 3 of `` and ``
witnessing `q = 1 ≥ 1` under the one-sided `C^1` and local-boundedness assumptions. -/
theorem exists_oneSided_not_adequate_expTaylorAug {r : ℝ} (hr : 0 < r) :
    erratum2Net.IsOneSidedC1Bounded ∧ erratum2DigraphNet.IsOneSidedC1Bounded ∧
      IsLocallyBounded erratum2Target ∧
      ∃ q : ℕ, 1 ≤ q ∧
        ¬ IsAdequateAugmentation squaredError erratum2Net.eval erratum2Target
          (expTaylorAug r q) ∧
        ¬ IsAdequateAugmentation squaredError erratum2DigraphNet.eval erratum2Target
          (expTaylorAug r q) :=
  ⟨erratum2Net_isOneSidedC1Bounded, erratum2DigraphNet_isOneSidedC1Bounded,
    erratum2Target_isLocallyBounded, 1, le_rfl,
    not_isAdequateAugmentation_expTaylorAug hr 1,
    not_isAdequateAugmentation_expTaylorAug_digraph hr 1⟩

end Papers.arxiv_2104_00539
