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

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples to One-Sided Error-Gradient Bounds

Counterexamples on canonical `FeedForwardNetwork` and `AcyclicNetwork` carriers showing that the
one-sided uniform `C^1`-boundedness hypothesis (`σ(t) ≤ M` and `σ'(t) ≤ M` without absolute values)
in `` and `` of Hao Wu, *A Stochastic Gradient
Descent Theorem and the Back-Propagation Algorithm* (`main.tex`,
`arXiv:2104.00539v1`), does not suffice for a polynomial bound on the weight gradient of squared
Euclidean error `E(z, y) = ‖z - y‖ ^ 2`.

With activation `σ(t) = -exp t` (`σ(t) ≤ 1` and `σ'(t) ≤ 1` for all `t ∈ ℝ`) and target `g ≡ 0` on
a `1`-hidden-layer single-width feed-forward network (equivalently, a `3`-vertex directed chain
network of graph height `2`), evaluating at `x = (1)` and `Λ_R = (R, 1)` produces
`‖∇_Λ E(F(x, ·), g(x))(Λ_R)‖ ^ 2 = 8 * exp (2 * R) ^ 2`, which exceeds `Θ * (‖Λ_R‖ ^ 2 + 1)`
for every `Θ > 0` at sufficiently large `R`.

## Main declarations

- `Papers.arxiv_2104_00539.erratum1Act`, `erratum1Act_def`, `erratum1Net`,
  `erratum1DigraphNet`, `erratum1Target`: counterexample activation `t ↦ -exp t`, `1`-hidden-layer
  feed-forward network, equivalent height-`2` acyclic chain network, and zero target map.
- `Papers.arxiv_2104_00539.erratum1Act_isOneSidedC1Bounded`,
  `erratum1Net_isOneSidedC1Bounded`, `erratum1DigraphNet_isOneSidedC1Bounded`,
  `erratum1Target_isLocallyBounded`: verification of the stated one-sided `C^1` and local
  boundedness hypotheses, contrasted with `not_isTwoSidedC1Bounded_erratum1Act`,
  `not_isTwoSidedC1Bounded_erratum1Net`, and `not_isTwoSidedC1Bounded_erratum1DigraphNet`.
- `Papers.arxiv_2104_00539.erratum1_counterexample_pointwise`: for every `Θ : ℝ`, existence of
  `x` with `‖x‖ ≤ 1` and weight vector `Λ` such that
  `Θ * (‖Λ‖ ^ 2 + 1) < ‖∇_Λ squaredError (erratum1Net.eval x ·) (erratum1Target x) Λ‖`.
- `Papers.arxiv_2104_00539.not_lemmaErrorBound_of_oneSided`: refutation of the literal
  one-sided statement of `` on `FeedForwardNetwork 1 (fun _ ↦ 1)`.
- `Papers.arxiv_2104_00539.not_lemmaErrorBoundG_of_oneSided`: refutation of the literal
  one-sided statement of `` on `AcyclicNetwork (Fin 3) 1 1 2` with
  exponent `erratum1DigraphNet.height`.

## Source correspondence

- `` (`main.tex`, L395–402, one-sided condition at L398):
  `erratum1Net_isOneSidedC1Bounded`, `erratum1_counterexample_pointwise`,
  `not_lemmaErrorBound_of_oneSided`.
- `` (`main.tex`, L668–675, one-sided condition at L671):
  `erratum1DigraphNet_isOneSidedC1Bounded`, `not_lemmaErrorBoundG_of_oneSided`.

## Formalization notes

In `main.tex` lines 398 and 671 (`arXiv:2104.00539v1`), uniform `C^1`-boundedness of the hidden
activations is written without absolute values (`σ(t) ≤ M` and `σ'(t) ≤ M`), whereas the inductive
estimates in lines 429–465 and 695–705 require two-sided bounds `|σ(t)| ≤ M` and `|σ'(t)| ≤ M`. The
repaired polynomial bounds under `IsTwoSidedC1Bounded` are proved in `FeedForwardAdequate.lean` and
`AcyclicAdequate.lean`; see `Papers/arxiv_2104_00539/README.md` (`## Formalization Notes`).
-/

public section

open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2104_00539

/-! ### Euclidean vector and exponential helpers -/

private lemma norm_vec1 (a : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma norm_sq_vec2 (a b : ℝ) :
    ‖(WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b) :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma hasGradientAt_of_hasFDerivAt_fin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Λ : EuclideanSpace ℝ (Fin n)} {c : Fin n → ℝ}
    (hf : HasFDerivAt f (∑ i : Fin n, c i • EuclideanSpace.proj (𝕜 := ℝ) i) Λ) :
    HasGradientAt f (WithLp.toLp 2 c) Λ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext u
  simp [PiLp.inner_apply, mul_comm]

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_self n)
  exact (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum

/-! ### Counterexample network and target definitions -/

/-- Smooth scalar activation `σ(t) = -exp t`, bounded above (`σ(t) ≤ 1`, `σ'(t) ≤ 1`) but unbounded
below as `t → +∞`. -/
noncomputable def erratum1Act (t : ℝ) : ℝ := -Real.exp t

/-- Definitional unfolding of `erratum1Act`. -/
theorem erratum1Act_def (t : ℝ) : erratum1Act t = -Real.exp t := by rfl

/-- Derivative of `erratum1Act` at `t` equals `-exp t`. -/
theorem hasDerivAt_erratum1Act (t : ℝ) : HasDerivAt erratum1Act (-Real.exp t) t := by
  have h : erratum1Act = fun s : ℝ ↦ -Real.exp s := funext erratum1Act_def
  rw [h]
  exact (Real.hasDerivAt_exp t).neg

@[simp]
theorem deriv_erratum1Act (t : ℝ) : deriv erratum1Act t = -Real.exp t :=
  (hasDerivAt_erratum1Act t).deriv

/-- `1`-hidden-layer single-width feed-forward network with hidden activation `erratum1Act`. -/
noncomputable def erratum1Net : FeedForwardNetwork 1 (fun _ ↦ 1) :=
  FeedForwardNetwork.constAct 1 erratum1Act

/-- Definitional unfolding of `erratum1Net`. -/
theorem erratum1Net_def : erratum1Net = FeedForwardNetwork.constAct 1 erratum1Act := by rfl

@[simp]
theorem erratum1Net_eval_apply (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin 2)) :
    erratum1Net.eval x Λ 0 = Λ 1 * erratum1Act (Λ 0 * x 0) := by
  rw [erratum1Net_def, FeedForwardNetwork.constAct_def, FeedForwardNetwork.singleWidth_eval_one]

/-- `3`-vertex directed chain realization of `erratum1Net` as an acyclic network of height `2`. -/
noncomputable def erratum1DigraphNet : AcyclicNetwork (Fin 3) 1 1 2 :=
  AcyclicNetwork.ofChain 1 fun _ ↦ erratum1Act

/-- Definitional unfolding of `erratum1DigraphNet`. -/
theorem erratum1DigraphNet_def :
    erratum1DigraphNet = AcyclicNetwork.ofChain 1 fun _ ↦ erratum1Act := by rfl

@[simp]
theorem erratum1DigraphNet_height : erratum1DigraphNet.height = 2 := by
  rw [erratum1DigraphNet_def, AcyclicNetwork.ofChain_height]

@[simp]
theorem erratum1DigraphNet_eval_eq (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin 2)) :
    erratum1DigraphNet.eval x Λ = erratum1Net.eval x Λ := by
  rw [erratum1DigraphNet_def, AcyclicNetwork.ofChain_eval_one, ← FeedForwardNetwork.constAct_def,
    ← erratum1Net_def]

/-- Constant zero target map `g(x) = 0` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratum1Target : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ 0

/-- Definitional unfolding of `erratum1Target`. -/
theorem erratum1Target_def : erratum1Target = fun _ ↦ 0 := by rfl

@[simp]
theorem erratum1Target_apply (x : EuclideanSpace ℝ (Fin 1)) : erratum1Target x = 0 := by rfl

/-! ### Verification of one-sided hypotheses and failure of two-sided bounds -/

/-- `erratum1Act` satisfies `IsOneSidedC1Bounded` with upper bound `M = 1`. -/
theorem erratum1Act_isOneSidedC1Bounded : IsOneSidedC1Bounded erratum1Act := by
  rw [isOneSidedC1Bounded_iff]
  refine ⟨fun t ↦ (hasDerivAt_erratum1Act t).differentiableAt, 1, one_pos, fun t ↦ ?_⟩
  have hexp : 0 ≤ Real.exp t := (Real.exp_pos t).le
  rw [erratum1Act_def, deriv_erratum1Act]
  exact ⟨by linarith, by linarith⟩

/-- `erratum1Net` satisfies `FeedForwardNetwork.IsOneSidedC1Bounded` (``,
L398). -/
theorem erratum1Net_isOneSidedC1Bounded : erratum1Net.IsOneSidedC1Bounded := by
  rw [FeedForwardNetwork.isOneSidedC1Bounded_iff]
  obtain ⟨hdiff, M, hM, hb⟩ := (isOneSidedC1Bounded_iff erratum1Act).mp
    erratum1Act_isOneSidedC1Bounded
  refine ⟨fun i j ↦ ?_, M, hM, fun i j t ↦ ?_⟩
  · rw [erratum1Net_def, FeedForwardNetwork.constAct_act]
    exact hdiff
  · rw [erratum1Net_def, FeedForwardNetwork.constAct_act]
    exact hb t

/-- `erratum1DigraphNet` satisfies `AcyclicNetwork.IsOneSidedC1Bounded`
(``, L671). -/
theorem erratum1DigraphNet_isOneSidedC1Bounded : erratum1DigraphNet.IsOneSidedC1Bounded := by
  rw [AcyclicNetwork.isOneSidedC1Bounded_iff]
  obtain ⟨hdiff, M, hM, hb⟩ := (isOneSidedC1Bounded_iff erratum1Act).mp
    erratum1Act_isOneSidedC1Bounded
  have hact_eq : ∀ v ∈ erratum1DigraphNet.hiddenVertices,
      erratum1DigraphNet.act v = erratum1Act := by
    intro v hv
    rw [erratum1DigraphNet_def] at hv ⊢
    have hv' := (AcyclicNetwork.ofChain_hiddenVertices 1 (fun _ ↦ erratum1Act) v).mp hv
    rw [AcyclicNetwork.ofChain_act, dite_eq_left_of_eq_true (eq_true hv')]
  exact ⟨fun v hv ↦ (hact_eq v hv) ▸ hdiff, M, hM, fun v hv t ↦ (hact_eq v hv) ▸ hb t⟩

/-- `erratum1Target` satisfies `IsLocallyBounded`. -/
theorem erratum1Target_isLocallyBounded : IsLocallyBounded erratum1Target := by
  rw [isLocallyBounded_iff]
  exact fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ by simp⟩

/-- `erratum1Act` violates `IsTwoSidedC1Bounded` because `|-exp t| = exp t` is unbounded. -/
theorem not_isTwoSidedC1Bounded_erratum1Act : ¬ IsTwoSidedC1Bounded erratum1Act := by
  rw [isTwoSidedC1Bounded_iff]
  rintro ⟨_, M, hM, hb⟩
  have hbound := (hb (Real.log (M + 1))).1
  rw [erratum1Act_def, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_log (by positivity)] at hbound
  linarith

/-- `erratum1Net` violates `FeedForwardNetwork.IsTwoSidedC1Bounded`. -/
theorem not_isTwoSidedC1Bounded_erratum1Net : ¬ erratum1Net.IsTwoSidedC1Bounded := by
  rw [FeedForwardNetwork.isTwoSidedC1Bounded_iff]
  rintro ⟨hdiff, M, hM, hb⟩
  apply not_isTwoSidedC1Bounded_erratum1Act
  rw [isTwoSidedC1Bounded_iff]
  refine ⟨?_, M, hM, fun t ↦ ?_⟩
  · have h0 := hdiff 0 0
    rwa [erratum1Net_def, FeedForwardNetwork.constAct_act] at h0
  · have h0 := hb 0 0 t
    rwa [erratum1Net_def, FeedForwardNetwork.constAct_act] at h0

/-- `erratum1DigraphNet` violates `AcyclicNetwork.IsTwoSidedC1Bounded`. -/
theorem not_isTwoSidedC1Bounded_erratum1DigraphNet : ¬ erratum1DigraphNet.IsTwoSidedC1Bounded := by
  rw [AcyclicNetwork.isTwoSidedC1Bounded_iff]
  rintro ⟨hdiff, M, hM, hb⟩
  apply not_isTwoSidedC1Bounded_erratum1Act
  rw [isTwoSidedC1Bounded_iff]
  have hv1 : (1 : Fin 3) ∈ erratum1DigraphNet.hiddenVertices := by
    rw [erratum1DigraphNet_def, AcyclicNetwork.ofChain_hiddenVertices]
    decide
  have hact1 : erratum1DigraphNet.act 1 = erratum1Act := by
    have h1 : 0 < (1 : Fin 3).1 ∧ (1 : Fin 3).1 ≤ 1 := by decide
    rw [erratum1DigraphNet_def, AcyclicNetwork.ofChain_act, dite_eq_left_of_eq_true (eq_true h1)]
  exact ⟨hact1 ▸ hdiff 1 hv1, M, hM, fun t ↦ hact1 ▸ hb 1 hv1 t⟩

/-! ### Exponential gradient growth and refutation of one-sided error bounds -/

private lemma erratum1_hasGradientAt (R : ℝ) :
    HasGradientAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        squaredError (erratum1Net.eval (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) w)
          (erratum1Target (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))))
      (WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then 2 * Real.exp (2 * R) else 2 * Real.exp (2 * R))
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then R else (1 : ℝ)) := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let Λ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then R else 1
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦
      squaredError (erratum1Net.eval x w) (erratum1Target x)) =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1 * (-Real.exp (w 0))) ^ 2 := by
    ext w
    have hx0 : x 0 = 1 := rfl
    rw [squaredError_fin_one, erratum1Net_eval_apply, erratum1Target_apply, PiLp.zero_apply,
      sub_zero, hx0, mul_one, erratum1Act_def]
  rw [hfun]
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) Λ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Λ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hexp := ((Real.hasDerivAt_exp (Λ 0)).comp_hasFDerivAt Λ hp0).neg
  have hprod := hp1.mul hexp
  have hsq : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1 * (-Real.exp (w 0))) ^ 2) _ Λ :=
    hprod.pow 2
  refine hasGradientAt_of_hasFDerivAt_fin (hsq.congr_fderiv ?_)
  rw [Fin.sum_univ_two]
  ext u
  have h2R : Real.exp (2 * R) = Real.exp R * Real.exp R := by rw [two_mul, Real.exp_add]
  simp only [Fin.isValue, Pi.mul_apply, one_ne_zero, ↓reduceIte, Pi.neg_apply,
    Function.comp_apply, mul_neg, one_mul, Nat.add_one_sub_one, pow_one, smul_neg, nsmul_eq_mul,
    Nat.cast_ofNat, one_smul, neg_smul, smul_add, neg_neg, add_apply, smul_apply,
    PiLp.proj_apply, smul_eq_mul, h2R, Λ]
  ring

/-- Squared norm of the weight gradient of `squaredError` at `x = (1)` and `Λ_R = (R, 1)` equals
`8 * exp (2 * R) ^ 2`. -/
theorem erratum1_grad_norm_sq_eq (R : ℝ) :
    ‖gradient
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          squaredError (erratum1Net.eval (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) w)
            (erratum1Target (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))))
        (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then R else (1 : ℝ))‖ ^ 2 =
      8 * Real.exp (2 * R) ^ 2 := by
  have hg := (erratum1_hasGradientAt R).gradient
  calc
    _ = ‖(WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then 2 * Real.exp (2 * R) else 2 * Real.exp (2 * R) :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2 := congrArg (fun v ↦ ‖v‖ ^ 2) hg
    _ = 8 * Real.exp (2 * R) ^ 2 := by rw [norm_sq_vec2]; ring

/-- Pointwise exponential-growth witness: for every `Θ : ℝ`, choosing `x = (1)` (`‖x‖ ≤ 1`) and
`Λ_R = (R, 1)` with `R = max 2 (Θ + 1)` yields
`Θ * (‖Λ_R‖ ^ 2 + 1) < ‖∇_Λ squaredError (erratum1Net.eval x ·) (erratum1Target x) Λ_R‖`. -/
theorem erratum1_counterexample_pointwise (Θ : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ 1 ∧
      ∃ Λ : EuclideanSpace ℝ (Fin 2),
        Θ * (‖Λ‖ ^ 2 + 1) <
          ‖gradient (fun w ↦ squaredError (erratum1Net.eval x w) (erratum1Target x)) Λ‖ := by
  let R : ℝ := max 2 (Θ + 1)
  have hR2 : 2 ≤ R := le_max_left 2 (Θ + 1)
  have hRΘ : Θ < R := lt_of_lt_of_le (lt_add_one Θ) (le_max_right 2 (Θ + 1))
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let Λ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then R else 1
  refine ⟨x, by simp [x, norm_vec1], Λ, ?_⟩
  have hnorm_sq : ‖gradient (fun w ↦ squaredError (erratum1Net.eval x w) (erratum1Target x)) Λ‖ ^ 2
      = 8 * Real.exp (2 * R) ^ 2 := erratum1_grad_norm_sq_eq R
  have hgrad_ge : 2 * Real.exp (2 * R) ≤
      ‖gradient (fun w ↦ squaredError (erratum1Net.eval x w) (erratum1Target x)) Λ‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), hnorm_sq]
    have hexp : 0 < Real.exp (2 * R) := Real.exp_pos _
    nlinarith
  have hexp_cub : (2 * R) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (2 * R) :=
    pow_div_factorial_le_exp (by linarith) 3
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac] at hexp_cub
  have hΛ_norm : ‖Λ‖ ^ 2 + 1 = R ^ 2 + 2 := by
    rw [norm_sq_vec2]
    ring
  rw [hΛ_norm]
  have hpoly : 2 * R ^ 3 ≤ 2 * Real.exp (2 * R) := by nlinarith
  have hcmp : Θ * (R ^ 2 + 2) < 2 * R ^ 3 := by
    by_cases hΘ0 : Θ ≤ 0
    · have h1 : Θ * (R ^ 2 + 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hΘ0 (by positivity)
      have h2 : 0 < 2 * R ^ 3 := by positivity
      linarith
    · push Not at hΘ0
      have hsq : R ^ 2 + 2 ≤ 2 * R ^ 2 := by nlinarith
      have hmul : Θ * (R ^ 2 + 2) ≤ Θ * (2 * R ^ 2) := mul_le_mul_of_nonneg_left hsq hΘ0.le
      have hstrict : Θ * (2 * R ^ 2) < R * (2 * R ^ 2) :=
        mul_lt_mul_of_pos_right hRΘ (by positivity)
      linarith
  linarith

/-- Refutation of the literal one-sided statement of `` (L395–402):
`erratum1Net` (`l = 1` hidden layer) satisfies `FeedForwardNetwork.IsOneSidedC1Bounded` and
`erratum1Target` satisfies `IsLocallyBounded`, yet no polynomial constant `Θ > 0` bounds
`‖∇_Λ squaredError (erratum1Net.eval x ·) (erratum1Target x) Λ‖` by `Θ * (‖Λ‖ ^ (1 + 1) + 1)` on
`‖x‖ ≤ ρ`. -/
theorem not_lemmaErrorBound_of_oneSided :
    erratum1Net.IsOneSidedC1Bounded ∧ IsLocallyBounded erratum1Target ∧
      ¬ ∀ ρ > 0, ∃ Θ > 0, ∀ (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin 2)),
        ‖x‖ ≤ ρ →
          ‖gradient (fun w ↦ squaredError (erratum1Net.eval x w) (erratum1Target x)) Λ‖ ≤
            Θ * (‖Λ‖ ^ (1 + 1) + 1) := by
  refine ⟨erratum1Net_isOneSidedC1Bounded, erratum1Target_isLocallyBounded, fun h ↦ ?_⟩
  obtain ⟨Θ, _, hbound⟩ := h 1 one_pos
  obtain ⟨x, hx, Λ, hlt⟩ := erratum1_counterexample_pointwise Θ
  exact lt_irrefl _ (hlt.trans_le (hbound x Λ hx))

/-- Refutation of the literal one-sided statement of `` (L668–675):
`erratum1DigraphNet` (`H(G) = 2`) satisfies `AcyclicNetwork.IsOneSidedC1Bounded` and
`erratum1Target` satisfies `IsLocallyBounded`, yet no polynomial constant `Θ > 0` bounds
`‖∇_Λ squaredError (erratum1DigraphNet.eval x ·) (erratum1Target x) Λ‖` by
`Θ * (‖Λ‖ ^ erratum1DigraphNet.height + 1)` on `‖x‖ ≤ ρ`. -/
theorem not_lemmaErrorBoundG_of_oneSided :
    erratum1DigraphNet.IsOneSidedC1Bounded ∧ IsLocallyBounded erratum1Target ∧
      ¬ ∀ ρ > 0, ∃ Θ > 0, ∀ (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin 2)),
        ‖x‖ ≤ ρ →
          ‖gradient (fun w ↦ squaredError (erratum1DigraphNet.eval x w) (erratum1Target x)) Λ‖ ≤
            Θ * (‖Λ‖ ^ erratum1DigraphNet.height + 1) := by
  refine ⟨erratum1DigraphNet_isOneSidedC1Bounded, erratum1Target_isLocallyBounded, fun h ↦ ?_⟩
  obtain ⟨Θ, _, hbound⟩ := h 1 one_pos
  obtain ⟨x, hx, Λ, hlt⟩ := erratum1_counterexample_pointwise Θ
  have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
      squaredError (erratum1DigraphNet.eval x w) (erratum1Target x)) =
      fun w : EuclideanSpace ℝ (Fin 2) ↦
        squaredError (erratum1Net.eval x w) (erratum1Target x) := by
    ext w
    rw [erratum1DigraphNet_eval_eq]
  have hle := hbound x Λ hx
  rw [heq, erratum1DigraphNet_height] at hle
  exact lt_irrefl _ (hlt.trans_le hle)

end Papers.arxiv_2104_00539
