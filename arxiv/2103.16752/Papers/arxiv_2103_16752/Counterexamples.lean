module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.ExtendedAdmmConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Formalization-Note Counterexamples (`arXiv:2103.16752`)

Provides machine-checked counterexamples for every literal statement discrepancy documented in
`Papers/arxiv_2103_16752/README.md` (`## Formalization Notes`). Concrete multi-block (`p = 2`)
joint non-vacuity witnesses are proved in `Papers/arxiv_2103_16752/NonVacuity.lean`.

## Main declarations

- `ceUnitVec`, `inner_euc1`: one-dimensional `EuclideanSpace ℝ (Fin 1)` unit-vector and
  scalar-inner-product helpers shared with `NonVacuity.lean`.
- `lemma1_nonconvex_theta_counterexample`: refutes existence in Lemma 1 when
  `\theta` is not assumed convex.
- `ceIter`, `ceIter_standing_hypotheses`: one-block `ADMM-LQP` trajectory with `g(y) = |y_0|` and
  `(\alpha, \tau) = (0, 3/2) \in \mathcal{K}` satisfying all standing hypotheses.
- `lemma7_k0_counterexample`, `theorem3_k0_counterexample`,
  `corollary31_contraction_k0_counterexample`, `corollary31_vi_k0_counterexample`: refute unguarded
  `k = 0` statements of Lemma 7, Theorem 3, and Corollary 3.1 on `ceIter`.
- `thm5CeIter`, `thm5CeIter_standing_hypotheses`, `theorem5_kappa0_counterexample`: exact-rational
  one-block `ADMM-LQP` trajectory satisfying all standing hypotheses and refuting Theorem 5 at
  `\kappa = 0, T = 1` (`0 < 1`).
- `eadmmCeIter`, `eadmmCeIter_standing_hypotheses`,
  `theorem8_missing_telescoping_counterexample`: refutes the literal statement of Theorem 8 at
  `k = 1` when the `\xi_4` telescoping `y`-step term is omitted.
- `lipschitz_value_not_grad_counterexample`: refutes under the literal
  prose typo `\|g(y) - g(\bar{y})\| \le L_g \|y - \bar{y}\|` instead of Lipschitz `\nabla g`.

## Source correspondence

- `main.tex` Sections 2, 3.2, 3.3, and 4.

## Formalization notes

- Backs the counterexamples documented in `Papers/arxiv_2103_16752/README.md`
  (`## Formalization Notes`).
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix

public section

/-- Standard unit basis vector `1` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def ceUnitVec : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

lemma ceUnitVec_apply (j : Fin 1) : ceUnitVec j = 1 := by rfl

lemma inner_euc1 (u v : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ u v = u 0 * v 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma norm_sq_euc1 (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc1]
  ring

lemma norm_euc1 (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ = |u 0| := by
  have hsq := norm_sq_euc1 u
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq_eq_abs] at h1

lemma mat1_toEuclideanLin_apply (M : Matrix (Fin 1) (Fin 1) ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    Matrix.toEuclideanLin M u j = M j 0 * u 0 := by
  fin_cases j
  change (M *ᵥ u.ofLp) 0 = M 0 0 * u.ofLp 0
  simp [Matrix.mulVec, dotProduct]

lemma opNorm_one_mat1_le :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) x = x := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    change ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x.ofLp) 0 = x.ofLp 0
    simp
  rw [h1, one_mul]

/-- Counterexample to existence in Lemma 1 without convexity of `\theta`:
for smooth nonconvex `\theta(v) = -v_0^2`, continuous monotone `q = 0`, `P = [1]`, `\mu = 1`,
and `\bar{z} = [1] \in \mathbb{R}_{++}^1`, no positive solution exists
(`README.md`, `## Formalization Notes`). -/
theorem lemma1_nonconvex_theta_counterexample :
    (∀ j : Fin 1, (0 : ℝ) < (fun _ : Fin 1 ↦ (1 : ℝ)) j) ∧
    ((0 : ℝ) < 1) ∧
    GameTheory.IsMonotoneOperatorOn (nonnegOrthant 1)
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) ∧
    ContinuousOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (nonnegOrthant 1) ∧
    ceUnitVec ∈ posOrthant 1 ∧
    ¬ ∃ z : EuclideanSpace ℝ (Fin 1), z ∈ posOrthant 1 ∧
      ∀ v ∈ nonnegOrthant 1,
        0 ≤ (-(v 0) ^ 2) - (-(z 0) ^ 2) +
          inner ℝ (v - z)
            ((0 : EuclideanSpace ℝ (Fin 1)) +
              Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)))
                (lqpGrad 1 ceUnitVec z)) := by
  refine ⟨fun _ ↦ zero_lt_one, zero_lt_one, ?_, continuousOn_const, fun _ ↦ zero_lt_one, ?_⟩
  · intro _ _ _ _
    simp
  · rintro ⟨z, hz, hvi⟩
    have hz0 : 0 < z 0 := hz 0
    let g0 : ℝ := lqpGrad 1 ceUnitVec z 0
    let v : EuclideanSpace ℝ (Fin 1) := (z 0 + |g0| + 1) • ceUnitVec
    have hv_nn : v ∈ nonnegOrthant 1 := by
      intro j
      fin_cases j
      simp only [v, PiLp.smul_apply, smul_eq_mul, ceUnitVec_apply, mul_one]
      linarith [abs_nonneg g0]
    have hv_vi := hvi v hv_nn
    have hdiag :
        Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)))
          (lqpGrad 1 ceUnitVec z) 0 = g0 := by
      change (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) *ᵥ (lqpGrad 1 ceUnitVec z).ofLp) 0 = g0
      simp [g0]
    rw [zero_add, inner_euc1] at hv_vi
    simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceUnitVec_apply, mul_one,
      hdiag] at hv_vi
    have hfac :
        -(z 0 + |g0| + 1) ^ 2 - -(z 0) ^ 2 + (z 0 + |g0| + 1 - z 0) * g0 =
        (|g0| + 1) * (g0 - |g0| - 2 * z 0 - 1) := by
      ring
    rw [hfac] at hv_vi
    have hpos1 : 0 < |g0| + 1 := by positivity
    have hneg2 : g0 - |g0| - 2 * z 0 - 1 < 0 := by linarith [le_abs_self g0]
    have hprod_neg : (|g0| + 1) * (g0 - |g0| - 2 * z 0 - 1) < 0 :=
      mul_neg_of_pos_of_neg hpos1 hneg2
    linarith

/-! ### Section 3 Counterexamples at `k = 0` (`\kappa = 0`) -/

/-- Scalar soft-thresholding shrinkage operator `\mathrm{prox}_{|\cdot|}(c)`. -/
noncomputable def ceShrink (c : ℝ) : ℝ :=
  if 1 < c then c - 1 else if c < -1 then c + 1 else 0

lemma ceShrink_vi (c t : ℝ) :
    0 ≤ |t| - |ceShrink c| + (t - ceShrink c) * (ceShrink c - c) := by
  dsimp only [ceShrink]
  split_ifs with h1 h2
  · rw [abs_of_pos (sub_pos.mpr h1 : 0 < c - 1)]
    have hring : |t| - (c - 1) + (t - (c - 1)) * (c - 1 - c) = |t| - t := by ring
    rw [hring]
    linarith [le_abs_self t]
  · rw [abs_of_neg (by linarith : c + 1 < 0)]
    have hring : |t| - -(c + 1) + (t - (c + 1)) * (c + 1 - c) = |t| + t := by ring
    rw [hring]
    linarith [neg_abs_le t]
  · rw [abs_zero, sub_zero, zero_sub]
    have hc_le : |c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : c * t ≤ |t| := by
      calc
        c * t ≤ |c * t| := le_abs_self _
        _ = |c| * |t| := abs_mul c t
        _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hc_le (abs_nonneg t)
        _ = |t| := one_mul _
    linarith

private noncomputable def ceStepX
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    { z : EuclideanSpace ℝ (Fin 1) // z ∈ posOrthant 1 ∧
      ∀ x ∈ nonnegOrthant 1,
        0 ≤ (0 : ℝ) - 0 +
          inner ℝ (x - z)
            (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
              (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
                (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z +
                  (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
                    else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
                  Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0) +
              (2 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) z) } := by
  let q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦
    -(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
      (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
        (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z +
          Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0)
  have hq_eq : ∀ z : EuclideanSpace ℝ (Fin 1), q z = z + (w.2.1 - w.2.2) := by
    intro z
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [q, Matrix.transpose_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, mat1_toEuclideanLin_apply,
      Matrix.one_apply_eq]
    ring
  have hq_mono : GameTheory.IsMonotoneOperatorOn (nonnegOrthant 1) q := by
    intro u _ v _
    rw [hq_eq u, hq_eq v, add_sub_add_right_eq_sub, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hq_cont : ContinuousOn q (nonnegOrthant 1) := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z + (w.2.1 - w.2.2)) :=
      continuous_id.add continuous_const
    exact (hc.congr fun z ↦ (hq_eq z).symm).continuousOn
  have hex := existsUnique_posOrthant_lqp_vi
    (p := fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ ↦ by norm_num)
    (μ := (1 / 2 : ℝ)) (by norm_num)
    hq_mono hq_cont
    (θ := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) (convexOn_const 0 convex_univ)
    hx
  let z := Classical.choose hex.exists
  have hz := Classical.choose_spec hex.exists
  refine ⟨z, hz.1, fun x hx_nn ↦ ?_⟩
  have hv := hz.2 x hx_nn
  have hdiag :
      Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)))
        (lqpGrad (1 / 2 : ℝ) (w.1 0) z) =
      (2 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) z := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    change (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) *ᵥ
      (lqpGrad (1 / 2 : ℝ) (w.1 0) z).ofLp) 0 = _
    simp
  have hsum0 : (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
      else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) = 0 := by
    simp
  rw [hsum0, add_zero]
  rwa [hdiag] at hv

private noncomputable def ceStepNext
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    VarW 1 1 1 (fun _ ↦ 1) × EuclideanSpace ℝ (Fin 1) :=
  let xNext : EuclideanSpace ℝ (Fin 1) := (ceStepX w hx).1
  let lamH : EuclideanSpace ℝ (Fin 1) :=
    w.2.2 - ((0 : ℝ) * 1) •
      (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ : Fin 1 ↦ xNext) +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0)
  let yNext : EuclideanSpace ℝ (Fin 1) := ceShrink (lamH 0 - xNext 0) • ceUnitVec
  let lamNext : EuclideanSpace ℝ (Fin 1) :=
    lamH - ((3 / 2 : ℝ) * 1) •
      (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ : Fin 1 ↦ xNext) +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) yNext - 0)
  ((fun _ ↦ xNext, yNext, lamNext), lamH)

private lemma ceStepNext_x_pos (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    (ceStepNext w hx).1.1 0 ∈ posOrthant 1 :=
  (ceStepX w hx).2.1

private lemma ceStepNext_x_vi (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1)
    (x : EuclideanSpace ℝ (Fin 1)) (hx_nn : x ∈ nonnegOrthant 1) :
    0 ≤ (0 : ℝ) - 0 +
      inner ℝ (x - (ceStepNext w hx).1.1 0)
        (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
          (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
            (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) ((ceStepNext w hx).1.1 0) +
              (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
                else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
              Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0) +
          (2 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) ((ceStepNext w hx).1.1 0)) :=
  (ceStepX w hx).2.2 x hx_nn

private lemma ceStepNext_y_vi (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1)
    (y : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ |y 0| - |(ceStepNext w hx).1.2.1 0| +
      inner ℝ (y - (ceStepNext w hx).1.2.1)
        (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ (ceStepNext w hx).2) +
          (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
            (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (ceStepNext w hx).1.1 +
              Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
                (ceStepNext w hx).1.2.1 - 0)) := by
  rw [inner_euc1]
  dsimp only [ceStepNext]
  let xN : ℝ := (ceStepX w hx).1 0
  let lH : ℝ := w.2.2 0
  have hlamH_eq :
      w.2.2 - ((0 : ℝ) * 1) •
        (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ : Fin 1 ↦ (ceStepX w hx).1) +
          Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0) = w.2.2 := by
    simp
  rw [hlamH_eq]
  have h1 : (ceShrink (w.2.2 0 - (ceStepX w hx).1 0) • ceUnitVec) 0 =
      ceShrink (lH - xN) := by
    simp [lH, xN, ceUnitVec_apply]
  have h2 :
      (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
        (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
          (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (fun _ : Fin 1 ↦ (ceStepX w hx).1) +
            Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (ceShrink (w.2.2 0 - (ceStepX w hx).1 0) • ceUnitVec) - 0)) 0 =
      ceShrink (lH - xN) - (lH - xN) := by
    simp only [lH, xN, sub_zero, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.transpose_one, one_smul, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, mat1_toEuclideanLin_apply, Matrix.one_apply_eq, one_mul,
      ceUnitVec_apply, mul_one]
    ring
  rw [PiLp.sub_apply, h1, h2]
  exact ceShrink_vi (lH - xN) (y 0)

private noncomputable def ceSeqRec :
    ∀ _k : ℕ, { p : VarW 1 1 1 (fun _ ↦ 1) × EuclideanSpace ℝ (Fin 1) //
      p.1.1 0 ∈ posOrthant 1 }
  | 0 => ⟨((fun _ ↦ ceUnitVec, -ceUnitVec, 0), 0), fun _ ↦ zero_lt_one⟩
  | 1 => ⟨((fun _ ↦ ceUnitVec, 0, -(3 / 2 : ℝ) • ceUnitVec), 0),
      fun _ ↦ zero_lt_one⟩
  | n + 2 =>
      let prev := ceSeqRec (n + 1)
      ⟨ceStepNext prev.1.1 prev.2, ceStepNext_x_pos prev.1.1 prev.2⟩

/-- Concrete `AdmmLqpIterates` trajectory for `p = 1`, `m_1 = n = d = 1`, `A_1 = [1]`, `B = [1]`,
`b = [0]`, `f_1(x) = 0`, `g(y) = |y_0|`, `\mathcal{Y} = \mathbb{R}`, `\mu = 1/2`, `\beta = 1`,
`\alpha = 0`, `\tau = 3/2`, `r_1 = 2`, initialized at `(x^0, y^0, \lambda^0) = (1, -1, 0)`. -/
noncomputable def ceIter :
    AdmmLqpIterates
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : EuclideanSpace ℝ (Fin 1))
      (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|)
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ : Fin 1 ↦ (2 : ℝ))
      (1 / 2 : ℝ) (1 : ℝ) (0 : ℝ) (3 / 2 : ℝ) where
  w k := (ceSeqRec k).1.1
  lamHalf k := (ceSeqRec (k + 1)).1.2
  x0_pos i := by
    fin_cases i
    exact (ceSeqRec 0).2
  x_succ_pos k i := by
    fin_cases i
    exact (ceSeqRec (k + 1)).2
  x_succ_vi k i x hx_nn := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    cases k with
    | zero =>
      rw [inner_euc1]
      simp only [ceSeqRec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
        mat1_toEuclideanLin_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, ↓reduceIte, lqpGrad_apply]
      norm_num
    | succ k' =>
      exact ceStepNext_x_vi (ceSeqRec (k' + 1)).1.1 (ceSeqRec (k' + 1)).2 x hx_nn
  lamHalf_eq k := by
    cases k with
    | zero =>
      ext j
      fin_cases j
      simp [ceSeqRec]
    | succ k' =>
      ext j
      fin_cases j
      simp [ceSeqRec, ceStepNext]
  y_succ_mem _ := Set.mem_univ _
  y_succ_vi k y _ := by
    cases k with
    | zero =>
      rw [inner_euc1]
      simp only [ceSeqRec, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
        mat1_toEuclideanLin_apply, Matrix.one_apply_eq, abs_zero]
      linarith [neg_abs_le (y 0)]
    | succ k' =>
      exact ceStepNext_y_vi (ceSeqRec (k' + 1)).1.1 (ceSeqRec (k' + 1)).2 y
  lam_succ_eq k := by
    cases k with
    | zero =>
      ext j
      fin_cases j
      simp [ceSeqRec, blockMul_def, ceUnitVec_apply]
    | succ k' =>
      ext j
      fin_cases j
      simp [ceSeqRec, ceStepNext]

/-- All standing problem and parameter hypotheses of `arXiv:2103.16752` hold on `ceIter`. -/
theorem ceIter_standing_hypotheses :
    (∀ i : Fin 1, Function.Injective
      (Matrix.toEuclideanLin ((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i))) ∧
    Function.Injective (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|) ∧
    ((0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    (((1 : ℝ) - 1) / (1 - (1 / 2 : ℝ)) < (1 : ℝ)) ∧
    (0 < (1 : ℝ)) ∧
    (∀ i : Fin 1,
      (1 : ℝ) * (1 : ℝ) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)ᵀ *
            (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)‖ ≤
      (fun _ : Fin 1 ↦ (2 : ℝ)) i) ∧
    ((0 : ℝ), (3 / 2 : ℝ)) ∈ stepsizeRegionK ∧
    IsVISol
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : EuclideanSpace ℝ (Fin 1))
      (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|)
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (0 : VarW 1 1 1 (fun _ ↦ 1)) := by
  refine ⟨?_, ?_, ?_, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i u v huv
    fin_cases i
    ext j
    fin_cases j
    have h0 := congrFun (congrArg WithLp.ofLp huv) 0
    simpa [mat1_toEuclideanLin_apply] using h0
  · intro u v huv
    ext j
    fin_cases j
    have h0 := congrFun (congrArg WithLp.ofLp huv) 0
    simpa [mat1_toEuclideanLin_apply] using h0
  · refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      |a * u 0 + b * v 0| ≤ |a * u 0| + |b * v 0| := abs_add_le _ _
      _ = a * |u 0| + b * |v 0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  · intro i
    fin_cases i
    simp only [Matrix.transpose_one, mul_one, one_mul]
    linarith [opNorm_one_mat1_le]
  · simp only [mem_stepsizeRegionK_iff]
    norm_num
  · rw [isVISol_iff]
    refine ⟨⟨fun _ _ ↦ le_rfl, Set.mem_univ _⟩, fun w _ ↦ ?_⟩
    have hvi0 : viOp (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : VarW 1 1 1 (fun _ ↦ 1)) = 0 := by
      refine Prod.ext (funext fun _ ↦ by simp [viOp_fst])
        (Prod.ext (by simp [viOp_snd_fst]) (by simp [viOp_snd_snd, blockMul_def]))
    rw [hvi0, innerW_zero_right, add_zero]
    simp only [thetaObj_apply, Finset.sum_const_zero, zero_add]
    have h0 : ((0 : VarW 1 1 1 (fun _ ↦ 1)).2.1 0) = 0 := rfl
    rw [h0, abs_zero, sub_zero]
    exact abs_nonneg _

/-- Counterexample to Lemma 7 at `k = 0`: the inequality fails strictly
(`0 \le -1`) on `ceIter` (`README.md`, `## Formalization Notes`). -/
theorem lemma7_k0_counterexample :
    ¬ (((3 / 2 : ℝ) - 1) / (1 + (0 : ℝ)) *
          inner ℝ
            (resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 0)
            (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (resEySucc ceIter.w 0)) -
        ((0 : ℝ) / (1 + (0 : ℝ))) *
          ‖Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (resEySucc ceIter.w 0)‖ ^ 2 ≤
      inner ℝ
        (resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 1)
        (-Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (resEySucc ceIter.w 0))) := by
  intro hle
  rw [inner_euc1, inner_euc1] at hle
  simp only [ceIter, ceSeqRec, resE_def, resEySucc_def, blockMul_def, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply,
    PiLp.neg_apply, PiLp.zero_apply, ceUnitVec_apply, mat1_toEuclideanLin_apply,
    Matrix.one_apply_eq, norm_sq_euc1] at hle
  norm_num at hle

/-- Counterexample to Theorem 3 at `k = 0`: for any `\xi_1, \xi_2 > 0` and
`\xi_3 \ge 0`, the lower bound fails strictly (`\xi_2 + \xi_3 \le -1/2`) on `ceIter`
(`README.md`, `## Formalization Notes`). -/
theorem theorem3_k0_counterexample :
    ¬ (∃ ξ₁ ξ₂ ξ₃ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 ≤ ξ₃ ∧
      ξ₁ * (∑ i : Fin 1,
        ‖Matrix.toEuclideanLin ((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)
          (resExSucc ceIter.w 0 i)‖ ^ 2) +
        ξ₂ * ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 1‖ ^ 2 +
        ξ₃ * (‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 1‖ ^ 2 -
          ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 0‖ ^ 2) ≤
      innerW
        (ceIter.w 0 - wTilde (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ceIter.w 0)
        (opG (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 2) (1 / 2) 1 0 (3 / 2)
          (ceIter.w 0 - wTilde (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ceIter.w 0))) := by
  rintro ⟨ξ₁, ξ₂, ξ₃, _, hξ₂, hξ₃, hle⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, norm_sq_euc1,
    innerW_def, opG_apply_fst, opG_apply_snd_fst, opG_apply_snd_snd, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, wTilde_fst, wTilde_snd_fst, wTilde_snd_snd, resE_def, resExSucc_apply,
    blockMul_def, Matrix.transpose_one, Matrix.one_apply_eq, mul_one, ↓reduceIte,
    sub_zero, inner_euc1, ceIter, ceSeqRec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply,
    mat1_toEuclideanLin_apply] at hle
  norm_num at hle
  linarith

/-- Counterexample to the contraction inequality in Corollary 3.1 at `k = 0`:
testing against `w^* = 0 \in \mathcal{W}^*` gives `9/2 + \xi_3 \le 4 - \xi_2`, a contradiction
for all `\xi_1, \xi_2 > 0` and `\xi_3 \ge 0` (`README.md`, `## Formalization Notes`). -/
theorem corollary31_contraction_k0_counterexample :
    ¬ (∃ ξ₁ ξ₂ ξ₃ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 ≤ ξ₃ ∧
      ∀ wStar : VarW 1 1 1 (fun _ ↦ 1),
        IsVISol (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|) Set.univ wStar →
        innerW (ceIter.w 1 - wStar)
            (opH (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 2) (1 / 2) 1 0 (3 / 2)
              (ceIter.w 1 - wStar)) +
          ξ₃ * ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 1‖ ^ 2 ≤
        innerW (ceIter.w 0 - wStar)
            (opH (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 2) (1 / 2) 1 0 (3 / 2)
              (ceIter.w 0 - wStar)) +
          ξ₃ * ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 0‖ ^ 2 -
          ξ₁ * (∑ i : Fin 1,
            ‖Matrix.toEuclideanLin ((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)
              (resExSucc ceIter.w 0 i)‖ ^ 2) -
          ξ₂ * ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 1‖ ^ 2) := by
  rintro ⟨ξ₁, ξ₂, ξ₃, _, hξ₂, hξ₃, hcontr⟩
  have hwStar0 := ceIter_standing_hypotheses.2.2.2.2.2.2.2.2
  have h0 := hcontr 0 hwStar0
  simp only [sub_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    norm_sq_euc1, innerW_def, opH_apply_fst, opQ_apply_fst, opH_apply_snd_fst,
    opH_apply_snd_snd, resE_def, resExSucc_apply, blockMul_def, Matrix.transpose_one,
    Matrix.one_apply_eq, mul_one, ↓reduceIte, smul_zero, inner_euc1, ceIter, ceSeqRec,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    smul_eq_mul, ceUnitVec_apply, mat1_toEuclideanLin_apply] at h0
  norm_num at h0
  linarith

/-- Counterexample to the telescoping VI in Corollary 3.1 at `k = 0`:
testing at `w = w^1 \in \mathcal{W}` gives `\frac{1}{2}\xi_3 - \frac{5}{4} \le -\frac{3}{2}`,
a contradiction for all `\xi_3 \ge 0` (`README.md`, `## Formalization Notes`). -/
theorem corollary31_vi_k0_counterexample :
    ¬ (∃ ξ₃ : ℝ, 0 ≤ ξ₃ ∧ ∀ w ∈ feasibleSet (fun _ : Fin 1 ↦ 1) Set.univ,
      (1 / 2 : ℝ) *
          (innerW (w - ceIter.w 1)
              (opH (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
                (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 2) (1 / 2) 1 0 (3 / 2)
                (w - ceIter.w 1)) +
            ξ₃ * ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 1‖ ^ 2) -
        (1 / 2 : ℝ) *
          (innerW (w - ceIter.w 0)
              (opH (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
                (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 2) (1 / 2) 1 0 (3 / 2)
                (w - ceIter.w 0)) +
            ξ₃ * ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ceIter.w 0‖ ^ 2) ≤
      thetaObj (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|) w -
        thetaObj (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|)
          (wTilde (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ceIter.w 0) +
        innerW
          (w - wTilde (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ceIter.w 0)
          (viOp (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 w)) := by
  rintro ⟨ξ₃, hξ₃, hvi⟩
  have hw1_mem : ceIter.w 1 ∈ feasibleSet (fun _ : Fin 1 ↦ 1) Set.univ := by
    refine ⟨fun i j ↦ ?_, Set.mem_univ _⟩
    fin_cases i
    fin_cases j
    simp [ceIter, ceSeqRec, ceUnitVec_apply]
  have h1 := hvi (ceIter.w 1) hw1_mem
  simp only [sub_self, map_zero, zero_add, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, norm_sq_euc1, innerW_def, opH_apply_fst,
    opQ_apply_fst, opH_apply_snd_fst, opH_apply_snd_snd, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, wTilde_fst, wTilde_snd_fst, wTilde_snd_snd, viOp_fst, viOp_snd_fst,
    viOp_snd_snd, thetaObj_apply, resE_def, blockMul_def, Matrix.transpose_one,
    Matrix.one_apply_eq, mul_one, ↓reduceIte, smul_zero, sub_zero, inner_euc1, ceIter, ceSeqRec,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    smul_eq_mul, ceUnitVec_apply, mat1_toEuclideanLin_apply, abs_zero] at h1
  norm_num at h1
  linarith

private noncomputable def thm5StepX
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    { z : EuclideanSpace ℝ (Fin 1) // z ∈ posOrthant 1 ∧
      ∀ x ∈ nonnegOrthant 1,
        0 ≤ (0 : ℝ) - 0 +
          inner ℝ (x - z)
            (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
              (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
                (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z +
                  (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
                    else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
                  Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0) +
              (7000 / 54107 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) z) } := by
  let q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦
    -(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
      (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
        (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z +
          Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0)
  have hq_eq : ∀ z : EuclideanSpace ℝ (Fin 1), q z = z + (w.2.1 - w.2.2) := by
    intro z
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [q, Matrix.transpose_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, mat1_toEuclideanLin_apply,
      Matrix.one_apply_eq]
    ring
  have hq_mono : GameTheory.IsMonotoneOperatorOn (nonnegOrthant 1) q := by
    intro u _ v _
    rw [hq_eq u, hq_eq v, add_sub_add_right_eq_sub, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hq_cont : ContinuousOn q (nonnegOrthant 1) := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z + (w.2.1 - w.2.2)) :=
      continuous_id.add continuous_const
    exact (hc.congr fun z ↦ (hq_eq z).symm).continuousOn
  have hex := existsUnique_posOrthant_lqp_vi
    (p := fun _ : Fin 1 ↦ (7000 / 54107 : ℝ)) (fun _ ↦ by norm_num)
    (μ := (1 / 2 : ℝ)) (by norm_num)
    hq_mono hq_cont
    (θ := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) (convexOn_const 0 convex_univ)
    hx
  let z := Classical.choose hex.exists
  have hz := Classical.choose_spec hex.exists
  refine ⟨z, hz.1, fun x hx_nn ↦ ?_⟩
  have hv := hz.2 x hx_nn
  have hdiag :
      Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ (7000 / 54107 : ℝ)))
        (lqpGrad (1 / 2 : ℝ) (w.1 0) z) =
      (7000 / 54107 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) z := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    change (Matrix.diagonal (fun _ : Fin 1 ↦ (7000 / 54107 : ℝ)) *ᵥ
      (lqpGrad (1 / 2 : ℝ) (w.1 0) z).ofLp) 0 = _
    simp
  have hsum0 : (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
      else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) = 0 := by
    simp
  rw [hsum0, add_zero]
  rwa [hdiag] at hv

private noncomputable def thm5StepNext
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    VarW 1 1 1 (fun _ ↦ 1) × EuclideanSpace ℝ (Fin 1) :=
  let xNext : EuclideanSpace ℝ (Fin 1) := (thm5StepX w hx).1
  let lamH : EuclideanSpace ℝ (Fin 1) :=
    w.2.2 - ((0 : ℝ) * 1) •
      (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ : Fin 1 ↦ xNext) +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0)
  let yNext : EuclideanSpace ℝ (Fin 1) := (lamH 0 - xNext 0) • ceUnitVec
  let lamNext : EuclideanSpace ℝ (Fin 1) :=
    lamH - ((3 / 2 : ℝ) * 1) •
      (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ : Fin 1 ↦ xNext) +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) yNext - 0)
  ((fun _ ↦ xNext, yNext, lamNext), lamH)

private lemma thm5StepNext_x_pos (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    (thm5StepNext w hx).1.1 0 ∈ posOrthant 1 :=
  (thm5StepX w hx).2.1

private lemma thm5StepNext_x_vi (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1)
    (x : EuclideanSpace ℝ (Fin 1)) (hx_nn : x ∈ nonnegOrthant 1) :
    0 ≤ (0 : ℝ) - 0 +
      inner ℝ (x - (thm5StepNext w hx).1.1 0)
        (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
          (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
            (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) ((thm5StepNext w hx).1.1 0) +
              (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
                else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
              Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0) +
          (7000 / 54107 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) ((thm5StepNext w hx).1.1 0)) :=
  (thm5StepX w hx).2.2 x hx_nn

private lemma thm5StepNext_y_vi (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1)
    (y : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ (0 : ℝ) - 0 +
      inner ℝ (y - (thm5StepNext w hx).1.2.1)
        (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ (thm5StepNext w hx).2) +
          (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
            (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
                (thm5StepNext w hx).1.1 +
              Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
                (thm5StepNext w hx).1.2.1 - 0)) := by
  rw [inner_euc1, sub_self, zero_add]
  dsimp only [thm5StepNext]
  have hlamH_eq :
      w.2.2 - ((0 : ℝ) * 1) •
        (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ : Fin 1 ↦ (thm5StepX w hx).1) +
          Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - 0) = w.2.2 := by
    simp
  rw [hlamH_eq]
  refine le_of_eq (Eq.symm (mul_eq_zero_of_right _ ?_))
  simp only [sub_zero, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.transpose_one, one_smul, PiLp.add_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul, mat1_toEuclideanLin_apply, Matrix.one_apply_eq, one_mul,
    ceUnitVec_apply, mul_one]
  ring

private noncomputable def thm5SeqRec :
    ∀ _k : ℕ, { p : VarW 1 1 1 (fun _ ↦ 1) × EuclideanSpace ℝ (Fin 1) //
      p.1.1 0 ∈ posOrthant 1 }
  | 0 =>
      ⟨((fun _ ↦ ceUnitVec, -ceUnitVec, (-(40699593 / 5410700 : ℝ)) • ceUnitVec), 0),
        fun _ ↦ zero_lt_one⟩
  | 1 =>
      ⟨((fun _ ↦ (1 / 100 : ℝ) • ceUnitVec,
         (-(407537 / 54107 : ℝ)) • ceUnitVec,
         (40699593 / 10821400 : ℝ) • ceUnitVec),
        (-(40699593 / 5410700 : ℝ)) • ceUnitVec),
        fun _ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, ceUnitVec_apply, mul_one]
          norm_num⟩
  | 2 =>
      ⟨((fun _ ↦ (10 : ℝ) • ceUnitVec,
         (-(67514407 / 10821400 : ℝ)) • ceUnitVec,
         (-(40699593 / 21642800 : ℝ)) • ceUnitVec),
        (40699593 / 10821400 : ℝ) • ceUnitVec),
        fun _ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, ceUnitVec_apply, mul_one]
          norm_num⟩
  | n + 3 =>
      let prev := thm5SeqRec (n + 2)
      ⟨thm5StepNext prev.1.1 prev.2, thm5StepNext_x_pos prev.1.1 prev.2⟩

/-- Exact-rational `AdmmLqpIterates` trajectory for `p = 1`, `m_1 = n = d = 1`, `A_1 = [1]`,
`B = [1]`, `b = [0]`, `f_1 = 0`, `g = 0`, `\mathcal{Y} = \mathbb{R}`, `r_1 = 7000/54107`,
`\mu = 1/2`, `\beta = 1`, `\alpha = 0`, `\tau = 3/2`, initialized at
`(x^0, y^0, \lambda^0) = (1, -1, -40699593/5410700)` with `E^0 = 0`, refuting Theorem 5 at
`\kappa = 0, T = 1` (`0 < 1`). -/
noncomputable def thm5CeIter :
    AdmmLqpIterates
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : EuclideanSpace ℝ (Fin 1))
      (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ : Fin 1 ↦ (7000 / 54107 : ℝ))
      (1 / 2 : ℝ) (1 : ℝ) (0 : ℝ) (3 / 2 : ℝ) where
  w k := (thm5SeqRec k).1.1
  lamHalf k := (thm5SeqRec (k + 1)).1.2
  x0_pos i := by
    fin_cases i
    exact (thm5SeqRec 0).2
  x_succ_pos k i := by
    fin_cases i
    exact (thm5SeqRec (k + 1)).2
  x_succ_vi k i x hx_nn := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    match k with
    | 0 =>
      rw [inner_euc1]
      simp only [thm5SeqRec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
        mat1_toEuclideanLin_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, ↓reduceIte, lqpGrad_apply]
      norm_num
    | 1 =>
      rw [inner_euc1]
      simp only [thm5SeqRec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
        mat1_toEuclideanLin_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, ↓reduceIte, lqpGrad_apply]
      norm_num
    | n + 2 =>
      dsimp only [thm5SeqRec]
      exact thm5StepNext_x_vi (thm5SeqRec (n + 2)).1.1 (thm5SeqRec (n + 2)).2 x hx_nn
  lamHalf_eq k := by
    match k with
    | 0 =>
      ext j; fin_cases j; simp [thm5SeqRec]
    | 1 =>
      ext j; fin_cases j; simp [thm5SeqRec]
    | n + 2 =>
      ext j; fin_cases j; simp [thm5SeqRec, thm5StepNext]
  y_succ_mem _ := Set.mem_univ _
  y_succ_vi k y _ := by
    match k with
    | 0 =>
      rw [inner_euc1]
      simp only [thm5SeqRec, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
        mat1_toEuclideanLin_apply, Matrix.one_apply_eq]
      norm_num
    | 1 =>
      rw [inner_euc1]
      simp only [thm5SeqRec, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
        mat1_toEuclideanLin_apply, Matrix.one_apply_eq]
      norm_num
    | n + 2 =>
      dsimp only [thm5SeqRec]
      exact thm5StepNext_y_vi (thm5SeqRec (n + 2)).1.1 (thm5SeqRec (n + 2)).2 y
  lam_succ_eq k := by
    match k with
    | 0 =>
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp only [thm5SeqRec, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, ceUnitVec_apply, mat1_toEuclideanLin_apply, Matrix.one_apply_eq]
      norm_num
    | 1 =>
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp only [thm5SeqRec, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, ceUnitVec_apply, mat1_toEuclideanLin_apply, Matrix.one_apply_eq]
      norm_num
    | n + 2 =>
      ext j; fin_cases j
      simp [thm5SeqRec, thm5StepNext]

/-- All standing problem and parameter hypotheses of Theorem 5 hold on
`thm5CeIter` (with `\gamma = 1/10`). -/
theorem thm5CeIter_standing_hypotheses :
    (∀ i : Fin 1, Function.Injective
      (Matrix.toEuclideanLin ((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i))) ∧
    Function.Injective (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    (∀ i : Fin 1,
      ConvexOn ℝ Set.univ
        ((fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) i)) ∧
    ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) ∧
    (∀ i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 ↦ (7000 / 54107 : ℝ)) i) ∧
    ((0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    (((1 : ℝ) - 1) / (1 - (1 / 2 : ℝ)) < (1 / 10 : ℝ)) ∧
    (0 < (1 : ℝ)) ∧
    (∀ i : Fin 1,
      (1 / 10 : ℝ) * (1 : ℝ) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)ᵀ *
            (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)‖ ≤
      (fun _ : Fin 1 ↦ (7000 / 54107 : ℝ)) i) ∧
    ((0 : ℝ), (3 / 2 : ℝ)) ∈ stepsizeRegionK ∧
    IsVISol
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : EuclideanSpace ℝ (Fin 1))
      (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (0 : VarW 1 1 1 (fun _ ↦ 1)) := by
  refine ⟨?_, ?_, fun _ ↦ convexOn_const 0 convex_univ, convexOn_const 0 convex_univ,
    fun _ ↦ by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i u v huv
    fin_cases i
    ext j
    fin_cases j
    have h0 := congrFun (congrArg WithLp.ofLp huv) 0
    simpa [mat1_toEuclideanLin_apply] using h0
  · intro u v huv
    ext j
    fin_cases j
    have h0 := congrFun (congrArg WithLp.ofLp huv) 0
    simpa [mat1_toEuclideanLin_apply] using h0
  · intro i
    fin_cases i
    simp only [Matrix.transpose_one, mul_one]
    linarith [opNorm_one_mat1_le]
  · simp only [mem_stepsizeRegionK_iff]
    norm_num
  · rw [isVISol_iff]
    refine ⟨⟨fun _ _ ↦ le_rfl, Set.mem_univ _⟩, fun _ _ ↦ ?_⟩
    have hvi0 : viOp (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : VarW 1 1 1 (fun _ ↦ 1)) = 0 := by
      refine Prod.ext (funext fun _ ↦ by simp [viOp_fst])
        (Prod.ext (by simp [viOp_snd_fst]) (by simp [viOp_snd_snd, blockMul_def]))
    rw [hvi0, innerW_zero_right, add_zero]
    simp [thetaObj_apply]

/-- Counterexample to Theorem 5 at `\kappa = 0, T = 1` (`0 < 1`): on
`thm5CeIter` (which satisfies all standing hypotheses and `E^0 = 0`), testing at the feasible
point `w = (0, -6, -2) \in \mathcal{W}` gives `32344857 / 2705350 \le 1999066062820249 /
175654046940000`, a contradiction for all `\xi_3 \ge 0` (`README.md`, `## Formalization Notes`). -/
theorem theorem5_kappa0_counterexample :
    (0 : ℕ) < 1 ∧
    ¬ (∃ ξ₃ : ℝ, 0 ≤ ξ₃ ∧ ∀ w ∈ feasibleSet (fun _ : Fin 1 ↦ 1) Set.univ,
      thetaObj (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
          (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
          (ergodicAvg (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 thm5CeIter.w 0 1) -
        thetaObj (fun _ : Fin 1 ↦ fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
          (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) w +
        innerW
          (ergodicAvg (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 thm5CeIter.w 0 1 - w)
          (viOp (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 w) ≤
      (1 / (2 * (1 + (1 : ℝ)))) *
        (innerW (w - thm5CeIter.w 0)
            (opH (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (7000 / 54107 : ℝ))
              (1 / 2) 1 0 (3 / 2) (w - thm5CeIter.w 0)) +
          ξ₃ * ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 thm5CeIter.w 0‖ ^ 2)) := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  rintro ⟨ξ₃, _, hle⟩
  let w : VarW 1 1 1 (fun _ ↦ 1) :=
    (fun _ ↦ 0, (-6 : ℝ) • ceUnitVec, (-2 : ℝ) • ceUnitVec)
  have hw_mem : w ∈ feasibleSet (fun _ : Fin 1 ↦ 1) Set.univ :=
    ⟨fun _ _ ↦ le_rfl, Set.mem_univ _⟩
  have h1 := hle w hw_mem
  have hIcc : Finset.Icc (0 : ℕ) (0 + 1) = {0, 1} := by decide
  have hhalf : (1 / (1 + ((1 : ℕ) : ℝ)) : ℝ) = (1 / 2 : ℝ) := by norm_num
  have herg : ergodicAvg (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 thm5CeIter.w 0 1 =
      (1 / 2 : ℝ) •
        (wTilde (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 thm5CeIter.w 0 +
         wTilde (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 thm5CeIter.w 1) := by
    rw [ergodicAvg_def, hIcc, hhalf, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  rw [herg] at h1
  dsimp only [w] at h1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, norm_sq_euc1,
    innerW_def, opH_apply_fst, opQ_apply_fst, opH_apply_snd_fst, opH_apply_snd_snd,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, wTilde_fst, wTilde_snd_fst, wTilde_snd_snd,
    viOp_fst, viOp_snd_fst, viOp_snd_snd, thetaObj_apply, resE_def, blockMul_def,
    Matrix.transpose_one, Matrix.one_apply_eq, mul_one, ↓reduceIte, sub_zero, inner_euc1,
    thm5CeIter, thm5SeqRec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
    PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, mat1_toEuclideanLin_apply] at h1
  norm_num at h1

/-! ### Section 4 Counterexamples (Theorem 8 at `k = 1`, Eq. (49)) -/

/-- Counterexample to under the literal prose typo
`\|g(y) - g(\bar{y})\| \le L_g \|y - \bar{y}\|` (`README.md`, `## Formalization Notes`):
`g(y) = \sqrt{y_0^2 + 1/16}` is convex, differentiable with `\nabla g(0) = 0`, and globally
`1`-Lipschitz in function value, yet violates the quadratic upper bound with `L_g = 1` at
`\bar{y} = 0, y = 1/4`. -/
theorem lipschitz_value_not_grad_counterexample :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ Real.sqrt ((y 0) ^ 2 + 1 / 16)
    ConvexOn ℝ Set.univ g ∧
    Differentiable ℝ g ∧
    HasGradientAt g 0 0 ∧
    (∀ y yBar : EuclideanSpace ℝ (Fin 1), |g y - g yBar| ≤ 1 * ‖y - yBar‖) ∧
    ¬ (g ((1 / 4 : ℝ) • ceUnitVec) ≤
        g 0 + inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (((1 / 4 : ℝ) • ceUnitVec) - 0) +
          ((1 : ℝ) / 2) * ‖((1 / 4 : ℝ) • ceUnitVec) - 0‖ ^ 2) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    let su := Real.sqrt ((u 0) ^ 2 + 1 / 16)
    let sv := Real.sqrt ((v 0) ^ 2 + 1 / 16)
    have hsu_nn : 0 ≤ su := Real.sqrt_nonneg _
    have hsv_nn : 0 ≤ sv := Real.sqrt_nonneg _
    have hsu_sq : su ^ 2 = (u 0) ^ 2 + 1 / 16 := Real.sq_sqrt (by positivity)
    have hsv_sq : sv ^ 2 = (v 0) ^ 2 + 1 / 16 := Real.sq_sqrt (by positivity)
    have hcs_uv : u 0 * v 0 + 1 / 16 ≤ su * sv := by
      have hprod_nn : 0 ≤ su * sv := mul_nonneg hsu_nn hsv_nn
      have hsq_le : (u 0 * v 0 + 1 / 16) ^ 2 ≤ (su * sv) ^ 2 := by
        have hdiff : (su * sv) ^ 2 - (u 0 * v 0 + 1 / 16) ^ 2 =
            (1 / 16 : ℝ) * (u 0 - v 0) ^ 2 := by
          rw [mul_pow, hsu_sq, hsv_sq]
          ring
        have hnn : 0 ≤ (1 / 16 : ℝ) * (u 0 - v 0) ^ 2 := by positivity
        linarith
      exact le_of_abs_le ((sq_le_sq.mp hsq_le).trans_eq (abs_of_nonneg hprod_nn))
    have hrhs_nn : 0 ≤ a * su + b * sv := by positivity
    have hsq_goal : (a * u 0 + b * v 0) ^ 2 + 1 / 16 ≤ (a * su + b * sv) ^ 2 := by
      have hc1 : (1 / 16 : ℝ) = (a + b) ^ 2 * (1 / 16 : ℝ) := by rw [hab]; ring
      calc
        (a * u 0 + b * v 0) ^ 2 + 1 / 16
          = a ^ 2 * ((u 0) ^ 2 + 1 / 16) + b ^ 2 * ((v 0) ^ 2 + 1 / 16) +
              2 * a * b * (u 0 * v 0 + 1 / 16) := by
              conv_lhs => rw [hc1]
              ring
        _ = a ^ 2 * su ^ 2 + b ^ 2 * sv ^ 2 + 2 * a * b * (u 0 * v 0 + 1 / 16) := by
              rw [hsu_sq, hsv_sq]
        _ ≤ a ^ 2 * su ^ 2 + b ^ 2 * sv ^ 2 + 2 * a * b * (su * sv) := by
              have hab_nn : 0 ≤ 2 * a * b := by positivity
              nlinarith
        _ = (a * su + b * sv) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq_goal⟩
  · intro y
    have h1d := HasDerivAt.sqrt
      (((hasDerivAt_id (y 0)).pow 2).add_const (1 / 16 : ℝ))
      (by change (y 0) ^ 2 + 1 / 16 ≠ 0; positivity)
    exact (h1d.comp_hasFDerivAt y
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).differentiableAt
  · rw [hasGradientAt_iff_tendsto]
    have hlim : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) * ‖y - 0‖)
        (nhds 0) (nhds 0) := by
      have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - 0‖) :=
        (continuous_id.sub continuous_const).norm
      simpa using tendsto_const_nhds.mul (hc.tendsto 0)
    refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_) hlim
    have hg0 : g 0 = 1 / 4 := by
      dsimp only [g]
      rw [show ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 + 1 / 16 = (1 / 4 : ℝ) ^ 2 by
        simp [PiLp.zero_apply]; norm_num, Real.sqrt_sq (by norm_num)]
    have hdiff_le : ‖g y - g 0 - inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (y - 0)‖ ≤
        2 * ‖y - 0‖ ^ 2 := by
      rw [inner_zero_left, sub_zero, hg0, Real.norm_eq_abs, norm_sq_euc1, sub_zero]
      dsimp only [g]
      let s := Real.sqrt ((y 0) ^ 2 + 1 / 16)
      have hs_ge : 1 / 4 ≤ s := by
        rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
          rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0)])
      rw [abs_of_nonneg (by linarith)]
      have hprod : (s - 1 / 4) * (s + 1 / 4) = (y 0) ^ 2 := by
        have hsq : s ^ 2 = (y 0) ^ 2 + 1 / 16 := Real.sq_sqrt (by positivity)
        nlinarith
      nlinarith
    by_cases hy0 : ‖y - 0‖ = 0
    · rw [hy0, inv_zero, zero_mul, mul_zero]
    · have hy_pos : 0 < ‖y - 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      calc
        ‖y - 0‖⁻¹ * ‖g y - g 0 - inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (y - 0)‖
          ≤ ‖y - 0‖⁻¹ * (2 * ‖y - 0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr (le_of_lt hy_pos))
        _ = 2 * ‖y - 0‖ := by field_simp [ne_of_gt hy_pos]
  · intro y yBar
    simp only [g, one_mul, norm_euc1, PiLp.sub_apply]
    let a := y 0
    let b := yBar 0
    let sa := Real.sqrt (a ^ 2 + 1 / 16)
    let sb := Real.sqrt (b ^ 2 + 1 / 16)
    have hsa_pos : 0 < sa := Real.sqrt_pos.mpr (by positivity)
    have hsb_pos : 0 < sb := Real.sqrt_pos.mpr (by positivity)
    have hsa_ge : |a| ≤ sa := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsb_ge : |b| ≤ sb := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hdiff_sq : (sa - sb) * (sa + sb) = (a - b) * (a + b) := by
      have h1 : sa ^ 2 = a ^ 2 + 1 / 16 := Real.sq_sqrt (by positivity)
      have h2 : sb ^ 2 = b ^ 2 + 1 / 16 := Real.sq_sqrt (by positivity)
      nlinarith
    have habs_prod : |sa - sb| * (sa + sb) ≤ |a - b| * (sa + sb) := by
      have h1 := congrArg abs hdiff_sq
      rw [abs_mul, abs_of_pos (add_pos hsa_pos hsb_pos), abs_mul] at h1
      rw [h1]
      exact mul_le_mul_of_nonneg_left ((abs_add_le a b).trans (add_le_add hsa_ge hsb_ge))
        (abs_nonneg (a - b))
    exact le_of_mul_le_mul_right habs_prod (add_pos hsa_pos hsb_pos)
  · intro hle
    simp only [g, inner_zero_left, add_zero, sub_zero, norm_sq_euc1, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, mul_one] at hle
    have h0 : Real.sqrt ((0 : ℝ) ^ 2 + 1 / 16) = 1 / 4 := by
      rw [show (0 : ℝ) ^ 2 + 1 / 16 = (1 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h0] at hle
    have h9 : (1 / 4 : ℝ) + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 = 9 / 32 := by norm_num
    rw [h9] at hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

private noncomputable def eadmmLinStepX
    (bVal : ℝ) (fSlope : ℝ)
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    { z : EuclideanSpace ℝ (Fin 1) // z ∈ posOrthant 1 ∧
      ∀ x ∈ nonnegOrthant 1,
        0 ≤ max fSlope 0 * |x 0 - 1| - max fSlope 0 * |z 0 - 1| +
          inner ℝ (x - z)
            (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
              (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
                (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z +
                  (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
                    else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
                  Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 -
                  bVal • ceUnitVec) +
              (2 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) z) } := by
  let b : EuclideanSpace ℝ (Fin 1) := bVal • ceUnitVec
  let q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦
    -(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
      (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
        (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z +
          Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - b)
  have hq_eq : ∀ z : EuclideanSpace ℝ (Fin 1), q z = z + (w.2.1 - b - w.2.2) := by
    intro z
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [q, Matrix.transpose_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, mat1_toEuclideanLin_apply, Matrix.one_apply_eq]
    ring
  have hq_mono : GameTheory.IsMonotoneOperatorOn (nonnegOrthant 1) q := by
    intro u _ v _
    rw [hq_eq u, hq_eq v, add_sub_add_right_eq_sub, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hq_cont : ContinuousOn q (nonnegOrthant 1) := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z + (w.2.1 - b - w.2.2)) :=
      continuous_id.add continuous_const
    exact (hc.congr fun z ↦ (hq_eq z).symm).continuousOn
  let θ_pos : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max fSlope 0 * |x 0 - 1|
  have hθ_pos_conv : ConvexOn ℝ Set.univ θ_pos := by
    refine ⟨convex_univ, fun u _ v _ a b₀ ha hb₀ hab ↦ ?_⟩
    simp only [θ_pos, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcomb : a * u 0 + b₀ * v 0 - 1 = a * (u 0 - 1) + b₀ * (v 0 - 1) := by
      calc
        a * u 0 + b₀ * v 0 - 1 = a * u 0 + b₀ * v 0 - (a + b₀) * 1 := by rw [hab, mul_one]
        _ = a * (u 0 - 1) + b₀ * (v 0 - 1) := by ring
    rw [hcomb]
    have habs : |a * (u 0 - 1) + b₀ * (v 0 - 1)| ≤ a * |u 0 - 1| + b₀ * |v 0 - 1| := by
      calc
        |a * (u 0 - 1) + b₀ * (v 0 - 1)| ≤ |a * (u 0 - 1)| + |b₀ * (v 0 - 1)| :=
          abs_add_le _ _
        _ = a * |u 0 - 1| + b₀ * |v 0 - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb₀]
    have hmul := mul_le_mul_of_nonneg_left habs (le_max_right fSlope 0)
    linarith
  have hex := existsUnique_posOrthant_lqp_vi
    (p := fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ ↦ by norm_num)
    (μ := (1 / 2 : ℝ)) (by norm_num)
    hq_mono hq_cont hθ_pos_conv hx
  let z := Classical.choose hex.exists
  have hz := Classical.choose_spec hex.exists
  refine ⟨z, hz.1, fun x hx_nn ↦ ?_⟩
  have hv := hz.2 x hx_nn
  have hdiag :
      Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)))
        (lqpGrad (1 / 2 : ℝ) (w.1 0) z) =
      (2 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) z := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    change (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) *ᵥ
      (lqpGrad (1 / 2 : ℝ) (w.1 0) z).ofLp) 0 = _
    simp
  have hsum0 : (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
      else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) = 0 := by
    simp
  rw [hsum0, add_zero]
  rwa [hdiag] at hv

private lemma eadmmD_lin :
    Matrix.toEuclideanLin
      ((13 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
    (3 / 10 : ℝ) • LinearMap.id := by
  ext u j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  change (((13 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
    (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))) *ᵥ
      u.ofLp) 0 = ((3 / 10 : ℝ) • u) 0
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  ring

private noncomputable def eadmmLinStepNext
    (bVal : ℝ) (fSlope : ℝ)
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    VarW 1 1 1 (fun _ ↦ 1) × EuclideanSpace ℝ (Fin 1) :=
  let xNext : EuclideanSpace ℝ (Fin 1) := (eadmmLinStepX bVal fSlope w hx).1
  let lamH : EuclideanSpace ℝ (Fin 1) :=
    w.2.2 - ((0 : ℝ) * 1) •
      (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ : Fin 1 ↦ xNext) +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - bVal • ceUnitVec)
  let yNext : EuclideanSpace ℝ (Fin 1) :=
    ((10 / 13 : ℝ) * (lamH 0 - (xNext 0 - bVal) + (3 / 10 : ℝ) * (w.2.1 0))) • ceUnitVec
  let lamNext : EuclideanSpace ℝ (Fin 1) :=
    lamH - ((3 / 2 : ℝ) * 1) •
      (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ : Fin 1 ↦ xNext) +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) yNext - bVal • ceUnitVec)
  ((fun _ ↦ xNext, yNext, lamNext), lamH)

private lemma eadmmLinStepNext_x_pos (bVal fSlope : ℝ)
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1) :
    (eadmmLinStepNext bVal fSlope w hx).1.1 0 ∈ posOrthant 1 :=
  (eadmmLinStepX bVal fSlope w hx).2.1

private lemma eadmmLinStepNext_x_vi (bVal : ℝ) {fSlope : ℝ} (hf : 0 ≤ fSlope)
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1)
    (x : EuclideanSpace ℝ (Fin 1)) (hx_nn : x ∈ nonnegOrthant 1) :
    0 ≤ fSlope * |x 0 - 1| - fSlope * |(eadmmLinStepNext bVal fSlope w hx).1.1 0 0 - 1| +
      inner ℝ (x - (eadmmLinStepNext bVal fSlope w hx).1.1 0)
        (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
          (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
            (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
                ((eadmmLinStepNext bVal fSlope w hx).1.1 0) +
              (∑ j : Fin 1, if j = 0 then (0 : EuclideanSpace ℝ (Fin 1))
                else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
              Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - bVal • ceUnitVec) +
          (2 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 0) ((eadmmLinStepNext bVal fSlope w hx).1.1 0)) := by
  have hm : max fSlope 0 = fSlope := max_eq_left hf
  have hv := (eadmmLinStepX bVal fSlope w hx).2.2 x hx_nn
  dsimp only [eadmmLinStepNext]
  have h1 : max fSlope 0 * |x 0 - 1| = fSlope * |x 0 - 1| :=
    congrArg (· * |x 0 - 1|) hm
  have h2 : max fSlope 0 * |(eadmmLinStepX bVal fSlope w hx).1 0 - 1| =
      fSlope * |(eadmmLinStepX bVal fSlope w hx).1 0 - 1| :=
    congrArg (· * |(eadmmLinStepX bVal fSlope w hx).1 0 - 1|) hm
  linarith [hv, h1, h2]

private lemma eadmmLinStepNext_y_vi (bVal fSlope : ℝ)
    (w : VarW 1 1 1 (fun _ ↦ 1)) (hx : w.1 0 ∈ posOrthant 1)
    (y : EuclideanSpace ℝ (Fin 1)) :
    let D : Matrix (Fin 1) (Fin 1) ℝ :=
      (13 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))
    0 ≤ (0 : ℝ) - 0 +
      inner ℝ (y - (eadmmLinStepNext bVal fSlope w hx).1.2.1)
        ((0 : EuclideanSpace ℝ (Fin 1)) -
          Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
            (eadmmLinStepNext bVal fSlope w hx).2 +
          (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
            (blockMul (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
                (eadmmLinStepNext bVal fSlope w hx).1.1 +
              Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
                (eadmmLinStepNext bVal fSlope w hx).1.2.1 - bVal • ceUnitVec) +
          Matrix.toEuclideanLin D ((eadmmLinStepNext bVal fSlope w hx).1.2.1 - w.2.1)) := by
  intro D
  dsimp only [D]
  rw [eadmmD_lin, inner_euc1]
  dsimp only [eadmmLinStepNext]
  rw [sub_self, zero_add]
  refine le_of_eq (Eq.symm (mul_eq_zero_of_right _ ?_))
  simp [blockMul_def, ceUnitVec_apply]
  ring

private noncomputable def eadmmCeSeqRec :
    ∀ _k : ℕ, { p : VarW 1 1 1 (fun _ ↦ 1) × EuclideanSpace ℝ (Fin 1) //
      p.1.1 0 ∈ posOrthant 1 }
  | 0 => ⟨((fun _ ↦ ceUnitVec, -(26 / 3 : ℝ) • ceUnitVec, (13 / 5 : ℝ) • ceUnitVec), 0),
      fun _ ↦ zero_lt_one⟩
  | 1 => ⟨((fun _ ↦ ceUnitVec, 0, (13 / 5 : ℝ) • ceUnitVec), (13 / 5 : ℝ) • ceUnitVec),
      fun _ ↦ zero_lt_one⟩
  | 2 => ⟨((fun _ ↦ ceUnitVec, (2 : ℝ) • ceUnitVec, -(2 / 5 : ℝ) • ceUnitVec),
      (13 / 5 : ℝ) • ceUnitVec), fun _ ↦ zero_lt_one⟩
  | n + 3 =>
      let prev := eadmmCeSeqRec (n + 2)
      ⟨eadmmLinStepNext 1 20 prev.1.1 prev.2,
        eadmmLinStepNext_x_pos 1 20 prev.1.1 prev.2⟩

/-- Concrete `EAdmmLqpIterates` trajectory for `p = 1`, `m_1 = n = d = 1`, `A_1 = [1]`,
`B = [1]`, `b = [1]`, `f_1(x) = 20|x_0 - 1|`, `g = 0`, `h = 0`, `L_g = 1/10`, `\sigma = 13/10`,
`D = [3/10]`, `\mu = 1/2`, `\beta = 1`, `\alpha = 0`, `\tau = 3/2`, `r_1 = 2`, initialized at
`(x^0, y^0, \lambda^0) = (1, -26/3, 13/5)`. -/
noncomputable def eadmmCeIter :
    EAdmmLqpIterates
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ceUnitVec
      (fun _ : Fin 1 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ 20 * |x 0 - 1|)
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      ((13 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (fun _ : Fin 1 ↦ (2 : ℝ))
      (1 / 2 : ℝ) (1 : ℝ) (0 : ℝ) (3 / 2 : ℝ) where
  w k := (eadmmCeSeqRec k).1.1
  lamHalf k := (eadmmCeSeqRec (k + 1)).1.2
  x0_pos i := by
    fin_cases i
    exact (eadmmCeSeqRec 0).2
  x_succ_pos k i := by
    fin_cases i
    exact (eadmmCeSeqRec (k + 1)).2
  x_succ_vi k i x hx_nn := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    match k with
    | 0 =>
      rw [inner_euc1]
      simp only [eadmmCeSeqRec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
        mat1_toEuclideanLin_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, ↓reduceIte, lqpGrad_apply]
      have h1 : -(169 / 15 : ℝ) * |x 0 - 1| ≤ -(169 / 15 : ℝ) * (x 0 - 1) := by
        have := neg_abs_le (x 0 - 1)
        have := le_abs_self (x 0 - 1)
        linarith
      have h2 : (0 : ℝ) ≤ |x 0 - 1| := abs_nonneg _
      have habs0 : |(1 : ℝ) - 1| = 0 := by norm_num
      rw [habs0]
      linarith
    | 1 =>
      rw [inner_euc1]
      simp only [eadmmCeSeqRec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
        mat1_toEuclideanLin_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, ↓reduceIte, lqpGrad_apply]
      have habs0 : |(1 : ℝ) - 1| = 0 := by norm_num
      rw [habs0]
      have h1 : -(13 / 5 : ℝ) * |x 0 - 1| ≤ -(13 / 5 : ℝ) * (x 0 - 1) := by
        have := le_abs_self (x 0 - 1)
        linarith
      have h2 : (0 : ℝ) ≤ |x 0 - 1| := abs_nonneg _
      linarith
    | n + 2 =>
      dsimp only [eadmmCeSeqRec]
      simpa using
        eadmmLinStepNext_x_vi 1 (by norm_num : (0 : ℝ) ≤ 20)
          (eadmmCeSeqRec (n + 2)).1.1 (eadmmCeSeqRec (n + 2)).2 x hx_nn
  lamHalf_eq k := by
    match k with
    | 0 =>
      ext j; fin_cases j; simp [eadmmCeSeqRec]
    | 1 =>
      ext j; fin_cases j; simp [eadmmCeSeqRec]
    | n + 2 =>
      ext j; fin_cases j; simp [eadmmCeSeqRec, eadmmLinStepNext]
  y_succ_vi k y := by
    match k with
    | 0 =>
      rw [eadmmD_lin, inner_euc1]
      simp only [eadmmCeSeqRec, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, LinearMap.smul_apply, LinearMap.id_apply, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        ceUnitVec_apply, Matrix.transpose_one, mat1_toEuclideanLin_apply, Matrix.one_apply_eq]
      norm_num
    | 1 =>
      rw [eadmmD_lin, inner_euc1]
      simp only [eadmmCeSeqRec, blockMul_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, LinearMap.smul_apply, LinearMap.id_apply, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        ceUnitVec_apply, Matrix.transpose_one, mat1_toEuclideanLin_apply, Matrix.one_apply_eq]
      norm_num
    | n + 2 =>
      dsimp only [eadmmCeSeqRec]
      simpa using
        eadmmLinStepNext_y_vi 1 20 (eadmmCeSeqRec (n + 2)).1.1 (eadmmCeSeqRec (n + 2)).2 y
  lam_succ_eq k := by
    match k with
    | 0 =>
      ext j; fin_cases j
      simp [eadmmCeSeqRec, blockMul_def, ceUnitVec_apply]
    | 1 =>
      ext j; fin_cases j
      simp [eadmmCeSeqRec, blockMul_def, ceUnitVec_apply]
      norm_num
    | n + 2 =>
      ext j; fin_cases j
      simp [eadmmCeSeqRec, eadmmLinStepNext]

/-- All standing problem and parameter hypotheses of Theorem 8 hold on
`eadmmCeIter`. -/
theorem eadmmCeIter_standing_hypotheses :
    (∀ i : Fin 1, Function.Injective
      (Matrix.toEuclideanLin ((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i))) ∧
    Function.Injective (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    (∀ i : Fin 1,
      ConvexOn ℝ Set.univ
        ((fun _ : Fin 1 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ 20 * |x 0 - 1|) i)) ∧
    ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) ∧
    ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) ∧
    (∀ y : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 y) ∧
    ((0 : ℝ) < (1 / 10 : ℝ)) ∧
    (∀ y yBar : EuclideanSpace ℝ (Fin 1),
      ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ≤ (1 / 10 : ℝ) * ‖y - yBar‖) ∧
    (∀ i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 ↦ (2 : ℝ)) i) ∧
    ((0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    (((1 : ℝ) - 1) / (1 - (1 / 2 : ℝ)) < (1 : ℝ)) ∧
    (0 < (1 : ℝ)) ∧
    (∀ i : Fin 1,
      (1 : ℝ) * (1 : ℝ) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)ᵀ *
            (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)‖ ≤
      (fun _ : Fin 1 ↦ (2 : ℝ)) i) ∧
    ((0 : ℝ), (3 / 2 : ℝ)) ∈ stepsizeRegionK ∧
    ((1 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ +
      ((3 - (0 : ℝ)) / (1 + (0 : ℝ))) * (1 / 10 : ℝ) ≤ (13 / 10 : ℝ)) ∧
    IsVISol
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ceUnitVec
      (fun _ : Fin 1 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ 20 * |x 0 - 1|)
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ) + 0)
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ ↦ ceUnitVec, 0, 0) := by
  refine ⟨?_, ?_, ?_, convexOn_const 0 convex_univ, convexOn_const 0 convex_univ,
    fun y ↦ hasGradientAt_const y 0, by norm_num, fun _ _ ↦ by simp, fun _ ↦ by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i u v huv
    fin_cases i
    ext j
    fin_cases j
    have h0 := congrFun (congrArg WithLp.ofLp huv) 0
    simpa [mat1_toEuclideanLin_apply] using h0
  · intro u v huv
    ext j
    fin_cases j
    have h0 := congrFun (congrArg WithLp.ofLp huv) 0
    simpa [mat1_toEuclideanLin_apply] using h0
  · intro _
    refine ⟨convex_univ, fun u _ v _ a b₀ ha hb₀ hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcomb : a * u 0 + b₀ * v 0 - 1 = a * (u 0 - 1) + b₀ * (v 0 - 1) := by
      calc
        a * u 0 + b₀ * v 0 - 1 = a * u 0 + b₀ * v 0 - (a + b₀) * 1 := by rw [hab, mul_one]
        _ = a * (u 0 - 1) + b₀ * (v 0 - 1) := by ring
    rw [hcomb]
    have habs : |a * (u 0 - 1) + b₀ * (v 0 - 1)| ≤ a * |u 0 - 1| + b₀ * |v 0 - 1| := by
      calc
        |a * (u 0 - 1) + b₀ * (v 0 - 1)| ≤ |a * (u 0 - 1)| + |b₀ * (v 0 - 1)| :=
          abs_add_le _ _
        _ = a * |u 0 - 1| + b₀ * |v 0 - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb₀]
    linarith
  · intro i
    fin_cases i
    simp only [Matrix.transpose_one, mul_one, one_mul]
    linarith [opNorm_one_mat1_le]
  · simp only [mem_stepsizeRegionK_iff]
    norm_num
  · simp only [Matrix.transpose_one, mul_one, one_mul]
    linarith [opNorm_one_mat1_le]
  · rw [isVISol_iff]
    refine ⟨⟨fun i j ↦ by fin_cases i; fin_cases j; simp [ceUnitVec_apply], Set.mem_univ _⟩,
      fun w _ ↦ ?_⟩
    have hvi0 : viOp (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec (fun _ ↦ ceUnitVec, 0, 0) = 0 := by
      refine Prod.ext (funext fun _ ↦ by simp [viOp_fst])
        (Prod.ext (by simp [viOp_snd_fst]) ?_)
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [viOp_snd_snd, blockMul_def]
    rw [hvi0, innerW_zero_right, add_zero]
    simp only [thetaObj_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ceUnitVec_apply, sub_self, abs_zero, mul_zero, add_zero, sub_zero]
    positivity

/-- Counterexample to the literal statement of Theorem 8 at `k = 1` when the
telescoping `y`-step term is omitted (`README.md`, `## Formalization Notes`): on `eadmmCeIter`,
at `k = 1` we have `\|w^1 - \tilde{w}^1\|_{G_{\mathrm{ext}}}^2 = -6/5 < 0`, while
`\mathbf{E}^1 = 0` and `\|\mathbf{E}^2\|^2 = 4 > 0`, refuting `4\xi_2 + 4\xi_3 \le -6/5` for all
`\xi_1, \xi_2 > 0` and `\xi_3 \ge 0`. -/
theorem theorem8_missing_telescoping_counterexample :
    let D : Matrix (Fin 1) (Fin 1) ℝ :=
      (13 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))
    ¬ (∃ ξ₁ ξ₂ ξ₃ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 ≤ ξ₃ ∧
      ξ₁ * (∑ i : Fin 1,
        ‖Matrix.toEuclideanLin ((fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)
          (resExSucc eadmmCeIter.w 1 i)‖ ^ 2) +
        ξ₂ * ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec eadmmCeIter.w 2‖ ^ 2 +
        ξ₃ * (‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec eadmmCeIter.w 2‖ ^ 2 -
          ‖resE (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec eadmmCeIter.w 1‖ ^ 2) ≤
      innerW
        (eadmmCeIter.w 1 - wTilde (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec 1 eadmmCeIter.w 1)
        (extOpG (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) D (fun _ ↦ 2) (1 / 2) 1 0 (3 / 2) (1 / 10)
          (eadmmCeIter.w 1 - wTilde (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec 1 eadmmCeIter.w 1))) := by
  intro D
  rintro ⟨ξ₁, ξ₂, ξ₃, _, hξ₂, hξ₃, hle⟩
  dsimp only [D] at hle
  simp only [innerW_def, extOpG_apply_fst, extOpG_apply_snd_fst, extOpG_apply_snd_snd] at hle
  rw [eadmmD_lin] at hle
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, norm_sq_euc1,
    opG_apply_fst, opG_apply_snd_fst, opG_apply_snd_snd, LinearMap.smul_apply, LinearMap.id_apply,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, wTilde_fst, wTilde_snd_fst, wTilde_snd_snd,
    resE_def, resExSucc_apply, blockMul_def, Matrix.transpose_one, Matrix.one_apply_eq, mul_one,
    ↓reduceIte, sub_zero, inner_euc1, eadmmCeIter, eadmmCeSeqRec, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, ceUnitVec_apply,
    mat1_toEuclideanLin_apply] at hle
  norm_num at hle
  linarith

end

end Papers.arxiv_2103_16752
