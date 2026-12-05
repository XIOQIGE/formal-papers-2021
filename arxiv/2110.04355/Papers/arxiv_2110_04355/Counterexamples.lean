module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Figen Oztoprak, Richard Byrd, Jorge
   Nocedal, "Constrained Optimization in the Presence of Noise", arXiv:2110.04355,
   https://arxiv.org/abs/2110.04355, DOI: https://doi.org/10.1137/21m1450999. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04355.Algorithm

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Counterexamples and Sharpness Witnesses for Noisy Equality-Constrained SQP

Concrete counterexamples on `NoisyNLP 1 2` (`1 = m < n = 2`) satisfying all standing smoothness,
bounded-noise, and trajectory-regularity assumptions of Oztoprak, Byrd, and Nocedal
(`arXiv:2110.04355`), documenting three statement discrepancies in the compiled source.

## Main declarations

- **Normal-step $\ell_1$ norm witness**: `vboundDiscrepancyNLP`, `vboundDiscrepancyPoint`,
  `vboundDiscrepancyNLP_hasLipschitzSmoothness`, `vboundDiscrepancyNLP_hasBoundedNoise`,
  `vboundDiscrepancyNLP_hasTrajectoryRegularity`,
  `vboundDiscrepancyNLP_normalStep_l1Norm_gt_noisy`,
  `vboundDiscrepancyNLP_normalStep_l1Norm_gt_exact`, `exists_normalStep_l1Norm_gt_delta_bound`.
- **Overshoot steplength witness ($\alpha_k > 1$)**: `overshootDiscrepancyNLP`,
  `overshootDiscrepancyPoint`, `overshootDiscrepancyNLP_hasLipschitzSmoothness`,
  `overshootDiscrepancyNLP_hasBoundedNoise`, `overshootDiscrepancyNLP_hasTrajectoryRegularity`,
  `overshootDiscrepancyNLP_lt_alphaHat`, `overshootDiscrepancyNLP_not_relaxedArmijo`,
  `exists_lt_alphaHat_not_relaxedArmijo_of_one_lt`.
- **Boundary relaxation under discontinuous noise**: `discontinuousArmijoNLP`,
  `discontinuousArmijoNLP_hasLipschitzSmoothness`, `discontinuousArmijoNLP_hasBoundedNoise`,
  `discontinuousArmijoNLP_hasTrajectoryRegularity`,
  `discontinuousArmijoNLP_not_relaxedArmijo_of_pos`,
  `exists_discontinuous_no_pos_step_relaxedArmijo`.

## Source correspondence

Anchored to `ConDFO.tex` (`arXiv:2110.04355`):
- Section 3.1 (Lemma 3.4, ``, `\eqref{vbound}`, line 458):
  `vboundDiscrepancyNLP`, `vboundDiscrepancyPoint`,
  `vboundDiscrepancyNLP_normalStep_l1Norm_gt_noisy`,
  `vboundDiscrepancyNLP_normalStep_l1Norm_gt_exact`, `exists_normalStep_l1Norm_gt_delta_bound`.
- Section 3.3 (Theorem 3.8, ``, `\eqref{critical11}`, `\eqref{critical2}`,
  `\eqref{alphabound}`, `\eqref{armijo-R}`, lines 672--690):
  `overshootDiscrepancyNLP`, `overshootDiscrepancyPoint`, `overshootDiscrepancyNLP_lt_alphaHat`,
  `overshootDiscrepancyNLP_not_relaxedArmijo`, `exists_lt_alphaHat_not_relaxedArmijo_of_one_lt`.
- Section 2 (Algorithm 1 Steps 6--7, `\eqref{relaxed}`, line 298):
  `discontinuousArmijoNLP`, `discontinuousArmijoNLP_not_relaxedArmijo_of_pos`,
  `exists_discontinuous_no_pos_step_relaxedArmijo`.

## Formalization Notes

Statement discrepancies documented for `arXiv:2110.04355`:
1. In Lemma 3.4 (`\eqref{vbound}`), the displayed $\ell_1$ bound
   $\|v_k\|_1 \le \delta \|\tilde c_k\|_1 \le \delta (\|c_k\|_1 + \epsilon_c)$ can fail by up to
   $\sqrt{n}$ because $\delta$ bounds the Euclidean operator norm of
   $\tilde J_k^\top (\tilde J_k \tilde J_k^\top)^{-1}$; on `vboundDiscrepancyNLP` at
   `vboundDiscrepancyPoint`, $\|v_0\|_1 = 7/5$ exceeds both $\delta \|\tilde c_0\|_1 = 6/5$ and
   $\delta (\|c_0\|_1 + \epsilon_c) = 63/50$.
2. In Theorem 3.8 (``), the steplength condition $\alpha_k < \hat\alpha_k$ alone does
   not imply `\eqref{armijo-R}` without the backtracking cap $\alpha_k \le 1$ needed to apply
   convexity of $\ell(x_k; \cdot)$ on $[0, 1]$; on `overshootDiscrepancyNLP` at
   `overshootDiscrepancyPoint`, $\alpha_0 = 2 < \hat\alpha_0$ violates `\eqref{armijo-R}`.
3. In Section 2 (line 298, `\eqref{relaxed}`), when $\tilde f$ and $\tilde c$ have bounded
   discontinuous noise under Assumption 3.2 and $\epsilon_R = 2(\epsilon_f + \pi_k \epsilon_c)$ sits
   at the exact boundary of `\eqref{erdef}`, `\eqref{relaxed}` need not hold for any $\alpha_k > 0$
   (`discontinuousArmijoNLP`); either continuity of $\tilde f, \tilde c$ at $x_k$ or a strict margin
   $\epsilon_R > 2(\epsilon_f + \pi_k \epsilon_c)$ restores small-step acceptance.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2110_04355

/-! ### Private Coordinate, Matrix, and Smoothness Helpers on `NoisyNLP 1 2` -/

section Helpers

private lemma l1Norm_fin1 (v : Fin 1 → ℝ) : l1Norm v = |v 0| := by
  rw [l1Norm_def, Fin.sum_univ_one]

private lemma l1Norm_fin2 (v : Fin 2 → ℝ) : l1Norm v = |v 0| + |v 1| := by
  rw [l1Norm_def, Fin.sum_univ_two]

private lemma l2Norm_fin1 (v : Fin 1 → ℝ) : l2Norm v = |v 0| := by
  have hsq : l2Norm v ^ 2 = |v 0| ^ 2 := by
    rw [l2Norm_sq_eq_dotProduct]
    simp [dotProduct, sq]
  exact (sq_eq_sq₀ (l2Norm_nonneg v) (abs_nonneg (v 0))).mp hsq

private lemma l2Norm_fin2_sq (v : Fin 2 → ℝ) : l2Norm v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [l2Norm_sq_eq_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]

private lemma l2Norm_fin2_eq_of_sq {v : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : v 0 ^ 2 + v 1 ^ 2 = r ^ 2) : l2Norm v = r := by
  rw [← l2Norm_fin2_sq] at h
  exact (sq_eq_sq₀ (l2Norm_nonneg v) hr).mp h

private def unitRowMat (a b : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then a else b

@[simp]
private lemma unitRowMat_mulVec (a b : ℝ) (v : Fin 2 → ℝ) :
    unitRowMat a b *ᵥ v = fun _ ↦ a * v 0 + b * v 1 := by
  ext i
  simp [unitRowMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
private lemma unitRowMat_transpose_mulVec (a b : ℝ) (u : Fin 1 → ℝ) :
    (unitRowMat a b)ᵀ *ᵥ u = ![a * u 0, b * u 0] := by
  ext j
  fin_cases j <;> simp [unitRowMat, Matrix.mulVec, dotProduct]

private lemma unitRowMat_mul_transpose {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    unitRowMat a b * (unitRowMat a b)ᵀ = 1 := by
  ext i k
  rw [Subsingleton.elim i 0, Subsingleton.elim k 0, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [unitRowMat, Matrix.of_apply, Matrix.transpose_apply]
  norm_num
  linear_combination hab

private lemma rightInverse_unitRowMat {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    rightInverse (unitRowMat a b) = (unitRowMat a b)ᵀ := by
  rw [rightInverse_def, unitRowMat_mul_transpose hab, inv_one, Matrix.mul_one]

private lemma sigmaMin_unitRowMat_ge_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    1 ≤ sigmaMin (unitRowMat a b) := by
  refine sigmaMin_ge_of_forall_l2Norm_transpose_ge Nat.one_pos zero_le_one fun u ↦ ?_
  have hnorm : l2Norm ((unitRowMat a b)ᵀ *ᵥ u) = |u 0| := by
    rw [unitRowMat_transpose_mulVec]
    refine l2Norm_fin2_eq_of_sq (abs_nonneg (u 0)) ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sq_abs]
    linear_combination u 0 ^ 2 * hab
  rw [l2Norm_fin1, hnorm, one_mul]

private noncomputable abbrev coordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private lemma hasFDerivAt_ofLp_fin2 (j : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp j) (coordCLM j) z :=
  (coordCLM j).hasFDerivAt

private lemma hasFDerivAt_affine_fin2 (a b d : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w.ofLp 0 + b * w.ofLp 1 + d)
      (a • coordCLM 0 + b • coordCLM 1) z :=
  (((hasFDerivAt_ofLp_fin2 0 z).const_mul a).add
    ((hasFDerivAt_ofLp_fin2 1 z).const_mul b)).add_const d

private lemma exactGrad_affine_fin2 {g : (Fin 2 → ℝ) → ℝ} {a b d : ℝ}
    (hg : ∀ x, g x = a * x 0 + b * x 1 + d) (x : Fin 2 → ℝ) :
    exactGrad g x = ![a, b] := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ g w.ofLp) =
      fun w ↦ a * w.ofLp 0 + b * w.ofLp 1 + d := funext fun w ↦ hg w.ofLp
  ext j
  rw [exactGrad_apply, hfun, (hasFDerivAt_affine_fin2 a b d (WithLp.toLp 2 x)).fderiv]
  fin_cases j <;> simp [coordCLM, EuclideanSpace.single]

private lemma exactJac_affine_fin2 {c : (Fin 2 → ℝ) → (Fin 1 → ℝ)} {a b d : ℝ}
    (hc : ∀ x i, c x i = a * x 0 + b * x 1 + d) (x : Fin 2 → ℝ) :
    exactJac c x = unitRowMat a b := by
  ext i j
  rw [Subsingleton.elim i 0, exactJac_apply]
  change exactGrad (fun z ↦ c z 0) x j = _
  rw [exactGrad_affine_fin2 (fun z ↦ hc z 0)]
  fin_cases j <;> simp [unitRowMat]

private lemma hasFDerivAt_diagQuad_fin2 (q₀ q₁ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (q₀ * (w.ofLp 0 * w.ofLp 0) + q₁ * (w.ofLp 1 * w.ofLp 1)))
      ((1 / 2 : ℝ) •
        (q₀ • ((z.ofLp 0) • coordCLM 0 + (z.ofLp 0) • coordCLM 0) +
          q₁ • ((z.ofLp 1) • coordCLM 1 + (z.ofLp 1) • coordCLM 1))) z := by
  have h0 := ((hasFDerivAt_ofLp_fin2 0 z).mul (hasFDerivAt_ofLp_fin2 0 z)).const_mul q₀
  have h1 := ((hasFDerivAt_ofLp_fin2 1 z).mul (hasFDerivAt_ofLp_fin2 1 z)).const_mul q₁
  exact (h0.add h1).const_mul (1 / 2 : ℝ)

private lemma exactGrad_diagQuad_fin2 {f : (Fin 2 → ℝ) → ℝ} {q₀ q₁ : ℝ}
    (hf : ∀ x, f x = (1 / 2 : ℝ) * (q₀ * x 0 ^ 2 + q₁ * x 1 ^ 2)) (x : Fin 2 → ℝ) :
    exactGrad f x = ![q₀ * x 0, q₁ * x 1] := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ f w.ofLp) =
      fun w ↦ (1 / 2 : ℝ) * (q₀ * (w.ofLp 0 * w.ofLp 0) + q₁ * (w.ofLp 1 * w.ofLp 1)) := by
    ext w; rw [hf w.ofLp]; ring
  ext j
  rw [exactGrad_apply, hfun, (hasFDerivAt_diagQuad_fin2 q₀ q₁ (WithLp.toLp 2 x)).fderiv]
  fin_cases j <;> simp [coordCLM, EuclideanSpace.single] <;> ring

private lemma hasLipschitzSmoothness_diagQuad_affine {P : NoisyNLP 1 2} {q₀ q₁ a b d : ℝ}
    (hf : ∀ x, P.f x = (1 / 2 : ℝ) * (q₀ * x 0 ^ 2 + q₁ * x 1 ^ 2))
    (hc : ∀ x i, P.c x i = a * x 0 + b * x 1 + d)
    (hLc : P.Lc = 0) (hq₀0 : 0 ≤ q₀) (hq₀L : q₀ ≤ P.Lf) (hq₁0 : 0 ≤ q₁) (hq₁L : q₁ ≤ P.Lf) :
    HasLipschitzSmoothness P := by
  have hLf0 : 0 ≤ P.Lf := hq₀0.trans hq₀L
  rw [hasLipschitzSmoothness_def]
  refine ⟨hLf0, fun i ↦ by simp [hLc], fun x ↦ ?_, fun i x ↦ ?_, fun x y ↦ ?_, fun i x y ↦ ?_⟩
  · have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ P.f w.ofLp) =
        fun w ↦ (1 / 2 : ℝ) * (q₀ * (w.ofLp 0 * w.ofLp 0) + q₁ * (w.ofLp 1 * w.ofLp 1)) := by
      ext w; rw [hf w.ofLp]; ring
    rw [hfun]
    exact (hasFDerivAt_diagQuad_fin2 q₀ q₁ (WithLp.toLp 2 x)).differentiableAt
  · have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ P.c w.ofLp i) =
        fun w ↦ a * w.ofLp 0 + b * w.ofLp 1 + d := funext fun w ↦ hc w.ofLp i
    rw [hfun]
    exact (hasFDerivAt_affine_fin2 a b d (WithLp.toLp 2 x)).differentiableAt
  · have hsq : l2Norm (exactGrad P.f x - exactGrad P.f y) ^ 2 ≤ (P.Lf * l2Norm (x - y)) ^ 2 := by
      rw [exactGrad_diagQuad_fin2 hf x, exactGrad_diagQuad_fin2 hf y, l2Norm_fin2_sq, mul_pow,
        l2Norm_fin2_sq]
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0sq : q₀ ^ 2 ≤ P.Lf ^ 2 := pow_le_pow_left₀ hq₀0 hq₀L 2
      have h1sq : q₁ ^ 2 ≤ P.Lf ^ 2 := pow_le_pow_left₀ hq₁0 hq₁L 2
      have hsub0 : (q₀ * x 0 - q₀ * y 0) ^ 2 = q₀ ^ 2 * (x 0 - y 0) ^ 2 := by ring
      have hsub1 : (q₁ * x 1 - q₁ * y 1) ^ 2 = q₁ ^ 2 * (x 1 - y 1) ^ 2 := by ring
      rw [hsub0, hsub1]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    exact (sq_le_sq₀ (l2Norm_nonneg _) (mul_nonneg hLf0 (l2Norm_nonneg _))).mp hsq
  · rw [exactGrad_affine_fin2 (fun z ↦ hc z i) x, exactGrad_affine_fin2 (fun z ↦ hc z i) y,
      sub_self, l2Norm_zero, hLc]
    simp

private def stepToZeroIter (x₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => x₀
  | _ + 1 => 0

private lemma hasTrajectoryRegularity_const {P : NoisyNLP 1 2} {a b : ℝ} (x₀ : Fin 2 → ℝ)
    (hεJ : P.εJ < 1) (hab : a ^ 2 + b ^ 2 = 1) (hJ : exactJac P.c x₀ = unitRowMat a b) :
    HasTrajectoryRegularity P 1 1 1 (fun _ ↦ x₀) (fun _ ↦ 1) := by
  rw [hasTrajectoryRegularity_def]
  refine ⟨zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩, zero_lt_one, hεJ, fun _ ↦ ?_,
    ⟨|P.f x₀|, fun _ ↦ le_rfl⟩, ⟨l2Norm (P.c x₀), fun _ ↦ le_rfl⟩,
    ⟨l2Norm (exactGrad P.f x₀), fun _ ↦ le_rfl⟩, ⟨‖exactJac P.c x₀‖, fun _ ↦ le_rfl⟩⟩
  rw [hJ]; exact sigmaMin_unitRowMat_ge_one hab

private lemma hasTrajectoryRegularity_stepToZero {P : NoisyNLP 1 2} {a b : ℝ} (x₀ : Fin 2 → ℝ)
    (hεJ : P.εJ < 1) (hab : a ^ 2 + b ^ 2 = 1) (hf0 : P.f 0 = 0) (hc0 : P.c 0 = 0)
    (hg0 : exactGrad P.f 0 = 0) (hJ : ∀ z, exactJac P.c z = unitRowMat a b) :
    HasTrajectoryRegularity P 1 1 1 (stepToZeroIter x₀) (fun _ ↦ 1) := by
  rw [hasTrajectoryRegularity_def]
  refine ⟨zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩, zero_lt_one, hεJ, fun k ↦ ?_,
    ⟨|P.f x₀|, fun k ↦ ?_⟩, ⟨l2Norm (P.c x₀), fun k ↦ ?_⟩,
    ⟨l2Norm (exactGrad P.f x₀), fun k ↦ ?_⟩, ⟨‖unitRowMat a b‖, fun k ↦ ?_⟩⟩
  · rw [hJ]; exact sigmaMin_unitRowMat_ge_one hab
  · cases k
    · exact le_rfl
    · simp only [stepToZeroIter, hf0, abs_zero]; exact abs_nonneg _
  · cases k
    · exact le_rfl
    · simp only [stepToZeroIter, hc0, l2Norm_zero]; exact l2Norm_nonneg _
  · cases k
    · exact le_rfl
    · simp only [stepToZeroIter, hg0, l2Norm_zero]; exact l2Norm_nonneg _
  · rw [hJ]

end Helpers

/-! ### 1. Normal-Step $\ell_1$ Norm Witness (`vboundDiscrepancyNLP`) -/

section VboundDiscrepancy

/-- Concrete noisy equality-constrained optimization problem on `Fin 2 → ℝ` with one linear
constraint witnessing that the $\ell_1$ norm of the normal step can exceed both
$\delta \|\tilde c(x)\|_1$ and $\delta (\|c(x)\|_1 + \epsilon_c)$. -/
noncomputable def vboundDiscrepancyNLP : NoisyNLP 1 2 where
  f := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
  c := fun x _ ↦ (3 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1
  fTilde := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
  cTilde := fun x _ ↦ (3 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1
  gTilde := fun x ↦ ![x 0, x 1]
  JTilde := fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)
  Lf := 1
  Lc := 0
  εf := 1 / 10
  εc := 1 / 20
  εg := 1 / 10
  εJ := 1 / 6

/-- Evaluation point `![3 / 5, 4 / 5]` aligned with the unit constraint normal of
`vboundDiscrepancyNLP`. -/
noncomputable def vboundDiscrepancyPoint : Fin 2 → ℝ := ![3 / 5, 4 / 5]

private lemma vboundDiscrepancyNLP_exactGrad (x : Fin 2 → ℝ) :
    exactGrad vboundDiscrepancyNLP.f x = ![x 0, x 1] := by
  simpa using exactGrad_diagQuad_fin2 (f := vboundDiscrepancyNLP.f) (q₀ := 1) (q₁ := 1)
    (fun z ↦ by simp [vboundDiscrepancyNLP]) x

private lemma vboundDiscrepancyNLP_exactJac (x : Fin 2 → ℝ) :
    exactJac vboundDiscrepancyNLP.c x = unitRowMat (3 / 5) (4 / 5) :=
  exactJac_affine_fin2 (a := 3 / 5) (b := 4 / 5) (d := 0)
    (fun z _ ↦ by simp [vboundDiscrepancyNLP]) x

/-- `vboundDiscrepancyNLP` satisfies global Lipschitz gradient smoothness. -/
theorem vboundDiscrepancyNLP_hasLipschitzSmoothness :
    HasLipschitzSmoothness vboundDiscrepancyNLP :=
  hasLipschitzSmoothness_diagQuad_affine (q₀ := 1) (q₁ := 1) (a := 3 / 5) (b := 4 / 5) (d := 0)
    (fun x ↦ by simp [vboundDiscrepancyNLP]) (fun x _ ↦ by simp [vboundDiscrepancyNLP]) rfl
    zero_le_one le_rfl zero_le_one le_rfl

/-- `vboundDiscrepancyNLP` satisfies uniformly bounded evaluation noise with positive bounds. -/
theorem vboundDiscrepancyNLP_hasBoundedNoise : HasBoundedNoise vboundDiscrepancyNLP := by
  rw [hasBoundedNoise_def]
  refine ⟨by norm_num [vboundDiscrepancyNLP], by norm_num [vboundDiscrepancyNLP],
    by norm_num [vboundDiscrepancyNLP], by norm_num [vboundDiscrepancyNLP],
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [vboundDiscrepancyNLP]
  · have hsub : vboundDiscrepancyNLP.cTilde x - vboundDiscrepancyNLP.c x = 0 :=
      sub_eq_zero.mpr rfl
    rw [hsub, l1Norm_zero]; norm_num [vboundDiscrepancyNLP]
  · rw [vboundDiscrepancyNLP_exactGrad]
    have hsub : vboundDiscrepancyNLP.gTilde x - ![x 0, x 1] = 0 := sub_eq_zero.mpr rfl
    rw [hsub, l2Norm_zero]; norm_num [vboundDiscrepancyNLP]
  · rw [vboundDiscrepancyNLP_exactJac]
    have hsub : vboundDiscrepancyNLP.JTilde x - unitRowMat (3 / 5) (4 / 5) = 0 :=
      sub_eq_zero.mpr rfl
    rw [hsub, opNorm12_zero]; norm_num [vboundDiscrepancyNLP]

/-- `vboundDiscrepancyNLP` satisfies trajectory regularity at `vboundDiscrepancyPoint` with
`bl = bu = γ = 1`. -/
theorem vboundDiscrepancyNLP_hasTrajectoryRegularity :
    HasTrajectoryRegularity vboundDiscrepancyNLP 1 1 1
      (fun _ ↦ vboundDiscrepancyPoint) (fun _ ↦ 1) :=
  hasTrajectoryRegularity_const vboundDiscrepancyPoint (by norm_num [vboundDiscrepancyNLP])
    (by norm_num) (vboundDiscrepancyNLP_exactJac vboundDiscrepancyPoint)

private lemma vboundDiscrepancyNLP_sqpStep_point :
    sqpStep 1 (vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint)
      (vboundDiscrepancyNLP.gTilde vboundDiscrepancyPoint)
      (vboundDiscrepancyNLP.cTilde vboundDiscrepancyPoint) = -vboundDiscrepancyPoint := by
  have hJ : vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint = unitRowMat (3 / 5) (4 / 5) := rfl
  have hlam : leastSquaresMultiplier (vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint)
      (vboundDiscrepancyNLP.gTilde vboundDiscrepancyPoint) = ![1] := by
    rw [leastSquaresMultiplier_def, hJ, unitRowMat_mul_transpose (by norm_num), inv_one,
      Matrix.one_mulVec, unitRowMat_mulVec]
    ext i; rw [Subsingleton.elim i 0]; simp [vboundDiscrepancyNLP, vboundDiscrepancyPoint]; norm_num
  have hP : tangentialProj (vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint) *ᵥ
      vboundDiscrepancyNLP.gTilde vboundDiscrepancyPoint = 0 := by
    rw [tangentialProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← leastSquaresMultiplier_def, hlam,
      hJ, unitRowMat_transpose_mulVec]
    ext j; fin_cases j <;> simp [vboundDiscrepancyNLP, vboundDiscrepancyPoint]
  rw [sqpStep_def, tangentialStep_def, hP, smul_zero, add_zero, normalStep_def, hJ,
    rightInverse_unitRowMat (by norm_num), unitRowMat_transpose_mulVec]
  ext j; fin_cases j <;> simp [vboundDiscrepancyNLP, vboundDiscrepancyPoint] <;> norm_num

private lemma vboundDiscrepancyNLP_isAlgorithmTrajectory :
    IsAlgorithmTrajectory vboundDiscrepancyNLP 2 (1 / 2) (1 / 2)
      (stepToZeroIter vboundDiscrepancyPoint) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) := by
  have hJ0 : ∀ z, vboundDiscrepancyNLP.JTilde z = unitRowMat (3 / 5) (4 / 5) := fun _ ↦ rfl
  have hlam0 : leastSquaresMultiplier (vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint)
      (vboundDiscrepancyNLP.gTilde vboundDiscrepancyPoint) = ![1] := by
    rw [leastSquaresMultiplier_def, hJ0, unitRowMat_mul_transpose (by norm_num), inv_one,
      Matrix.one_mulVec, unitRowMat_mulVec]
    ext i; rw [Subsingleton.elim i 0]; simp [vboundDiscrepancyNLP, vboundDiscrepancyPoint]; norm_num
  have hg0 : vboundDiscrepancyNLP.gTilde 0 = 0 := by
    ext j; fin_cases j <;> simp [vboundDiscrepancyNLP]
  have hc0 : vboundDiscrepancyNLP.cTilde 0 = 0 := by
    ext i; simp [vboundDiscrepancyNLP]
  have hPen : IsPenaltySequence vboundDiscrepancyNLP (1 / 2) 2
      (stepToZeroIter vboundDiscrepancyPoint) (fun _ ↦ 2) := by
    rw [isPenaltySequence_def]
    refine ⟨zero_lt_two, ?_, fun k ↦ ?_⟩
    · simp only [stepToZeroIter, hlam0, penaltyUpdate_def, linfNorm_def, Pi.norm_def,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, Matrix.cons_val_zero,
        nnNorm_one, NNReal.coe_one]
      norm_num
    · simp only [stepToZeroIter, hg0, leastSquaresMultiplier_zero, penaltyUpdate_def,
        linfNorm_zero]
      norm_num
  rw [isAlgorithmTrajectory_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hPen, fun _ ↦ zero_lt_one,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [isBacktrackingStep_def]
    refine ⟨0, by simp, ?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    cases k with
    | zero =>
        rw [relaxedArmijo_def, stepToZeroIter, vboundDiscrepancyNLP_sqpStep_point, one_smul,
          add_neg_cancel, noisyMerit_def, noisyMerit_def, noisyModel_def, meritError_def, hJ0,
          unitRowMat_mulVec, l1Norm_fin1, l1Norm_fin1, l1Norm_fin1]
        simp [vboundDiscrepancyNLP, vboundDiscrepancyPoint, dotProduct, Fin.sum_univ_two]
        norm_num
    | succ k =>
        rw [relaxedArmijo_def, stepToZeroIter, hg0, hc0, sqpStep_zero, one_smul, add_zero,
          noisyModel_zero, meritError_def]
        norm_num [vboundDiscrepancyNLP]
  · cases k with
    | zero =>
        simp [stepToZeroIter, vboundDiscrepancyNLP_sqpStep_point]
    | succ k =>
        simp [stepToZeroIter, hg0, hc0]

private lemma vboundDiscrepancyNLP_normalStep_l1Norm :
    l1Norm (normalStep (vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint)
      (vboundDiscrepancyNLP.cTilde vboundDiscrepancyPoint)) = 7 / 5 := by
  have hJ : vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint = unitRowMat (3 / 5) (4 / 5) := rfl
  rw [normalStep_def, l1Norm_neg, hJ, rightInverse_unitRowMat (by norm_num),
    unitRowMat_transpose_mulVec, l1Norm_fin2]
  simp [vboundDiscrepancyNLP, vboundDiscrepancyPoint]
  norm_num

/-- At `vboundDiscrepancyPoint`, the $\ell_1$ norm of the normal step (`7 / 5`) strictly exceeds
`(1 / (1 - εJ)) * l1Norm (cTilde x₀)` (`6 / 5`). -/
theorem vboundDiscrepancyNLP_normalStep_l1Norm_gt_noisy :
    (1 / (1 - vboundDiscrepancyNLP.εJ)) *
        l1Norm (vboundDiscrepancyNLP.cTilde vboundDiscrepancyPoint) <
      l1Norm (normalStep (vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint)
        (vboundDiscrepancyNLP.cTilde vboundDiscrepancyPoint)) := by
  rw [vboundDiscrepancyNLP_normalStep_l1Norm, l1Norm_fin1]
  simp [vboundDiscrepancyNLP, vboundDiscrepancyPoint]
  norm_num

/-- At `vboundDiscrepancyPoint`, the $\ell_1$ norm of the normal step (`7 / 5`) strictly exceeds
`(1 / (1 - εJ)) * (l1Norm (c x₀) + εc)` (`63 / 50`). -/
theorem vboundDiscrepancyNLP_normalStep_l1Norm_gt_exact :
    (1 / (1 - vboundDiscrepancyNLP.εJ)) *
        (l1Norm (vboundDiscrepancyNLP.c vboundDiscrepancyPoint) + vboundDiscrepancyNLP.εc) <
      l1Norm (normalStep (vboundDiscrepancyNLP.JTilde vboundDiscrepancyPoint)
        (vboundDiscrepancyNLP.cTilde vboundDiscrepancyPoint)) := by
  rw [vboundDiscrepancyNLP_normalStep_l1Norm, l1Norm_fin1]
  simp [vboundDiscrepancyNLP, vboundDiscrepancyPoint]
  norm_num

/-- There exist a smooth, bounded-noise problem `P : NoisyNLP 1 2` with `0 < P.Lf` and a
non-constant noise-tolerant SQP trajectory `x` satisfying `HasTrajectoryRegularity` such that at
`x 0`, `l1Norm (normalStep (P.JTilde (x 0)) (P.cTilde (x 0)))` strictly exceeds both
`(1 / (1 - P.εJ)) * l1Norm (P.cTilde (x 0))` and `(1 / (1 - P.εJ)) * (l1Norm (P.c (x 0)) + P.εc)`.
-/
theorem exists_normalStep_l1Norm_gt_delta_bound :
    ∃ (P : NoisyNLP 1 2) (x : ℕ → Fin 2 → ℝ),
      HasLipschitzSmoothness P ∧
      0 < P.Lf ∧
      HasBoundedNoise P ∧
      IsAlgorithmTrajectory P 2 (1 / 2) (1 / 2) x (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) ∧
      HasTrajectoryRegularity P 1 1 1 x (fun _ ↦ 1) ∧
      (1 / (1 - P.εJ)) * l1Norm (P.cTilde (x 0)) <
        l1Norm (normalStep (P.JTilde (x 0)) (P.cTilde (x 0))) ∧
      (1 / (1 - P.εJ)) * (l1Norm (P.c (x 0)) + P.εc) <
        l1Norm (normalStep (P.JTilde (x 0)) (P.cTilde (x 0))) := by
  refine ⟨vboundDiscrepancyNLP, stepToZeroIter vboundDiscrepancyPoint,
    vboundDiscrepancyNLP_hasLipschitzSmoothness, by norm_num [vboundDiscrepancyNLP],
    vboundDiscrepancyNLP_hasBoundedNoise, vboundDiscrepancyNLP_isAlgorithmTrajectory, ?_,
    vboundDiscrepancyNLP_normalStep_l1Norm_gt_noisy,
    vboundDiscrepancyNLP_normalStep_l1Norm_gt_exact⟩
  refine hasTrajectoryRegularity_stepToZero vboundDiscrepancyPoint
    (by norm_num [vboundDiscrepancyNLP]) (by norm_num) (by simp [vboundDiscrepancyNLP])
    (by ext i; simp [vboundDiscrepancyNLP]) ?_ vboundDiscrepancyNLP_exactJac
  rw [vboundDiscrepancyNLP_exactGrad]; ext j; fin_cases j <;> simp

end VboundDiscrepancy

/-! ### 2. Overshoot Steplength Witness (`overshootDiscrepancyNLP`) -/

section OvershootDiscrepancy

/-- Concrete noisy equality-constrained optimization problem on `Fin 2 → ℝ` with small objective
curvature (`Lf = 1 / 100`) and linear constraint `x 0 = 0`, witnessing that steplengths `1 < α₀`
below `alphaHat` can overshoot the linearized constraint zero and violate the relaxed Armijo
inequality. -/
noncomputable def overshootDiscrepancyNLP : NoisyNLP 1 2 where
  f := fun x ↦ (1 / 200 : ℝ) * x 1 ^ 2
  c := fun x _ ↦ x 0
  fTilde := fun x ↦ (1 / 200 : ℝ) * x 1 ^ 2
  cTilde := fun x _ ↦ x 0
  gTilde := exactGrad (fun x : Fin 2 → ℝ ↦ (1 / 200 : ℝ) * x 1 ^ 2)
  JTilde := exactJac (fun (x : Fin 2 → ℝ) (_ : Fin 1) ↦ x 0)
  Lf := 1 / 100
  Lc := 0
  εf := 1 / 10000
  εc := 1 / 10000
  εg := 1 / 10000
  εJ := 1 / 10000

/-- Evaluation point `![10, 0]` where `alphaHat` exceeds `2` on `overshootDiscrepancyNLP`. -/
noncomputable def overshootDiscrepancyPoint : Fin 2 → ℝ := ![10, 0]

private lemma overshootDiscrepancyNLP_exactGrad (x : Fin 2 → ℝ) :
    exactGrad overshootDiscrepancyNLP.f x = ![0, (1 / 100 : ℝ) * x 1] := by
  simpa using exactGrad_diagQuad_fin2 (f := overshootDiscrepancyNLP.f) (q₀ := 0) (q₁ := 1 / 100)
    (fun z ↦ by simp [overshootDiscrepancyNLP]; ring) x

private lemma overshootDiscrepancyNLP_exactGrad_point :
    exactGrad overshootDiscrepancyNLP.f overshootDiscrepancyPoint = 0 := by
  rw [overshootDiscrepancyNLP_exactGrad]
  ext j
  fin_cases j <;> simp [overshootDiscrepancyPoint]

private lemma overshootDiscrepancyNLP_exactJac (x : Fin 2 → ℝ) :
    exactJac overshootDiscrepancyNLP.c x = unitRowMat 1 0 :=
  exactJac_affine_fin2 (a := 1) (b := 0) (d := 0)
    (fun z _ ↦ by simp [overshootDiscrepancyNLP]) x

private lemma overshootDiscrepancyNLP_c_l1Norm_point :
    l1Norm (overshootDiscrepancyNLP.c overshootDiscrepancyPoint) = 10 := by
  rw [l1Norm_fin1]
  simp [overshootDiscrepancyNLP, overshootDiscrepancyPoint]

/-- `overshootDiscrepancyNLP` satisfies global Lipschitz gradient smoothness. -/
theorem overshootDiscrepancyNLP_hasLipschitzSmoothness :
    HasLipschitzSmoothness overshootDiscrepancyNLP :=
  hasLipschitzSmoothness_diagQuad_affine (q₀ := 0) (q₁ := 1 / 100) (a := 1) (b := 0) (d := 0)
    (fun x ↦ by simp [overshootDiscrepancyNLP]; ring)
    (fun x _ ↦ by simp [overshootDiscrepancyNLP]) rfl le_rfl
    (by norm_num [overshootDiscrepancyNLP]) (by norm_num) le_rfl

/-- `overshootDiscrepancyNLP` satisfies uniformly bounded evaluation noise with positive bounds. -/
theorem overshootDiscrepancyNLP_hasBoundedNoise : HasBoundedNoise overshootDiscrepancyNLP := by
  rw [hasBoundedNoise_def]
  refine ⟨by norm_num [overshootDiscrepancyNLP], by norm_num [overshootDiscrepancyNLP],
    by norm_num [overshootDiscrepancyNLP], by norm_num [overshootDiscrepancyNLP],
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [overshootDiscrepancyNLP]
  · have hsub : overshootDiscrepancyNLP.cTilde x - overshootDiscrepancyNLP.c x = 0 :=
      sub_eq_zero.mpr rfl
    rw [hsub, l1Norm_zero]; norm_num [overshootDiscrepancyNLP]
  · have hsub : overshootDiscrepancyNLP.gTilde x - exactGrad overshootDiscrepancyNLP.f x = 0 :=
      sub_self _
    rw [hsub, l2Norm_zero]; norm_num [overshootDiscrepancyNLP]
  · have hsub : overshootDiscrepancyNLP.JTilde x - exactJac overshootDiscrepancyNLP.c x = 0 :=
      sub_self _
    rw [hsub, opNorm12_zero]; norm_num [overshootDiscrepancyNLP]

/-- `overshootDiscrepancyNLP` satisfies trajectory regularity at `overshootDiscrepancyPoint` with
`bl = bu = γ = 1`. -/
theorem overshootDiscrepancyNLP_hasTrajectoryRegularity :
    HasTrajectoryRegularity overshootDiscrepancyNLP 1 1 1
      (fun _ ↦ overshootDiscrepancyPoint) (fun _ ↦ 1) :=
  hasTrajectoryRegularity_const overshootDiscrepancyPoint (by norm_num [overshootDiscrepancyNLP])
    (by norm_num) (overshootDiscrepancyNLP_exactJac overshootDiscrepancyPoint)

/-- At `overshootDiscrepancyPoint` with unit parameters and `τ = ν = θ₂ = 1 / 2`, the threshold
`alphaHat` strictly exceeds `2`. -/
theorem overshootDiscrepancyNLP_lt_alphaHat :
    (2 : ℝ) < alphaHat overshootDiscrepancyNLP 1 (1 / 2) 1 1 (1 / 2) (1 / 2)
      overshootDiscrepancyPoint := by
  rw [alphaHat_def, totalLipschitz_def, overshootDiscrepancyNLP_exactGrad_point,
    overshootDiscrepancyNLP_c_l1Norm_point, Matrix.mulVec_zero, l2Norm_zero]
  have hLc : l1Norm overshootDiscrepancyNLP.Lc = 0 := l1Norm_zero
  rw [hLc]
  norm_num [overshootDiscrepancyNLP]

private lemma overshootDiscrepancyNLP_sqpStep_point :
    sqpStep 1 (overshootDiscrepancyNLP.JTilde overshootDiscrepancyPoint)
      (overshootDiscrepancyNLP.gTilde overshootDiscrepancyPoint)
      (overshootDiscrepancyNLP.cTilde overshootDiscrepancyPoint) = ![-10, 0] := by
  have hg : overshootDiscrepancyNLP.gTilde overshootDiscrepancyPoint = 0 :=
    overshootDiscrepancyNLP_exactGrad_point
  have hJ : overshootDiscrepancyNLP.JTilde overshootDiscrepancyPoint = unitRowMat 1 0 :=
    overshootDiscrepancyNLP_exactJac overshootDiscrepancyPoint
  rw [sqpStep_def, hg, tangentialStep_zero_grad, add_zero, normalStep_def, hJ,
    rightInverse_unitRowMat (by norm_num), unitRowMat_transpose_mulVec]
  ext j
  fin_cases j <;> simp [overshootDiscrepancyNLP, overshootDiscrepancyPoint]

private lemma overshootDiscrepancyNLP_isAlgorithmTrajectory :
    IsAlgorithmTrajectory overshootDiscrepancyNLP 1 (1 / 2) (1 / 2)
      (stepToZeroIter overshootDiscrepancyPoint) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hg_pt : overshootDiscrepancyNLP.gTilde overshootDiscrepancyPoint = 0 :=
    overshootDiscrepancyNLP_exactGrad_point
  have hg0 : overshootDiscrepancyNLP.gTilde 0 = 0 := by
    change exactGrad overshootDiscrepancyNLP.f 0 = 0
    rw [overshootDiscrepancyNLP_exactGrad]; ext j; fin_cases j <;> simp
  have hc0 : overshootDiscrepancyNLP.cTilde 0 = 0 := by ext i; simp [overshootDiscrepancyNLP]
  have hJ_pt : overshootDiscrepancyNLP.JTilde overshootDiscrepancyPoint = unitRowMat 1 0 :=
    overshootDiscrepancyNLP_exactJac overshootDiscrepancyPoint
  have hPen : IsPenaltySequence overshootDiscrepancyNLP (1 / 2) 1
      (stepToZeroIter overshootDiscrepancyPoint) (fun _ ↦ 1) := by
    rw [isPenaltySequence_def]
    refine ⟨zero_lt_one, ?_, fun k ↦ ?_⟩
    · simp only [stepToZeroIter, hg_pt, leastSquaresMultiplier_zero, penaltyUpdate_def,
        linfNorm_zero]
      norm_num
    · simp only [stepToZeroIter, hg0, leastSquaresMultiplier_zero, penaltyUpdate_def,
        linfNorm_zero]
      norm_num
  rw [isAlgorithmTrajectory_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hPen, fun _ ↦ zero_lt_one,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [isBacktrackingStep_def]
    refine ⟨0, by simp, ?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    cases k with
    | zero =>
        rw [relaxedArmijo_def, stepToZeroIter, overshootDiscrepancyNLP_sqpStep_point,
          noisyMerit_def, noisyMerit_def, noisyModel_def, meritError_def, hg_pt, hJ_pt,
          unitRowMat_mulVec, l1Norm_fin1, l1Norm_fin1, l1Norm_fin1]
        simp [overshootDiscrepancyNLP, overshootDiscrepancyPoint]
        norm_num
    | succ k =>
        rw [relaxedArmijo_def, stepToZeroIter, hg0, hc0, sqpStep_zero, one_smul, add_zero,
          noisyModel_zero, meritError_def]
        norm_num [overshootDiscrepancyNLP]
  · cases k with
    | zero =>
        rw [stepToZeroIter, stepToZeroIter, overshootDiscrepancyNLP_sqpStep_point]
        ext j; fin_cases j <;> simp [overshootDiscrepancyPoint]
    | succ k =>
        simp [stepToZeroIter, hg0, hc0]

/-- At `overshootDiscrepancyPoint`, steplength `α₀ = 2 < alphaHat` violates the relaxed Armijo
condition with `π = 1`, `ν = 1 / 2`, and `εR = 2 * meritError overshootDiscrepancyNLP 1`. -/
theorem overshootDiscrepancyNLP_not_relaxedArmijo :
    let d := sqpStep 1 (overshootDiscrepancyNLP.JTilde overshootDiscrepancyPoint)
      (overshootDiscrepancyNLP.gTilde overshootDiscrepancyPoint)
      (overshootDiscrepancyNLP.cTilde overshootDiscrepancyPoint)
    ¬ (noisyMerit overshootDiscrepancyNLP.fTilde overshootDiscrepancyNLP.cTilde 1
          (overshootDiscrepancyPoint + (2 : ℝ) • d) ≤
        noisyMerit overshootDiscrepancyNLP.fTilde overshootDiscrepancyNLP.cTilde 1
          overshootDiscrepancyPoint +
          (1 / 2 : ℝ) * 2 *
            noisyModel (overshootDiscrepancyNLP.gTilde overshootDiscrepancyPoint)
              (overshootDiscrepancyNLP.cTilde overshootDiscrepancyPoint)
              (overshootDiscrepancyNLP.JTilde overshootDiscrepancyPoint) 1 d +
          2 * meritError overshootDiscrepancyNLP 1) := by
  dsimp only
  have hg : overshootDiscrepancyNLP.gTilde overshootDiscrepancyPoint = 0 :=
    overshootDiscrepancyNLP_exactGrad_point
  have hJ : overshootDiscrepancyNLP.JTilde overshootDiscrepancyPoint = unitRowMat 1 0 :=
    overshootDiscrepancyNLP_exactJac overshootDiscrepancyPoint
  rw [overshootDiscrepancyNLP_sqpStep_point, noisyMerit_def, noisyMerit_def, noisyModel_def,
    meritError_def, hg, hJ, unitRowMat_mulVec, l1Norm_fin1, l1Norm_fin1, l1Norm_fin1]
  simp [overshootDiscrepancyNLP, overshootDiscrepancyPoint]
  norm_num

/-- Without the unit-step cap `α₀ ≤ 1`, a smooth, bounded-noise problem `P : NoisyNLP 1 2` and a
stabilized noise-tolerant SQP trajectory `x` can satisfy all trajectory-regularity, stationarity,
model-error, multiplier, and `α₀ < alphaHat` hypotheses at `x 0` while violating the relaxed Armijo
inequality at `α₀ > 1`. -/
theorem exists_lt_alphaHat_not_relaxedArmijo_of_one_lt :
    ∃ (P : NoisyNLP 1 2) (x : ℕ → Fin 2 → ℝ) (piBar τ ν θ₁ θ₂ Cg Cc α₀ : ℝ),
      HasLipschitzSmoothness P ∧
      0 < totalLipschitz P piBar ∧
      HasBoundedNoise P ∧
      IsAlgorithmTrajectory P piBar τ ν x (fun _ ↦ 1) (fun _ ↦ piBar) (fun _ ↦ 1) ∧
      HasTrajectoryRegularity P 1 1 1 x (fun _ ↦ 1) ∧
      0 < τ ∧ τ < 1 ∧ 0 < ν ∧ ν < 1 ∧ 0 ≤ θ₁ ∧ θ₁ < 1 ∧ 0 < θ₂ ∧ θ₂ < θ₁ ∧
      (∀ k, l2Norm (exactGrad P.f (x k)) ≤ Cg) ∧
      (∀ k, l1Norm (P.c (x k)) ≤ Cc) ∧
      (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde (x 0)) (P.gTilde (x 0))) ≤ piBar ∧
      pointwiseError P 1 τ 1 piBar (x 0) / (1 - θ₁) ≤ stationarityMeasure P 1 piBar τ (x 0) ∧
      2 * ν * globalModelError P 1 1 piBar Cg Cc <
        (1 - ν) * (θ₁ - θ₂) *
          ((1 / (1 : ℝ)) * l2Norm (tangentialProj (exactJac P.c (x 0)) *ᵥ exactGrad P.f (x 0)) ^ 2 +
            piBar * τ * l1Norm (P.c (x 0))) ∧
      0 < α₀ ∧ 1 < α₀ ∧
      α₀ < alphaHat P 1 τ 1 piBar θ₂ ν (x 0) ∧
      (let d := sqpStep 1 (P.JTilde (x 0)) (P.gTilde (x 0)) (P.cTilde (x 0))
       ¬ (noisyMerit P.fTilde P.cTilde piBar (x 0 + α₀ • d) ≤
            noisyMerit P.fTilde P.cTilde piBar (x 0) +
              ν * α₀ * noisyModel (P.gTilde (x 0)) (P.cTilde (x 0)) (P.JTilde (x 0)) piBar d +
              2 * meritError P piBar)) := by
  refine ⟨overshootDiscrepancyNLP, stepToZeroIter overshootDiscrepancyPoint, 1, 1 / 2, 1 / 2,
    3 / 4, 1 / 2, 1, 10, 2, overshootDiscrepancyNLP_hasLipschitzSmoothness, ?_,
    overshootDiscrepancyNLP_hasBoundedNoise, overshootDiscrepancyNLP_isAlgorithmTrajectory, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, zero_lt_two, one_lt_two,
    overshootDiscrepancyNLP_lt_alphaHat, overshootDiscrepancyNLP_not_relaxedArmijo⟩
  · rw [totalLipschitz_def]
    have hLc : l1Norm overshootDiscrepancyNLP.Lc = 0 := l1Norm_zero
    rw [hLc]; norm_num [overshootDiscrepancyNLP]
  · refine hasTrajectoryRegularity_stepToZero overshootDiscrepancyPoint
      (by norm_num [overshootDiscrepancyNLP]) (by norm_num) (by simp [overshootDiscrepancyNLP])
      (by ext i; simp [overshootDiscrepancyNLP]) ?_ overshootDiscrepancyNLP_exactJac
    rw [overshootDiscrepancyNLP_exactGrad]; ext j; fin_cases j <;> simp
  · intro k
    cases k with
    | zero => rw [stepToZeroIter, overshootDiscrepancyNLP_exactGrad_point, l2Norm_zero]; norm_num
    | succ k =>
        have hg0 : exactGrad overshootDiscrepancyNLP.f 0 = 0 := by
          rw [overshootDiscrepancyNLP_exactGrad]; ext j; fin_cases j <;> simp
        rw [stepToZeroIter, hg0, l2Norm_zero]; norm_num
  · intro k
    cases k with
    | zero => rw [stepToZeroIter, overshootDiscrepancyNLP_c_l1Norm_point]
    | succ k =>
        have hc0 : overshootDiscrepancyNLP.c 0 = 0 := by ext i; simp [overshootDiscrepancyNLP]
        rw [stepToZeroIter, hc0, l1Norm_zero]; norm_num
  · have hg : overshootDiscrepancyNLP.gTilde overshootDiscrepancyPoint = 0 :=
      overshootDiscrepancyNLP_exactGrad_point
    rw [stepToZeroIter, hg, leastSquaresMultiplier_zero, linfNorm_zero, mul_zero]; exact zero_le_one
  · rw [stepToZeroIter, pointwiseError_def, stationarityMeasure_def,
      overshootDiscrepancyNLP_exactGrad_point, overshootDiscrepancyNLP_c_l1Norm_point,
      Matrix.mulVec_zero, l2Norm_zero]
    norm_num [overshootDiscrepancyNLP]
  · rw [stepToZeroIter, globalModelError_def, overshootDiscrepancyNLP_exactGrad_point,
      overshootDiscrepancyNLP_c_l1Norm_point, Matrix.mulVec_zero, l2Norm_zero]
    norm_num [overshootDiscrepancyNLP]

end OvershootDiscrepancy

/-! ### 3. Boundary Relaxation Under Discontinuous Noise (`discontinuousArmijoNLP`) -/

section DiscontinuousArmijo

/-- Concrete noisy equality-constrained optimization problem on `Fin 2 → ℝ` whose noisy objective
and constraint oracles jump from `-1` at `0` to `+1` away from `0` within unit noise bounds,
witnessing that the exact boundary relaxation `εR = 2 * (εf + π * εc)` need not admit any positive
steplength when the noisy oracles are discontinuous. -/
noncomputable def discontinuousArmijoNLP : NoisyNLP 1 2 where
  f := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
  c := fun x _ ↦ x 0 + 2
  fTilde := fun x ↦
    (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + by classical exact if x = 0 then (-1 : ℝ) else 1
  cTilde := fun x _ ↦ (x 0 + 2) + by classical exact if x = 0 then (-1 : ℝ) else 1
  gTilde := fun x ↦ ![x 0, x 1 - 1]
  JTilde := fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  Lf := 1
  Lc := 0
  εf := 1
  εc := 1
  εg := 1
  εJ := 1 / 2

private lemma discontinuousArmijoNLP_exactGrad (x : Fin 2 → ℝ) :
    exactGrad discontinuousArmijoNLP.f x = ![x 0, x 1] := by
  simpa using exactGrad_diagQuad_fin2 (f := discontinuousArmijoNLP.f) (q₀ := 1) (q₁ := 1)
    (fun z ↦ by simp [discontinuousArmijoNLP]) x

private lemma discontinuousArmijoNLP_exactJac (x : Fin 2 → ℝ) :
    exactJac discontinuousArmijoNLP.c x = unitRowMat 1 0 :=
  exactJac_affine_fin2 (a := 1) (b := 0) (d := 2)
    (fun z _ ↦ by simp [discontinuousArmijoNLP]) x

/-- `discontinuousArmijoNLP` satisfies global Lipschitz gradient smoothness. -/
theorem discontinuousArmijoNLP_hasLipschitzSmoothness :
    HasLipschitzSmoothness discontinuousArmijoNLP :=
  hasLipschitzSmoothness_diagQuad_affine (q₀ := 1) (q₁ := 1) (a := 1) (b := 0) (d := 2)
    (fun x ↦ by simp [discontinuousArmijoNLP])
    (fun x _ ↦ by simp [discontinuousArmijoNLP]) rfl zero_le_one le_rfl zero_le_one le_rfl

/-- `discontinuousArmijoNLP` satisfies uniformly bounded evaluation noise with positive bounds. -/
theorem discontinuousArmijoNLP_hasBoundedNoise : HasBoundedNoise discontinuousArmijoNLP := by
  classical
  rw [hasBoundedNoise_def]
  refine ⟨by norm_num [discontinuousArmijoNLP], by norm_num [discontinuousArmijoNLP],
    by norm_num [discontinuousArmijoNLP], by norm_num [discontinuousArmijoNLP],
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [discontinuousArmijoNLP, add_sub_cancel_left]
    split_ifs <;> norm_num
  · rw [l1Norm_fin1]
    simp only [discontinuousArmijoNLP, Pi.sub_apply, add_sub_cancel_left]
    split_ifs <;> norm_num
  · rw [discontinuousArmijoNLP_exactGrad]
    have hnorm : l2Norm (discontinuousArmijoNLP.gTilde x - ![x 0, x 1]) = 1 :=
      l2Norm_fin2_eq_of_sq zero_le_one (by simp [discontinuousArmijoNLP])
    rw [hnorm]
    norm_num [discontinuousArmijoNLP]
  · rw [discontinuousArmijoNLP_exactJac]
    have hsub : discontinuousArmijoNLP.JTilde x - unitRowMat 1 0 = 0 := sub_eq_zero.mpr rfl
    rw [hsub, opNorm12_zero]
    norm_num [discontinuousArmijoNLP]

/-- `discontinuousArmijoNLP` satisfies trajectory regularity at `0` with `bl = bu = γ = 1`. -/
theorem discontinuousArmijoNLP_hasTrajectoryRegularity :
    HasTrajectoryRegularity discontinuousArmijoNLP 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) :=
  hasTrajectoryRegularity_const 0 (by norm_num [discontinuousArmijoNLP]) (by norm_num)
    (discontinuousArmijoNLP_exactJac 0)

private lemma discontinuousArmijoNLP_mulVec_gTilde_zero :
    discontinuousArmijoNLP.JTilde 0 *ᵥ discontinuousArmijoNLP.gTilde 0 = 0 := by
  have hJ : discontinuousArmijoNLP.JTilde 0 = unitRowMat 1 0 := rfl
  rw [hJ, unitRowMat_mulVec]
  ext i
  simp [discontinuousArmijoNLP]

private lemma discontinuousArmijoNLP_sqpStep_zero :
    sqpStep 1 (discontinuousArmijoNLP.JTilde 0) (discontinuousArmijoNLP.gTilde 0)
      (discontinuousArmijoNLP.cTilde 0) = ![-1, 1] := by
  classical
  have hJ : discontinuousArmijoNLP.JTilde 0 = unitRowMat 1 0 := rfl
  have hP : tangentialProj (discontinuousArmijoNLP.JTilde 0) *ᵥ
      discontinuousArmijoNLP.gTilde 0 = ![0, -1] := by
    rw [tangentialProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, discontinuousArmijoNLP_mulVec_gTilde_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
    ext j
    fin_cases j <;> simp [discontinuousArmijoNLP]
  rw [sqpStep_def, normalStep_def, tangentialStep_def, hP, hJ,
    rightInverse_unitRowMat (by norm_num), unitRowMat_transpose_mulVec]
  ext j
  fin_cases j <;> simp [discontinuousArmijoNLP]; norm_num

/-- At `x₀ = 0` with `β = 1`, `π₀ = 1`, `ν = 3 / 4`, and boundary relaxation
`2 * meritError discontinuousArmijoNLP 1`, the relaxed Armijo inequality fails for every positive
steplength `0 < α`. -/
theorem discontinuousArmijoNLP_not_relaxedArmijo_of_pos {α : ℝ} (hα : 0 < α) :
    let d := sqpStep 1 (discontinuousArmijoNLP.JTilde 0) (discontinuousArmijoNLP.gTilde 0)
      (discontinuousArmijoNLP.cTilde 0)
    ¬ (noisyMerit discontinuousArmijoNLP.fTilde discontinuousArmijoNLP.cTilde 1 (0 + α • d) ≤
        noisyMerit discontinuousArmijoNLP.fTilde discontinuousArmijoNLP.cTilde 1 0 +
          (3 / 4 : ℝ) * α *
            noisyModel (discontinuousArmijoNLP.gTilde 0) (discontinuousArmijoNLP.cTilde 0)
              (discontinuousArmijoNLP.JTilde 0) 1 d +
          2 * meritError discontinuousArmijoNLP 1) := by
  classical
  dsimp only
  rw [discontinuousArmijoNLP_sqpStep_zero, zero_add]
  have hne : α • ![-1, (1 : ℝ)] ≠ 0 := by
    intro h0
    have hcoord := congrFun h0 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply] at hcoord
    linarith
  have hlhs : noisyMerit discontinuousArmijoNLP.fTilde discontinuousArmijoNLP.cTilde 1
      (α • ![-1, (1 : ℝ)]) = α ^ 2 + 1 + |3 - α| := by
    rw [noisyMerit_def, l1Norm_fin1]
    simp only [discontinuousArmijoNLP, hne, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have harg : α * -1 + 2 + 1 = 3 - α := by ring
    rw [harg]; ring
  have hrhs0 : noisyMerit discontinuousArmijoNLP.fTilde discontinuousArmijoNLP.cTilde 1 0 = 0 := by
    rw [noisyMerit_def, l1Norm_fin1]
    simp only [discontinuousArmijoNLP, ↓reduceIte, Pi.zero_apply, one_mul]; norm_num
  have hmod : noisyModel (discontinuousArmijoNLP.gTilde 0) (discontinuousArmijoNLP.cTilde 0)
      (discontinuousArmijoNLP.JTilde 0) 1 ![-1, 1] = -2 := by
    have hJ : discontinuousArmijoNLP.JTilde 0 = unitRowMat 1 0 := rfl
    rw [noisyModel_def, hJ, unitRowMat_mulVec, l1Norm_fin1, l1Norm_fin1]
    simp only [discontinuousArmijoNLP, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Pi.add_apply, one_mul]; norm_num
  have herr : meritError discontinuousArmijoNLP 1 = 2 := by
    rw [meritError_def]; norm_num [discontinuousArmijoNLP]
  rw [hlhs, hrhs0, hmod, herr]
  intro hle; linarith [sq_nonneg α, le_abs_self (3 - α)]

/-- Under bounded (possibly discontinuous) evaluation noise, there exist a smooth, regular problem
`P : NoisyNLP 1 2` with `0 < P.Lf`, an initial point `x₀`, and valid parameters `π₀ > 0` and
`τ, ν ∈ (0, 1)` satisfying the penalty lower bound such that the boundary-relaxed Armijo condition
with `εR = 2 * meritError P π₀` fails for every positive steplength `α > 0`. -/
theorem exists_discontinuous_no_pos_step_relaxedArmijo :
    ∃ (P : NoisyNLP 1 2) (x₀ : Fin 2 → ℝ) (π₀ τ ν : ℝ),
      HasLipschitzSmoothness P ∧
      0 < P.Lf ∧
      HasBoundedNoise P ∧
      HasTrajectoryRegularity P 1 1 1 (fun _ ↦ x₀) (fun _ ↦ 1) ∧
      0 < π₀ ∧ 0 < τ ∧ τ < 1 ∧ 0 < ν ∧ ν < 1 ∧
      (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x₀) (P.gTilde x₀)) ≤ π₀ ∧
      ∀ α : ℝ, 0 < α →
        let d := sqpStep 1 (P.JTilde x₀) (P.gTilde x₀) (P.cTilde x₀)
        ¬ (noisyMerit P.fTilde P.cTilde π₀ (x₀ + α • d) ≤
            noisyMerit P.fTilde P.cTilde π₀ x₀ +
              ν * α * noisyModel (P.gTilde x₀) (P.cTilde x₀) (P.JTilde x₀) π₀ d +
              2 * meritError P π₀) := by
  refine ⟨discontinuousArmijoNLP, 0, 1, 1 / 2, 3 / 4,
    discontinuousArmijoNLP_hasLipschitzSmoothness, by norm_num [discontinuousArmijoNLP],
    discontinuousArmijoNLP_hasBoundedNoise, discontinuousArmijoNLP_hasTrajectoryRegularity,
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    fun α hα ↦ discontinuousArmijoNLP_not_relaxedArmijo_of_pos hα⟩
  rw [leastSquaresMultiplier_def, discontinuousArmijoNLP_mulVec_gTilde_zero, Matrix.mulVec_zero,
    linfNorm_zero, mul_zero]
  exact zero_le_one

end DiscontinuousArmijo

end Papers.arxiv_2110_04355
