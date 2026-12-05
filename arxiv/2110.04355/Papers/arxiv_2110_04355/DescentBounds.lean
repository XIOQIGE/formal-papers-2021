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

public import Papers.arxiv_2110_04355.MatrixBounds

import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Descent, Model, and Step Bounds for Noisy Equality-Constrained SQP

Problem specification, exact Fréchet derivatives, exact and noisy $\ell_1$ merit functions and
first-order models, smoothness, bounded-noise, and trajectory-regularity assumptions, step bounds,
model-decrease estimates, and the relaxed Armijo line-search guarantee for the noise-tolerant SQP
algorithm of Oztoprak, Byrd, and Nocedal (`arXiv:2110.04355`).

## Main declarations

- **Problem specification and exact derivatives**: `NoisyNLP`, `exactGrad`, `exactJac`,
  `exactMerit`, `noisyMerit`, `exactModel`, `noisyModel`, `totalLipschitz`, `meritError`.
- **Assumptions and smoothness/merit remainders**: `HasLipschitzSmoothness`, `HasBoundedNoise`,
  `HasTrajectoryRegularity`, `HasTrajectoryRegularity.exists_c_l1_bound`,
  `HasTrajectoryRegularity.exists_g_l2_bound`, `HasTrajectoryRegularity.bddBelow_exactMerit`,
  `exactMerit_descent_lemma`, `exactMerit_descent_lemma_unit`, `exactModel_convex_le`,
  `exists_exactModel_smul_gt_of_one_lt`, `abs_noisyMerit_sub_exactMerit_le`,
  `noisyMerit_sub_le_exactMerit_sub_add`, `exactMerit_sub_le_noisyMerit_sub_add`.
- **Stationarity and error bounds**: `stationarityMeasure`, `pointwiseError`, `globalModelError`,
  `globalErrorBound`, `pointwiseError_le_globalErrorBound`, `alphaHat`, `alphaHatLowerBound`,
  `alphaHatLowerBound_pos`, `alphaHatLowerBound_le_alphaHat`, `critical2_of_critical22`.
- **Step bounds and model decrease**: `normalStep_l2Norm_le_l2Norm`, `normalStep_l2Norm_le_noisy`,
  `normalStep_l2Norm_le`, `tangentialStep_l2Norm_le`, `sqpStep_l2Norm_le`, `sqpStep_l2Norm_sq_le`,
  `exactModel_sqpStep_le`, `exactModel_sqpStep_le_of_critical1`,
  `exactModel_sqpStep_le_of_critical11`, `exactModel_sqpStep_le_neg_mul_stationarityMeasure`.
- **Line-search model discrepancy and relaxed Armijo guarantee**:
  `abs_noisyModel_sub_exactModel_le_pointwise`, `abs_noisyModel_sub_exactModel_le`,
  `relaxedArmijo_of_quad_bound`, `relaxedArmijo_of_lt_alphaHat`.

## Source correspondence

Anchored to `ConDFO.tex` (`arXiv:2110.04355`):
- Section 1 & Section 3 (`\eqref{realphi}`, `\eqref{merit}`, `\eqref{linearm}`, `\eqref{lineart}`,
  ``, ``, ``, `\eqref{betab}`, `\eqref{singv}`,
  `\eqref{Cs}`, `\eqref{plinear}`, `\eqref{bb}`): `NoisyNLP`, `exactMerit`, `noisyMerit`,
  `exactModel`, `noisyModel`, `HasLipschitzSmoothness`, `HasBoundedNoise`,
  `HasTrajectoryRegularity`, `HasTrajectoryRegularity.exists_c_l1_bound`,
  `HasTrajectoryRegularity.exists_g_l2_bound`, `HasTrajectoryRegularity.bddBelow_exactMerit`,
  `exactMerit_descent_lemma`, `exactMerit_descent_lemma_unit`.
- Section 3.1 (``, `\eqref{vbound}`, `\eqref{tanupperbound}`, `\eqref{dkbound}`):
  `normalStep_l2Norm_le_l2Norm`, `normalStep_l2Norm_le_noisy`, `normalStep_l2Norm_le`,
  `tangentialStep_l2Norm_le`, `sqpStep_l2Norm_le`, `sqpStep_l2Norm_sq_le`.
- Section 3.2 (``, `\eqref{lchange}`, ``, `\eqref{epsilonbar}`,
  `\eqref{ldecrease}`, `\eqref{psi}`, ``, `\eqref{lde2}`):
  `exactModel_sqpStep_le`, `pointwiseError`, `exactModel_sqpStep_le_of_critical1`,
  `stationarityMeasure`, `exactModel_sqpStep_le_of_critical11`,
  `exactModel_sqpStep_le_neg_mul_stationarityMeasure`.
- Section 3.3 (`\eqref{bwon0}`, `\eqref{bwon}`, `\eqref{ltotal}`, ``,
  `\eqref{erdef}`, `\eqref{critical2}`, `\eqref{alphabound}`, `\eqref{armijo-R}`,
  `\eqref{critical22}`, `\eqref{ebar}`):
  `abs_noisyModel_sub_exactModel_le_pointwise`, `globalModelError`,
  `abs_noisyModel_sub_exactModel_le`, `totalLipschitz`, `meritError`, `alphaHat`,
  `relaxedArmijo_of_lt_alphaHat`, `alphaHatLowerBound`, `alphaHatLowerBound_le_alphaHat`,
  `globalErrorBound`, `pointwiseError_le_globalErrorBound`.

## Formalization Notes

Statement discrepancies noted for `arXiv:2110.04355`:
1. In Lemma 3.4 (`\eqref{vbound}`), the displayed bound $\|v_k\|_1 \le \delta \|\tilde c_k\|_1$ can
   exceed the right-hand side by up to $\sqrt{n}$; the $\ell_2$ bound used downstream is
   $\|v_k\|_2 \le \delta \|\tilde c_k\|_2 \le \delta \|\tilde c_k\|_1 \le
   \delta (\|c_k\|_1 + \epsilon_c)$ (`normalStep_l2Norm_le_l2Norm`, `normalStep_l2Norm_le_noisy`,
   `normalStep_l2Norm_le`).
2. In Theorem 3.8 (``), the convexity inequality $\ell(x_k; \alpha_k d_k) \le \alpha_k
   \ell(x_k; d_k)$ and `\eqref{armijo-R}` require the unit backtracking bound $\alpha_k \le 1$ in
   addition to $\alpha_k < \hat\alpha_k$ (`exactModel_convex_le`,
   `exists_exactModel_smul_gt_of_one_lt`, `relaxedArmijo_of_lt_alphaHat`).
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2110_04355

/-! ### 1. Problem Specification, Exact Derivatives, Merit Functions, and Models -/

section ProblemAndModels

/-- Noisy equality-constrained nonlinear optimization problem on `Fin n → ℝ` with `m` equality
constraints, noisy function/derivative oracles, Lipschitz constants, and absolute noise bounds. -/
@[ext]
structure NoisyNLP (m n : ℕ) where
  /-- Exact objective function $f : \mathbb{R}^n \to \mathbb{R}$. -/
  f : (Fin n → ℝ) → ℝ
  /-- Exact equality constraint map $c : \mathbb{R}^n \to \mathbb{R}^m$. -/
  c : (Fin n → ℝ) → (Fin m → ℝ)
  /-- Noisy objective oracle $\tilde f : \mathbb{R}^n \to \mathbb{R}$. -/
  fTilde : (Fin n → ℝ) → ℝ
  /-- Noisy constraint oracle $\tilde c : \mathbb{R}^n \to \mathbb{R}^m$. -/
  cTilde : (Fin n → ℝ) → (Fin m → ℝ)
  /-- Noisy gradient oracle $\tilde g : \mathbb{R}^n \to \mathbb{R}^n$. -/
  gTilde : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Noisy Jacobian oracle $\tilde J : \mathbb{R}^n \to \mathbb{R}^{m \times n}$. -/
  JTilde : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ
  /-- Lipschitz constant $L_f$ of the exact objective gradient. -/
  Lf : ℝ
  /-- Componentwise Lipschitz constants $L_c \in \mathbb{R}^m$ of constraint gradients. -/
  Lc : Fin m → ℝ
  /-- Noise bound $\epsilon_f$ on $|\tilde f(x) - f(x)|$. -/
  εf : ℝ
  /-- Noise bound $\epsilon_c$ on $\|\tilde c(x) - c(x)\|_1$. -/
  εc : ℝ
  /-- Noise bound $\epsilon_g$ on $\|\tilde g(x) - g(x)\|_2$. -/
  εg : ℝ
  /-- Noise bound $\epsilon_J$ on $\|\tilde J(x) - J(x)\|_{1,2}$. -/
  εJ : ℝ

/-- Exact Euclidean gradient of `f : (Fin n → ℝ) → ℝ` at `x`, extracted from the Fréchet
derivative on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def exactGrad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp)
    (WithLp.toLp 2 x) (EuclideanSpace.single i 1)

/-- Exact Jacobian matrix $J(x) \in \mathbb{R}^{m \times n}$ of `c` at `x`, extracted from the
component Fréchet derivatives on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def exactJac {m n : ℕ} (c : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ c z.ofLp i)
    (WithLp.toLp 2 x) (EuclideanSpace.single j 1)

/-- Exact $\ell_1$ merit function $\phi_\pi(x) = f(x) + \pi \|c(x)\|_1$. -/
noncomputable def exactMerit {m n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (c : (Fin n → ℝ) → (Fin m → ℝ)) (π : ℝ) (x : Fin n → ℝ) : ℝ :=
  f x + π * l1Norm (c x)

/-- Noisy $\ell_1$ merit function $\tilde\phi_\pi(x) = \tilde f(x) + \pi \|\tilde c(x)\|_1$. -/
noncomputable def noisyMerit {m n : ℕ} (fTilde : (Fin n → ℝ) → ℝ)
    (cTilde : (Fin n → ℝ) → (Fin m → ℝ)) (π : ℝ) (x : Fin n → ℝ) : ℝ :=
  fTilde x + π * l1Norm (cTilde x)

/-- Exact first-order change model
$\ell(x; s) = g(x)^\top s + \pi \|c(x) + J(x) s\|_1 - \pi \|c(x)\|_1$. -/
noncomputable def exactModel {m n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (c : (Fin n → ℝ) → (Fin m → ℝ)) (π : ℝ) (x s : Fin n → ℝ) : ℝ :=
  exactGrad f x ⬝ᵥ s + π * l1Norm (c x + exactJac c x *ᵥ s) - π * l1Norm (c x)

/-- Noisy first-order change model
$\tilde\ell = \tilde g^\top d + \pi \|\tilde c + \tilde J d\|_1 - \pi \|\tilde c\|_1$. -/
noncomputable def noisyModel {m n : ℕ} (gTilde : Fin n → ℝ) (cTilde : Fin m → ℝ)
    (JTilde : Matrix (Fin m) (Fin n) ℝ) (π : ℝ) (d : Fin n → ℝ) : ℝ :=
  gTilde ⬝ᵥ d + π * l1Norm (cTilde + JTilde *ᵥ d) - π * l1Norm cTilde

/-- Combined merit Lipschitz constant $L = L_f + \bar\pi \|L_c\|_1$. -/
noncomputable def totalLipschitz {m n : ℕ} (P : NoisyNLP m n) (piBar : ℝ) : ℝ :=
  P.Lf + piBar * l1Norm P.Lc

/-- Merit-function evaluation error $\epsilon_\phi = \epsilon_f + \bar\pi \epsilon_c$. -/
noncomputable def meritError {m n : ℕ} (P : NoisyNLP m n) (piBar : ℝ) : ℝ :=
  P.εf + piBar * P.εc

theorem exactGrad_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    exactGrad f x = fun i ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp)
      (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := rfl

@[simp, grind =] theorem exactGrad_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    exactGrad f x i = fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp)
      (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := rfl

/-- The exact gradient of a constant function is zero. -/
theorem exactGrad_const {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : exactGrad (fun _ ↦ r) x = 0 := by
  ext i; simp [exactGrad_apply]

/-- The exact gradient of `-f` is `-exactGrad f`. -/
theorem exactGrad_neg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    exactGrad (fun z ↦ -f z) x = -exactGrad f x := by
  ext i
  change fderiv ℝ (-(fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp))
    (WithLp.toLp 2 x) (EuclideanSpace.single i 1) = _
  rw [fderiv_neg, neg_apply]; rfl

theorem exactJac_def {m n : ℕ} (c : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    exactJac c x = Matrix.of fun i j ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ c z.ofLp i)
        (WithLp.toLp 2 x) (EuclideanSpace.single j 1) := rfl

@[simp, grind =] theorem exactJac_apply {m n : ℕ} (c : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    exactJac c x i j = fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ c z.ofLp i)
      (WithLp.toLp 2 x) (EuclideanSpace.single j 1) := rfl

/-- Row `i` of `exactJac c x` equals the exact gradient of the `i`-th constraint component. -/
theorem exactJac_row {m n : ℕ} (c : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (i : Fin m) :
    exactJac c x i = exactGrad (fun z ↦ c z i) x := rfl

theorem exactMerit_def {m n : ℕ} (f : (Fin n → ℝ) → ℝ) (c : (Fin n → ℝ) → (Fin m → ℝ))
    (π : ℝ) (x : Fin n → ℝ) : exactMerit f c π x = f x + π * l1Norm (c x) := rfl

@[simp, grind =] theorem exactMerit_zero_penalty {m n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (c : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) : exactMerit f c 0 x = f x := by
  simp [exactMerit_def]

theorem noisyMerit_def {m n : ℕ} (fTilde : (Fin n → ℝ) → ℝ)
    (cTilde : (Fin n → ℝ) → (Fin m → ℝ)) (π : ℝ) (x : Fin n → ℝ) :
    noisyMerit fTilde cTilde π x = fTilde x + π * l1Norm (cTilde x) := rfl

@[simp, grind =] theorem noisyMerit_zero_penalty {m n : ℕ} (fTilde : (Fin n → ℝ) → ℝ)
    (cTilde : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    noisyMerit fTilde cTilde 0 x = fTilde x := by simp [noisyMerit_def]

theorem exactModel_def {m n : ℕ} (f : (Fin n → ℝ) → ℝ) (c : (Fin n → ℝ) → (Fin m → ℝ))
    (π : ℝ) (x s : Fin n → ℝ) :
    exactModel f c π x s =
      exactGrad f x ⬝ᵥ s + π * l1Norm (c x + exactJac c x *ᵥ s) - π * l1Norm (c x) := rfl

@[simp, grind =] theorem exactModel_zero {m n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (c : (Fin n → ℝ) → (Fin m → ℝ)) (π : ℝ) (x : Fin n → ℝ) :
    exactModel f c π x 0 = 0 := by simp [exactModel_def]

@[simp, grind =] theorem exactModel_zero_penalty {m n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (c : (Fin n → ℝ) → (Fin m → ℝ)) (x s : Fin n → ℝ) :
    exactModel f c 0 x s = exactGrad f x ⬝ᵥ s := by simp [exactModel_def]

theorem noisyModel_def {m n : ℕ} (gTilde : Fin n → ℝ) (cTilde : Fin m → ℝ)
    (JTilde : Matrix (Fin m) (Fin n) ℝ) (π : ℝ) (d : Fin n → ℝ) :
    noisyModel gTilde cTilde JTilde π d =
      gTilde ⬝ᵥ d + π * l1Norm (cTilde + JTilde *ᵥ d) - π * l1Norm cTilde := rfl

@[simp, grind =] theorem noisyModel_zero {m n : ℕ} (gTilde : Fin n → ℝ) (cTilde : Fin m → ℝ)
    (JTilde : Matrix (Fin m) (Fin n) ℝ) (π : ℝ) :
    noisyModel gTilde cTilde JTilde π 0 = 0 := by simp [noisyModel_def]

@[simp, grind =] theorem noisyModel_zero_penalty {m n : ℕ} (gTilde : Fin n → ℝ)
    (cTilde : Fin m → ℝ) (JTilde : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    noisyModel gTilde cTilde JTilde 0 d = gTilde ⬝ᵥ d := by simp [noisyModel_def]

theorem totalLipschitz_def {m n : ℕ} (P : NoisyNLP m n) (piBar : ℝ) :
    totalLipschitz P piBar = P.Lf + piBar * l1Norm P.Lc := rfl

@[simp, grind =] theorem totalLipschitz_zero_penalty {m n : ℕ} (P : NoisyNLP m n) :
    totalLipschitz P 0 = P.Lf := by simp [totalLipschitz_def]

theorem meritError_def {m n : ℕ} (P : NoisyNLP m n) (piBar : ℝ) :
    meritError P piBar = P.εf + piBar * P.εc := rfl

@[simp, grind =] theorem meritError_zero_penalty {m n : ℕ} (P : NoisyNLP m n) :
    meritError P 0 = P.εf := by simp [meritError_def]

private lemma toLp_eq_sum_single {n : ℕ} (d : Fin n → ℝ) :
    (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin n, d i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma clm_toLp_eq_dotProduct {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (d : Fin n → ℝ) :
    L (WithLp.toLp 2 d) = (fun i ↦ L (EuclideanSpace.single i 1)) ⬝ᵥ d := by
  conv_lhs => rw [toLp_eq_sum_single d]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, dotProduct, mul_comm]

private lemma l2Norm_clm_single_eq_norm {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    l2Norm (fun i ↦ L (EuclideanSpace.single i 1)) = ‖L‖ := by
  let u : Fin n → ℝ := fun i ↦ L (EuclideanSpace.single i 1)
  have hup : ‖L‖ ≤ l2Norm u := by
    refine ContinuousLinearMap.opNorm_le_bound _ (l2Norm_nonneg u) fun z ↦ ?_
    have hz : L z = u ⬝ᵥ z.ofLp := by
      simpa only [WithLp.toLp_ofLp] using clm_toLp_eq_dotProduct L z.ofLp
    rw [hz, Real.norm_eq_abs]
    exact (abs_dotProduct_le_l2Norm_mul_l2Norm u z.ofLp).trans_eq
      (by rw [l2Norm_def z.ofLp, WithLp.toLp_ofLp])
  have hlow : l2Norm u ≤ ‖L‖ := by
    have hsq : l2Norm u ^ 2 ≤ ‖L‖ * l2Norm u := by
      calc l2Norm u ^ 2 = u ⬝ᵥ u := l2Norm_sq_eq_dotProduct u
        _ = L (WithLp.toLp 2 u) := (clm_toLp_eq_dotProduct L u).symm
        _ ≤ ‖L (WithLp.toLp 2 u)‖ := Real.le_norm_self _
        _ ≤ ‖L‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ := L.le_opNorm _
        _ = ‖L‖ * l2Norm u := by rw [l2Norm_def]
    rcases (l2Norm_nonneg u).eq_or_lt with hu0 | hu_pos
    · rw [← hu0]; exact norm_nonneg L
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hu_pos
  exact le_antisymm hlow hup

/-- Directional derivative identity `exactGrad f x ⬝ᵥ d = fderiv ... (WithLp.toLp 2 d)`. -/
theorem exactGrad_dotProduct {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x d : Fin n → ℝ) :
    exactGrad f x ⬝ᵥ d =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp)
        (WithLp.toLp 2 x) (WithLp.toLp 2 d) := by
  simpa only [exactGrad_def] using
    (clm_toLp_eq_dotProduct
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp) (WithLp.toLp 2 x)) d).symm

/-- Jacobian action identity `(exactJac c x *ᵥ d) i = fderiv ... (WithLp.toLp 2 d)`. -/
theorem exactJac_mulVec_apply {m n : ℕ} (c : (Fin n → ℝ) → (Fin m → ℝ)) (x d : Fin n → ℝ)
    (i : Fin m) :
    (exactJac c x *ᵥ d) i =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ c z.ofLp i)
        (WithLp.toLp 2 x) (WithLp.toLp 2 d) := by
  rw [Matrix.mulVec, exactJac_row]; exact exactGrad_dotProduct (fun z ↦ c z i) x d

/-- Exact Euclidean gradient difference equals the operator norm of the Fréchet derivative
difference on `EuclideanSpace ℝ (Fin n)`. -/
theorem l2Norm_exactGrad_sub {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    l2Norm (exactGrad f x - exactGrad f y) =
      ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp) (WithLp.toLp 2 x) -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp) (WithLp.toLp 2 y)‖ := by
  let L := fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp) (WithLp.toLp 2 x) -
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f z.ofLp) (WithLp.toLp 2 y)
  have hu : exactGrad f x - exactGrad f y = fun i ↦ L (EuclideanSpace.single i 1) := by
    ext i; simp [L, exactGrad_apply]
  rw [hu]; exact l2Norm_clm_single_eq_norm L

/-- **Convexity of the exact linear model on `[0, 1]`**: for `0 ≤ π` and `0 ≤ α ≤ 1`,
`exactModel f c π x (α • d) ≤ α * exactModel f c π x d`. -/
theorem exactModel_convex_le {m n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (c : (Fin n → ℝ) → (Fin m → ℝ)) {π α : ℝ} (hπ : 0 ≤ π) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x d : Fin n → ℝ) :
    exactModel f c π x (α • d) ≤ α * exactModel f c π x d := by
  have h1 : c x + exactJac c x *ᵥ (α • d) =
      (1 - α) • c x + α • (c x + exactJac c x *ᵥ d) := by
    rw [Matrix.mulVec_smul, smul_add, sub_smul, one_smul]; abel
  have hnorm : l1Norm (c x + exactJac c x *ᵥ (α • d)) ≤
      (1 - α) * l1Norm (c x) + α * l1Norm (c x + exactJac c x *ᵥ d) := by
    rw [h1]; refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
  rw [exactModel_def, exactModel_def, dotProduct_smul, smul_eq_mul]; nlinarith

/-- Sharpness witness: for `1 < α`, the linear model inequality
`exactModel f c π x (α • d) ≤ α * exactModel f c π x d` can fail. -/
theorem exists_exactModel_smul_gt_of_one_lt :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (c : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (π x d α : ℝ),
      0 ≤ π ∧ 1 < α ∧ α * exactModel f c π (fun _ ↦ x) (fun _ ↦ d) <
        exactModel f c π (fun _ ↦ x) (α • fun _ ↦ d) := by
  refine ⟨fun _ ↦ 0, fun z ↦ z, 1, 1, -1, 2, zero_le_one, one_lt_two, ?_⟩
  have hid : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) =
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin 1) → ℝ) := rfl
  have hJ : exactJac (fun z : Fin 1 → ℝ ↦ z) (fun _ ↦ (1 : ℝ)) = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, exactJac_apply, hid,
      ContinuousLinearMap.fderiv]
    rfl
  rw [exactModel_def, exactModel_def, exactGrad_const, hJ]
  simp [l1Norm_def]; norm_num

end ProblemAndModels

/-! ### 2. Assumptions 3.1--3.3, Descent Lemma, and Merit Error Bounds -/

section AssumptionsAndDescent

/-- **Lipschitz-continuous gradients**: `P.Lf` and `P.Lc` are nonnegative, `P.f` and each
`P.c · i` are Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin n)`, and their gradients
are Lipschitz with constants `P.Lf` and `P.Lc i`. -/
def HasLipschitzSmoothness {m n : ℕ} (P : NoisyNLP m n) : Prop :=
  0 ≤ P.Lf ∧
    (∀ i, 0 ≤ P.Lc i) ∧
    (∀ x, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.f z.ofLp)
      (WithLp.toLp 2 x)) ∧
    (∀ i x, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.c z.ofLp i)
      (WithLp.toLp 2 x)) ∧
    (∀ x y, l2Norm (exactGrad P.f x - exactGrad P.f y) ≤ P.Lf * l2Norm (x - y)) ∧
    (∀ i x y, l2Norm (exactGrad (fun z ↦ P.c z i) x - exactGrad (fun z ↦ P.c z i) y) ≤
      P.Lc i * l2Norm (x - y))

/-- **Uniformly bounded evaluation noise**: positive noise bounds `εf, εc, εg, εJ` holding globally
across `Fin n → ℝ`. -/
def HasBoundedNoise {m n : ℕ} (P : NoisyNLP m n) : Prop :=
  0 < P.εf ∧ 0 < P.εc ∧ 0 < P.εg ∧ 0 < P.εJ ∧
    (∀ x, |P.fTilde x - P.f x| ≤ P.εf) ∧
    (∀ x, l1Norm (P.cTilde x - P.c x) ≤ P.εc) ∧
    (∀ x, l2Norm (P.gTilde x - exactGrad P.f x) ≤ P.εg) ∧
    (∀ x, opNorm12 (P.JTilde x - exactJac P.c x) ≤ P.εJ)

/-- Trajectory regularity and boundedness: Hessian scalars satisfy `0 < bl ≤ β k ≤ bu`,
exact constraint Jacobians satisfy `0 < γ ≤ sigmaMin (exactJac P.c (x k))` with `P.εJ < γ`,
and the sequences `{f(x_k)}`, `{‖c(x_k)‖}`, `{‖g(x_k)‖}`, `{‖J(x_k)‖}` are bounded. -/
def HasTrajectoryRegularity {m n : ℕ} (P : NoisyNLP m n) (bl bu γ : ℝ)
    (x : ℕ → Fin n → ℝ) (β : ℕ → ℝ) : Prop :=
  0 < bl ∧
    (∀ k, bl ≤ β k ∧ β k ≤ bu) ∧
    0 < γ ∧
    P.εJ < γ ∧
    (∀ k, γ ≤ sigmaMin (exactJac P.c (x k))) ∧
    (∃ Cf, ∀ k, |P.f (x k)| ≤ Cf) ∧
    (∃ Cc2, ∀ k, l2Norm (P.c (x k)) ≤ Cc2) ∧
    (∃ Cg, ∀ k, l2Norm (exactGrad P.f (x k)) ≤ Cg) ∧
    (∃ CJ, ∀ k, ‖exactJac P.c (x k)‖ ≤ CJ)

theorem hasLipschitzSmoothness_def {m n : ℕ} (P : NoisyNLP m n) :
    HasLipschitzSmoothness P ↔
      0 ≤ P.Lf ∧ (∀ i, 0 ≤ P.Lc i) ∧
        (∀ x, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.f z.ofLp)
          (WithLp.toLp 2 x)) ∧
        (∀ i x, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.c z.ofLp i)
          (WithLp.toLp 2 x)) ∧
        (∀ x y, l2Norm (exactGrad P.f x - exactGrad P.f y) ≤ P.Lf * l2Norm (x - y)) ∧
        (∀ i x y, l2Norm (exactGrad (fun z ↦ P.c z i) x - exactGrad (fun z ↦ P.c z i) y) ≤
          P.Lc i * l2Norm (x - y)) := Iff.rfl

theorem hasBoundedNoise_def {m n : ℕ} (P : NoisyNLP m n) :
    HasBoundedNoise P ↔
      0 < P.εf ∧ 0 < P.εc ∧ 0 < P.εg ∧ 0 < P.εJ ∧
        (∀ x, |P.fTilde x - P.f x| ≤ P.εf) ∧
        (∀ x, l1Norm (P.cTilde x - P.c x) ≤ P.εc) ∧
        (∀ x, l2Norm (P.gTilde x - exactGrad P.f x) ≤ P.εg) ∧
        (∀ x, opNorm12 (P.JTilde x - exactJac P.c x) ≤ P.εJ) := Iff.rfl

theorem hasTrajectoryRegularity_def {m n : ℕ} (P : NoisyNLP m n) (bl bu γ : ℝ)
    (x : ℕ → Fin n → ℝ) (β : ℕ → ℝ) :
    HasTrajectoryRegularity P bl bu γ x β ↔
      0 < bl ∧ (∀ k, bl ≤ β k ∧ β k ≤ bu) ∧ 0 < γ ∧ P.εJ < γ ∧
        (∀ k, γ ≤ sigmaMin (exactJac P.c (x k))) ∧
        (∃ Cf, ∀ k, |P.f (x k)| ≤ Cf) ∧
        (∃ Cc2, ∀ k, l2Norm (P.c (x k)) ≤ Cc2) ∧
        (∃ Cg, ∀ k, l2Norm (exactGrad P.f (x k)) ≤ Cg) ∧
        (∃ CJ, ∀ k, ‖exactJac P.c (x k)‖ ≤ CJ) := Iff.rfl

section AssumptionProjections

variable {m n : ℕ} {P : NoisyNLP m n}

theorem HasLipschitzSmoothness.lf_nonneg (h : HasLipschitzSmoothness P) : 0 ≤ P.Lf := h.1
theorem HasLipschitzSmoothness.lc_nonneg (h : HasLipschitzSmoothness P) (i : Fin m) :
    0 ≤ P.Lc i := h.2.1 i
theorem HasLipschitzSmoothness.f_differentiableAt (h : HasLipschitzSmoothness P)
    (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.f z.ofLp) (WithLp.toLp 2 x) :=
  h.2.2.1 x
theorem HasLipschitzSmoothness.c_differentiableAt (h : HasLipschitzSmoothness P) (i : Fin m)
    (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.c z.ofLp i) (WithLp.toLp 2 x) :=
  h.2.2.2.1 i x
theorem HasLipschitzSmoothness.grad_lipschitz (h : HasLipschitzSmoothness P) (x y : Fin n → ℝ) :
    l2Norm (exactGrad P.f x - exactGrad P.f y) ≤ P.Lf * l2Norm (x - y) := h.2.2.2.2.1 x y
theorem HasLipschitzSmoothness.jac_row_lipschitz (h : HasLipschitzSmoothness P) (i : Fin m)
    (x y : Fin n → ℝ) :
    l2Norm (exactGrad (fun z ↦ P.c z i) x - exactGrad (fun z ↦ P.c z i) y) ≤
      P.Lc i * l2Norm (x - y) := h.2.2.2.2.2 i x y

theorem HasBoundedNoise.εf_pos (h : HasBoundedNoise P) : 0 < P.εf := h.1
theorem HasBoundedNoise.εc_pos (h : HasBoundedNoise P) : 0 < P.εc := h.2.1
theorem HasBoundedNoise.εg_pos (h : HasBoundedNoise P) : 0 < P.εg := h.2.2.1
theorem HasBoundedNoise.εJ_pos (h : HasBoundedNoise P) : 0 < P.εJ := h.2.2.2.1
theorem HasBoundedNoise.f_bound (h : HasBoundedNoise P) (x : Fin n → ℝ) :
    |P.fTilde x - P.f x| ≤ P.εf := h.2.2.2.2.1 x
theorem HasBoundedNoise.c_bound (h : HasBoundedNoise P) (x : Fin n → ℝ) :
    l1Norm (P.cTilde x - P.c x) ≤ P.εc := h.2.2.2.2.2.1 x
theorem HasBoundedNoise.g_bound (h : HasBoundedNoise P) (x : Fin n → ℝ) :
    l2Norm (P.gTilde x - exactGrad P.f x) ≤ P.εg := h.2.2.2.2.2.2.1 x
theorem HasBoundedNoise.J_bound (h : HasBoundedNoise P) (x : Fin n → ℝ) :
    opNorm12 (P.JTilde x - exactJac P.c x) ≤ P.εJ := h.2.2.2.2.2.2.2 x

variable {bl bu γ : ℝ} {x : ℕ → Fin n → ℝ} {β : ℕ → ℝ}

theorem HasTrajectoryRegularity.bl_pos (h : HasTrajectoryRegularity P bl bu γ x β) :
    0 < bl := h.1
theorem HasTrajectoryRegularity.bl_le_beta (h : HasTrajectoryRegularity P bl bu γ x β) (k : ℕ) :
    bl ≤ β k := (h.2.1 k).1
theorem HasTrajectoryRegularity.beta_le_bu (h : HasTrajectoryRegularity P bl bu γ x β) (k : ℕ) :
    β k ≤ bu := (h.2.1 k).2
theorem HasTrajectoryRegularity.gamma_pos (h : HasTrajectoryRegularity P bl bu γ x β) :
    0 < γ := h.2.2.1
theorem HasTrajectoryRegularity.εJ_lt_gamma (h : HasTrajectoryRegularity P bl bu γ x β) :
    P.εJ < γ := h.2.2.2.1
theorem HasTrajectoryRegularity.sigmaMin_ge (h : HasTrajectoryRegularity P bl bu γ x β)
    (k : ℕ) : γ ≤ sigmaMin (exactJac P.c (x k)) := h.2.2.2.2.1 k
theorem HasTrajectoryRegularity.f_bdd (h : HasTrajectoryRegularity P bl bu γ x β) :
    ∃ Cf, ∀ k, |P.f (x k)| ≤ Cf := h.2.2.2.2.2.1
theorem HasTrajectoryRegularity.c_l2_bdd (h : HasTrajectoryRegularity P bl bu γ x β) :
    ∃ Cc2, ∀ k, l2Norm (P.c (x k)) ≤ Cc2 := h.2.2.2.2.2.2.1
theorem HasTrajectoryRegularity.g_l2_bdd (h : HasTrajectoryRegularity P bl bu γ x β) :
    ∃ Cg, ∀ k, l2Norm (exactGrad P.f (x k)) ≤ Cg := h.2.2.2.2.2.2.2.1
theorem HasTrajectoryRegularity.J_opNorm_bdd (h : HasTrajectoryRegularity P bl bu γ x β) :
    ∃ CJ, ∀ k, ‖exactJac P.c (x k)‖ ≤ CJ := h.2.2.2.2.2.2.2.2

/-- Existence of a nonnegative uniform $\ell_1$ bound on `{c(x_k)}` from trajectory regularity. -/
theorem HasTrajectoryRegularity.exists_c_l1_bound (h : HasTrajectoryRegularity P bl bu γ x β) :
    ∃ Cc, 0 ≤ Cc ∧ ∀ k, l1Norm (P.c (x k)) ≤ Cc := by
  obtain ⟨Cc2, hCc2⟩ := h.c_l2_bdd
  have h0 : 0 ≤ Cc2 := (l2Norm_nonneg _).trans (hCc2 0)
  refine ⟨m * Cc2, by positivity, fun k ↦ ?_⟩
  calc l1Norm (P.c (x k)) = ∑ i : Fin m, |P.c (x k) i| := l1Norm_def _
    _ ≤ ∑ _i : Fin m, Cc2 := Finset.sum_le_sum fun i _ ↦
        (abs_apply_le_linfNorm _ i).trans ((linfNorm_le_l2Norm _).trans (hCc2 k))
    _ = m * Cc2 := by simp

/-- Existence of a nonnegative uniform $\ell_2$ bound on `{g(x_k)}` from trajectory regularity. -/
theorem HasTrajectoryRegularity.exists_g_l2_bound (h : HasTrajectoryRegularity P bl bu γ x β) :
    ∃ Cg, 0 ≤ Cg ∧ ∀ k, l2Norm (exactGrad P.f (x k)) ≤ Cg := by
  obtain ⟨Cg, hCg⟩ := h.g_l2_bdd
  exact ⟨Cg, (l2Norm_nonneg _).trans (hCg 0), hCg⟩

/-- Under trajectory regularity and `0 ≤ piBar`, the exact merit sequence `{ϕ(x_k)}` is bounded
below. -/
theorem HasTrajectoryRegularity.bddBelow_exactMerit (h : HasTrajectoryRegularity P bl bu γ x β)
    {piBar : ℝ} (hπ : 0 ≤ piBar) :
    BddBelow (Set.range fun k ↦ exactMerit P.f P.c piBar (x k)) := by
  obtain ⟨Cf, hCf⟩ := h.f_bdd
  refine ⟨-Cf, ?_⟩; rintro _ ⟨k, rfl⟩
  dsimp only; rw [exactMerit_def]
  linarith [(abs_le.mp (hCf k)).1, mul_nonneg hπ (l1Norm_nonneg (P.c (x k)))]

end AssumptionProjections

/-- Nonnegativity of `totalLipschitz P piBar` under smoothness and nonnegative `piBar`. -/
theorem totalLipschitz_nonneg {m n : ℕ} {P : NoisyNLP m n} (hLip : HasLipschitzSmoothness P)
    {piBar : ℝ} (hπ : 0 ≤ piBar) : 0 ≤ totalLipschitz P piBar := by
  rw [totalLipschitz_def]; exact add_nonneg hLip.lf_nonneg (mul_nonneg hπ (l1Norm_nonneg _))

/-- Nonnegativity of `meritError P piBar` under bounded noise and nonnegative `piBar`. -/
theorem meritError_nonneg {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {piBar : ℝ} (hπ : 0 ≤ piBar) : 0 ≤ meritError P piBar := by
  rw [meritError_def]; exact add_nonneg hNoise.εf_pos.le (mul_nonneg hπ hNoise.εc_pos.le)

/-- **Exact $\ell_1$ merit-function descent lemma**: for all `0 ≤ π` and `0 ≤ α`,
`exactMerit P.f P.c π (x + α • d) - exactMerit P.f P.c π x` is bounded above by
`exactModel P.f P.c π x (α • d) + (1 / 2) * (P.Lf + π * l1Norm P.Lc) * α ^ 2 * l2Norm d ^ 2`. -/
theorem exactMerit_descent_lemma {m n : ℕ} {P : NoisyNLP m n} (hLip : HasLipschitzSmoothness P)
    {π α : ℝ} (hπ : 0 ≤ π) (hα : 0 ≤ α) (x d : Fin n → ℝ) :
    exactMerit P.f P.c π (x + α • d) - exactMerit P.f P.c π x ≤
      exactModel P.f P.c π x (α • d) +
        (1 / 2 : ℝ) * (P.Lf + π * l1Norm P.Lc) * α ^ 2 * l2Norm d ^ 2 := by
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let dE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 d
  have hf_rem :
      |P.f (x + α • d) - P.f x -
          α * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.f z.ofLp) xE dE| ≤
        (P.Lf / 2) * α ^ 2 * ‖dE‖ ^ 2 := by
    have hrem := Optimization.abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment
      (f := fun z : EuclideanSpace ℝ (Fin n) ↦ P.f z.ofLp) (S := Set.univ) (x := xE) (d := dE) hα
      (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ by
        simpa only [WithLp.toLp_ofLp] using hLip.f_differentiableAt z.ofLp)
      fun y _ z _ ↦ by
        have hgl := hLip.grad_lipschitz y.ofLp z.ofLp
        rwa [l2Norm_exactGrad_sub, l2Norm_def, WithLp.toLp_sub, WithLp.toLp_ofLp,
          WithLp.toLp_ofLp] at hgl
    simpa only [xE, dE, ← WithLp.toLp_smul, ← WithLp.toLp_add, WithLp.ofLp_toLp] using hrem
  have hf_up : P.f (x + α • d) - P.f x ≤
      exactGrad P.f x ⬝ᵥ (α • d) + (1 / 2 : ℝ) * P.Lf * α ^ 2 * l2Norm d ^ 2 := by
    have hle := (abs_le.mp hf_rem).2
    rw [← exactGrad_dotProduct P.f x d] at hle
    rw [dotProduct_smul, smul_eq_mul, l2Norm_def]; linarith
  have hc_rem : ∀ i : Fin m,
      |P.c (x + α • d) i - P.c x i -
          α * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.c z.ofLp i) xE dE| ≤
        (P.Lc i / 2) * α ^ 2 * ‖dE‖ ^ 2 := fun i ↦ by
    have hrem := Optimization.abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment
      (f := fun z : EuclideanSpace ℝ (Fin n) ↦ P.c z.ofLp i) (S := Set.univ) (x := xE) (d := dE) hα
      (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ by
        simpa only [WithLp.toLp_ofLp] using hLip.c_differentiableAt i z.ofLp)
      fun y _ z _ ↦ by
        have hgl := hLip.jac_row_lipschitz i y.ofLp z.ofLp
        rwa [l2Norm_exactGrad_sub, l2Norm_def, WithLp.toLp_sub, WithLp.toLp_ofLp,
          WithLp.toLp_ofLp] at hgl
    simpa only [xE, dE, ← WithLp.toLp_smul, ← WithLp.toLp_add, WithLp.ofLp_toLp] using hrem
  have hc_term : ∀ i : Fin m, |P.c (x + α • d) i| ≤
      |P.c x i + (exactJac P.c x *ᵥ (α • d)) i| +
        (1 / 2 : ℝ) * P.Lc i * α ^ 2 * l2Norm d ^ 2 := fun i ↦ by
    have hid : α * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.c z.ofLp i) xE dE =
        (exactJac P.c x *ᵥ (α • d)) i := by
      rw [← exactJac_mulVec_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hsplit : P.c (x + α • d) i =
        (P.c x i + (exactJac P.c x *ᵥ (α • d)) i) +
          (P.c (x + α • d) i - P.c x i -
            α * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ P.c z.ofLp i) xE dE) := by
      rw [hid]; ring
    have htri := (abs_add_le (P.c x i + (exactJac P.c x *ᵥ (α • d)) i) _).trans
      (add_le_add le_rfl (hc_rem i))
    rw [← hsplit] at htri; rw [l2Norm_def]; linarith
  have hLc_sum : l1Norm P.Lc = ∑ i : Fin m, P.Lc i := by
    rw [l1Norm_def]; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hLip.lc_nonneg i)
  have hc_sum : l1Norm (P.c (x + α • d)) ≤
      l1Norm (P.c x + exactJac P.c x *ᵥ (α • d)) +
        (1 / 2 : ℝ) * l1Norm P.Lc * α ^ 2 * l2Norm d ^ 2 := by
    calc l1Norm (P.c (x + α • d)) = ∑ i : Fin m, |P.c (x + α • d) i| := l1Norm_def _
      _ ≤ ∑ i : Fin m, (|P.c x i + (exactJac P.c x *ᵥ (α • d)) i| +
            (1 / 2 : ℝ) * P.Lc i * α ^ 2 * l2Norm d ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hc_term i
      _ = l1Norm (P.c x + exactJac P.c x *ᵥ (α • d)) +
            (1 / 2 : ℝ) * l1Norm P.Lc * α ^ 2 * l2Norm d ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
            ← hLc_sum, l1Norm_def (P.c x + exactJac P.c x *ᵥ (α • d))]; rfl
  rw [exactMerit_def, exactMerit_def, exactModel_def]
  linarith [mul_le_mul_of_nonneg_left hc_sum hπ]

/-- **Unit-step descent lemma**: when `0 ≤ π` and `0 ≤ α ≤ 1`,
`exactMerit P.f P.c π (x + α • d) - exactMerit P.f P.c π x` is bounded above by
`α * exactModel P.f P.c π x d + (1 / 2) * (P.Lf + π * l1Norm P.Lc) * α ^ 2 * l2Norm d ^ 2`. -/
theorem exactMerit_descent_lemma_unit {m n : ℕ} {P : NoisyNLP m n}
    (hLip : HasLipschitzSmoothness P) {π α : ℝ} (hπ : 0 ≤ π) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x d : Fin n → ℝ) :
    exactMerit P.f P.c π (x + α • d) - exactMerit P.f P.c π x ≤
      α * exactModel P.f P.c π x d +
        (1 / 2 : ℝ) * (P.Lf + π * l1Norm P.Lc) * α ^ 2 * l2Norm d ^ 2 :=
  (exactMerit_descent_lemma hLip hπ hα0 x d).trans
    (add_le_add (exactModel_convex_le P.f P.c hπ hα0 hα1 x d) le_rfl)

/-- Pointwise merit error bound `|noisyMerit ... x - exactMerit ... x| ≤ meritError P piBar`. -/
theorem abs_noisyMerit_sub_exactMerit_le {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {piBar : ℝ} (hπ : 0 ≤ piBar) (x : Fin n → ℝ) :
    |noisyMerit P.fTilde P.cTilde piBar x - exactMerit P.f P.c piBar x| ≤
      meritError P piBar := by
  have hsplit : noisyMerit P.fTilde P.cTilde piBar x - exactMerit P.f P.c piBar x =
      (P.fTilde x - P.f x) + piBar * (l1Norm (P.cTilde x) - l1Norm (P.c x)) := by
    rw [noisyMerit_def, exactMerit_def]; ring
  rw [hsplit, meritError_def]
  calc |(P.fTilde x - P.f x) + piBar * (l1Norm (P.cTilde x) - l1Norm (P.c x))|
      ≤ |P.fTilde x - P.f x| + |piBar * (l1Norm (P.cTilde x) - l1Norm (P.c x))| := abs_add_le _ _
    _ = |P.fTilde x - P.f x| + piBar * |l1Norm (P.cTilde x) - l1Norm (P.c x)| := by
          rw [abs_mul, abs_of_nonneg hπ]
    _ ≤ P.εf + piBar * l1Norm (P.cTilde x - P.c x) :=
          add_le_add (hNoise.f_bound x) (mul_le_mul_of_nonneg_left (abs_l1Norm_sub_le _ _) hπ)
    _ ≤ P.εf + piBar * P.εc := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hNoise.c_bound x) hπ)

/-- Noisy merit increment bounded by exact merit increment plus `2 * meritError P piBar`. -/
theorem noisyMerit_sub_le_exactMerit_sub_add {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {piBar : ℝ} (hπ : 0 ≤ piBar) (y x : Fin n → ℝ) :
    noisyMerit P.fTilde P.cTilde piBar y - noisyMerit P.fTilde P.cTilde piBar x ≤
      exactMerit P.f P.c piBar y - exactMerit P.f P.c piBar x + 2 * meritError P piBar := by
  linarith [(abs_le.mp (abs_noisyMerit_sub_exactMerit_le hNoise hπ y)).2,
    (abs_le.mp (abs_noisyMerit_sub_exactMerit_le hNoise hπ x)).1]

/-- Exact merit increment bounded by noisy merit increment plus `2 * meritError P piBar`. -/
theorem exactMerit_sub_le_noisyMerit_sub_add {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {piBar : ℝ} (hπ : 0 ≤ piBar) (y x : Fin n → ℝ) :
    exactMerit P.f P.c piBar y - exactMerit P.f P.c piBar x ≤
      noisyMerit P.fTilde P.cTilde piBar y - noisyMerit P.fTilde P.cTilde piBar x +
        2 * meritError P piBar := by
  linarith [(abs_le.mp (abs_noisyMerit_sub_exactMerit_le hNoise hπ y)).1,
    (abs_le.mp (abs_noisyMerit_sub_exactMerit_le hNoise hπ x)).2]

end AssumptionsAndDescent

/-! ### 3. Stationarity Measure and Noise Error Functions -/

section ErrorDefinitions

/-- Non-stationarity measure $\psi_\pi(x) = \frac{1}{b_u}\|P(x)g(x)\|^2 + \pi \tau \|c(x)\|_1$. -/
noncomputable def stationarityMeasure {m n : ℕ} (P : NoisyNLP m n) (bu π τ : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (1 / bu) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
    π * τ * l1Norm (P.c x)

/-- Pointwise model-decrease error term $E(x, \beta, \pi)$. -/
noncomputable def pointwiseError {m n : ℕ} (P : NoisyNLP m n) (γ τ β π : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  let g := exactGrad P.f x; let c := P.c x; let J := exactJac P.c x
  let η := 1 / γ; let δ := 1 / (γ - P.εJ)
  (1 / β) * (l2Norm g ^ 2 * η * P.εJ + P.εg * l2Norm g) + P.εg * δ * (l1Norm c + P.εc) +
    π * ((2 - τ) * P.εc +
      P.εJ * (δ * (l1Norm c + P.εc) +
        (1 / β) * (l2Norm (tangentialProj J *ᵥ g) + l2Norm g * η * P.εJ + P.εg)))

/-- Global upper bound $\epsilon_\ell$ on the discrepancy between exact and noisy linear models. -/
noncomputable def globalModelError {m n : ℕ} (P : NoisyNLP m n)
    (γ bl piBar Cg Cc : ℝ) : ℝ :=
  let η := 1 / γ; let δ := 1 / (γ - P.εJ)
  (P.εg + piBar * P.εJ) * (δ * (Cc + P.εc) + (1 / bl) * (Cg + Cg * η * P.εJ + P.εg)) +
    2 * piBar * P.εc

/-- Global upper bound $\mathcal{E}$ on the pointwise model-decrease error
$E(x, \beta, \bar\pi)$. -/
noncomputable def globalErrorBound {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl piBar Cg Cc : ℝ) : ℝ :=
  let η := 1 / γ; let δ := 1 / (γ - P.εJ)
  (1 / bl) * (Cg ^ 2 * η * P.εJ + P.εg * Cg) + P.εg * δ * (Cc + P.εc) +
    piBar * ((2 - τ) * P.εc +
      P.εJ * (δ * (Cc + P.εc) + (1 / bl) * (Cg + Cg * η * P.εJ + P.εg)))

/-- Threshold steplength $\hat\alpha(x)$ guaranteeing the relaxed Armijo condition for `α ≤ 1`. -/
noncomputable def alphaHat {m n : ℕ} (P : NoisyNLP m n)
    (γ τ β piBar θ₂ ν : ℝ) (x : Fin n → ℝ) : ℝ :=
  let g := exactGrad P.f x; let c := P.c x; let J := exactJac P.c x
  let η := 1 / γ; let δ := 1 / (γ - P.εJ); let L := totalLipschitz P piBar
  ((1 - ν) * θ₂ * ((1 / β) * l2Norm (tangentialProj J *ᵥ g) ^ 2 + piBar * τ * l1Norm c)) /
    ((L / 2) * (δ ^ 2 * (l1Norm c + P.εc) ^ 2 +
      (1 / β) ^ 2 * (l2Norm (tangentialProj J *ᵥ g) + l2Norm g * η * P.εJ + P.εg) ^ 2))

/-- Uniform positive lower bound on `alphaHat` when `stationarityMeasure P bu piBar τ x ≥ ψMin`. -/
noncomputable def alphaHatLowerBound {m n : ℕ} (P : NoisyNLP m n)
    (γ bl piBar θ₂ ν ψMin Cg Cc : ℝ) : ℝ :=
  let η := 1 / γ; let δ := 1 / (γ - P.εJ); let L := totalLipschitz P piBar
  ((1 - ν) * θ₂ * ψMin) /
    ((L / 2) * (δ ^ 2 * (Cc + P.εc) ^ 2 + (1 / bl) ^ 2 * (Cg + Cg * η * P.εJ + P.εg) ^ 2))

theorem stationarityMeasure_def {m n : ℕ} (P : NoisyNLP m n) (bu π τ : ℝ) (x : Fin n → ℝ) :
    stationarityMeasure P bu π τ x =
      (1 / bu) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
        π * τ * l1Norm (P.c x) := rfl

@[simp, grind =] theorem stationarityMeasure_zero_penalty {m n : ℕ} (P : NoisyNLP m n)
    (bu τ : ℝ) (x : Fin n → ℝ) :
    stationarityMeasure P bu 0 τ x =
      (1 / bu) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 := by
  simp [stationarityMeasure_def]

@[simp, grind =] theorem stationarityMeasure_zero_rows {n : ℕ} (P : NoisyNLP 0 n)
    (bu π τ : ℝ) (x : Fin n → ℝ) :
    stationarityMeasure P bu π τ x = (1 / bu) * l2Norm (exactGrad P.f x) ^ 2 := by
  have hc0 : P.c x = 0 := Subsingleton.elim _ _
  simp [stationarityMeasure_def, tangentialProj_zero_rows, hc0]

theorem pointwiseError_def {m n : ℕ} (P : NoisyNLP m n) (γ τ β π : ℝ) (x : Fin n → ℝ) :
    pointwiseError P γ τ β π x =
      (1 / β) * (l2Norm (exactGrad P.f x) ^ 2 * (1 / γ) * P.εJ +
          P.εg * l2Norm (exactGrad P.f x)) +
        P.εg * (1 / (γ - P.εJ)) * (l1Norm (P.c x) + P.εc) +
        π * ((2 - τ) * P.εc +
          P.εJ * ((1 / (γ - P.εJ)) * (l1Norm (P.c x) + P.εc) +
            (1 / β) * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
              l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg))) := rfl

@[simp, grind =] theorem pointwiseError_zero_penalty {m n : ℕ} (P : NoisyNLP m n)
    (γ τ β : ℝ) (x : Fin n → ℝ) :
    pointwiseError P γ τ β 0 x =
      (1 / β) * (l2Norm (exactGrad P.f x) ^ 2 * (1 / γ) * P.εJ +
          P.εg * l2Norm (exactGrad P.f x)) +
        P.εg * (1 / (γ - P.εJ)) * (l1Norm (P.c x) + P.εc) := by simp [pointwiseError_def]

theorem globalModelError_def {m n : ℕ} (P : NoisyNLP m n) (γ bl piBar Cg Cc : ℝ) :
    globalModelError P γ bl piBar Cg Cc =
      (P.εg + piBar * P.εJ) *
          ((1 / (γ - P.εJ)) * (Cc + P.εc) +
            (1 / bl) * (Cg + Cg * (1 / γ) * P.εJ + P.εg)) +
        2 * piBar * P.εc := rfl

@[simp, grind =] theorem globalModelError_zero_penalty {m n : ℕ} (P : NoisyNLP m n)
    (γ bl Cg Cc : ℝ) :
    globalModelError P γ bl 0 Cg Cc =
      P.εg * ((1 / (γ - P.εJ)) * (Cc + P.εc) +
        (1 / bl) * (Cg + Cg * (1 / γ) * P.εJ + P.εg)) := by simp [globalModelError_def]

theorem globalErrorBound_def {m n : ℕ} (P : NoisyNLP m n) (γ τ bl piBar Cg Cc : ℝ) :
    globalErrorBound P γ τ bl piBar Cg Cc =
      (1 / bl) * (Cg ^ 2 * (1 / γ) * P.εJ + P.εg * Cg) +
        P.εg * (1 / (γ - P.εJ)) * (Cc + P.εc) +
        piBar * ((2 - τ) * P.εc +
          P.εJ * ((1 / (γ - P.εJ)) * (Cc + P.εc) +
            (1 / bl) * (Cg + Cg * (1 / γ) * P.εJ + P.εg))) := rfl

@[simp, grind =] theorem globalErrorBound_zero_penalty {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl Cg Cc : ℝ) :
    globalErrorBound P γ τ bl 0 Cg Cc =
      (1 / bl) * (Cg ^ 2 * (1 / γ) * P.εJ + P.εg * Cg) +
        P.εg * (1 / (γ - P.εJ)) * (Cc + P.εc) := by simp [globalErrorBound_def]

theorem alphaHat_def {m n : ℕ} (P : NoisyNLP m n) (γ τ β piBar θ₂ ν : ℝ) (x : Fin n → ℝ) :
    alphaHat P γ τ β piBar θ₂ ν x =
      ((1 - ν) * θ₂ *
          ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
            piBar * τ * l1Norm (P.c x))) /
        ((totalLipschitz P piBar / 2) *
          ((1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
            (1 / β) ^ 2 *
              (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
                l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2)) := rfl

@[simp, grind =] theorem alphaHat_zero_theta {m n : ℕ} (P : NoisyNLP m n)
    (γ τ β piBar ν : ℝ) (x : Fin n → ℝ) :
    alphaHat P γ τ β piBar 0 ν x = 0 := by simp [alphaHat_def]

@[simp, grind =] theorem alphaHat_one_nu {m n : ℕ} (P : NoisyNLP m n)
    (γ τ β piBar θ₂ : ℝ) (x : Fin n → ℝ) :
    alphaHat P γ τ β piBar θ₂ 1 x = 0 := by simp [alphaHat_def]

theorem alphaHatLowerBound_def {m n : ℕ} (P : NoisyNLP m n)
    (γ bl piBar θ₂ ν ψMin Cg Cc : ℝ) :
    alphaHatLowerBound P γ bl piBar θ₂ ν ψMin Cg Cc =
      ((1 - ν) * θ₂ * ψMin) /
        ((totalLipschitz P piBar / 2) *
          ((1 / (γ - P.εJ)) ^ 2 * (Cc + P.εc) ^ 2 +
            (1 / bl) ^ 2 * (Cg + Cg * (1 / γ) * P.εJ + P.εg) ^ 2)) := rfl

@[simp, grind =] theorem alphaHatLowerBound_zero_theta {m n : ℕ} (P : NoisyNLP m n)
    (γ bl piBar ν ψMin Cg Cc : ℝ) :
    alphaHatLowerBound P γ bl piBar 0 ν ψMin Cg Cc = 0 := by simp [alphaHatLowerBound_def]

@[simp, grind =] theorem alphaHatLowerBound_one_nu {m n : ℕ} (P : NoisyNLP m n)
    (γ bl piBar θ₂ ψMin Cg Cc : ℝ) :
    alphaHatLowerBound P γ bl piBar θ₂ 1 ψMin Cg Cc = 0 := by simp [alphaHatLowerBound_def]

@[simp, grind =] theorem alphaHatLowerBound_zero_psi {m n : ℕ} (P : NoisyNLP m n)
    (γ bl piBar θ₂ ν Cg Cc : ℝ) :
    alphaHatLowerBound P γ bl piBar θ₂ ν 0 Cg Cc = 0 := by simp [alphaHatLowerBound_def]

/-- Nonnegativity of `stationarityMeasure`. -/
theorem stationarityMeasure_nonneg {m n : ℕ} (P : NoisyNLP m n) {bu π τ : ℝ}
    (hbu : 0 ≤ bu) (hπ : 0 ≤ π) (hτ : 0 ≤ τ) (x : Fin n → ℝ) :
    0 ≤ stationarityMeasure P bu π τ x := by
  rw [stationarityMeasure_def]
  have hc := l1Norm_nonneg (P.c x)
  positivity

/-- Monotonicity of the stationarity measure when `0 < β ≤ bu`. -/
theorem stationarityMeasure_le_beta_form {m n : ℕ} (P : NoisyNLP m n) {β bu : ℝ} (π τ : ℝ)
    (hβ : 0 < β) (hbu : β ≤ bu) (x : Fin n → ℝ) :
    stationarityMeasure P bu π τ x ≤
      (1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
        τ * π * l1Norm (P.c x) := by
  rw [stationarityMeasure_def, mul_comm π τ]
  gcongr

/-- Nonnegativity of `pointwiseError`. -/
theorem pointwiseError_nonneg {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ τ β π : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1) (hβ : 0 < β) (hπ : 0 ≤ π)
    (x : Fin n → ℝ) : 0 ≤ pointwiseError P γ τ β π x := by
  rw [pointwiseError_def]
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have h2τ : 0 ≤ 2 - τ := by linarith
  have hεc := hNoise.εc_pos.le; have hεg := hNoise.εg_pos.le; have hεJ := hNoise.εJ_pos.le
  have hg := l2Norm_nonneg (exactGrad P.f x); have hc := l1Norm_nonneg (P.c x)
  have hPg := l2Norm_nonneg (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x)
  positivity

/-- Nonnegativity of `globalModelError`. -/
theorem globalModelError_nonneg {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ bl piBar Cg Cc : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hbl : 0 < bl) (hπ : 0 ≤ piBar)
    (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc) : 0 ≤ globalModelError P γ bl piBar Cg Cc := by
  rw [globalModelError_def]
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have hεc := hNoise.εc_pos.le; have hεg := hNoise.εg_pos.le; have hεJ := hNoise.εJ_pos.le
  positivity

/-- Nonnegativity of `globalErrorBound`. -/
theorem globalErrorBound_nonneg {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ τ bl piBar Cg Cc : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1) (hbl : 0 < bl)
    (hπ : 0 ≤ piBar) (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc) :
    0 ≤ globalErrorBound P γ τ bl piBar Cg Cc := by
  rw [globalErrorBound_def]
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have h2τ : 0 ≤ 2 - τ := by linarith
  have hεc := hNoise.εc_pos.le; have hεg := hNoise.εg_pos.le; have hεJ := hNoise.εJ_pos.le
  positivity

/-- Uniform upper bound `pointwiseError P γ τ β piBar x ≤ globalErrorBound P γ τ bl piBar Cg Cc`. -/
theorem pointwiseError_le_globalErrorBound {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {γ τ bl β piBar Cg Cc : ℝ}
    (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hbl0 : 0 < bl) (hbl : bl ≤ β) (hπ : 0 ≤ piBar)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc) :
    pointwiseError P γ τ β piBar x ≤ globalErrorBound P γ τ bl piBar Cg Cc := by
  have hinj := injective_transpose_mulVec_of_sigmaMin_ge hγ hσ
  have hPg : l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ≤ Cg :=
    (l2Norm_tangentialProj_mulVec_le hinj _).trans hCg
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have hg0 := l2Norm_nonneg (exactGrad P.f x); have hc0 := l1Norm_nonneg (P.c x)
  have hPg0 := l2Norm_nonneg (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x)
  have hεc := hNoise.εc_pos.le; have hεg := hNoise.εg_pos.le; have hεJ := hNoise.εJ_pos.le
  have hη : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ.le
  have hβ_inv : 1 / β ≤ 1 / bl := one_div_le_one_div_of_le hbl0 hbl
  have hβ_inv0 : 0 ≤ 1 / β := one_div_nonneg.mpr (lt_of_lt_of_le hbl0 hbl).le
  rw [pointwiseError_def, globalErrorBound_def]
  gcongr

/-- Positivity of `alphaHatLowerBound`. -/
theorem alphaHatLowerBound_pos {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ bl piBar θ₂ ν ψMin Cg Cc : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hbl : 0 < bl)
    (hL : 0 < totalLipschitz P piBar) (hθ₂ : 0 < θ₂) (hν1 : ν < 1) (hψ : 0 < ψMin)
    (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc) :
    0 < alphaHatLowerBound P γ bl piBar θ₂ ν ψMin Cg Cc := by
  rw [alphaHatLowerBound_def]
  have hnum : 0 < (1 - ν) * θ₂ * ψMin := mul_pos (mul_pos (sub_pos.mpr hν1) hθ₂) hψ
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have hεc := hNoise.εc_pos; have hεg := hNoise.εg_pos; have hεJ := hNoise.εJ_pos.le
  have hη : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ.le
  have hbr : 0 < (1 / (γ - P.εJ)) ^ 2 * (Cc + P.εc) ^ 2 +
      (1 / bl) ^ 2 * (Cg + Cg * (1 / γ) * P.εJ + P.εg) ^ 2 := by positivity
  exact div_pos hnum (mul_pos (half_pos hL) hbr)

/-- Uniform lower bound `alphaHatLowerBound ≤ alphaHat` when `ψMin ≤ stationarityMeasure`. -/
theorem alphaHatLowerBound_le_alphaHat {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {γ τ bl β bu piBar θ₂ ν ψMin Cg Cc : ℝ}
    (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hbl0 : 0 < bl) (hbl : bl ≤ β) (hbu : β ≤ bu)
    (hL : 0 < totalLipschitz P piBar) (hθ₂ : 0 < θ₂) (hν1 : ν < 1)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc)
    (hψ0 : 0 < ψMin) (hψ : ψMin ≤ stationarityMeasure P bu piBar τ x) :
    alphaHatLowerBound P γ bl piBar θ₂ ν ψMin Cg Cc ≤ alphaHat P γ τ β piBar θ₂ ν x := by
  have hβ0 : 0 < β := lt_of_lt_of_le hbl0 hbl
  have hinj := injective_transpose_mulVec_of_sigmaMin_ge hγ hσ
  have hPg : l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ≤ Cg :=
    (l2Norm_tangentialProj_mulVec_le hinj _).trans hCg
  have hS_ge : ψMin ≤ (1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
      piBar * τ * l1Norm (P.c x) := by
    have hs := stationarityMeasure_le_beta_form P piBar τ hβ0 hbu x
    rw [mul_comm τ piBar] at hs
    exact hψ.trans hs
  have hnum_le : (1 - ν) * θ₂ * ψMin ≤
      (1 - ν) * θ₂ * ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
        piBar * τ * l1Norm (P.c x)) :=
    mul_le_mul_of_nonneg_left hS_ge (mul_nonneg (sub_pos.mpr hν1).le hθ₂.le)
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have hεc := hNoise.εc_pos; have hεg := hNoise.εg_pos.le; have hεJ := hNoise.εJ_pos.le
  have hη : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ.le
  have hc0 := l1Norm_nonneg (P.c x); have hg0 := l2Norm_nonneg (exactGrad P.f x)
  have hPg0 := l2Norm_nonneg (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x)
  have hβ_inv : 1 / β ≤ 1 / bl := one_div_le_one_div_of_le hbl0 hbl
  have hβ_inv0 : 0 ≤ 1 / β := one_div_nonneg.mpr hβ0.le
  have hdenom_pos : 0 < (totalLipschitz P piBar / 2) *
      ((1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
        (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
          l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2) :=
    mul_pos (half_pos hL) (by positivity)
  have hdenom_le : (totalLipschitz P piBar / 2) *
      ((1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
        (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
          l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2) ≤
      (totalLipschitz P piBar / 2) *
        ((1 / (γ - P.εJ)) ^ 2 * (Cc + P.εc) ^ 2 +
          (1 / bl) ^ 2 * (Cg + Cg * (1 / γ) * P.εJ + P.εg) ^ 2) := by gcongr
  have hnum_pos : 0 < (1 - ν) * θ₂ * ψMin := mul_pos (mul_pos (sub_pos.mpr hν1) hθ₂) hψ0
  rw [alphaHatLowerBound_def, alphaHat_def]
  exact div_le_div₀ (hnum_pos.le.trans hnum_le) hnum_le hdenom_pos hdenom_le

/-- Weakening from the `bu`-stationarity condition to the `β`-form condition. -/
theorem critical2_of_critical22 {m n : ℕ} {P : NoisyNLP m n}
    {γ bl β bu piBar τ θ₁ θ₂ ν Cg Cc : ℝ}
    (hβ : 0 < β) (hbu : β ≤ bu) (hθ : θ₂ < θ₁) (hν1 : ν < 1) {x : Fin n → ℝ}
    (hcrit : 2 * ν * globalModelError P γ bl piBar Cg Cc <
      (1 - ν) * (θ₁ - θ₂) * stationarityMeasure P bu piBar τ x) :
    2 * ν * globalModelError P γ bl piBar Cg Cc <
      (1 - ν) * (θ₁ - θ₂) *
        ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
          piBar * τ * l1Norm (P.c x)) := by
  have hs := stationarityMeasure_le_beta_form P piBar τ hβ hbu x
  rw [mul_comm τ piBar] at hs
  have hfac : 0 < (1 - ν) * (θ₁ - θ₂) := mul_pos (sub_pos.mpr hν1) (sub_pos.mpr hθ)
  exact hcrit.trans_le (mul_le_mul_of_nonneg_left hs hfac.le)

end ErrorDefinitions

/-! ### 4. SQP Step Bounds (Lemma 3.4) -/

section StepBounds

/-- **Normal step $\ell_2$-to-$\ell_2$ bound**:
`l2Norm (normalStep (P.JTilde x) (P.cTilde x)) ≤ (1 / (γ - P.εJ)) * l2Norm (P.cTilde x)`. -/
theorem normalStep_l2Norm_le_l2Norm {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    l2Norm (normalStep (P.JTilde x) (P.cTilde x)) ≤
      (1 / (γ - P.εJ)) * l2Norm (P.cTilde x) := by
  rw [normalStep_def, l2Norm_neg]
  exact l2Norm_rightInverse_mulVec_perturbed_le hγ hεJ_lt hσ (hNoise.J_bound x) (P.cTilde x)

/-- **Normal step noisy $\ell_1$ bound**:
`l2Norm (normalStep (P.JTilde x) (P.cTilde x)) ≤ (1 / (γ - P.εJ)) * l1Norm (P.cTilde x)`. -/
theorem normalStep_l2Norm_le_noisy {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    l2Norm (normalStep (P.JTilde x) (P.cTilde x)) ≤
      (1 / (γ - P.εJ)) * l1Norm (P.cTilde x) := by
  rw [normalStep_def, l2Norm_neg]
  exact l2Norm_rightInverse_mulVec_perturbed_le_l1 hγ hεJ_lt hσ (hNoise.J_bound x) (P.cTilde x)

/-- **Normal step exact-constraint bound**:
`l2Norm (normalStep (P.JTilde x) (P.cTilde x)) ≤ (1 / (γ - P.εJ)) * (l1Norm (P.c x) + P.εc)`. -/
theorem normalStep_l2Norm_le {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    l2Norm (normalStep (P.JTilde x) (P.cTilde x)) ≤
      (1 / (γ - P.εJ)) * (l1Norm (P.c x) + P.εc) := by
  have hc_le : l1Norm (P.cTilde x) ≤ l1Norm (P.c x) + P.εc := by
    calc l1Norm (P.cTilde x) = l1Norm (P.c x + (P.cTilde x - P.c x)) := by rw [add_sub_cancel]
      _ ≤ l1Norm (P.c x) + l1Norm (P.cTilde x - P.c x) := l1Norm_add_le _ _
      _ ≤ l1Norm (P.c x) + P.εc := add_le_add le_rfl (hNoise.c_bound x)
  have hδ : 0 ≤ 1 / (γ - P.εJ) := one_div_nonneg.mpr (sub_pos.mpr hεJ_lt).le
  exact (normalStep_l2Norm_le_noisy hNoise hγ hεJ_lt hσ).trans
    (mul_le_mul_of_nonneg_left hc_le hδ)

/-- Perturbation bound on the projected gradient:
`l2Norm (tangentialProj (P.JTilde x) *ᵥ P.gTilde x -`
`tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x)` is bounded above by
`l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg`. -/
theorem l2Norm_tangentialProj_mulVec_sub_le {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {γ : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    l2Norm (tangentialProj (P.JTilde x) *ᵥ P.gTilde x -
        tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ≤
      l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg := by
  let J := exactJac P.c x; let Jtilde := P.JTilde x
  let g := exactGrad P.f x; let gtilde := P.gTilde x
  have hinj' := injective_perturbed_transpose_mulVec hγ hεJ_lt hσ (hNoise.J_bound x)
  have hP_sub : ‖tangentialProj Jtilde - tangentialProj J‖ ≤ P.εJ / γ :=
    l2_opNorm_tangentialProj_sub_le hγ hNoise.εJ_pos.le hεJ_lt hσ (hNoise.J_bound x)
  have hP_one : ‖tangentialProj Jtilde‖ ≤ 1 := l2_opNorm_tangentialProj_le_one hinj'
  have hsplit : tangentialProj Jtilde *ᵥ gtilde - tangentialProj J *ᵥ g =
      (tangentialProj Jtilde - tangentialProj J) *ᵥ g + tangentialProj Jtilde *ᵥ (gtilde - g) := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
  calc l2Norm (tangentialProj Jtilde *ᵥ gtilde - tangentialProj J *ᵥ g)
      = l2Norm ((tangentialProj Jtilde - tangentialProj J) *ᵥ g +
          tangentialProj Jtilde *ᵥ (gtilde - g)) := by rw [hsplit]
    _ ≤ l2Norm ((tangentialProj Jtilde - tangentialProj J) *ᵥ g) +
          l2Norm (tangentialProj Jtilde *ᵥ (gtilde - g)) := l2Norm_add_le _ _
    _ ≤ ‖tangentialProj Jtilde - tangentialProj J‖ * l2Norm g +
          ‖tangentialProj Jtilde‖ * l2Norm (gtilde - g) :=
        add_le_add (l2Norm_mulVec_le_l2_opNorm _ _) (l2Norm_mulVec_le_l2_opNorm _ _)
    _ ≤ (P.εJ / γ) * l2Norm g + 1 * P.εg :=
        add_le_add (mul_le_mul_of_nonneg_right hP_sub (l2Norm_nonneg g))
          (mul_le_mul hP_one (hNoise.g_bound x) (l2Norm_nonneg _) zero_le_one)
    _ = l2Norm g * (1 / γ) * P.εJ + P.εg := by ring

/-- **Tangential step upper bound**: `l2Norm (tangentialStep β (P.JTilde x) (P.gTilde x))` is
bounded above by `(1 / β) * (‖P g‖₂ + ‖g‖₂ * (1 / γ) * P.εJ + P.εg)`. -/
theorem tangentialStep_l2Norm_le {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    l2Norm (tangentialStep β (P.JTilde x) (P.gTilde x)) ≤
      (1 / β) * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
        l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) := by
  have hP_proj : l2Norm (tangentialProj (P.JTilde x) *ᵥ P.gTilde x) ≤
      l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
        l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg := by
    calc l2Norm (tangentialProj (P.JTilde x) *ᵥ P.gTilde x)
        = l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x +
            (tangentialProj (P.JTilde x) *ᵥ P.gTilde x -
              tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x)) := by rw [add_sub_cancel]
      _ ≤ l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
            l2Norm (tangentialProj (P.JTilde x) *ᵥ P.gTilde x -
              tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) := l2Norm_add_le _ _
      _ ≤ l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
            (l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) :=
          add_le_add le_rfl (l2Norm_tangentialProj_mulVec_sub_le hNoise hγ hεJ_lt hσ)
      _ = _ := by ring
  have hβ_inv : 0 < 1 / β := one_div_pos.mpr hβ
  rw [tangentialStep_def, l2Norm_smul, abs_neg, abs_of_nonneg hβ_inv.le]
  exact mul_le_mul_of_nonneg_left hP_proj hβ_inv.le

/-- **Full SQP step bound**: `l2Norm (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x))` is bounded
above by the sum of the normal and tangential step bounds. -/
theorem sqpStep_l2Norm_le {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    l2Norm (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) ≤
      (1 / (γ - P.εJ)) * (l1Norm (P.c x) + P.εc) +
        (1 / β) * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
          l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) := by
  rw [sqpStep_def]
  exact (l2Norm_add_le _ _).trans
    (add_le_add (normalStep_l2Norm_le hNoise hγ hεJ_lt hσ)
      (tangentialStep_l2Norm_le hNoise hβ hγ hεJ_lt hσ))

/-- **Orthogonal squared step bound**: `l2Norm (sqpStep ...) ^ 2` is bounded above by the sum of
the squared normal and tangential step bounds. -/
theorem sqpStep_l2Norm_sq_le {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    l2Norm (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) ^ 2 ≤
      (1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
        (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
          l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2 := by
  have hinj' := injective_perturbed_transpose_mulVec hγ hεJ_lt hσ (hNoise.J_bound x)
  have hv_sq : l2Norm (normalStep (P.JTilde x) (P.cTilde x)) ^ 2 ≤
      (1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) (normalStep_l2Norm_le hNoise hγ hεJ_lt hσ) 2
  have hu_sq : l2Norm (tangentialStep β (P.JTilde x) (P.gTilde x)) ^ 2 ≤
      (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
        l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) (tangentialStep_l2Norm_le hNoise hβ hγ hεJ_lt hσ) 2
  rw [l2Norm_sqpStep_sq hinj']; exact add_le_add hv_sq hu_sq

end StepBounds

/-! ### 5. Model Decrease and Criticality Corollaries (Lemma 3.5, Corollaries 3.6--3.7) -/

section ModelDecrease

/-- Quadratic-form identity `g ⬝ᵥ (P g) = ‖P g‖^2` for `exactGrad` and `tangentialProj`. -/
theorem exactGrad_dotProduct_tangentialProj {m n : ℕ} (P : NoisyNLP m n) {γ : ℝ}
    (hγ : 0 < γ) {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    exactGrad P.f x ⬝ᵥ (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) =
      l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 :=
  dotProduct_tangentialProj_eq_l2Norm_sq (injective_transpose_mulVec_of_sigmaMin_ge hγ hσ) _

/-- **Exact linear model decrease**: when `π ≥ (1 / (1 - τ)) * ‖λ̂‖_∞` (`τ < 1`),
`exactModel P.f P.c π x (sqpStep ...)` is bounded above by
`-(1 / β) * ‖P g‖^2 - τ * π * ‖c‖_1 + pointwiseError P γ τ β π x`. -/
theorem exactModel_sqpStep_le {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {β γ τ π : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ π) :
    exactModel P.f P.c π x (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) ≤
      -(1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 -
        τ * π * l1Norm (P.c x) + pointwiseError P γ τ β π x := by
  let g := exactGrad P.f x; let c := P.c x; let J := exactJac P.c x
  let gtilde := P.gTilde x; let ctilde := P.cTilde x; let Jtilde := P.JTilde x
  let v := normalStep Jtilde ctilde; let u := tangentialStep β Jtilde gtilde
  let d := sqpStep β Jtilde gtilde ctilde
  have hinj := injective_transpose_mulVec_of_sigmaMin_ge hγ hσ
  have hinj' := injective_perturbed_transpose_mulVec hγ hεJ_lt hσ (hNoise.J_bound x)
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hπ_nonneg : 0 ≤ π :=
    (mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg _)).trans hπ
  have hc_lin : l1Norm (c + J *ᵥ d) ≤ P.εc + P.εJ * l2Norm d := by
    have hfeas : ctilde + Jtilde *ᵥ d = 0 := mulVec_sqpStep_add_eq_zero hinj' gtilde ctilde
    have hsplit : c + J *ᵥ d = (c - ctilde) + (J - Jtilde) *ᵥ d := by
      calc c + J *ᵥ d = c + J *ᵥ d - (ctilde + Jtilde *ᵥ d) := by rw [hfeas, sub_zero]
        _ = (c - ctilde) + (J - Jtilde) *ᵥ d := by rw [Matrix.sub_mulVec]; abel
    have hJneg : opNorm12 (J - Jtilde) ≤ P.εJ := by
      simpa only [← neg_sub Jtilde J, opNorm12_neg] using hNoise.J_bound x
    have hcneg : l1Norm (c - ctilde) ≤ P.εc := by
      simpa only [← neg_sub ctilde c, l1Norm_neg] using hNoise.c_bound x
    calc l1Norm (c + J *ᵥ d) = l1Norm ((c - ctilde) + (J - Jtilde) *ᵥ d) := by rw [hsplit]
      _ ≤ l1Norm (c - ctilde) + l1Norm ((J - Jtilde) *ᵥ d) := l1Norm_add_le _ _
      _ ≤ P.εc + opNorm12 (J - Jtilde) * l2Norm d :=
          add_le_add hcneg (l1Norm_mulVec_le_opNorm12 _ _)
      _ ≤ P.εc + P.εJ * l2Norm d :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hJneg (l2Norm_nonneg d))
  have hc_lin2 : l1Norm (c + J *ᵥ d) ≤
      P.εc + P.εJ * ((1 / (γ - P.εJ)) * (l1Norm c + P.εc) +
        (1 / β) * (l2Norm (tangentialProj J *ᵥ g) + l2Norm g * (1 / γ) * P.εJ + P.εg)) :=
    hc_lin.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sqpStep_l2Norm_le hNoise hβ hγ hεJ_lt hσ) hNoise.εJ_pos.le))
  have hgu : g ⬝ᵥ u ≤ -(1 / β) * l2Norm (tangentialProj J *ᵥ g) ^ 2 +
      (1 / β) * (l2Norm g ^ 2 * (1 / γ) * P.εJ + P.εg * l2Norm g) := by
    have hP_proj : -(g ⬝ᵥ (tangentialProj Jtilde *ᵥ gtilde)) ≤
        -(g ⬝ᵥ (tangentialProj J *ᵥ g)) + (l2Norm g ^ 2 * (1 / γ) * P.εJ + P.εg * l2Norm g) := by
      have hsub : -(g ⬝ᵥ (tangentialProj Jtilde *ᵥ gtilde)) =
          -(g ⬝ᵥ (tangentialProj J *ᵥ g)) +
            g ⬝ᵥ (tangentialProj J *ᵥ g - tangentialProj Jtilde *ᵥ gtilde) := by
        rw [dotProduct_sub]; ring
      have herr : g ⬝ᵥ (tangentialProj J *ᵥ g - tangentialProj Jtilde *ᵥ gtilde) ≤
          l2Norm g ^ 2 * (1 / γ) * P.εJ + P.εg * l2Norm g := by
        have hcs := (le_abs_self _).trans (abs_dotProduct_le_l2Norm_mul_l2Norm g
          (tangentialProj J *ᵥ g - tangentialProj Jtilde *ᵥ gtilde))
        have hdiff : l2Norm (tangentialProj J *ᵥ g - tangentialProj Jtilde *ᵥ gtilde) ≤
            l2Norm g * (1 / γ) * P.εJ + P.εg := by
          simpa only [← neg_sub (tangentialProj Jtilde *ᵥ gtilde), l2Norm_neg] using
            l2Norm_tangentialProj_mulVec_sub_le hNoise hγ hεJ_lt hσ
        calc g ⬝ᵥ (tangentialProj J *ᵥ g - tangentialProj Jtilde *ᵥ gtilde)
            ≤ l2Norm g * l2Norm (tangentialProj J *ᵥ g - tangentialProj Jtilde *ᵥ gtilde) := hcs
          _ ≤ l2Norm g * (l2Norm g * (1 / γ) * P.εJ + P.εg) :=
              mul_le_mul_of_nonneg_left hdiff (l2Norm_nonneg g)
          _ = l2Norm g ^ 2 * (1 / γ) * P.εJ + P.εg * l2Norm g := by ring
      linarith
    have hgu_eq : g ⬝ᵥ u = (1 / β) * -(g ⬝ᵥ (tangentialProj Jtilde *ᵥ gtilde)) := by
      simp only [u, tangentialStep_def, dotProduct_smul, smul_eq_mul]; ring
    rw [hgu_eq, ← dotProduct_tangentialProj_eq_l2Norm_sq hinj g]
    linarith [mul_le_mul_of_nonneg_left hP_proj (one_div_nonneg.mpr hβ.le)]
  have hgv_err : (g - gtilde) ⬝ᵥ v ≤ P.εg * ((1 / (γ - P.εJ)) * (l1Norm c + P.εc)) := by
    have hgneg : l2Norm (g - gtilde) ≤ P.εg := by
      simpa only [← neg_sub gtilde g, l2Norm_neg] using hNoise.g_bound x
    calc (g - gtilde) ⬝ᵥ v ≤ |(g - gtilde) ⬝ᵥ v| := le_abs_self _
      _ ≤ l2Norm (g - gtilde) * l2Norm v := abs_dotProduct_le_l2Norm_mul_l2Norm _ _
      _ ≤ P.εg * ((1 / (γ - P.εJ)) * (l1Norm c + P.εc)) :=
          mul_le_mul hgneg (normalStep_l2Norm_le hNoise hγ hεJ_lt hσ)
            (l2Norm_nonneg v) hNoise.εg_pos.le
  have hgv_main : gtilde ⬝ᵥ v ≤ (1 - τ) * π * (l1Norm c + P.εc) := by
    have hlam_eq : -(gtilde ⬝ᵥ v) = leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde := by
      have hsymm : ((Jtilde * Jtildeᵀ)⁻¹)ᵀ = (Jtilde * Jtildeᵀ)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← dotProduct_neg, show -v = Jtildeᵀ *ᵥ ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde) by
          simp [v, normalStep_def, rightInverse_def, Matrix.mulVec_mulVec]]
      calc gtilde ⬝ᵥ (Jtildeᵀ *ᵥ ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde))
          = (gtilde ᵥ* Jtildeᵀ) ⬝ᵥ ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde) := dotProduct_mulVec _ _ _
        _ = (Jtilde *ᵥ gtilde) ⬝ᵥ ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde) := by
            rw [Matrix.vecMul_transpose]
        _ = ((Jtilde *ᵥ gtilde) ᵥ* (Jtilde * Jtildeᵀ)⁻¹) ⬝ᵥ ctilde := dotProduct_mulVec _ _ _
        _ = leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde := by
            nth_rw 1 [← hsymm]
            rw [Matrix.vecMul_transpose, leastSquaresMultiplier_def]
    have hgv_eq : gtilde ⬝ᵥ v = -(leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde) := by linarith
    have hc_tilde_le : l1Norm ctilde ≤ l1Norm c + P.εc := by
      calc l1Norm ctilde = l1Norm (c + (ctilde - c)) := by rw [add_sub_cancel]
        _ ≤ l1Norm c + l1Norm (ctilde - c) := l1Norm_add_le _ _
        _ ≤ l1Norm c + P.εc := add_le_add le_rfl (hNoise.c_bound x)
    have hlam_le : linfNorm (leastSquaresMultiplier Jtilde gtilde) ≤ (1 - τ) * π := by
      have h1 := mul_le_mul_of_nonneg_left hπ h1τ.le
      rwa [one_div, mul_inv_cancel_left₀ h1τ.ne'] at h1
    calc gtilde ⬝ᵥ v = -(leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde) := hgv_eq
      _ ≤ |leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde| := neg_le_abs _
      _ ≤ linfNorm (leastSquaresMultiplier Jtilde gtilde) * l1Norm ctilde :=
          abs_dotProduct_le_linfNorm_mul_l1Norm _ _
      _ ≤ ((1 - τ) * π) * (l1Norm c + P.εc) :=
          mul_le_mul hlam_le hc_tilde_le (l1Norm_nonneg _) (mul_nonneg h1τ.le hπ_nonneg)
      _ = (1 - τ) * π * (l1Norm c + P.εc) := by ring
  have hgd : g ⬝ᵥ d = g ⬝ᵥ u + gtilde ⬝ᵥ v + (g - gtilde) ⬝ᵥ v := by
    have hg_split : g ⬝ᵥ v = gtilde ⬝ᵥ v + (g - gtilde) ⬝ᵥ v := by rw [sub_dotProduct]; ring
    rw [show d = v + u from sqpStep_def _ _ _ _, dotProduct_add, hg_split]; ring
  rw [exactModel_def, hgd, pointwiseError_def]
  linarith [mul_le_mul_of_nonneg_left hc_lin2 hπ_nonneg]

/-- **Sufficient model decrease under pointwise criticality**. -/
theorem exactModel_sqpStep_le_of_critical1 {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {β γ τ π θ₁ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ π)
    (hcrit : pointwiseError P γ τ β π x ≤
      (1 - θ₁) * ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
        τ * π * l1Norm (P.c x))) :
    exactModel P.f P.c π x (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) ≤
      -θ₁ * ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
        τ * π * l1Norm (P.c x)) := by
  linarith [exactModel_sqpStep_le hNoise hβ hγ hεJ_lt hτ1 hσ hπ]

/-- **Sufficient model decrease (`β`-form)** under the `stationarityMeasure` threshold. -/
theorem exactModel_sqpStep_le_of_critical11 {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {β bu γ τ π θ₁ : ℝ}
    (hβ : 0 < β) (hbu : β ≤ bu) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1) (hθ₁1 : θ₁ < 1)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ π)
    (hcrit : pointwiseError P γ τ β π x / (1 - θ₁) ≤ stationarityMeasure P bu π τ x) :
    exactModel P.f P.c π x (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) ≤
      -θ₁ * ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
        τ * π * l1Norm (P.c x)) := by
  have h1θ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁1
  have hcrit1 : pointwiseError P γ τ β π x ≤
      (1 - θ₁) * ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
        τ * π * l1Norm (P.c x)) :=
    ((div_le_iff₀' h1θ).mp hcrit).trans
      (mul_le_mul_of_nonneg_left (stationarityMeasure_le_beta_form P π τ hβ hbu x) h1θ.le)
  exact exactModel_sqpStep_le_of_critical1 hNoise hβ hγ hεJ_lt hτ1 hσ hπ hcrit1

/-- **Sufficient model decrease** in terms of `stationarityMeasure`. -/
theorem exactModel_sqpStep_le_neg_mul_stationarityMeasure {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {β bu γ τ π θ₁ : ℝ}
    (hβ : 0 < β) (hbu : β ≤ bu) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1)
    (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1) {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ π)
    (hcrit : pointwiseError P γ τ β π x / (1 - θ₁) ≤ stationarityMeasure P bu π τ x) :
    exactModel P.f P.c π x (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) ≤
      -θ₁ * stationarityMeasure P bu π τ x := by
  have h1 := exactModel_sqpStep_le_of_critical11 hNoise hβ hbu hγ hεJ_lt hτ1 hθ₁1 hσ hπ hcrit
  have h2 := mul_le_mul_of_nonneg_left (stationarityMeasure_le_beta_form P π τ hβ hbu x) hθ₁0
  linarith

end ModelDecrease

/-! ### 6. Model Discrepancy and Relaxed Armijo Line Search (Theorem 3.8) -/

section LineSearch

/-- General bound on `|noisyModel - exactModel|` in terms of `l2Norm d`. -/
theorem abs_noisyModel_sub_exactModel_le_of_l2Norm {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {π : ℝ} (hπ : 0 ≤ π) (x d : Fin n → ℝ) :
    |noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) π d - exactModel P.f P.c π x d| ≤
      (P.εg + π * P.εJ) * l2Norm d + 2 * π * P.εc := by
  have hsplit : noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) π d -
      exactModel P.f P.c π x d =
      (P.gTilde x - exactGrad P.f x) ⬝ᵥ d +
        π * (l1Norm (P.cTilde x + P.JTilde x *ᵥ d) - l1Norm (P.c x + exactJac P.c x *ᵥ d)) +
        π * (l1Norm (P.c x) - l1Norm (P.cTilde x)) := by
    rw [noisyModel_def, exactModel_def, sub_dotProduct]; ring
  have hg : |(P.gTilde x - exactGrad P.f x) ⬝ᵥ d| ≤ P.εg * l2Norm d :=
    (abs_dotProduct_le_l2Norm_mul_l2Norm _ d).trans
      (mul_le_mul_of_nonneg_right (hNoise.g_bound x) (l2Norm_nonneg d))
  have hc1 : |l1Norm (P.cTilde x + P.JTilde x *ᵥ d) - l1Norm (P.c x + exactJac P.c x *ᵥ d)| ≤
      P.εc + P.εJ * l2Norm d := by
    have hdiff : (P.cTilde x + P.JTilde x *ᵥ d) - (P.c x + exactJac P.c x *ᵥ d) =
        (P.cTilde x - P.c x) + (P.JTilde x - exactJac P.c x) *ᵥ d := by
      rw [Matrix.sub_mulVec]; abel
    calc |l1Norm (P.cTilde x + P.JTilde x *ᵥ d) - l1Norm (P.c x + exactJac P.c x *ᵥ d)|
        ≤ l1Norm ((P.cTilde x + P.JTilde x *ᵥ d) - (P.c x + exactJac P.c x *ᵥ d)) :=
            abs_l1Norm_sub_le _ _
      _ = l1Norm ((P.cTilde x - P.c x) + (P.JTilde x - exactJac P.c x) *ᵥ d) := by rw [hdiff]
      _ ≤ l1Norm (P.cTilde x - P.c x) + l1Norm ((P.JTilde x - exactJac P.c x) *ᵥ d) :=
            l1Norm_add_le _ _
      _ ≤ P.εc + opNorm12 (P.JTilde x - exactJac P.c x) * l2Norm d :=
            add_le_add (hNoise.c_bound x) (l1Norm_mulVec_le_opNorm12 _ _)
      _ ≤ P.εc + P.εJ * l2Norm d :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (hNoise.J_bound x) (l2Norm_nonneg d))
  have hc2 : |l1Norm (P.c x) - l1Norm (P.cTilde x)| ≤ P.εc := by
    calc |l1Norm (P.c x) - l1Norm (P.cTilde x)| ≤ l1Norm (P.c x - P.cTilde x) :=
          abs_l1Norm_sub_le _ _
      _ = l1Norm (P.cTilde x - P.c x) := by rw [← neg_sub (P.cTilde x), l1Norm_neg]
      _ ≤ P.εc := hNoise.c_bound x
  rw [hsplit]
  calc |(P.gTilde x - exactGrad P.f x) ⬝ᵥ d +
          π * (l1Norm (P.cTilde x + P.JTilde x *ᵥ d) - l1Norm (P.c x + exactJac P.c x *ᵥ d)) +
          π * (l1Norm (P.c x) - l1Norm (P.cTilde x))|
      ≤ |(P.gTilde x - exactGrad P.f x) ⬝ᵥ d +
            π * (l1Norm (P.cTilde x + P.JTilde x *ᵥ d) - l1Norm (P.c x + exactJac P.c x *ᵥ d))| +
          |π * (l1Norm (P.c x) - l1Norm (P.cTilde x))| := abs_add_le _ _
    _ ≤ (|(P.gTilde x - exactGrad P.f x) ⬝ᵥ d| +
            |π * (l1Norm (P.cTilde x + P.JTilde x *ᵥ d) -
              l1Norm (P.c x + exactJac P.c x *ᵥ d))|) +
          |π * (l1Norm (P.c x) - l1Norm (P.cTilde x))| := add_le_add (abs_add_le _ _) le_rfl
    _ = |(P.gTilde x - exactGrad P.f x) ⬝ᵥ d| +
          π * |l1Norm (P.cTilde x + P.JTilde x *ᵥ d) - l1Norm (P.c x + exactJac P.c x *ᵥ d)| +
          π * |l1Norm (P.c x) - l1Norm (P.cTilde x)| := by rw [abs_mul, abs_mul, abs_of_nonneg hπ]
    _ ≤ P.εg * l2Norm d + π * (P.εc + P.εJ * l2Norm d) + π * P.εc := by gcongr
    _ = (P.εg + π * P.εJ) * l2Norm d + 2 * π * P.εc := by ring

/-- **Pointwise model discrepancy**: bound on `|noisyModel - exactModel|` at the SQP step in terms
of `c x` and `g x`. -/
theorem abs_noisyModel_sub_exactModel_le_pointwise {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {β γ π : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ)
    (hπ : 0 ≤ π) {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    |noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) π
          (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) -
        exactModel P.f P.c π x (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x))| ≤
      (P.εg + π * P.εJ) *
          ((1 / (γ - P.εJ)) * (l1Norm (P.c x) + P.εc) +
            (1 / β) * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
              l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg)) +
        2 * π * P.εc := by
  have h0 : 0 ≤ P.εg + π * P.εJ := add_nonneg hNoise.εg_pos.le (mul_nonneg hπ hNoise.εJ_pos.le)
  exact (abs_noisyModel_sub_exactModel_le_of_l2Norm hNoise hπ x _).trans
    (add_le_add (mul_le_mul_of_nonneg_left (sqpStep_l2Norm_le hNoise hβ hγ hεJ_lt hσ) h0) le_rfl)

/-- **Global model discrepancy**: uniform bound
`|noisyModel - exactModel| ≤ globalModelError P γ bl π Cg Cc`. -/
theorem abs_noisyModel_sub_exactModel_le {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {bl β γ π Cg Cc : ℝ}
    (hbl0 : 0 < bl) (hbl : bl ≤ β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hπ : 0 ≤ π)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc) :
    |noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) π
          (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) -
        exactModel P.f P.c π x (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x))| ≤
      globalModelError P γ bl π Cg Cc := by
  have hβ0 : 0 < β := lt_of_lt_of_le hbl0 hbl
  have hinj := injective_transpose_mulVec_of_sigmaMin_ge hγ hσ
  have hPg : l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ≤ Cg :=
    (l2Norm_tangentialProj_mulVec_le hinj _).trans hCg
  have hpw := abs_noisyModel_sub_exactModel_le_pointwise hNoise hβ0 hγ hεJ_lt hπ hσ
  have h0 : 0 ≤ P.εg + π * P.εJ := add_nonneg hNoise.εg_pos.le (mul_nonneg hπ hNoise.εJ_pos.le)
  have hδ : 0 ≤ 1 / (γ - P.εJ) := one_div_nonneg.mpr (sub_pos.mpr hεJ_lt).le
  have hη : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ.le
  have hεJ := hNoise.εJ_pos.le; have hεg := hNoise.εg_pos.le
  have hg0 := l2Norm_nonneg (exactGrad P.f x)
  have hPg0 := l2Norm_nonneg (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x)
  have hβ_inv : 1 / β ≤ 1 / bl := one_div_le_one_div_of_le hbl0 hbl
  have hβ_inv0 : 0 ≤ 1 / β := one_div_nonneg.mpr hβ0.le
  have hCg0 : 0 ≤ Cg := hg0.trans hCg
  rw [globalModelError_def]
  exact hpw.trans (by gcongr)

/-- **Denominator-free relaxed Armijo decrease** (valid for `0 ≤ L` and `0 ≤ α ≤ 1`). -/
theorem relaxedArmijo_of_quad_bound {m n : ℕ} {P : NoisyNLP m n}
    (hLip : HasLipschitzSmoothness P) (hNoise : HasBoundedNoise P)
    {bl β bu γ τ piBar θ₁ θ₂ ν εR Cg Cc α : ℝ}
    (hbl0 : 0 < bl) (hbl : bl ≤ β) (hbu : β ≤ bu)
    (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1) (hθ₁1 : θ₁ < 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hεR : 2 * meritError P piBar ≤ εR)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ piBar)
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc)
    (hcrit1 : pointwiseError P γ τ β piBar x / (1 - θ₁) ≤ stationarityMeasure P bu piBar τ x)
    (hcrit2 : 2 * ν * globalModelError P γ bl piBar Cg Cc ≤
      (1 - ν) * (θ₁ - θ₂) *
        ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
          piBar * τ * l1Norm (P.c x)))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hquad : (totalLipschitz P piBar / 2) * α *
        ((1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
          (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
            l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2) ≤
      (1 - ν) * θ₂ *
        ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
          piBar * τ * l1Norm (P.c x))) :
    let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
    noisyMerit P.fTilde P.cTilde piBar (x + α • d) ≤
      noisyMerit P.fTilde P.cTilde piBar x +
        ν * α * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d + εR := by
  dsimp only
  let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
  let S := (1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
    piBar * τ * l1Norm (P.c x)
  have hβ0 : 0 < β := lt_of_lt_of_le hbl0 hbl
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hπ_nonneg : 0 ≤ piBar :=
    (mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg _)).trans hπ
  have hL_nonneg : 0 ≤ totalLipschitz P piBar := totalLipschitz_nonneg hLip hπ_nonneg
  have hCg0 : 0 ≤ Cg := (l2Norm_nonneg _).trans hCg
  have hCc0 : 0 ≤ Cc := (l1Norm_nonneg _).trans hCc
  have hεl_nonneg : 0 ≤ globalModelError P γ bl piBar Cg Cc :=
    globalModelError_nonneg hNoise hγ hεJ_lt hbl0 hπ_nonneg hCg0 hCc0
  have hmerit := noisyMerit_sub_le_exactMerit_sub_add hNoise hπ_nonneg (x + α • d) x
  have hdesc := exactMerit_descent_lemma_unit hLip hπ_nonneg hα0 hα1 x d
  rw [← totalLipschitz_def] at hdesc
  have hsq := sqpStep_l2Norm_sq_le hNoise hβ0 hγ hεJ_lt hσ
  have hquad_term : (1 / 2 : ℝ) * totalLipschitz P piBar * α ^ 2 * l2Norm d ^ 2 ≤
      (1 - ν) * θ₂ * α * S := by
    have hcoeff : 0 ≤ (1 / 2 : ℝ) * totalLipschitz P piBar * α ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsq hcoeff
    have h2 : (1 / 2 : ℝ) * totalLipschitz P piBar * α ^ 2 *
        ((1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
          (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
            l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2) =
        α * ((totalLipschitz P piBar / 2) * α *
          ((1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
            (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
              l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2)) := by ring
    linarith [mul_le_mul_of_nonneg_left hquad hα0]
  have hmod_diff := (abs_le.mp
    (abs_noisyModel_sub_exactModel_le hNoise hbl0 hbl hγ hεJ_lt hπ_nonneg hσ hCg hCc)).1
  have hmod_le : exactModel P.f P.c piBar x d ≤
      noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d +
        globalModelError P γ bl piBar Cg Cc := by linarith
  have hmod_neg : exactModel P.f P.c piBar x d ≤ -θ₁ * S := by
    simpa only [S, mul_comm τ piBar] using
      exactModel_sqpStep_le_of_critical11 hNoise hβ0 hbu hγ hεJ_lt hτ1 hθ₁1 hσ hπ hcrit1
  have hsplit_mod : α * exactModel P.f P.c piBar x d =
      ν * α * exactModel P.f P.c piBar x d + (1 - ν) * α * exactModel P.f P.c piBar x d := by ring
  have hpart1 : ν * α * exactModel P.f P.c piBar x d ≤
      ν * α * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d +
        2 * ν * α * globalModelError P γ bl piBar Cg Cc := by
    have h1 := mul_le_mul_of_nonneg_left hmod_le (mul_nonneg hν0 hα0)
    have hpos : 0 ≤ ν * α * globalModelError P γ bl piBar Cg Cc :=
      mul_nonneg (mul_nonneg hν0 hα0) hεl_nonneg
    linarith
  have hpart2 : (1 - ν) * α * exactModel P.f P.c piBar x d ≤ -(1 - ν) * α * θ₁ * S := by
    linarith [mul_le_mul_of_nonneg_left hmod_neg (mul_nonneg (sub_nonneg.mpr hν1) hα0)]
  linarith [mul_le_mul_of_nonneg_left hcrit2 hα0]

/-- **Relaxed Armijo line-search guarantee** under `0 ≤ α ≤ 1` and `α < alphaHat`. -/
theorem relaxedArmijo_of_lt_alphaHat {m n : ℕ} {P : NoisyNLP m n}
    (hLip : HasLipschitzSmoothness P) (hNoise : HasBoundedNoise P)
    {bl β bu γ τ piBar θ₁ θ₂ ν εR Cg Cc α : ℝ}
    (hbl0 : 0 < bl) (hbl : bl ≤ β) (hbu : β ≤ bu)
    (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1) (hθ₁1 : θ₁ < 1)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hL : 0 < totalLipschitz P piBar)
    (hεR : 2 * meritError P piBar ≤ εR)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ piBar)
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc)
    (hcrit1 : pointwiseError P γ τ β piBar x / (1 - θ₁) ≤ stationarityMeasure P bu piBar τ x)
    (hcrit2 : 2 * ν * globalModelError P γ bl piBar Cg Cc <
      (1 - ν) * (θ₁ - θ₂) *
        ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
          piBar * τ * l1Norm (P.c x)))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hα_lt : α < alphaHat P γ τ β piBar θ₂ ν x) :
    let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
    noisyMerit P.fTilde P.cTilde piBar (x + α • d) ≤
      noisyMerit P.fTilde P.cTilde piBar x +
        ν * α * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d + εR := by
  have hβ0 : 0 < β := lt_of_lt_of_le hbl0 hbl
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have hεc := hNoise.εc_pos; have hεg := hNoise.εg_pos.le; have hεJ := hNoise.εJ_pos.le
  have hη : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ.le
  have hc0 := l1Norm_nonneg (P.c x); have hg0 := l2Norm_nonneg (exactGrad P.f x)
  have hPg0 := l2Norm_nonneg (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x)
  have hdenom_pos : 0 < (totalLipschitz P piBar / 2) *
      ((1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
        (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
          l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2) :=
    mul_pos (half_pos hL) (by positivity)
  rw [alphaHat_def, lt_div_iff₀ hdenom_pos] at hα_lt
  exact relaxedArmijo_of_quad_bound hLip hNoise hbl0 hbl hbu hγ hεJ_lt hτ1 hθ₁1 hν0.le hν1.le
    hεR hσ hπ hCg hCc hcrit1 hcrit2.le hα0 hα1 (by linarith)

end LineSearch

end Papers.arxiv_2110_04355
