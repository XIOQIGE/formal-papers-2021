module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Touraj Nikazad and Mahdi Mirzapour,
"A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation", arXiv:2104.14832 (v1), https://arxiv.org/abs/2104.14832 (J. Nonlinear Convex
Anal. 22(4), 801-817, 2021). Original paper copyright (c) 2021 Touraj Nikazad and Mahdi
Mirzapour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_14832.StringAveraging

/-!
# Weak Convergence, Single-String Rate Comparison, and Two-String Projection Witness

Formalizes Theorem 3.4 (``, Eqs. ``, ``, ``,
``, ``, ``), the single-string ($E = 1$) rate comparison
with Cegielski--Censor (``, ``), and a concrete two-string orthogonal
projection witness on $\mathbb{R}^2$ from Section 3 of Touraj Nikazad and Mahdi Mirzapour,
*A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation* (`arXiv:2104.14832v1`).
-/

@[expose] public section

namespace Papers.arxiv_2104_14832

open Filter Topology
open MonotoneOperator
open scoped InnerProductSpace NNReal

/-! ### Descent Inequalities, Fejér Monotonicity, and Weak Convergence (Theorem 3.4) -/

section WeakConvergence

variable {H τ : Type*} [Fintype τ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma two_mul_inner_eq_neg_midpoint (S : H → H) (x z : H) :
    2 * ⟪x - z, S x - x⟫_ℝ = -2 * ⟪z - (1 / 2 : ℝ) • (S x + x), S x - x⟫_ℝ - ‖S x - x‖ ^ 2 := by
  have hxz : x - z = -(z - x) := by abel
  rw [inner_sub_midpoint_eq, hxz, inner_neg_left]; ring

/-- Non-strict inner-product bound for $T_{\sigma_{\max}, 1}$ when $\lambda \ge 0$ and
$z \in \mathrm{Fix}(\sum_t \omega_t U_t)$. -/
theorem two_mul_inner_sub_genRelax_maxStepSize_le {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) (x : H)
    {z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) :
    2 * lam * ⟪x - z, genRelax (maxStepSize ω U) 1 (weightedAvgOp ω U) x - x⟫_ℝ ≤
      -lam * ‖genRelax (maxStepSize ω U) 1 (weightedAvgOp ω U) x - x‖ ^ 2 := by
  set Tσ := genRelax (maxStepSize ω U) 1 (weightedAvgOp ω U)
  have hsqne := isStrictlyQuasiNonexpansive_genRelax_maxStepSize hω_pos hω_sum hU hfix
  have hz_Tσ : z ∈ Function.fixedPoints Tσ := by
    rwa [fixedPoints_genRelax (fun y ↦ maxStepSize_pos (fun t ↦ (hω_pos t).le) hω_sum U y)
      one_ne_zero]
  have hmid := isQuasiNonexpansive_iff_inner_nonneg.mp hsqne.isQuasiNonexpansive x z hz_Tσ
  have hid := two_mul_inner_eq_neg_midpoint Tσ x z
  linarith [mul_le_mul_of_nonneg_left (by linarith : 2 * ⟪x - z, Tσ x - x⟫_ℝ ≤ -‖Tσ x - x‖ ^ 2)
    hlam]

private lemma two_mul_inner_sub_genRelax_maxStepSize_lt {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) {lam : ℝ} (hlam : 0 < lam)
    {x : H} (hx : x ∉ Function.fixedPoints (weightedAvgOp ω U))
    {z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) :
    2 * lam * ⟪x - z, genRelax (maxStepSize ω U) 1 (weightedAvgOp ω U) x - x⟫_ℝ <
      -lam * ‖genRelax (maxStepSize ω U) 1 (weightedAvgOp ω U) x - x‖ ^ 2 := by
  set Tσ := genRelax (maxStepSize ω U) 1 (weightedAvgOp ω U)
  have hsqne := isStrictlyQuasiNonexpansive_genRelax_maxStepSize hω_pos hω_sum hU hfix
  have hfix_eq := fixedPoints_genRelax
    (fun y ↦ maxStepSize_pos (fun t ↦ (hω_pos t).le) hω_sum U y)
    (lam := 1) one_ne_zero (weightedAvgOp ω U)
  have hmid := isStrictlyQuasiNonexpansive_iff_inner_pos.mp hsqne
    x (hfix_eq.symm ▸ hx) z (hfix_eq.symm ▸ hz)
  have hid := two_mul_inner_eq_neg_midpoint Tσ x z
  linarith [mul_lt_mul_of_pos_left (by linarith : 2 * ⟪x - z, Tσ x - x⟫_ℝ < -‖Tσ x - x‖ ^ 2) hlam]

private lemma norm_genRelax_one_sub_self_sq (σ : H → ℝ) (T : H → H) (x : H) :
    ‖genRelax σ 1 T x - x‖ ^ 2 = (σ x) ^ 2 * ‖T x - x‖ ^ 2 := by
  rw [genRelax_sub_self, one_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma step_sq_alg (lam s r : ℝ) :
    -lam * (s ^ 2 * r) + lam ^ 2 * (s ^ 2 * r) = -(lam * (1 - lam) * s ^ 2 * r) := by ring

/-- One-step squared-norm inequality in terms of $\sigma_{\max}(x)^2 \|T(x) - x\|^2$. -/
theorem norm_genRelax_maxStepSize_sub_sq_le_step {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) (x : H)
    {z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) :
    ‖genRelax (maxStepSize ω U) lam (weightedAvgOp ω U) x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - lam * (1 - lam) * (maxStepSize ω U x) ^ 2 *
        ‖weightedAvgOp ω U x - x‖ ^ 2 := by
  have hexp := norm_genRelax_sub_sq (maxStepSize ω U) lam (weightedAvgOp ω U) x z
  have hin := two_mul_inner_sub_genRelax_maxStepSize_le hω_pos hω_sum hU hfix hlam x hz
  have halg := step_sq_alg lam (maxStepSize ω U x) (‖weightedAvgOp ω U x - x‖ ^ 2)
  rw [norm_genRelax_one_sub_self_sq] at hexp hin; linarith

/-- Strict one-step squared-norm inequality in terms of $\sigma_{\max}(x)^2 \|T(x) - x\|^2$. -/
theorem norm_genRelax_maxStepSize_sub_sq_lt_step {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) {lam : ℝ} (hlam : 0 < lam)
    {x : H} (hx : x ∉ Function.fixedPoints (weightedAvgOp ω U))
    {z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) :
    ‖genRelax (maxStepSize ω U) lam (weightedAvgOp ω U) x - z‖ ^ 2 <
      ‖x - z‖ ^ 2 - lam * (1 - lam) * (maxStepSize ω U x) ^ 2 *
        ‖weightedAvgOp ω U x - x‖ ^ 2 := by
  have hexp := norm_genRelax_sub_sq (maxStepSize ω U) lam (weightedAvgOp ω U) x z
  have hin := two_mul_inner_sub_genRelax_maxStepSize_lt hω_pos hω_sum hU hfix hlam hx hz
  have halg := step_sq_alg lam (maxStepSize ω U x) (‖weightedAvgOp ω U x - x‖ ^ 2)
  rw [norm_genRelax_one_sub_self_sq] at hexp hin; linarith

private lemma sum_norm_sub_sq_le_maxStepSize_sq_mul {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) (x : H) :
    ∑ t, ω t * ‖U t x - x‖ ^ 2 ≤ (maxStepSize ω U x) ^ 2 * ‖weightedAvgOp ω U x - x‖ ^ 2 := by
  classical
  by_cases hx : x ∈ Function.fixedPoints (weightedAvgOp ω U)
  · have hx_inter : x ∈ ⋂ t, Function.fixedPoints (U t) := by
      rwa [← fixedPoints_weightedAvgOp hω_pos hω_sum hU hfix]
    have hsum_zero : ∑ t, ω t * ‖U t x - x‖ ^ 2 = 0 := Finset.sum_eq_zero fun t _ ↦ by
      rw [Function.mem_fixedPoints_iff.mp (Set.mem_iInter.mp hx_inter t), sub_self, norm_zero]; ring
    rw [hsum_zero]; positivity
  · have hne : weightedAvgOp ω U x - x ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hx (Function.mem_fixedPoints_iff.mpr heq)
    have hden_pos : 0 < ‖weightedAvgOp ω U x - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have h1 : 1 ≤ maxStepSize ω U x := one_le_maxStepSize (fun t ↦ (hω_pos t).le) hω_sum U x
    have hmul_eq : maxStepSize ω U x * ‖weightedAvgOp ω U x - x‖ ^ 2 =
        ∑ t, ω t * ‖U t x - x‖ ^ 2 := by
      rw [maxStepSize_of_notMem_fixedPoints hx, div_mul_cancel₀ _ hden_pos.ne']
    have hsum_nonneg : 0 ≤ ∑ t, ω t * ‖U t x - x‖ ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hω_pos t).le (sq_nonneg _)
    calc ∑ t, ω t * ‖U t x - x‖ ^ 2
        = 1 * (maxStepSize ω U x * ‖weightedAvgOp ω U x - x‖ ^ 2) := by rw [one_mul, hmul_eq]
      _ ≤ maxStepSize ω U x * (maxStepSize ω U x * ‖weightedAvgOp ω U x - x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (hmul_eq.symm ▸ hsum_nonneg)
      _ = (maxStepSize ω U x) ^ 2 * ‖weightedAvgOp ω U x - x‖ ^ 2 := by ring

private lemma sum_sq_alg (lam s r : ℝ) :
    lam * (1 - lam) * (s ^ 2 * r) = lam * (1 - lam) * s ^ 2 * r := by ring

/-- Componentwise one-step squared-norm descent inequality for `maxStepSize` on $[0, 1]$. -/
theorem norm_genRelax_maxStepSize_sub_sq_le_sum {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (x : H) {z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) :
    ‖genRelax (maxStepSize ω U) lam (weightedAvgOp ω U) x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - lam * (1 - lam) * ∑ t, ω t * ‖U t x - x‖ ^ 2 := by
  have hstep := norm_genRelax_maxStepSize_sub_sq_le_step hω_pos hω_sum hU hfix hlam0 x hz
  have hmul := mul_le_mul_of_nonneg_left
    (sum_norm_sub_sq_le_maxStepSize_sq_mul hω_pos hω_sum hU hfix x)
    (mul_nonneg hlam0 (sub_nonneg.mpr hlam1))
  have halg := sum_sq_alg lam (maxStepSize ω U x) (‖weightedAvgOp ω U x - x‖ ^ 2)
  linarith

/-- Strict componentwise one-step squared-norm descent inequality for `maxStepSize` on
$\lambda \in (0, 1)$ outside $\mathrm{Fix}(\sum_t \omega_t U_t)$. -/
theorem norm_genRelax_maxStepSize_sub_sq_lt_sum {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {x : H} (hx : x ∉ Function.fixedPoints (weightedAvgOp ω U))
    {z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) :
    ‖genRelax (maxStepSize ω U) lam (weightedAvgOp ω U) x - z‖ ^ 2 <
      ‖x - z‖ ^ 2 - lam * (1 - lam) * ∑ t, ω t * ‖U t x - x‖ ^ 2 := by
  have hstep := norm_genRelax_maxStepSize_sub_sq_lt_step hω_pos hω_sum hU hfix hlam0 hx hz
  have hmul := mul_le_mul_of_nonneg_left
    (sum_norm_sub_sq_le_maxStepSize_sq_mul hω_pos hω_sum hU hfix x)
    (mul_nonneg hlam0.le (sub_nonneg.mpr hlam1.le))
  have halg := sum_sq_alg lam (maxStepSize ω U x) (‖weightedAvgOp ω U x - x‖ ^ 2)
  linarith

/-- Averaged-residual one-step squared-norm descent inequality for `maxStepSize` on $[0, 1]$. -/
theorem norm_genRelax_maxStepSize_sub_sq_le {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (x : H) {z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) :
    ‖genRelax (maxStepSize ω U) lam (weightedAvgOp ω U) x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - lam * (1 - lam) * ‖weightedAvgOp ω U x - x‖ ^ 2 := by
  have hsum := norm_genRelax_maxStepSize_sub_sq_le_sum hω_pos hω_sum hU hfix hlam0 hlam1 x hz
  have hmul := mul_le_mul_of_nonneg_left
    (norm_weightedAvgOp_sub_sq_le_sum (fun t ↦ (hω_pos t).le) hω_sum U x)
    (mul_nonneg hlam0 (sub_nonneg.mpr hlam1))
  linarith

/-- Strict averaged-residual one-step squared-norm descent inequality for `maxStepSize`. -/
theorem norm_genRelax_maxStepSize_sub_sq_lt {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {x : H} (hx : x ∉ Function.fixedPoints (weightedAvgOp ω U))
    {z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) :
    ‖genRelax (maxStepSize ω U) lam (weightedAvgOp ω U) x - z‖ ^ 2 <
      ‖x - z‖ ^ 2 - lam * (1 - lam) * ‖weightedAvgOp ω U x - x‖ ^ 2 := by
  have hsum := norm_genRelax_maxStepSize_sub_sq_lt_sum hω_pos hω_sum hU hfix hlam0 hlam1 hx hz
  have hmul := mul_le_mul_of_nonneg_left
    (norm_weightedAvgOp_sub_sq_le_sum (fun t ↦ (hω_pos t).le) hω_sum U x)
    (mul_nonneg hlam0.le (sub_nonneg.mpr hlam1.le))
  linarith

/-- Fejér monotonicity of `genRelaxIter` with `maxStepSize ω U` and $\lambda_k \in [0, 1]$. -/
theorem isFejerMonotone_genRelaxIter_maxStepSize {ω : τ → ℝ} {U : τ → H → H} {lam : ℕ → ℝ}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hlam : ∀ k, lam k ∈ Set.Icc 0 1) (x₀ : H) :
    Metric.IsFejerMonotone (Function.fixedPoints (weightedAvgOp ω U))
      (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀) := by
  rw [Metric.isFejerMonotone_iff]; intro z hz k
  rw [dist_eq_norm, dist_eq_norm, genRelaxIter_succ]
  set xk := genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k
  have hstep := norm_genRelax_maxStepSize_sub_sq_le hω_pos hω_sum hU hfix
    (hlam k).1 (hlam k).2 xk hz
  have hnonneg : 0 ≤ lam k * (1 - lam k) * ‖weightedAvgOp ω U xk - xk‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)) (sq_nonneg _)
  have habs := sq_le_sq.mp (by linarith :
    ‖genRelax (maxStepSize ω U) (lam k) (weightedAvgOp ω U) xk - z‖ ^ 2 ≤ ‖xk - z‖ ^ 2)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma tendsto_weighted_sum_sq_genRelaxIter_zero {ω : τ → ℝ} {U : τ → H → H} {lam : ℕ → ℝ}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hlam : ∀ k, lam k ∈ Set.Icc 0 1) (x₀ : H) :
    Tendsto (fun k ↦ lam k * (1 - lam k) * ∑ t, ω t *
      ‖U t (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) -
        genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨z, hz_inter⟩ := hfix
  have hz : z ∈ Function.fixedPoints (weightedAvgOp ω U) := by
    rwa [fixedPoints_weightedAvgOp hω_pos hω_sum hU ⟨z, hz_inter⟩]
  set x := genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀
  refine (quasi_fejer_additive (u := fun k ↦ ‖x k - z‖ ^ 2)
    (b := fun k ↦ lam k * (1 - lam k) * ∑ t, ω t * ‖U t (x k) - x k‖ ^ 2) (ε := 0)
    (fun _ ↦ sq_nonneg _) (fun k ↦ mul_nonneg (mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2))
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hω_pos t).le (sq_nonneg _)))
    (fun _ ↦ le_rfl) (fun k ↦ ?_) summable_zero).2.1
  simp only [x, genRelaxIter_succ, Pi.zero_apply, add_zero]
  exact norm_genRelax_maxStepSize_sub_sq_le_sum hω_pos hω_sum hU ⟨z, hz_inter⟩
    (hlam k).1 (hlam k).2 (x k) hz

private lemma mem_Icc_zero_one_of_mem_Icc_eps {ε lam : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2))
    (hlam : lam ∈ Set.Icc ε (1 - ε)) : lam ∈ Set.Icc 0 1 :=
  ⟨hε.1.le.trans hlam.1, hlam.2.trans (by linarith [hε.1])⟩

private lemma sq_le_mul_sub_of_mem_Icc {ε lam : ℝ} (hε : 0 ≤ ε)
    (hlam : lam ∈ Set.Icc ε (1 - ε)) : ε ^ 2 ≤ lam * (1 - lam) := by
  rw [sq]; exact mul_le_mul hlam.1 (by linarith [hlam.2]) hε (hε.trans hlam.1)

/-- Componentwise asymptotic regularity in norm: $\|U_t(x_k) - x_k\| \to 0$ when
$\varepsilon \in (0, 1/2)$ and $\lambda_k \in [\varepsilon, 1 - \varepsilon]$. -/
theorem tendsto_norm_apply_sub_genRelaxIter_zero {ω : τ → ℝ} {U : τ → H → H} {ε : ℝ} {lam : ℕ → ℝ}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) (t : τ) :
    Tendsto (fun k ↦ ‖U t (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) -
      genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k‖) atTop (𝓝 0) := by
  classical
  have hlam01 : ∀ k, lam k ∈ Set.Icc 0 1 := fun k ↦ mem_Icc_zero_one_of_mem_Icc_eps hε (hlam k)
  have hdis := tendsto_weighted_sum_sq_genRelaxIter_zero hω_pos hω_sum hU hfix hlam01 x₀
  set x := genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀
  refine tendsto_norm_zero_of_mul_sq_le (v := fun k ↦ U t (x k) - x k)
    (mul_pos (sq_pos_of_pos hε.1) (hω_pos t)) (fun k ↦ ?_) hdis
  have hsingle : ω t * ‖U t (x k) - x k‖ ^ 2 ≤ ∑ s, ω s * ‖U s (x k) - x k‖ ^ 2 :=
    Finset.single_le_sum (f := fun s ↦ ω s * ‖U s (x k) - x k‖ ^ 2)
      (fun s _ ↦ mul_nonneg (hω_pos s).le (sq_nonneg _)) (Finset.mem_univ t)
  calc (ε ^ 2 * ω t) * ‖U t (x k) - x k‖ ^ 2
      = ε ^ 2 * (ω t * ‖U t (x k) - x k‖ ^ 2) := by ring
    _ ≤ (lam k * (1 - lam k)) * ∑ s, ω s * ‖U s (x k) - x k‖ ^ 2 :=
        mul_le_mul (sq_le_mul_sub_of_mem_Icc hε.1.le (hlam k)) hsingle
          (mul_nonneg (hω_pos t).le (sq_nonneg _))
          (mul_nonneg (hlam01 k).1 (sub_nonneg.mpr (hlam01 k).2))

/-- Componentwise asymptotic regularity: $U_t(x_k) - x_k \to 0$ when $\varepsilon \in (0, 1/2)$
and $\lambda_k \in [\varepsilon, 1 - \varepsilon]$. -/
theorem tendsto_apply_sub_genRelaxIter_zero {ω : τ → ℝ} {U : τ → H → H} {ε : ℝ} {lam : ℕ → ℝ}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) (t : τ) :
    Tendsto (fun k ↦ U t (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) -
      genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_norm_apply_sub_genRelaxIter_zero hω_pos hω_sum hU hfix hε hlam x₀ t)

/-- Asymptotic regularity of the averaged operator in norm: $\|\sum_t \omega_t U_t(x_k) - x_k\|
\to 0$ when $\varepsilon \in (0, 1/2)$ and $\lambda_k \in [\varepsilon, 1 - \varepsilon]$. -/
theorem tendsto_norm_weightedAvgOp_sub_genRelaxIter_zero {ω : τ → ℝ} {U : τ → H → H}
    {ε : ℝ} {lam : ℕ → ℝ} (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) :
    Tendsto (fun k ↦ ‖weightedAvgOp ω U
        (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) -
      genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k‖) atTop (𝓝 0) := by
  have hlam01 : ∀ k, lam k ∈ Set.Icc 0 1 := fun k ↦ mem_Icc_zero_one_of_mem_Icc_eps hε (hlam k)
  have hdis := tendsto_weighted_sum_sq_genRelaxIter_zero hω_pos hω_sum hU hfix hlam01 x₀
  set x := genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀
  refine tendsto_norm_zero_of_mul_sq_le (v := fun k ↦ weightedAvgOp ω U (x k) - x k)
    (sq_pos_of_pos hε.1) (fun k ↦ ?_) hdis
  exact mul_le_mul (sq_le_mul_sub_of_mem_Icc hε.1.le (hlam k))
    (norm_weightedAvgOp_sub_sq_le_sum (fun t ↦ (hω_pos t).le) hω_sum U (x k))
    (sq_nonneg _) (mul_nonneg (hlam01 k).1 (sub_nonneg.mpr (hlam01 k).2))

/-- Asymptotic regularity of the averaged operator: $\sum_t \omega_t U_t(x_k) - x_k \to 0$ when
$\varepsilon \in (0, 1/2)$ and $\lambda_k \in [\varepsilon, 1 - \varepsilon]$. -/
theorem tendsto_weightedAvgOp_sub_genRelaxIter_zero {ω : τ → ℝ} {U : τ → H → H}
    {ε : ℝ} {lam : ℕ → ℝ} (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) :
    Tendsto (fun k ↦ weightedAvgOp ω U
        (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) -
      genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_norm_weightedAvgOp_sub_genRelaxIter_zero hω_pos hω_sum hU hfix hε hlam x₀)

/-- Weak convergence of generalized relaxation with adaptive step size `maxStepSize ω U` in a real
Hilbert space to a unique fixed point $x^* \in \mathrm{Fix}(T)$. -/
theorem existsUnique_tendsto_toWeakSpace_genRelaxIter_maxStepSize [CompleteSpace H]
    {ω : τ → ℝ} {U : τ → H → H} {ε : ℝ} {lam : ℕ → ℝ}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε))
    (hdemi : IsDemiclosedAtZero (fun x ↦ weightedAvgOp ω U x - x) ∨
      ∀ t, IsDemiclosedAtZero (fun x ↦ U t x - x)) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints (weightedAvgOp ω U) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H
        (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hfix_eq := fixedPoints_weightedAvgOp hω_pos hω_sum hU hfix
  have hfejer := isFejerMonotone_genRelaxIter_maxStepSize hω_pos hω_sum hU hfix
    (fun k ↦ mem_Icc_zero_one_of_mem_Icc_eps hε (hlam k)) x₀
  refine hfejer.existsUnique_mem_and_tendsto_toWeakSpace (hfix_eq.symm ▸ hfix) fun φ hφ z hz ↦ ?_
  rcases hdemi with hdemiT | hdemiU
  · have hres := (tendsto_weightedAvgOp_sub_genRelaxIter_zero hω_pos hω_sum hU hfix hε hlam
      x₀).comp hφ.tendsto_atTop
    exact Function.mem_fixedPoints_iff.mpr
      (sub_eq_zero.mp (isDemiclosedAtZero_iff.mp hdemiT _ z hz hres))
  · rw [hfix_eq, Set.mem_iInter]; intro t
    have hres := (tendsto_apply_sub_genRelaxIter_zero hω_pos hω_sum hU hfix hε hlam x₀ t).comp
      hφ.tendsto_atTop
    exact Function.mem_fixedPoints_iff.mpr
      (sub_eq_zero.mp (isDemiclosedAtZero_iff.mp (hdemiU t) _ z hz hres))

/-- Existential weak convergence theorem for generalized relaxation with `maxStepSize ω U`. -/
theorem exists_tendsto_toWeakSpace_genRelaxIter_maxStepSize [CompleteSpace H]
    {ω : τ → ℝ} {U : τ → H → H} {ε : ℝ} {lam : ℕ → ℝ}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε))
    (hdemi : IsDemiclosedAtZero (fun x ↦ weightedAvgOp ω U x - x) ∨
      ∀ t, IsDemiclosedAtZero (fun x ↦ U t x - x)) (x₀ : H) :
    ∃ xStar ∈ Function.fixedPoints (weightedAvgOp ω U),
      Tendsto (fun k ↦ toWeakSpace ℝ H
        (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, ⟨hmem, hlim⟩, -⟩ := existsUnique_tendsto_toWeakSpace_genRelaxIter_maxStepSize
    hω_pos hω_sum hU hfix hε hlam hdemi x₀
  exact ⟨xStar, hmem, hlim⟩

end WeakConvergence

section StringAvgConvergence

variable {H ι τ : Type*} [Fintype τ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {T : ι → H → H} {strings : τ → List ι} {ω : τ → ℝ} {ε : ℝ} {lam : ℕ → ℝ}

/-- Weak convergence of the generalized-relaxation string-averaging method in a real Hilbert space
to a unique common fixed point $x^* \in \mathrm{Fix}(\mathrm{stringAvgOp}(T, \mathrm{strings},
\omega)) = \bigcap_i \mathrm{Fix}(T_i)$. -/
theorem existsUnique_tendsto_toWeakSpace_stringAvgOp (hcover : ∀ i : ι, ∃ t : τ, i ∈ strings t)
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hT : ∀ i, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε))
    (hdemi : IsDemiclosedAtZero (fun x ↦ stringAvgOp T strings ω x - x) ∨
      ∀ t, IsDemiclosedAtZero (fun x ↦ stringCompOp T (strings t) x - x)) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints (stringAvgOp T strings ω) ∧
      xStar ∈ (⋂ i, Function.fixedPoints (T i)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H
        (genRelaxIter (maxStepSize ω (fun t ↦ stringCompOp T (strings t))) lam
          (stringAvgOp T strings ω) x₀ k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  let U : τ → H → H := fun t ↦ stringCompOp T (strings t)
  have hU := isStrictlyQuasiNonexpansive_stringCompOp_of_common strings hT hfix
  have hfix_U : (⋂ t, Function.fixedPoints (U t)).Nonempty := by
    rwa [biInter_fixedPoints_stringCompOp_eq hcover hT hfix]
  have hfix_avg := fixedPoints_stringAvgOp hcover hω_pos hω_sum hT hfix
  obtain ⟨xStar, ⟨hmem, hlim⟩, huniq⟩ := existsUnique_tendsto_toWeakSpace_genRelaxIter_maxStepSize
    hω_pos hω_sum hU hfix_U hε hlam hdemi x₀
  rw [← stringAvgOp_def] at hmem hlim
  exact ⟨xStar, ⟨hmem, hfix_avg ▸ hmem, hlim⟩, fun y ⟨hy_mem, _, hy_lim⟩ ↦ huniq y ⟨hy_mem, hy_lim⟩⟩

/-- Existential weak convergence theorem for the generalized-relaxation string-averaging method in
a real Hilbert space. -/
theorem exists_tendsto_toWeakSpace_stringAvgOp (hcover : ∀ i : ι, ∃ t : τ, i ∈ strings t)
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hT : ∀ i, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε))
    (hdemi : IsDemiclosedAtZero (fun x ↦ stringAvgOp T strings ω x - x) ∨
      ∀ t, IsDemiclosedAtZero (fun x ↦ stringCompOp T (strings t) x - x)) (x₀ : H) :
    ∃ xStar ∈ Function.fixedPoints (stringAvgOp T strings ω),
      xStar ∈ (⋂ i, Function.fixedPoints (T i)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H
          (genRelaxIter (maxStepSize ω (fun t ↦ stringCompOp T (strings t))) lam
            (stringAvgOp T strings ω) x₀ k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, ⟨hmem, hinter, hlim⟩, -⟩ :=
    existsUnique_tendsto_toWeakSpace_stringAvgOp hcover hω_pos hω_sum hT hfix hε hlam hdemi x₀
  exact ⟨xStar, hmem, hinter, hlim⟩

/-- Weak convergence specialization of `existsUnique_tendsto_toWeakSpace_stringAvgOp` when every
component operator $T_i$ is both strictly quasi-nonexpansive and $1$-Lipschitz. -/
theorem existsUnique_tendsto_toWeakSpace_stringAvgOp_of_lipschitzWith_one
    (hcover : ∀ i : ι, ∃ t : τ, i ∈ strings t) (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hT_sqne : ∀ i, IsStrictlyQuasiNonexpansive (T i)) (hT_lip : ∀ i, LipschitzWith 1 (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 - ε)) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints (stringAvgOp T strings ω) ∧
      xStar ∈ (⋂ i, Function.fixedPoints (T i)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H
        (genRelaxIter (maxStepSize ω (fun t ↦ stringCompOp T (strings t))) lam
          (stringAvgOp T strings ω) x₀ k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  existsUnique_tendsto_toWeakSpace_stringAvgOp hcover hω_pos hω_sum hT_sqne hfix hε hlam
    (Or.inr fun _ ↦ lipschitzWith_one_isDemiclosedAtZero_sub_id
      (lipschitzWith_one_stringCompOp fun i _ ↦ hT_lip i))
    x₀

end StringAvgConvergence

/-! ### Comparison with Single-String Relaxation ($E = 1$) -/

section SingleStringComparison

/-- When the string index type $\tau$ has a unique element ($E = 1$) and $\sum_t \omega_t = 1$,
the adaptive step-size function reduces identically to $\sigma_{\max}(x) = 1$. -/
theorem maxStepSize_eq_one_of_unique {H τ : Type*} [Unique τ] [NormedAddCommGroup H] [Module ℝ H]
    {ω : τ → ℝ} (hω : ∑ t : τ, ω t = 1) (U : τ → H → H) (x : H) : maxStepSize ω U x = 1 := by
  classical
  have hω_def : ω default = 1 := by rwa [Fintype.sum_unique] at hω
  have havg : weightedAvgOp ω U x = U default x := by
    rw [weightedAvgOp_apply, Fintype.sum_unique, hω_def, one_smul]
  by_cases hx : x ∈ Function.fixedPoints (weightedAvgOp ω U)
  · exact maxStepSize_of_mem_fixedPoints hx
  · rw [maxStepSize_of_notMem_fixedPoints hx, Fintype.sum_unique, hω_def, one_mul, havg]
    have hux_ne : U default x - x ≠ 0 := fun hzero ↦
      hx (Function.mem_fixedPoints_iff.mpr (havg.trans (sub_eq_zero.mp hzero)))
    exact div_self (sq_pos_of_pos (norm_pos_iff.mpr hux_ne)).ne'

/-- Strict successive squared-error reduction along `genRelaxIter` with `maxStepSize ω U`. -/
theorem strict_error_reduction_genRelaxIter_maxStepSize
    {H τ : Type*} [Fintype τ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ω : τ → ℝ} {U : τ → H → H} {lam : ℕ → ℝ} (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    {x₀ z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) {k : ℕ}
    (hxk : genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k ∉
      Function.fixedPoints (weightedAvgOp ω U)) (hlam0 : 0 < lam k) (hlam1 : lam k < 1) :
    lam k * (1 - lam k) *
        ‖weightedAvgOp ω U (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) -
          genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k‖ ^ 2 <
      ‖genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k - z‖ ^ 2 -
        ‖genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ (k + 1) - z‖ ^ 2 := by
  rw [genRelaxIter_succ]
  linarith [norm_genRelax_maxStepSize_sub_sq_lt hω_pos hω_sum hU hfix hlam0 hlam1 hxk hz]

/-- For $m \ge 1$ and $0 < \lambda < \frac{4m^2 - 2}{4m^2 - 1}$, the Cegielski–Censor rate
factor $\frac{\lambda(2 - \lambda)}{4 m^2}$ is strictly smaller than $\lambda(1 - \lambda)$. -/
theorem cegielski_censor_rate_lt {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam_ub : lam < (4 * (m : ℝ) ^ 2 - 2) / (4 * (m : ℝ) ^ 2 - 1)) :
    lam * (2 - lam) / (4 * (m : ℝ) ^ 2) < lam * (1 - lam) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hmul_ub := (lt_div_iff₀ (by linarith : 0 < 4 * (m : ℝ) ^ 2 - 1)).mp hlam_ub
  rw [div_lt_iff₀ (by linarith : 0 < 4 * (m : ℝ) ^ 2)]; nlinarith

/-- Exact characterization of when the single-string bound $\lambda(1 - \lambda)$ strictly
exceeds the Cegielski–Censor bound $\frac{\lambda(2 - \lambda)}{4 m^2}$ for $m \ge 1$ and
$\lambda > 0$. -/
theorem cegielski_censor_rate_lt_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 < lam) :
    lam * (2 - lam) / (4 * (m : ℝ) ^ 2) < lam * (1 - lam) ↔
      lam < (4 * (m : ℝ) ^ 2 - 2) / (4 * (m : ℝ) ^ 2 - 1) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith : 0 < 4 * (m : ℝ) ^ 2),
    lt_div_iff₀ (by linarith : 0 < 4 * (m : ℝ) ^ 2 - 1)]
  constructor <;> intro h <;> nlinarith

/-- At midpoint relaxation $\lambda = 1/2$, $\frac{\lambda(2 - \lambda)}{4 m^2} <
\lambda(1 - \lambda)$ holds for all $m \ge 1$. -/
theorem cegielski_censor_rate_lt_half {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * (2 - (1 / 2 : ℝ)) / (4 * (m : ℝ) ^ 2) < (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  refine cegielski_censor_rate_lt hm (by norm_num) ?_
  rw [lt_div_iff₀ (by linarith : 0 < 4 * (m : ℝ) ^ 2 - 1)]; linarith

/-- Operator-level strict dominance over $\frac{\lambda_k (2 - \lambda_k)}{4 m^2}
\|T(x_k) - x_k\|^2$ when $m \ge 1$, $x_k \notin \mathrm{Fix}(T)$, and
$0 < \lambda_k < \frac{4m^2 - 2}{4m^2 - 1}$. -/
theorem cegielski_censor_error_reduction_lt
    {H τ : Type*} [Fintype τ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ω : τ → ℝ} {U : τ → H → H} {lam : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    {x₀ z : H} (hz : z ∈ Function.fixedPoints (weightedAvgOp ω U)) {k : ℕ}
    (hxk : genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k ∉
      Function.fixedPoints (weightedAvgOp ω U))
    (hlam0 : 0 < lam k) (hlam_ub : lam k < (4 * (m : ℝ) ^ 2 - 2) / (4 * (m : ℝ) ^ 2 - 1)) :
    lam k * (2 - lam k) / (4 * (m : ℝ) ^ 2) *
        ‖weightedAvgOp ω U (genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k) -
          genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k‖ ^ 2 <
      ‖genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ k - z‖ ^ 2 -
        ‖genRelaxIter (maxStepSize ω U) lam (weightedAvgOp ω U) x₀ (k + 1) - z‖ ^ 2 := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hub1 : (4 * (m : ℝ) ^ 2 - 2) / (4 * (m : ℝ) ^ 2 - 1) < 1 := by
    rw [div_lt_one (by linarith : 0 < 4 * (m : ℝ) ^ 2 - 1)]; linarith
  have hstrict := strict_error_reduction_genRelaxIter_maxStepSize
    hω_pos hω_sum hU hfix hz hxk hlam0 (hlam_ub.trans hub1)
  exact (mul_le_mul_of_nonneg_right (cegielski_censor_rate_lt hm hlam0 hlam_ub).le
    (sq_nonneg _)).trans_lt hstrict

/-- Single-string ($E = 1$) specialization of the error-reduction comparison (`` vs.
``) for `stringAvgOp T strings ω` with string length $m = |\mathrm{strings}(\star)|
\ge 1$. -/
theorem single_string_error_reduction_lt_cegielski_censor
    {H ι τ : Type*} [Unique τ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ι → H → H} {strings : τ → List ι} {ω : τ → ℝ} {lam : ℕ → ℝ}
    (hm : 1 ≤ (strings default).length) (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hT : ∀ i, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    {x₀ z : H} (hz : z ∈ Function.fixedPoints (stringAvgOp T strings ω)) {k : ℕ}
    (hxk : genRelaxIter (maxStepSize ω (fun t ↦ stringCompOp T (strings t))) lam
      (stringAvgOp T strings ω) x₀ k ∉ Function.fixedPoints (stringAvgOp T strings ω))
    (hlam0 : 0 < lam k)
    (hlam_ub : lam k < (4 * ((strings default).length : ℝ) ^ 2 - 2) /
      (4 * ((strings default).length : ℝ) ^ 2 - 1)) :
    lam k * (2 - lam k) / (4 * ((strings default).length : ℝ) ^ 2) *
        ‖stringAvgOp T strings ω
            (genRelaxIter (maxStepSize ω (fun t ↦ stringCompOp T (strings t))) lam
              (stringAvgOp T strings ω) x₀ k) -
          genRelaxIter (maxStepSize ω (fun t ↦ stringCompOp T (strings t))) lam
            (stringAvgOp T strings ω) x₀ k‖ ^ 2 <
      ‖genRelaxIter (maxStepSize ω (fun t ↦ stringCompOp T (strings t))) lam
          (stringAvgOp T strings ω) x₀ k - z‖ ^ 2 -
        ‖genRelaxIter (maxStepSize ω (fun t ↦ stringCompOp T (strings t))) lam
          (stringAvgOp T strings ω) x₀ (k + 1) - z‖ ^ 2 := by
  obtain ⟨w, hw⟩ := hfix
  have hw_all : ∀ i, w ∈ Function.fixedPoints (T i) := Set.mem_iInter.mp hw
  have hfix_U : (⋂ t, Function.fixedPoints (stringCompOp T (strings t))).Nonempty := by
    refine ⟨w, Set.mem_iInter.mpr fun t ↦ ?_⟩
    rw [fixedPoints_stringCompOp (fun i _ ↦ hT i) ⟨w, Set.mem_iInter₂.mpr fun i _ ↦ hw_all i⟩]
    exact Set.mem_iInter₂.mpr fun i _ ↦ hw_all i
  exact cegielski_censor_error_reduction_lt hm hω_pos hω_sum
    (isStrictlyQuasiNonexpansive_stringCompOp_of_common strings hT ⟨w, hw⟩)
    hfix_U hz hxk hlam0 hlam_ub

end SingleStringComparison

/-! ### Concrete Two-String Euclidean Projection Witness with Strict Extrapolation -/

section ConcreteTwoStringWitness

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

/-- Three orthogonal projections onto distinct lines through the origin in $\mathbb{R}^2$:
$P_0$ onto $x_1 = 0$, $P_1$ onto $x_0 = 0$, and $P_2$ onto $x_0 = x_1$. -/
noncomputable def twoStringProjOp : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun x ↦ WithLp.toLp 2 ![x.ofLp 0, 0]
  | 1 => fun x ↦ WithLp.toLp 2 ![0, x.ofLp 1]
  | 2 => fun x ↦ WithLp.toLp 2 ![(x.ofLp 0 + x.ofLp 1) / 2, (x.ofLp 0 + x.ofLp 1) / 2]

/-- Two-string covering schedule on `Fin 3`: $U_0 = P_2 \circ P_0$ and $U_1 = P_1$. -/
def twoStringSchedule : Fin 2 → List (Fin 3)
  | 0 => [0, 2]
  | 1 => [1]

/-- Uniform string weights $\omega = (1/2, 1/2)$ on `Fin 2`. -/
noncomputable def twoStringWeights : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Off-intersection initial point $x_0 = (2, 2) \in \mathbb{R}^2$. -/
noncomputable def twoStringInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]

private lemma isFirmlyNonexpansive_twoStringProjOp (i : Fin 3) :
    IsFirmlyNonexpansive (twoStringProjOp i) := by
  rw [isFirmlyNonexpansive_iff]; intro x y; rw [norm_sq_fin2, norm_sq_fin2, norm_sq_fin2]
  fin_cases i
  · change (x.ofLp 0 - y.ofLp 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 + (((x.ofLp 0 - x.ofLp 0) -
        (y.ofLp 0 - y.ofLp 0)) ^ 2 + ((x.ofLp 1 - 0) - (y.ofLp 1 - 0)) ^ 2) ≤
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2; linarith
  · change ((0 : ℝ) - 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 + (((x.ofLp 0 - 0) -
        (y.ofLp 0 - 0)) ^ 2 + ((x.ofLp 1 - x.ofLp 1) - (y.ofLp 1 - y.ofLp 1)) ^ 2) ≤
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2; linarith
  · change ((x.ofLp 0 + x.ofLp 1) / 2 - (y.ofLp 0 + y.ofLp 1) / 2) ^ 2 +
        ((x.ofLp 0 + x.ofLp 1) / 2 - (y.ofLp 0 + y.ofLp 1) / 2) ^ 2 +
      (((x.ofLp 0 - (x.ofLp 0 + x.ofLp 1) / 2) - (y.ofLp 0 - (y.ofLp 0 + y.ofLp 1) / 2)) ^ 2 +
        ((x.ofLp 1 - (x.ofLp 0 + x.ofLp 1) / 2) - (y.ofLp 1 - (y.ofLp 0 + y.ofLp 1) / 2)) ^ 2) ≤
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2; linarith

private lemma zero_mem_iInter_fixedPoints_twoStringProjOp :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ i, Function.fixedPoints (twoStringProjOp i) := by
  rw [Set.mem_iInter]; intro i; rw [Function.mem_fixedPoints_iff]
  fin_cases i <;> · ext j; fin_cases j <;> simp [twoStringProjOp]

private lemma cover_twoStringSchedule : ∀ i : Fin 3, ∃ t : Fin 2, i ∈ twoStringSchedule t := by
  intro i; fin_cases i
  · exact ⟨0, by simp [twoStringSchedule]⟩
  · exact ⟨1, by simp [twoStringSchedule]⟩
  · exact ⟨0, by simp [twoStringSchedule]⟩

/-- At $x_0 = (2, 2) \in \mathbb{R}^2$, $\sigma_{\max}(x_0) = 6 / 5 > 1$, demonstrating strict
extrapolation. -/
theorem one_lt_maxStepSize_twoString :
    maxStepSize twoStringWeights
        (fun t ↦ stringCompOp twoStringProjOp (twoStringSchedule t)) twoStringInit = 6 / 5 ∧
      1 < maxStepSize twoStringWeights
        (fun t ↦ stringCompOp twoStringProjOp (twoStringSchedule t)) twoStringInit := by
  let U := fun t ↦ stringCompOp twoStringProjOp (twoStringSchedule t)
  have hU0 : U 0 twoStringInit = WithLp.toLp 2 ![1, 1] := by
    ext j; fin_cases j <;> simp [U, twoStringSchedule, twoStringProjOp, twoStringInit]
  have hU1 : U 1 twoStringInit = WithLp.toLp 2 ![0, 2] := by
    ext j; fin_cases j <;> simp [U, twoStringSchedule, twoStringProjOp, twoStringInit]
  have havg0 : (weightedAvgOp twoStringWeights U twoStringInit).ofLp 0 = 1 / 2 := by
    rw [weightedAvgOp_apply, Fin.sum_univ_two, hU0, hU1]; simp [twoStringWeights]
  have havg1 : (weightedAvgOp twoStringWeights U twoStringInit).ofLp 1 = 3 / 2 := by
    rw [weightedAvgOp_apply, Fin.sum_univ_two, hU0, hU1]; simp [twoStringWeights]; norm_num
  have hnot_fix : twoStringInit ∉ Function.fixedPoints (weightedAvgOp twoStringWeights U) := by
    intro hmem
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
      (Function.mem_fixedPoints_iff.mp hmem)
    rw [havg0] at heq; change (1 / 2 : ℝ) = 2 at heq; norm_num at heq
  have hnorm0 : ‖U 0 twoStringInit - twoStringInit‖ ^ 2 = 2 := by
    rw [norm_sq_fin2, hU0]; change ((1 : ℝ) - 2) ^ 2 + ((1 : ℝ) - 2) ^ 2 = 2; norm_num
  have hnorm1 : ‖U 1 twoStringInit - twoStringInit‖ ^ 2 = 4 := by
    rw [norm_sq_fin2, hU1]; change ((0 : ℝ) - 2) ^ 2 + ((2 : ℝ) - 2) ^ 2 = 4; norm_num
  have hnorm_avg : ‖weightedAvgOp twoStringWeights U twoStringInit - twoStringInit‖ ^ 2 =
    5 / 2 := by
    rw [norm_sq_fin2]
    change ((weightedAvgOp twoStringWeights U twoStringInit).ofLp 0 - twoStringInit.ofLp 0) ^ 2 +
      ((weightedAvgOp twoStringWeights U twoStringInit).ofLp 1 - twoStringInit.ofLp 1) ^ 2 = 5 / 2
    rw [havg0, havg1]; change ((1 / 2 : ℝ) - 2) ^ 2 + ((3 / 2 : ℝ) - 2) ^ 2 = 5 / 2; norm_num
  have hval : maxStepSize twoStringWeights U twoStringInit = 6 / 5 := by
    rw [maxStepSize_of_notMem_fixedPoints hnot_fix, Fin.sum_univ_two, hnorm0, hnorm1, hnorm_avg]
    norm_num [twoStringWeights]
  exact ⟨hval, by linarith⟩

/-- Joint non-vacuity check: the two-string three-projection system on `EuclideanSpace ℝ (Fin 2)`
satisfies every hypothesis of `existsUnique_tendsto_toWeakSpace_stringAvgOp`. -/
theorem existsUnique_tendsto_toWeakSpace_twoString :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      xStar ∈ Function.fixedPoints
          (stringAvgOp twoStringProjOp twoStringSchedule twoStringWeights) ∧
        xStar ∈ (⋂ i, Function.fixedPoints (twoStringProjOp i)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))
          (genRelaxIter (maxStepSize twoStringWeights
              (fun t ↦ stringCompOp twoStringProjOp (twoStringSchedule t)))
            (fun _ ↦ (1 / 2 : ℝ)) (stringAvgOp twoStringProjOp twoStringSchedule twoStringWeights)
            twoStringInit k)) atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) xStar)) :=
  existsUnique_tendsto_toWeakSpace_stringAvgOp_of_lipschitzWith_one
    cover_twoStringSchedule (fun _ ↦ by norm_num [twoStringWeights])
    (by rw [Fin.sum_univ_two]; norm_num [twoStringWeights])
    (fun i ↦
      (isFirmlyNonexpansive_isCutter
        (isFirmlyNonexpansive_twoStringProjOp i)).isStrictlyQuasiNonexpansive)
    (fun i ↦ (isFirmlyNonexpansive_twoStringProjOp i).lipschitzWith_one)
    ⟨0, zero_mem_iInter_fixedPoints_twoStringProjOp⟩
    (ε := 1 / 4) ⟨by norm_num, by norm_num⟩ (fun _ ↦ ⟨by norm_num, by norm_num⟩) twoStringInit

end ConcreteTwoStringWitness

end Papers.arxiv_2104_14832
