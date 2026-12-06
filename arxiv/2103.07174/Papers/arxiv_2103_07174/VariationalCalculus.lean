module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.Defs

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Calculus, Dilation Chain Rule, and $O(3)$ Symmetry on $H^1(\mathbb{R}^3)$
Fréchet derivatives and $C^1$ regularity of the Kirchhoff energy $E$, mass functional $\Psi$,
$L^p$ power integrals ($2 < p \le 6$, including $p = 6$), weighted action $J_\lambda$, and
auxiliary functional $I(u, s)$ on $H^1(\mathbb{R}^3)$ and $\mathbb{H} = H^1(\mathbb{R}^3) \times
\mathbb{R}$, together with the explicit dilation chain rule (`\ref{main.tex:375-393}`), $O(3)$
equivariance, and orthogonal-projection norm transfer onto the radial tangent space.
## Main declarations
* `gradNormSqDeriv`, `hasFDerivAt_gradNormSq`, `contDiff_gradNormSq`,
  `massFunctionalDeriv`, `hasFDerivAt_massFunctional`,
  `contDiff_massFunctional`: Fréchet derivatives and $C^1$ regularity of
  $\|\nabla u\|_2^2$ and $\Psi(u) = \frac{1}{2}\|u\|_2^2$.
* `lpIntegralDeriv`, `hasFDerivAt_lpIntegral`,
  `continuous_lpIntegralDeriv`, `contDiff_lpIntegral`,
  `continuous_lpIntegral`: Fréchet differentiability and $C^1$ regularity of $\|u\|_p^p$
  for $2 < p \le 6$ (including $p = 6$), and continuity for $2 \le p \le 6$.
* `kirchhoffEnergyDeriv`, `hasFDerivAt_kirchhoffEnergy`,
  `contDiff_kirchhoffEnergy`, `kirchhoffEnergyDeriv_apply`,
  `kirchhoffEnergyDeriv_sub_mul_massFunctionalDeriv`,
  `isWeakKirchhoffSol_iff_deriv`: Fréchet derivative of $E$ and weak Kirchhoff solutions.
* `weightedActionJDeriv`, `hasFDerivAt_weightedActionJ`,
  `contDiff_weightedActionJ`, `weightedActionJDeriv_apply`,
  `weightedActionJDeriv_eq_zero_iff_isWeightedWeakEllipticSol`: Fréchet derivative of
  $J_\lambda$ and frozen-coefficient weak solutions.
* `auxiliaryFunctionalIDeriv`, `hasFDerivAt_auxiliaryFunctionalI`,
  `contDiff_auxiliaryFunctionalI`, `auxiliaryFunctionalIDeriv_apply`:
  Fréchet derivative and $C^1$ regularity of $I(u, s)$.
## Source correspondence
Corresponds to `main.tex`:
* `ll. 360-394`: dilation chain rule `I'(u, s)(\hat{h}, 0) = E'(H(u, s))(h)` and
  `I'(u, s)(0, 1) = P(H(u, s))`.
* `ll. 576-580`: Lagrange multiplier derivative `E'(v) - \lambda \Psi'(v)`.
* `ll. 643-655`: critical point characterization `J_\lambda'(v) = 0`.
## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma ae_top_iff {P : R3 → Prop} :
    (∀ᵐ x ∂((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)), P x) ↔
      ∀ᵐ x ∂(volume : Measure R3), P x := by
  simp only [Opens.coe_top, Measure.restrict_univ]
private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) :=
  ae_top_iff

/-! ### Fréchet derivatives and $C^1$ regularity on $H^1(\mathbb{R}^3)$ and $\mathbb{H}$ -/

section FrechetDerivatives

private lemma contDiff_one_of_lipschitz_fderiv {f : H1R3 → ℝ} {f' : H1R3 → H1R3 →L[ℝ] ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hfd : ∀ u, HasFDerivAt f (f' u) u)
    (hlip : ∀ u₁ u₂ h, ‖f' u₁ h - f' u₂ h‖ ≤ K * ‖u₁ - u₂‖ * ‖h‖) : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hfd u).differentiableAt, ?_⟩
  rw [show fderiv ℝ f = f' from funext fun u ↦ (hfd u).fderiv]
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun u₁ u₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _)) fun h ↦ by
    simpa only [sub_apply] using hlip u₁ u₂ h).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _))
/-- Fréchet derivative of $u \mapsto \|\nabla u\|_2^2$ at $u \in H^1(\mathbb{R}^3)$. -/
def gradNormSqDeriv (u : H1R3) : H1R3 →L[ℝ] ℝ :=
  (2 : ℝ) • ((innerSL ℝ (TauCeti.W1p0.gradientL u)).comp TauCeti.W1p0.gradientL)
theorem gradNormSqDeriv_def (u : H1R3) : gradNormSqDeriv u =
    (2 : ℝ) • ((innerSL ℝ (TauCeti.W1p0.gradientL u)).comp TauCeti.W1p0.gradientL) := by rfl
@[simp, grind =]
theorem gradNormSqDeriv_apply (u h : H1R3) :
    gradNormSqDeriv u h = 2 * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient h.1⟫_ℝ := by
  rw [gradNormSqDeriv_def, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p0.gradientL_apply, TauCeti.W1p0.gradientL_apply, smul_eq_mul]
theorem hasFDerivAt_gradNormSq (u : H1R3) : HasFDerivAt gradNormSq (gradNormSqDeriv u) u := by
  have heq : gradNormSq = fun w : H1R3 ↦ ‖TauCeti.W1p0.gradientL w‖ ^ 2 := by
    ext w; rw [gradNormSq_def, TauCeti.W1p0.gradientL_apply]
  rw [heq, gradNormSqDeriv_def]
  simpa only [two_smul] using (TauCeti.W1p0.gradientL (mu := volume)
    (Omega := (⊤ : Opens R3)) (p := 2)).hasFDerivAt (x := u) |>.norm_sq
theorem contDiff_gradNormSq : ContDiff ℝ 1 gradNormSq := by
  refine contDiff_one_of_lipschitz_fderiv (K := 2) zero_le_two hasFDerivAt_gradNormSq
    fun u₁ u₂ h ↦ ?_
  rw [gradNormSqDeriv_apply, gradNormSqDeriv_apply, ← mul_sub, ← inner_sub_left,
    ← TauCeti.W1p.gradient_sub, ← Submodule.coe_sub, Real.norm_eq_abs, abs_mul,
    abs_of_pos zero_lt_two]
  have h1 : ‖TauCeti.W1p.gradient (u₁ - u₂).1‖ ≤ ‖u₁ - u₂‖ :=
    (TauCeti.W1p.norm_gradient_le (u₁ - u₂).1).trans_eq rfl
  have h2 : ‖TauCeti.W1p.gradient h.1‖ ≤ ‖h‖ := (TauCeti.W1p.norm_gradient_le h.1).trans_eq rfl
  have hi := (abs_real_inner_le_norm (TauCeti.W1p.gradient (u₁ - u₂).1)
    (TauCeti.W1p.gradient h.1)).trans (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
  linarith
/-- Fréchet derivative of the mass functional $\Psi(u) = \frac{1}{2} \|u\|_2^2$. -/
def massFunctionalDeriv (u : H1R3) : H1R3 →L[ℝ] ℝ :=
  (innerSL ℝ (TauCeti.W1p0.valueL u)).comp TauCeti.W1p0.valueL
theorem massFunctionalDeriv_def (u : H1R3) :
    massFunctionalDeriv u = (innerSL ℝ (TauCeti.W1p0.valueL u)).comp TauCeti.W1p0.valueL := by rfl
@[simp, grind =]
theorem massFunctionalDeriv_apply (u h : H1R3) :
    massFunctionalDeriv u h = ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value h.1⟫_ℝ := by
  rw [massFunctionalDeriv_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply]
theorem hasFDerivAt_massFunctional (u : H1R3) :
    HasFDerivAt massFunctional (massFunctionalDeriv u) u := by
  have heq : massFunctional = fun w : H1R3 ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p0.valueL w‖ ^ 2 := by
    ext w; rw [massFunctional_def, l2NormSq_def, TauCeti.W1p0.valueL_apply]
  rw [heq]
  have hsq := (TauCeti.W1p0.valueL (mu := volume) (Omega := (⊤ : Opens R3))
    (p := 2)).hasFDerivAt (x := u) |>.norm_sq
  refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p0.valueL_apply, massFunctionalDeriv_apply, two_smul, add_apply, smul_eq_mul]
  ring
theorem contDiff_massFunctional : ContDiff ℝ 1 massFunctional := by
  refine contDiff_one_of_lipschitz_fderiv (K := 1) zero_le_one hasFDerivAt_massFunctional
    fun u₁ u₂ h ↦ ?_
  rw [massFunctionalDeriv_apply, massFunctionalDeriv_apply, ← inner_sub_left,
    ← TauCeti.W1p.value_sub, ← Submodule.coe_sub, Real.norm_eq_abs, one_mul]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (TauCeti.W1p.norm_value_le _)
    (TauCeti.W1p.norm_value_le _) (norm_nonneg _) (norm_nonneg _))
theorem mem_tangentSpace_iff_massFunctionalDeriv {u h : H1R3} :
    h ∈ tangentSpace u ↔ massFunctionalDeriv u h = 0 := by
  rw [mem_tangentSpace_iff, massFunctionalDeriv_apply]
private lemma rpow_sub_two_mul_self_of_pos {x p : ℝ} (hx : 0 < x) :
    x ^ (p - 2) * x = x ^ (p - 1) := by
  conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
private lemma rpow_sub_two_mul_abs {x p : ℝ} (hp : 2 ≤ p) :
    |x| ^ (p - 2) * |x| = |x| ^ (p - 1) := by
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0]; by_cases h2 : p = 2
    · subst h2; norm_num
    · simp [Real.zero_rpow (sub_ne_zero.mpr h2), Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · exact rpow_sub_two_mul_self_of_pos hpos
private lemma tendsto_abs_rpow_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ |t| ^ q) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have habs : Tendsto (abs : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [abs_zero] using continuous_abs.tendsto (0 : ℝ)
  have hc : Tendsto (fun t : ℝ ↦ |t| ^ q) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero, Real.zero_rpow hq.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) q (Or.inr hq.le)).tendsto.comp habs
  exact hc.mono_left nhdsWithin_le_nhds
private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |x| ^ (p - 2) * x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hd := (Real.hasDerivAt_rpow_const (p := p) (x := -x) (Or.inl hpos.ne')).comp x
      (hasDerivAt_id x).neg
    have heq : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] (fun t : ℝ ↦ (-t) ^ p) :=
      (isOpen_Iio.eventually_mem hx).mono fun t ht ↦ by dsimp only; rw [abs_of_neg ht]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_neg hx, ← rpow_sub_two_mul_self_of_pos hpos]; simp only [mul_neg, mul_one]; ring
  · simp only [abs_zero, mul_zero]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' ?_ (tendsto_abs_rpow_zero (by linarith : 0 < p - 1))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    simp only [zero_add, abs_zero, Real.zero_rpow (zero_lt_two.trans hp).ne', sub_zero,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
    rw [← div_eq_inv_mul, div_le_iff₀ ht_pos,
      show |t| ^ (p - 1) * |t| = |t| ^ p by
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ht_pos, Real.rpow_one]]
  · have hd := Real.hasDerivAt_rpow_const (p := p) (x := x) (Or.inl hx.ne')
    have heq : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ p) :=
      (isOpen_Ioi.eventually_mem hx).mono fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hx, mul_assoc, rpow_sub_two_mul_self_of_pos hx]
private lemma hasDerivAt_abs_rpow_mul_self {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (p - 2) * t) ((p - 1) * |x| ^ (p - 2)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hd := ((Real.hasDerivAt_rpow_const (p := p - 1) (x := -x) (Or.inl hpos.ne')).comp x
      (hasDerivAt_id x).neg).neg
    have heq : (fun t : ℝ ↦ |t| ^ (p - 2) * t) =ᶠ[𝓝 x] (fun t : ℝ ↦ -((-t) ^ (p - 1))) :=
      (isOpen_Iio.eventually_mem hx).mono fun t ht ↦ by
        dsimp only; rw [abs_of_neg ht, ← rpow_sub_two_mul_self_of_pos (neg_pos.mpr ht)]; ring
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [abs_of_neg hx, show p - 1 - 1 = p - 2 by ring, mul_neg, mul_one, neg_neg]
  · simp only [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' ?_ (tendsto_abs_rpow_zero (by linarith : 0 < p - 2))
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_zero, sub_zero]
    rw [mul_comm (|t| ^ (p - 2)), ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]
  · have hd := Real.hasDerivAt_rpow_const (p := p - 1) (x := x) (Or.inl hx.ne')
    have heq : (fun t : ℝ ↦ |t| ^ (p - 2) * t) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ (p - 1)) :=
      (isOpen_Ioi.eventually_mem hx).mono fun t ht ↦ by
        dsimp only; rw [abs_of_pos ht, rpow_sub_two_mul_self_of_pos ht]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hx, show p - 1 - 1 = p - 2 by ring]
private lemma abs_rpow_mul_self_sub_le {p : ℝ} (hp : 2 < p) (a b : ℝ) :
    |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)| ≤ (p - 1) * (|a| + |b|) ^ (p - 2) * |a - b| := by
  let g : ℝ → ℝ := fun t ↦ |b + t * (a - b)| ^ (p - 2) * (b + t * (a - b))
  have hg : ∀ t : ℝ, HasDerivAt g ((p - 1) * |b + t * (a - b)| ^ (p - 2) * (a - b)) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ b + s * (a - b)) (a - b) t := by
        simpa using ((hasDerivAt_id t).mul_const (a - b)).const_add b
      exact (hasDerivAt_abs_rpow_mul_self hp (b + t * (a - b))).comp t hlin
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ hg t)
  have heq : |a| ^ (p - 2) * a - |b| ^ (p - 2) * b =
      (p - 1) * |b + θ * (a - b)| ^ (p - 2) * (a - b) := by
    have hg1 : g 1 = |a| ^ (p - 2) * a := by simp [g]
    have hg0 : g 0 = |b| ^ (p - 2) * b := by simp [g]
    rw [← hg1, ← hg0]; simpa only [sub_zero, div_one] using hslope.symm
  rw [heq, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p - 1),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hmid : |b + θ * (a - b)| ≤ |a| + |b| := by
    rw [show b + θ * (a - b) = (1 - θ) * b + θ * a by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1.le]
    nlinarith [abs_nonneg a, abs_nonneg b, hθ.1, hθ.2]
  gcongr; linarith
private lemma abs_rpow_taylor_sub_le {p : ℝ} (hp : 2 < p) (a b : ℝ) :
    |(|a + b| ^ p - |a| ^ p - p * |a| ^ (p - 2) * a * b)| ≤
      p * (p - 1) * (2 : ℝ) ^ (p - 2) * (|a| + |b|) ^ (p - 2) * |b| * |b| := by
  let f : ℝ → ℝ := fun t ↦ |a + t * b| ^ p
  have hf : ∀ t : ℝ, HasDerivAt f (p * |a + t * b| ^ (p - 2) * (a + t * b) * b) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a + s * b) b t := by
      simpa using ((hasDerivAt_id t).mul_const b).const_add a
    exact (hasDerivAt_abs_rpow hp (a + t * b)).comp t hlin
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ hf t)
  have hdiff : |a + b| ^ p - |a| ^ p - p * |a| ^ (p - 2) * a * b =
      p * (|a + θ * b| ^ (p - 2) * (a + θ * b) - |a| ^ (p - 2) * a) * b := by
    have hf1 : f 1 = |a + b| ^ p := by simp [f]
    have hf0 : f 0 = |a| ^ p := by simp [f]
    have h1 : |a + b| ^ p - |a| ^ p = p * |a + θ * b| ^ (p - 2) * (a + θ * b) * b := by
      rw [← hf1, ← hf0]; simpa only [sub_zero, div_one] using hslope.symm
    rw [h1]; ring
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (zero_lt_two.trans hp)]
  have hmid : |a + θ * b| + |a| ≤ 2 * (|a| + |b|) := by
    have h1 : |a + θ * b| ≤ |a| + |b| := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg hθ.1.le]
      linarith [mul_le_of_le_one_left (abs_nonneg b) hθ.2.le])
    linarith [abs_nonneg b]
  have hpow : (|a + θ * b| + |a|) ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) * (|a| + |b|) ^ (p - 2) := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hmid (by linarith)
  have hsub : |a + θ * b - a| ≤ |b| := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hθ.1.le]
    exact mul_le_of_le_one_left (abs_nonneg b) hθ.2.le
  have hp1 : 0 ≤ p - 1 := by linarith
  have h2p : 0 ≤ (2 : ℝ) ^ (p - 2) * (|a| + |b|) ^ (p - 2) := by positivity
  have hmv := (abs_rpow_mul_self_sub_le hp (a + θ * b) a).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpow hp1) hsub (abs_nonneg _) (mul_nonneg hp1 h2p))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmv (zero_lt_two.trans hp).le) (abs_nonneg _)).trans_eq (by ring)
private lemma memLp_rpow_of_memLp {q r : ℝ} (hq : 0 < q) (hr : 0 < r) {f : R3 → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : MemLp f (ENNReal.ofReal (q * r)) volume) :
    MemLp (fun x ↦ f x ^ r) (ENNReal.ofReal q) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f x ^ r) volume :=
    (hf.aestronglyMeasurable.aemeasurable.pow_const r).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le]
  exact (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (mul_pos hq hr)).ne'
    ENNReal.ofReal_ne_top).congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn x) r),
      Real.norm_of_nonneg (hf_nn x), ← Real.rpow_mul (hf_nn x),
      ENNReal.toReal_ofReal (mul_pos hq hr).le, mul_comm r q])
private lemma integrable_rpow_of_memLp {q : ℝ} (hq : 0 < q) {f : R3 → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : MemLp f (ENNReal.ofReal q) volume) :
    Integrable (fun x ↦ f x ^ q) volume :=
  (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).congr
    (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hf_nn x), ENNReal.toReal_ofReal hq.le])
private lemma eLpNorm_toReal_eq_integral_rpow {f : R3 → ℝ} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    (∫ x : R3, |f x| ^ q) ^ (1 / q) = (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
    ENNReal.toReal_ofReal hq.le, one_div]
  simp only [Real.norm_eq_abs]
private lemma integrable_mul_of_memLp_conj {q₁ q₂ : ℝ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hconj : q₁.HolderConjugate q₂) {a b : R3 → ℝ} (ha_nn : ∀ x, 0 ≤ a x)
    (hb_nn : ∀ x, 0 ≤ b x) (ha : MemLp a (ENNReal.ofReal q₁) volume)
    (hb : MemLp b (ENNReal.ofReal q₂) volume) : Integrable (fun x ↦ a x * b x) volume := by
  have h1 : 0 < q₁ := by linarith
  have h2 : 0 < q₂ := by linarith
  have hdom := (integrable_rpow_of_memLp h1 ha_nn ha).add (integrable_rpow_of_memLp h2 hb_nn hb)
  refine hdom.mono' (continuous_mul.comp_aestronglyMeasurable₂ ha.aestronglyMeasurable
    hb.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (ha_nn x) (hb_nn x))]
  have hwm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr h1.le)
    (inv_nonneg.mpr h2.le) (Real.rpow_nonneg (ha_nn x) q₁) (Real.rpow_nonneg (hb_nn x) q₂)
    hconj.inv_add_inv_eq_one
  rw [← Real.rpow_mul (ha_nn x), mul_inv_cancel₀ h1.ne', Real.rpow_one,
    ← Real.rpow_mul (hb_nn x), mul_inv_cancel₀ h2.ne', Real.rpow_one] at hwm
  exact hwm.trans (add_le_add (mul_le_of_le_one_left (Real.rpow_nonneg (ha_nn x) q₁)
    (inv_le_one_of_one_le₀ hq₁)) (mul_le_of_le_one_left (Real.rpow_nonneg (hb_nn x) q₂)
    (inv_le_one_of_one_le₀ hq₂)))
private lemma nemytskii_memLp {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    MemLp (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x)
      (ENNReal.ofReal (p / (p - 1))) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1
  have hm := memLp_value_of_two_le_six hp2 hp6 u
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦
      |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x) volume :=
    ((hm.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
      hm.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le]
  refine (integrable_abs_rpow_of_two_le_six hp2 hp6 u).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    rpow_sub_two_mul_abs hp2]
  rcases eq_or_lt_of_le (abs_nonneg (TauCeti.W1p.value u.1 x)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p - 1 ≠ 0),
      Real.zero_rpow hq_pos.ne']
  · rw [← Real.rpow_mul hpos.le]; congr 1; field_simp [hp1.ne']
private lemma nemytskii_abs_integral_le {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u w : H1R3) :
    ∫ x : R3, |(|TauCeti.W1p.value u.1 x| ^ (p - 2) *
        TauCeti.W1p.value u.1 x * TauCeti.W1p.value w.1 x)| ≤
      (eLpNorm (fun x : R3 ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x)
        (ENNReal.ofReal (p / (p - 1))) volume).toReal *
      (eLpNorm (TauCeti.W1p.value w.1 : R3 → ℝ) (ENNReal.ofReal p) volume).toReal := by
  let g : R3 → ℝ := fun x ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hconj : (p / (p - 1)).HolderConjugate p := Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_div hp1]; linarith, by field_simp [hp0.ne', hp1.ne']; ring⟩
  have hg_mem := nemytskii_memLp hp2 hp6 u
  have hw_mem := memLp_value_of_two_le_six hp2 hp6 w
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun x ↦ abs_nonneg (g x))
    (Eventually.of_forall fun x ↦ abs_nonneg (TauCeti.W1p.value w.1 x)) hg_mem.abs hw_mem.abs
  have hcongr : ∫ x : R3, |g x * TauCeti.W1p.value w.1 x| =
      ∫ x : R3, |g x| * |TauCeti.W1p.value w.1 x| :=
    integral_congr_ae (Eventually.of_forall fun x ↦ abs_mul _ _)
  change ∫ x : R3, |g x * TauCeti.W1p.value w.1 x| ≤ _
  rw [hcongr, ← eLpNorm_toReal_eq_integral_rpow (div_pos hp0 hp1) hg_mem,
    ← eLpNorm_toReal_eq_integral_rpow hp0 hw_mem]
  exact hhold
private lemma toReal_eLpNorm_value_le {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H1R3,
      (eLpNorm (TauCeti.W1p.value u.1 : R3 → ℝ) (ENNReal.ofReal p) volume).toReal ≤ C * ‖u‖ := by
  obtain ⟨C, hC_pos, hbd⟩ := TauCeti.exists_eLpNorm_value_le_of_two_le_le_six hp2 hp6
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hbd' := hbd u.1; rw [← ofReal_norm] at hbd'
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_lt_top.ne) hbd'
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg _)] at hto
private lemma holder_two_two_prod {p : ℝ} (hp0 : 0 < p) {k m : R3 → ℝ}
    (hk : MemLp k (ENNReal.ofReal p) volume) (hm : MemLp m (ENNReal.ofReal p) volume) :
    MemLp (fun x : R3 ↦ |k x| * |m x|) (ENNReal.ofReal (p / 2)) volume ∧
      (eLpNorm (fun x : R3 ↦ |k x| * |m x|) (ENNReal.ofReal (p / 2)) volume).toReal ≤
        (eLpNorm k (ENNReal.ofReal p) volume).toReal *
          (eLpNorm m (ENNReal.ofReal p) volume).toReal := by
  have hp_eq : (2 : ℝ) * (p / 2) = p := by ring
  have hk_half := memLp_rpow_of_memLp zero_lt_two (by positivity : 0 < p / 2)
    (fun x ↦ abs_nonneg (k x)) (by rw [hp_eq]; exact hk.abs)
  have hm_half := memLp_rpow_of_memLp zero_lt_two (by positivity : 0 < p / 2)
    (fun x ↦ abs_nonneg (m x)) (by rw [hp_eq]; exact hm.abs)
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hint_prod : Integrable (fun x : R3 ↦ (|k x| * |m x|) ^ (p / 2)) volume :=
    (integrable_mul_of_memLp_conj one_le_two one_le_two h22
      (fun x ↦ Real.rpow_nonneg (abs_nonneg (k x)) _)
      (fun x ↦ Real.rpow_nonneg (abs_nonneg (m x)) _) hk_half hm_half).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)])
  have hmeas_km : AEStronglyMeasurable (fun x : R3 ↦ |k x| * |m x|) volume :=
    continuous_mul.comp_aestronglyMeasurable₂ hk.abs.aestronglyMeasurable
      hm.abs.aestronglyMeasurable
  have hmem_prod : MemLp (fun x : R3 ↦ |k x| * |m x|) (ENNReal.ofReal (p / 2)) volume := by
    rw [← integrable_norm_rpow_iff hmeas_km (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    exact hint_prod.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))])
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h22
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hk_half hm_half
  have hleft : ∫ x : R3, (|k x| * |m x|) ^ (p / 2) ≤
      (∫ x : R3, |k x| ^ p) ^ (1 / 2 : ℝ) * (∫ x : R3, |m x| ^ p) ^ (1 / 2 : ℝ) := by
    have hc1 : (fun x : R3 ↦ (|k x| * |m x|) ^ (p / 2)) =
        fun x ↦ |k x| ^ (p / 2) * |m x| ^ (p / 2) :=
      funext fun x ↦ Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    have hc2 : (fun x : R3 ↦ (|k x| ^ (p / 2)) ^ (2 : ℝ)) = fun x ↦ |k x| ^ p :=
      funext fun x ↦ by rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    have hc3 : (fun x : R3 ↦ (|m x| ^ (p / 2)) ^ (2 : ℝ)) = fun x ↦ |m x| ^ p :=
      funext fun x ↦ by rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    simpa only [hc1, hc2, hc3, one_div] using hhold
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)
    hleft (by positivity : 0 ≤ 2 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    show (1 / 2 : ℝ) * (2 / p) = 1 / p by field_simp [hp0.ne']] at hrpow
  have heq_prod : (∫ x : R3, (|k x| * |m x|) ^ (p / 2)) ^ (2 / p) =
      (eLpNorm (fun x : R3 ↦ |k x| * |m x|) (ENNReal.ofReal (p / 2)) volume).toReal := by
    have h := eLpNorm_toReal_eq_integral_rpow (by positivity : 0 < p / 2) hmem_prod
    have hab : (fun x : R3 ↦ |(|k x| * |m x|)| ^ (p / 2)) = fun x ↦ (|k x| * |m x|) ^ (p / 2) :=
      funext fun x ↦ by rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    simpa only [hab, one_div_div] using h
  rw [heq_prod, eLpNorm_toReal_eq_integral_rpow hp0 hk, eLpNorm_toReal_eq_integral_rpow hp0 hm]
    at hrpow
  exact ⟨hmem_prod, hrpow⟩
private lemma holder_triple_value_bound {p : ℝ} (hp2 : 2 < p) {f g k m : R3 → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hk : MemLp k (ENNReal.ofReal p) volume) (hm : MemLp m (ENNReal.ofReal p) volume) :
    Integrable (fun x : R3 ↦ (|f x| + |g x|) ^ (p - 2) * |k x| * |m x|) volume ∧
      ∫ x : R3, (|f x| + |g x|) ^ (p - 2) * |k x| * |m x| ≤
        ((eLpNorm f (ENNReal.ofReal p) volume).toReal +
          (eLpNorm g (ENNReal.ofReal p) volume).toReal) ^ (p - 2) *
          (eLpNorm k (ENNReal.ofReal p) volume).toReal *
          (eLpNorm m (ENNReal.ofReal p) volume).toReal := by
  have hp0 : 0 < p := zero_lt_two.trans hp2
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp2
  have hq1_gt1 : 1 < p / (p - 2) := by rw [one_lt_div hp2_pos]; linarith
  have hq2_gt1 : 1 < p / 2 := by linarith
  have hconj : (p / (p - 2)).HolderConjugate (p / 2) := Real.holderConjugate_iff.mpr
    ⟨hq1_gt1, by field_simp [hp0.ne', hp2_pos.ne']; ring⟩
  let s : R3 → ℝ := fun x ↦ |f x| + |g x|
  have hs_nn : ∀ x, 0 ≤ s x := fun x ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hs_mem : MemLp s (ENNReal.ofReal p) volume := hf.abs.add hg.abs
  have hs_pow_mem := memLp_rpow_of_memLp (div_pos hp0 hp2_pos) hp2_pos hs_nn
    (by rw [show p / (p - 2) * (p - 2) = p by field_simp [hp2_pos.ne']]; exact hs_mem)
  obtain ⟨hkm_mem, hkm_le⟩ := holder_two_two_prod hp0 hk hm
  have hint_all : Integrable (fun x : R3 ↦ s x ^ (p - 2) * |k x| * |m x|) volume :=
    (integrable_mul_of_memLp_conj hq1_gt1.le hq2_gt1.le hconj
      (fun x ↦ Real.rpow_nonneg (hs_nn x) _) (fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      hs_pow_mem hkm_mem).congr (Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hs_nn x) _)
    (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hs_pow_mem hkm_mem
  have hs_pow_norm : (∫ x : R3, (s x ^ (p - 2)) ^ (p / (p - 2))) ^ (1 / (p / (p - 2))) ≤
      ((eLpNorm f (ENNReal.ofReal p) volume).toReal +
        (eLpNorm g (ENNReal.ofReal p) volume).toReal) ^ (p - 2) := by
    have heq_s : ∫ x : R3, (s x ^ (p - 2)) ^ (p / (p - 2)) = ∫ x : R3, s x ^ p :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← Real.rpow_mul (hs_nn x)]; congr 1; field_simp [hp2_pos.ne'])
    rw [heq_s, one_div_div]
    have htri := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hf.abs.eLpNorm_ne_top, hg.abs.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (f := |f|) (g := |g|) (μ := volume) (by
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by linarith)))
    rw [ENNReal.toReal_add hf.abs.eLpNorm_ne_top hg.abs.eLpNorm_ne_top] at htri
    have hna : eLpNorm |f| (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume :=
      (eLpNorm_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_eq_abs (f x)).symm)).trans
        (eLpNorm_norm f hf.aestronglyMeasurable)
    have hnb : eLpNorm |g| (ENNReal.ofReal p) volume = eLpNorm g (ENNReal.ofReal p) volume :=
      (eLpNorm_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_eq_abs (g x)).symm)).trans
        (eLpNorm_norm g hg.aestronglyMeasurable)
    rw [hna, hnb] at htri
    have h0 : (∫ x : R3, s x ^ p) ^ (1 / p) = (eLpNorm s (ENNReal.ofReal p) volume).toReal := by
      have h := eLpNorm_toReal_eq_integral_rpow hp0 hs_mem
      have hab : (fun x : R3 ↦ |s x| ^ p) = fun x ↦ s x ^ p :=
        funext fun x ↦ by rw [abs_of_nonneg (hs_nn x)]
      simpa only [hab] using h
    rw [show (∫ x : R3, s x ^ p) ^ ((p - 2) / p) =
        (eLpNorm s (ENNReal.ofReal p) volume).toReal ^ (p - 2) by
      rw [← h0, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (hs_nn _) _)]
      congr 1; ring]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg htri hp2_pos.le
  have hkm_norm : (∫ x : R3, (|k x| * |m x|) ^ (p / 2)) ^ (1 / (p / 2)) =
      (eLpNorm (fun x : R3 ↦ |k x| * |m x|) (ENNReal.ofReal (p / 2)) volume).toReal := by
    have h := eLpNorm_toReal_eq_integral_rpow (by positivity : 0 < p / 2) hkm_mem
    have hab : (fun x : R3 ↦ |(|k x| * |m x|)| ^ (p / 2)) = fun x ↦ (|k x| * |m x|) ^ (p / 2) :=
      funext fun x ↦ by rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    simpa only [hab] using h
  refine ⟨hint_all, ?_⟩
  rw [show ∫ x : R3, s x ^ (p - 2) * |k x| * |m x| =
      ∫ x : R3, s x ^ (p - 2) * (|k x| * |m x|) from by simp only [mul_assoc]]
  refine hhold.trans ?_
  rw [hkm_norm]
  exact (mul_le_mul hs_pow_norm hkm_le ENNReal.toReal_nonneg
    (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring)
private def lpIntegralDerivLinear {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    H1R3 →ₗ[ℝ] ℝ where
  toFun h := p * ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
    TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x
  map_add' h₁ h₂ := by
    let g : R3 → ℝ := fun x ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x
    have hae : (fun x : R3 ↦ g x * TauCeti.W1p.value (h₁ + h₂).1 x) =ᵐ[volume]
        fun x ↦ g x * TauCeti.W1p.value h₁.1 x + g x * TauCeti.W1p.value h₂.1 x := by
      filter_upwards [ae_eq_top_iff.mp (TauCeti.W1p.value_add_ae h₁.1 h₂.1)] with x hx
      rw [Submodule.coe_add, hx, Pi.add_apply, mul_add]
    have h_int : (∫ x : R3, g x * TauCeti.W1p.value (h₁ + h₂).1 x) =
        (∫ x : R3, g x * TauCeti.W1p.value h₁.1 x) + ∫ x : R3, g x * TauCeti.W1p.value h₂.1 x :=
      (integral_congr_ae hae).trans (integral_add (integrable_rpow_mul_value hp2 hp6 u h₁)
        (integrable_rpow_mul_value hp2 hp6 u h₂))
    exact (congrArg (p * ·) h_int).trans (mul_add p _ _)
  map_smul' c h := by
    let g : R3 → ℝ := fun x ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x
    have hae : (fun x : R3 ↦ g x * TauCeti.W1p.value (c • h).1 x) =ᵐ[volume]
        fun x ↦ c * (g x * TauCeti.W1p.value h.1 x) := by
      filter_upwards [ae_eq_top_iff.mp (TauCeti.W1p.value_smul_ae c h.1)] with x hx
      rw [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
    have h_int : (∫ x : R3, g x * TauCeti.W1p.value (c • h).1 x) =
        c * ∫ x : R3, g x * TauCeti.W1p.value h.1 x :=
      (integral_congr_ae hae).trans (integral_const_mul c _)
    change p * ∫ x : R3, g x * TauCeti.W1p.value (c • h).1 x =
      c * (p * ∫ x : R3, g x * TauCeti.W1p.value h.1 x)
    rw [h_int]; ring
private def lpIntegralDerivAux {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) : H1R3 →L[ℝ] ℝ :=
  let g : R3 → ℝ := fun x ↦ |TauCeti.W1p.value u.1 x| ^ (p - 2) * TauCeti.W1p.value u.1 x
  let C_gn : ℝ := (toReal_eLpNorm_value_le hp2 hp6).choose
  let K : ℝ := |p| * (eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume).toReal * C_gn
  (lpIntegralDerivLinear hp2 hp6 u).mkContinuous K fun h ↦ by
    have hbd := (toReal_eLpNorm_value_le hp2 hp6).choose_spec.2 h
    have hreal := nemytskii_abs_integral_le hp2 hp6 u h
    change ‖p * ∫ x : R3, g x * TauCeti.W1p.value h.1 x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg p)).trans ?_
    refine (mul_le_mul_of_nonneg_left hreal (abs_nonneg p)).trans ?_
    dsimp only [K]; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbd ENNReal.toReal_nonneg) (abs_nonneg p)
/-- Fréchet derivative of the $L^p$ integral $u \mapsto \int_{\mathbb{R}^3} |u|^p$ for
$2 \le p \le 6$ (and $0$ outside $[2, 6]$). -/
def lpIntegralDeriv (p : ℝ) (u : H1R3) : H1R3 →L[ℝ] ℝ :=
  if h : 2 ≤ p ∧ p ≤ 6 then lpIntegralDerivAux h.1 h.2 u else 0
theorem lpIntegralDeriv_def (p : ℝ) (u h : H1R3) :
    lpIntegralDeriv p u h =
      if 2 ≤ p ∧ p ≤ 6 then
        p * ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
          TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x
      else 0 := by
  by_cases hp : 2 ≤ p ∧ p ≤ 6
  · rw [lpIntegralDeriv, dite_eq_left hp, ite_eq_left hp]; rfl
  · rw [lpIntegralDeriv, dite_eq_right hp, ite_eq_right hp, zero_apply]
@[simp, grind =]
theorem lpIntegralDeriv_apply {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u h : H1R3) :
    lpIntegralDeriv p u h =
      p * ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
        TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x := by
  rw [lpIntegralDeriv_def, ite_eq_left ⟨hp2, hp6⟩]
/-- Fréchet differentiability of $u \mapsto \int_{\mathbb{R}^3} |u|^p$ on $H^1(\mathbb{R}^3)$ for
all $2 < p \le 6$, including $p = 6$. -/
theorem hasFDerivAt_lpIntegral {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) (u : H1R3) :
    HasFDerivAt (lpIntegral p) (lpIntegralDeriv p u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  obtain ⟨C, hC_pos, hC_bd⟩ := toReal_eLpNorm_value_le hp2.le hp6
  have hp1 : 0 < p - 1 := by linarith
  have hp2' : 0 ≤ p - 2 := by linarith
  let uf : R3 → ℝ := TauCeti.W1p.value u.1
  let M : ℝ := p * (p - 1) * (2 : ℝ) ^ (p - 2) * C ^ 2
  have hM_nn : 0 ≤ M := by positivity
  intro ε hε
  let B : ℝ := ((eLpNorm uf (ENNReal.ofReal p) volume).toReal + C) ^ (p - 2)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 (ε / (M * B + 1)),
    lt_min zero_lt_one (div_pos hε (by positivity)), fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hh_eps : M * B * ‖h‖ ≤ ε := by
    have hlt : ‖h‖ < ε / (M * B + 1) := hh.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hlt; nlinarith [norm_nonneg h]
  let hf : R3 → ℝ := TauCeti.W1p.value h.1
  have hadd_ae : (TauCeti.W1p.value (u + h).1 : R3 → ℝ) =ᵐ[volume] fun x ↦ uf x + hf x := by
    filter_upwards [ae_eq_top_iff.mp (TauCeti.W1p.value_add_ae u.1 h.1)] with x hx
    dsimp only [uf, hf] at hx ⊢; rw [Submodule.coe_add, hx, Pi.add_apply]
  have hint_uh : Integrable (fun x : R3 ↦ |uf x + hf x| ^ p) volume :=
    (integrable_abs_rpow_of_two_le_six hp2.le hp6 (u + h)).congr
      (hadd_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_u := integrable_abs_rpow_of_two_le_six hp2.le hp6 u
  have hint_sub1 : Integrable (fun x : R3 ↦ |uf x + hf x| ^ p - |uf x| ^ p) volume :=
    hint_uh.sub hint_u
  have hint_der : Integrable (fun x : R3 ↦ p * |uf x| ^ (p - 2) * uf x * hf x) volume :=
    ((integrable_rpow_mul_value hp2.le hp6 u h).const_mul p).congr
      (Eventually.of_forall fun x ↦ by dsimp only [uf, hf]; ring)
  have hdiff_eq : lpIntegral p (u + h) - lpIntegral p u - lpIntegralDeriv p u h =
      ∫ x : R3, (|uf x + hf x| ^ p - |uf x| ^ p - p * |uf x| ^ (p - 2) * uf x * hf x) := by
    have hl1 : lpIntegral p (u + h) = ∫ x : R3, |uf x + hf x| ^ p :=
      (lpIntegral_def p (u + h)).trans
        (integral_congr_ae (hadd_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
    have hl2 : lpIntegralDeriv p u h = ∫ x : R3, p * |uf x| ^ (p - 2) * uf x * hf x :=
      (lpIntegralDeriv_apply hp2.le hp6 u h).trans ((integral_const_mul _ _).symm.trans
        (integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [uf, hf]; ring)))
    exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) hl1 (lpIntegral_def p u)) hl2).trans
      ((congrArg (· - _) (integral_sub hint_uh hint_u).symm).trans
        (integral_sub hint_sub1 hint_der).symm)
  obtain ⟨hint_bd, hbd_int⟩ := holder_triple_value_bound hp2
    (memLp_value_of_two_le_six hp2.le hp6 u) (memLp_value_of_two_le_six hp2.le hp6 h)
    (memLp_value_of_two_le_six hp2.le hp6 h) (memLp_value_of_two_le_six hp2.le hp6 h)
  have hnorm_le : ‖lpIntegral p (u + h) - lpIntegral p u - lpIntegralDeriv p u h‖ ≤
      (p * (p - 1) * (2 : ℝ) ^ (p - 2)) *
        ((eLpNorm uf (ENNReal.ofReal p) volume).toReal +
          (eLpNorm hf (ENNReal.ofReal p) volume).toReal) ^ (p - 2) *
        (eLpNorm hf (ENNReal.ofReal p) volume).toReal *
        (eLpNorm hf (ENNReal.ofReal p) volume).toReal := by
    rw [hdiff_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h2 : ∫ x : R3, ‖|uf x + hf x| ^ p - |uf x| ^ p - p * |uf x| ^ (p - 2) * uf x * hf x‖ ≤
        (p * (p - 1) * (2 : ℝ) ^ (p - 2)) *
          ∫ x : R3, (|uf x| + |hf x|) ^ (p - 2) * |hf x| * |hf x| := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hint_bd.const_mul _) (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs]; exact (abs_rpow_taylor_sub_le hp2 _ _).trans_eq (by ring)
    exact h2.trans ((mul_le_mul_of_nonneg_left hbd_int (by positivity)).trans_eq (by ring))
  have hh_norm := hC_bd h
  have hpow_le : ((eLpNorm uf (ENNReal.ofReal p) volume).toReal +
      (eLpNorm hf (ENNReal.ofReal p) volume).toReal) ^ (p - 2) ≤ B :=
    Real.rpow_le_rpow (by positivity)
      (by linarith [hh_norm, mul_le_mul_of_nonneg_left hh1 hC_pos.le]) hp2'
  refine hnorm_le.trans ?_
  calc (p * (p - 1) * (2 : ℝ) ^ (p - 2)) *
        ((eLpNorm uf (ENNReal.ofReal p) volume).toReal +
          (eLpNorm hf (ENNReal.ofReal p) volume).toReal) ^ (p - 2) *
        (eLpNorm hf (ENNReal.ofReal p) volume).toReal *
        (eLpNorm hf (ENNReal.ofReal p) volume).toReal
      ≤ (p * (p - 1) * (2 : ℝ) ^ (p - 2)) * B * (C * ‖h‖) * (C * ‖h‖) := by gcongr
    _ = (M * B * ‖h‖) * ‖h‖ := by dsimp only [M]; ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh_eps (norm_nonneg h)
private lemma continuous_of_opNorm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E →L[ℝ] ℝ}
    (h : ∀ u₀ : E, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ‖u - u₀‖ ≤ 1 → ‖F u - F u₀‖ ≤ M * ‖u - u₀‖) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro u₀
  obtain ⟨M, hM, hbd⟩ := h u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 (ε / (M + 1)),
    lt_min zero_lt_one (div_pos hε (by positivity)), fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu
  rw [dist_zero_right, norm_norm]
  calc ‖F u - F u₀‖ ≤ M * ‖u - u₀‖ := hbd u (hu.trans_le (min_le_left _ _)).le
    _ < (M + 1) * (ε / (M + 1)) := by
        nlinarith [hu.trans_le (min_le_right _ _), norm_nonneg (u - u₀)]
    _ = ε := mul_div_cancel₀ _ (by positivity)
theorem continuous_lpIntegralDeriv {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) :
    Continuous (lpIntegralDeriv p) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := toReal_eLpNorm_value_le hp2.le hp6
  have hp1 : 0 < p - 1 := by linarith
  have hp2' : 0 ≤ p - 2 := by linarith
  refine continuous_of_opNorm_sub_le fun u₀ ↦ ?_
  let uf₀ : R3 → ℝ := TauCeti.W1p.value u₀.1
  let B : ℝ := (2 * (eLpNorm uf₀ (ENNReal.ofReal p) volume).toReal + C) ^ (p - 2)
  let M : ℝ := p * (p - 1) * C ^ 2 * B
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨M, hM_nn, fun u hu1 ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (norm_nonneg _)) fun h ↦ ?_
  let uf : R3 → ℝ := TauCeti.W1p.value u.1
  let df : R3 → ℝ := TauCeti.W1p.value (u - u₀).1
  let hf : R3 → ℝ := TauCeti.W1p.value h.1
  have hi1 := integrable_rpow_mul_value hp2.le hp6 u h
  have hi2 := integrable_rpow_mul_value hp2.le hp6 u₀ h
  have hi_sub : Integrable (fun x : R3 ↦
      |uf x| ^ (p - 2) * uf x * hf x - |uf₀ x| ^ (p - 2) * uf₀ x * hf x) volume := hi1.sub hi2
  have hdiff_eval : ‖(lpIntegralDeriv p u - lpIntegralDeriv p u₀) h‖ =
      p * |∫ x : R3, (|uf x| ^ (p - 2) * uf x * hf x -
        |uf₀ x| ^ (p - 2) * uf₀ x * hf x)| := by
    have hev : (lpIntegralDeriv p u - lpIntegralDeriv p u₀) h =
        p * ((∫ x : R3, |uf x| ^ (p - 2) * uf x * hf x) -
          ∫ x : R3, |uf₀ x| ^ (p - 2) * uf₀ x * hf x) := by
      rw [sub_apply, lpIntegralDeriv_apply hp2.le hp6, lpIntegralDeriv_apply hp2.le hp6, mul_sub]
    rw [hev, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two.trans hp2)]
    exact congrArg (fun z ↦ p * |z|) (integral_sub hi1 hi2).symm
  rw [hdiff_eval]
  obtain ⟨hint_bd, hbd_int⟩ := holder_triple_value_bound hp2
    (memLp_value_of_two_le_six hp2.le hp6 u) (memLp_value_of_two_le_six hp2.le hp6 u₀)
    (memLp_value_of_two_le_six hp2.le hp6 (u - u₀)) (memLp_value_of_two_le_six hp2.le hp6 h)
  have hsub_ae : df =ᵐ[volume] fun x ↦ uf x - uf₀ x := by
    filter_upwards [ae_eq_top_iff.mp (TauCeti.W1p.value_sub_ae u.1 u₀.1)] with x hx
    dsimp only [df, uf, uf₀] at hx ⊢; rw [Submodule.coe_sub, hx, Pi.sub_apply]
  have h_int_abs : |∫ x : R3, (|uf x| ^ (p - 2) * uf x * hf x -
      |uf₀ x| ^ (p - 2) * uf₀ x * hf x)| ≤
      (p - 1) * ∫ x : R3, (|uf x| + |uf₀ x|) ^ (p - 2) * |df x| * |hf x| := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hi_sub.norm (hint_bd.const_mul (p - 1))
      (hsub_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, ← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_rpow_mul_self_sub_le hp2 _ _)
      (abs_nonneg _)).trans_eq (by ring)
  have h_u_bd : (eLpNorm uf (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm uf₀ (ENNReal.ofReal p) volume).toReal + C := by
    have hm_u0 := memLp_value_of_two_le_six hp2.le hp6 u₀
    have hm_d := memLp_value_of_two_le_six hp2.le hp6 (u - u₀)
    have hadd : uf =ᵐ[volume] fun x ↦ uf₀ x + df x :=
      hsub_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring
    have htri : (eLpNorm uf (ENNReal.ofReal p) volume).toReal ≤
        (eLpNorm uf₀ (ENNReal.ofReal p) volume).toReal +
          (eLpNorm df (ENNReal.ofReal p) volume).toReal := by
      rw [eLpNorm_congr_ae hadd]
      have hle := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hm_u0.eLpNorm_ne_top, hm_d.eLpNorm_ne_top⟩)
        (eLpNorm_add_le (f := uf₀) (g := df) (μ := volume) (by
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
          exact ENNReal.ofReal_le_ofReal (by linarith)))
      rwa [ENNReal.toReal_add hm_u0.eLpNorm_ne_top hm_d.eLpNorm_ne_top] at hle
    linarith [hC_bd (u - u₀), mul_le_of_le_one_right hC_pos.le hu1]
  have hpow_le : ((eLpNorm uf (ENNReal.ofReal p) volume).toReal +
      (eLpNorm uf₀ (ENNReal.ofReal p) volume).toReal) ^ (p - 2) ≤ B :=
    Real.rpow_le_rpow (by positivity) (by linarith) hp2'
  calc p * |∫ x : R3, (|uf x| ^ (p - 2) * uf x * hf x - |uf₀ x| ^ (p - 2) * uf₀ x * hf x)|
      ≤ p * ((p - 1) * ∫ x : R3, (|uf x| + |uf₀ x|) ^ (p - 2) * |df x| * |hf x|) :=
        mul_le_mul_of_nonneg_left h_int_abs (zero_lt_two.trans hp2).le
    _ ≤ p * ((p - 1) * (((eLpNorm uf (ENNReal.ofReal p) volume).toReal +
          (eLpNorm uf₀ (ENNReal.ofReal p) volume).toReal) ^ (p - 2) *
          (eLpNorm df (ENNReal.ofReal p) volume).toReal *
          (eLpNorm hf (ENNReal.ofReal p) volume).toReal)) := by gcongr
    _ ≤ p * ((p - 1) * (B * (C * ‖u - u₀‖) * (C * ‖h‖))) := by
        have h1 := hC_bd (u - u₀); have h2 := hC_bd h; gcongr
    _ = M * ‖u - u₀‖ * ‖h‖ := by dsimp only [M]; ring
theorem contDiff_lpIntegral {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) : ContDiff ℝ 1 (lpIntegral p) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_lpIntegral hp2 hp6 u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (lpIntegral p) = lpIntegralDeriv p from
    funext fun u ↦ (hasFDerivAt_lpIntegral hp2 hp6 u).fderiv]
  exact continuous_lpIntegralDeriv hp2 hp6
theorem continuous_lpIntegral {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) : Continuous (lpIntegral p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · rw [show lpIntegral 2 = l2NormSq from funext fun u ↦ (l2NormSq_eq_lpIntegral_two u).symm]
    exact continuous_l2NormSq
  · exact (contDiff_lpIntegral hp2_lt hp6).continuous
private lemma kirchhoffCombo_deriv_apply {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (c₁ c₂ : ℝ) (u h : H1R3) :
    (c₁ • gradNormSqDeriv u - c₂ • massFunctionalDeriv u -
      (1 / p) • lpIntegralDeriv p u - (1 / 6 : ℝ) • lpIntegralDeriv 6 u) h =
      2 * c₁ * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient h.1⟫_ℝ -
        c₂ * ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value h.1⟫_ℝ -
        (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
          TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x) -
        ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value h.1 x := by
  have hp0 : p ≠ 0 := by linarith
  have hfive : (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ ((6 : ℝ) - 2) *
      TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x) =
      ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value h.1 x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [show (6 : ℝ) - 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      ring)
  have hp_term : (1 / p) * lpIntegralDeriv p u h =
      ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
        TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x :=
    (congrArg ((1 / p) * ·) (lpIntegralDeriv_apply hp2 hp6 u h)).trans (by field_simp [hp0])
  have h6_term : (1 / 6 : ℝ) * lpIntegralDeriv 6 u h =
      ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value h.1 x :=
    (congrArg ((1 / 6 : ℝ) * ·) ((lpIntegralDeriv_apply (by norm_num : (2 : ℝ) ≤ 6) le_rfl u h
      ).trans (congrArg ((6 : ℝ) * ·) hfive))).trans (by ring)
  have h12 : c₁ * gradNormSqDeriv u h - c₂ * massFunctionalDeriv u h =
      2 * c₁ * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient h.1⟫_ℝ -
        c₂ * ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value h.1⟫_ℝ :=
    (congrArg₂ (· - ·) (congrArg (c₁ * ·) (gradNormSqDeriv_apply u h))
      (congrArg (c₂ * ·) (massFunctionalDeriv_apply u h))).trans (by ring)
  have hexp : (c₁ • gradNormSqDeriv u - c₂ • massFunctionalDeriv u -
      (1 / p) • lpIntegralDeriv p u - (1 / 6 : ℝ) • lpIntegralDeriv 6 u) h =
      (c₁ * gradNormSqDeriv u h - c₂ * massFunctionalDeriv u h) -
        (1 / p) * lpIntegralDeriv p u h - (1 / 6 : ℝ) * lpIntegralDeriv 6 u h := rfl
  exact hexp.trans (congrArg₂ (· - ·) (congrArg₂ (· - ·) h12 hp_term) h6_term)
/-- Fréchet derivative of the Kirchhoff energy functional $E(u)$. -/
def kirchhoffEnergyDeriv (a b p : ℝ) (u : H1R3) : H1R3 →L[ℝ] ℝ :=
  (a / 2 + (b / 2) * gradNormSq u) • gradNormSqDeriv u -
    (1 / p) • lpIntegralDeriv p u - (1 / 6 : ℝ) • lpIntegralDeriv 6 u
theorem kirchhoffEnergyDeriv_def (a b p : ℝ) (u : H1R3) : kirchhoffEnergyDeriv a b p u =
    (a / 2 + (b / 2) * gradNormSq u) • gradNormSqDeriv u -
      (1 / p) • lpIntegralDeriv p u - (1 / 6 : ℝ) • lpIntegralDeriv 6 u := by rfl
theorem kirchhoffEnergyDeriv_apply {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (a b : ℝ) (u h : H1R3) :
    kirchhoffEnergyDeriv a b p u h =
      (a + b * gradNormSq u) * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient h.1⟫_ℝ -
        (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
          TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x) -
        ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value h.1 x := by
  have hcombo := kirchhoffCombo_deriv_apply hp2 hp6 (a / 2 + (b / 2) * gradNormSq u) 0 u h
  have hd : kirchhoffEnergyDeriv a b p u h =
      (a / 2 + (b / 2) * gradNormSq u) * gradNormSqDeriv u h -
        (1 / p) * lpIntegralDeriv p u h - (1 / 6 : ℝ) * lpIntegralDeriv 6 u h := rfl
  have hc : ((a / 2 + (b / 2) * gradNormSq u) • gradNormSqDeriv u -
      (0 : ℝ) • massFunctionalDeriv u - (1 / p) • lpIntegralDeriv p u -
      (1 / 6 : ℝ) • lpIntegralDeriv 6 u) h =
      ((a / 2 + (b / 2) * gradNormSq u) * gradNormSqDeriv u h -
        0 * massFunctionalDeriv u h) -
        (1 / p) * lpIntegralDeriv p u h - (1 / 6 : ℝ) * lpIntegralDeriv 6 u h := rfl
  linarith
theorem hasFDerivAt_kirchhoffEnergy {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) (a b : ℝ) (u : H1R3) :
    HasFDerivAt (kirchhoffEnergy a b p) (kirchhoffEnergyDeriv a b p u) u := by
  rw [show kirchhoffEnergy a b p = fun w ↦ (a / 2) * gradNormSq w + (b / 4) * (gradNormSq w) ^ 2 -
      (1 / p) * lpIntegral p w - (1 / 6) * lpIntegral 6 w from funext (kirchhoffEnergy_def a b p)]
  have hg := hasFDerivAt_gradNormSq u
  have hg2 := ((hasDerivAt_pow 2 (gradNormSq u)).comp_hasFDerivAt u hg).const_mul (b / 4)
  refine ((((hg.const_mul (a / 2)).add hg2).sub
    ((hasFDerivAt_lpIntegral hp2 hp6 u).const_mul (1 / p))).sub
    ((hasFDerivAt_lpIntegral (by norm_num : (2 : ℝ) < 6) le_rfl u).const_mul (1 / 6))).congr_fderiv
    ?_
  rw [kirchhoffEnergyDeriv_def]; ext h
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Nat.cast_ofNat]; ring
theorem contDiff_kirchhoffEnergy {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) (a b : ℝ) :
    ContDiff ℝ 1 (kirchhoffEnergy a b p) := by
  rw [show kirchhoffEnergy a b p = fun w ↦ (a / 2) * gradNormSq w + (b / 4) * (gradNormSq w) ^ 2 -
      (1 / p) * lpIntegral p w - (1 / 6) * lpIntegral 6 w from funext (kirchhoffEnergy_def a b p)]
  exact (((contDiff_const.mul contDiff_gradNormSq).add
    (contDiff_const.mul (contDiff_gradNormSq.pow 2))).sub
    (contDiff_const.mul (contDiff_lpIntegral hp2 hp6))).sub
    (contDiff_const.mul (contDiff_lpIntegral (by norm_num) le_rfl))
theorem kirchhoffEnergyDeriv_sub_mul_massFunctionalDeriv {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (a b lam : ℝ) (u h : H1R3) :
    kirchhoffEnergyDeriv a b p u h - lam * massFunctionalDeriv u h =
      (a + b * gradNormSq u) * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient h.1⟫_ℝ -
        lam * ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value h.1⟫_ℝ -
        (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
          TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x) -
        ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value h.1 x :=
  (congrArg₂ (· - ·) (kirchhoffEnergyDeriv_apply hp2 hp6 a b u h)
    (congrArg (lam * ·) (massFunctionalDeriv_apply u h))).trans (by ring)
theorem isWeakKirchhoffSol_iff_deriv {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (a b : ℝ) (u : H1R3) (lam : ℝ) :
    IsWeakKirchhoffSol a b p u lam ↔
      kirchhoffEnergyDeriv a b p u - lam • massFunctionalDeriv u = 0 := by
  rw [isWeakKirchhoffSol_def, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun phi ↦ ?_
  have hev : (kirchhoffEnergyDeriv a b p u - lam • massFunctionalDeriv u) phi =
      kirchhoffEnergyDeriv a b p u phi - lam * massFunctionalDeriv u phi := rfl
  have hz : (0 : H1R3 →L[ℝ] ℝ) phi = 0 := rfl
  have hexp := kirchhoffEnergyDeriv_sub_mul_massFunctionalDeriv hp2 hp6 a b lam u phi
  constructor <;> intro h <;> linarith
/-- Fréchet derivative of the weighted action functional $J_\lambda(u)$ (`\ref{weak-solu}`). -/
def weightedActionJDeriv (a b A p lam : ℝ) (u : H1R3) : H1R3 →L[ℝ] ℝ :=
  ((a + b * A ^ 2) / 2) • gradNormSqDeriv u - lam • massFunctionalDeriv u -
    (1 / p) • lpIntegralDeriv p u - (1 / 6 : ℝ) • lpIntegralDeriv 6 u
theorem weightedActionJDeriv_def (a b A p lam : ℝ) (u : H1R3) : weightedActionJDeriv a b A p lam u =
    ((a + b * A ^ 2) / 2) • gradNormSqDeriv u - lam • massFunctionalDeriv u -
      (1 / p) • lpIntegralDeriv p u - (1 / 6 : ℝ) • lpIntegralDeriv 6 u := by rfl
theorem weightedActionJDeriv_apply {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (a b A lam : ℝ) (u h : H1R3) :
    weightedActionJDeriv a b A p lam u h =
      (a + b * A ^ 2) * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient h.1⟫_ℝ -
        lam * ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value h.1⟫_ℝ -
        (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
          TauCeti.W1p.value u.1 x * TauCeti.W1p.value h.1 x) -
        ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value h.1 x :=
  (DFunLike.congr_fun (weightedActionJDeriv_def a b A p lam u) h).trans
    ((kirchhoffCombo_deriv_apply hp2 hp6 _ _ u h).trans (by ring))
theorem hasFDerivAt_weightedActionJ {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6)
    (a b A lam : ℝ) (u : H1R3) :
    HasFDerivAt (weightedActionJ a b A p lam) (weightedActionJDeriv a b A p lam u) u := by
  rw [show weightedActionJ a b A p lam = fun w ↦ (a / 2) * gradNormSq w - lam * massFunctional w +
      (b * A ^ 2 / 2) * gradNormSq w - (1 / p) * lpIntegral p w - (1 / 6) * lpIntegral 6 w from
      funext fun w ↦ by rw [weightedActionJ_def, massFunctional_def]; ring]
  have hg := hasFDerivAt_gradNormSq u
  refine (((((hg.const_mul (a / 2)).sub ((hasFDerivAt_massFunctional u).const_mul lam)).add
    (hg.const_mul (b * A ^ 2 / 2))).sub
    ((hasFDerivAt_lpIntegral hp2 hp6 u).const_mul (1 / p))).sub
    ((hasFDerivAt_lpIntegral (by norm_num : (2 : ℝ) < 6) le_rfl u).const_mul (1 / 6))).congr_fderiv
    ?_
  rw [weightedActionJDeriv_def]; ext h; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring
theorem contDiff_weightedActionJ {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) (a b A lam : ℝ) :
    ContDiff ℝ 1 (weightedActionJ a b A p lam) := by
  rw [show weightedActionJ a b A p lam = fun w ↦ (a / 2) * gradNormSq w - lam * massFunctional w +
      (b * A ^ 2 / 2) * gradNormSq w - (1 / p) * lpIntegral p w - (1 / 6) * lpIntegral 6 w from
      funext fun w ↦ by rw [weightedActionJ_def, massFunctional_def]; ring]
  exact ((((contDiff_const.mul contDiff_gradNormSq).sub
    (contDiff_const.mul contDiff_massFunctional)).add
    (contDiff_const.mul contDiff_gradNormSq)).sub
    (contDiff_const.mul (contDiff_lpIntegral hp2 hp6))).sub
    (contDiff_const.mul (contDiff_lpIntegral (by norm_num) le_rfl))
theorem weightedActionJDeriv_eq_zero_iff_isWeightedWeakEllipticSol {p : ℝ} (hp2 : 2 ≤ p)
    (hp6 : p ≤ 6) (a b A lam : ℝ) (v : H1R3) :
    weightedActionJDeriv a b A p lam v = 0 ↔ IsWeightedWeakEllipticSol a b A p lam v := by
  rw [ContinuousLinearMap.ext_iff, isWeightedWeakEllipticSol_def]
  refine forall_congr' fun phi ↦ ?_
  have hz : (0 : H1R3 →L[ℝ] ℝ) phi = 0 := rfl
  have hexp := weightedActionJDeriv_apply hp2 hp6 a b A lam v phi
  constructor <;> intro h <;> linarith
/-- Fréchet derivative of the auxiliary functional $I(u, s)$ on
$\mathbb{H} = H^1(\mathbb{R}^3) \times \mathbb{R}$. -/
def auxiliaryFunctionalIDeriv (a b p : ℝ) (z : ProductH) : ProductH →L[ℝ] ℝ :=
  ((a * Real.exp (2 * z.snd) * gradNormSq z.fst +
      b * Real.exp (4 * z.snd) * (gradNormSq z.fst) ^ 2 -
      betaP p * Real.exp (p * betaP p * z.snd) * lpIntegral p z.fst -
      Real.exp (6 * z.snd) * lpIntegral 6 z.fst) • WithLp.sndL 2 ℝ H1R3 ℝ) +
    ((a / 2 * Real.exp (2 * z.snd) + b / 2 * Real.exp (4 * z.snd) * gradNormSq z.fst) •
        (gradNormSqDeriv z.fst).comp (WithLp.fstL 2 ℝ H1R3 ℝ) -
      (Real.exp (p * betaP p * z.snd) / p) •
        (lpIntegralDeriv p z.fst).comp (WithLp.fstL 2 ℝ H1R3 ℝ) -
      (Real.exp (6 * z.snd) / 6) •
        (lpIntegralDeriv 6 z.fst).comp (WithLp.fstL 2 ℝ H1R3 ℝ))
theorem auxiliaryFunctionalIDeriv_def (a b p : ℝ) (z : ProductH) :
    auxiliaryFunctionalIDeriv a b p z =
      ((a * Real.exp (2 * z.snd) * gradNormSq z.fst +
          b * Real.exp (4 * z.snd) * (gradNormSq z.fst) ^ 2 -
          betaP p * Real.exp (p * betaP p * z.snd) * lpIntegral p z.fst -
          Real.exp (6 * z.snd) * lpIntegral 6 z.fst) • WithLp.sndL 2 ℝ H1R3 ℝ) +
        ((a / 2 * Real.exp (2 * z.snd) + b / 2 * Real.exp (4 * z.snd) * gradNormSq z.fst) •
            (gradNormSqDeriv z.fst).comp (WithLp.fstL 2 ℝ H1R3 ℝ) -
          (Real.exp (p * betaP p * z.snd) / p) •
            (lpIntegralDeriv p z.fst).comp (WithLp.fstL 2 ℝ H1R3 ℝ) -
          (Real.exp (6 * z.snd) / 6) •
            (lpIntegralDeriv 6 z.fst).comp (WithLp.fstL 2 ℝ H1R3 ℝ)) := by rfl
theorem auxiliaryFunctionalIDeriv_apply (a b p : ℝ) (z w : ProductH) :
    auxiliaryFunctionalIDeriv a b p z w =
      (a * Real.exp (2 * z.snd) * gradNormSq z.fst +
        b * Real.exp (4 * z.snd) * (gradNormSq z.fst) ^ 2 -
        betaP p * Real.exp (p * betaP p * z.snd) * lpIntegral p z.fst -
        Real.exp (6 * z.snd) * lpIntegral 6 z.fst) * w.snd +
      (a / 2 * Real.exp (2 * z.snd) + b / 2 * Real.exp (4 * z.snd) * gradNormSq z.fst) *
        gradNormSqDeriv z.fst w.fst -
      (Real.exp (p * betaP p * z.snd) / p) * lpIntegralDeriv p z.fst w.fst -
      (Real.exp (6 * z.snd) / 6) * lpIntegralDeriv 6 z.fst w.fst := by
  have hev : auxiliaryFunctionalIDeriv a b p z w =
      (a * Real.exp (2 * z.snd) * gradNormSq z.fst +
        b * Real.exp (4 * z.snd) * (gradNormSq z.fst) ^ 2 -
        betaP p * Real.exp (p * betaP p * z.snd) * lpIntegral p z.fst -
        Real.exp (6 * z.snd) * lpIntegral 6 z.fst) * w.snd +
      ((a / 2 * Real.exp (2 * z.snd) + b / 2 * Real.exp (4 * z.snd) * gradNormSq z.fst) *
          gradNormSqDeriv z.fst w.fst -
        (Real.exp (p * betaP p * z.snd) / p) * lpIntegralDeriv p z.fst w.fst -
        (Real.exp (6 * z.snd) / 6) * lpIntegralDeriv 6 z.fst w.fst) := rfl
  rw [hev]; ring
private lemma hasFDerivAt_exp_snd_mul_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} (c k : ℝ) (z : WithLp 2 (E × ℝ)) (hg : HasFDerivAt g g' z.fst) :
    HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ c * Real.exp (k * w.snd) * g w.fst)
      ((c * k * Real.exp (k * z.snd) * g z.fst) • WithLp.sndL 2 ℝ E ℝ +
        (c * Real.exp (k * z.snd)) • g'.comp (WithLp.fstL 2 ℝ E ℝ)) z := by
  have hlin : HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ k * w.snd) (k • WithLp.sndL 2 ℝ E ℝ) z :=
    ((WithLp.sndL 2 ℝ E ℝ).hasFDerivAt (x := z)).const_mul k
  have hexp0 := (Real.hasDerivAt_exp (k * z.snd)).comp_hasFDerivAt z hlin
  have hexp : HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ Real.exp (k * w.snd))
      ((k * Real.exp (k * z.snd)) • WithLp.sndL 2 ℝ E ℝ) z := by
    refine hexp0.congr_fderiv ?_
    ext w; simp only [smul_apply, WithLp.sndL_apply, smul_eq_mul]; ring
  have hfst : HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ w.fst) (WithLp.fstL 2 ℝ E ℝ) z :=
    (WithLp.fstL 2 ℝ E ℝ).hasFDerivAt (x := z)
  have hprod := (hexp.const_mul c).mul (hg.comp z hfst)
  have hf_eq : ((fun y : WithLp 2 (E × ℝ) ↦ c * Real.exp (k * y.snd)) *
      (g ∘ fun w : WithLp 2 (E × ℝ) ↦ w.fst)) =
      fun w : WithLp 2 (E × ℝ) ↦ c * Real.exp (k * w.snd) * g w.fst := rfl
  rw [hf_eq] at hprod
  refine hprod.congr_fderiv ?_
  ext w
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul]
  ring
private lemma hasFDerivAt_four_term_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ g₃ g₄ : E → ℝ} {g₁' g₃' g₄' : E →L[ℝ] ℝ}
    (a b p : ℝ) (hp0 : p ≠ 0) (z : WithLp 2 (E × ℝ))
    (hg₁ : HasFDerivAt g₁ g₁' z.fst) (hg₂ : HasFDerivAt g₂ ((2 * g₁ z.fst) • g₁') z.fst)
    (hg₃ : HasFDerivAt g₃ g₃' z.fst) (hg₄ : HasFDerivAt g₄ g₄' z.fst) :
    HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦
      (a / 2) * Real.exp (2 * w.snd) * g₁ w.fst +
        (b / 4) * Real.exp (4 * w.snd) * g₂ w.fst -
        (Real.exp (p * betaP p * w.snd) / p) * g₃ w.fst -
        (Real.exp (6 * w.snd) / 6) * g₄ w.fst)
      (((a * Real.exp (2 * z.snd) * g₁ z.fst +
          b * Real.exp (4 * z.snd) * g₂ z.fst -
          betaP p * Real.exp (p * betaP p * z.snd) * g₃ z.fst -
          Real.exp (6 * z.snd) * g₄ z.fst) • WithLp.sndL 2 ℝ E ℝ) +
        ((a / 2 * Real.exp (2 * z.snd) + b / 2 * Real.exp (4 * z.snd) * g₁ z.fst) •
            g₁'.comp (WithLp.fstL 2 ℝ E ℝ) -
          (Real.exp (p * betaP p * z.snd) / p) • g₃'.comp (WithLp.fstL 2 ℝ E ℝ) -
          (Real.exp (6 * z.snd) / 6) • g₄'.comp (WithLp.fstL 2 ℝ E ℝ))) z := by
  have hsum := (((hasFDerivAt_exp_snd_mul_fst (a / 2) 2 z hg₁).add
    (hasFDerivAt_exp_snd_mul_fst (b / 4) 4 z hg₂)).sub
    (hasFDerivAt_exp_snd_mul_fst (1 / p) (p * betaP p) z hg₃)).sub
    (hasFDerivAt_exp_snd_mul_fst (1 / 6 : ℝ) 6 z hg₄)
  have hf_eq : (((fun w : WithLp 2 (E × ℝ) ↦ a / 2 * Real.exp (2 * w.snd) * g₁ w.fst) +
      fun w ↦ b / 4 * Real.exp (4 * w.snd) * g₂ w.fst) -
      (fun w ↦ 1 / p * Real.exp (p * betaP p * w.snd) * g₃ w.fst) -
      fun w ↦ (1 / 6 : ℝ) * Real.exp (6 * w.snd) * g₄ w.fst) =
      fun w : WithLp 2 (E × ℝ) ↦
        (a / 2) * Real.exp (2 * w.snd) * g₁ w.fst +
          (b / 4) * Real.exp (4 * w.snd) * g₂ w.fst -
          (Real.exp (p * betaP p * w.snd) / p) * g₃ w.fst -
          (Real.exp (6 * w.snd) / 6) * g₄ w.fst := by
    ext w; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hf_eq] at hsum
  refine hsum.congr_fderiv ?_
  ext w
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul]
  have hc : 1 / p * (p * betaP p) * Real.exp (p * betaP p * z.snd) * g₃ z.fst * w.snd =
      betaP p * Real.exp (p * betaP p * z.snd) * g₃ z.fst * w.snd := by field_simp [hp0]
  rw [hc]; ring
theorem hasFDerivAt_auxiliaryFunctionalI {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) (a b : ℝ)
    (z : ProductH) :
    HasFDerivAt (auxiliaryFunctionalI a b p) (auxiliaryFunctionalIDeriv a b p z) z := by
  have hp0 : p ≠ 0 := by linarith
  have hg := hasFDerivAt_gradNormSq z.fst
  have hg2 : HasFDerivAt (fun u : H1R3 ↦ (gradNormSq u) ^ 2)
      ((2 * gradNormSq z.fst) • gradNormSqDeriv z.fst) z.fst := by
    have hmul := hg.mul hg
    have hsq : gradNormSq * gradNormSq = fun u : H1R3 ↦ (gradNormSq u) ^ 2 :=
      funext fun u ↦ (sq (gradNormSq u)).symm
    rw [hsq] at hmul
    exact hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      change gradNormSq z.fst * gradNormSqDeriv z.fst v +
          gradNormSq z.fst * gradNormSqDeriv z.fst v =
        (2 * gradNormSq z.fst) * gradNormSqDeriv z.fst v
      ring)
  have hmain := hasFDerivAt_four_term_combo a b p hp0 z hg hg2
    (hasFDerivAt_lpIntegral hp2 hp6 z.fst)
    (hasFDerivAt_lpIntegral (by norm_num : (2 : ℝ) < 6) le_rfl z.fst)
  have hf_eq : (fun w : ProductH ↦
      (a / 2) * Real.exp (2 * w.snd) * gradNormSq w.fst +
        (b / 4) * Real.exp (4 * w.snd) * (gradNormSq w.fst) ^ 2 -
        (Real.exp (p * betaP p * w.snd) / p) * lpIntegral p w.fst -
        (Real.exp (6 * w.snd) / 6) * lpIntegral 6 w.fst) = auxiliaryFunctionalI a b p :=
    funext fun w ↦ (auxiliaryFunctionalI_def a b p w).symm
  rw [hf_eq, ← auxiliaryFunctionalIDeriv_def] at hmain
  exact hmain
theorem contDiff_auxiliaryFunctionalI {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) (a b : ℝ) :
    ContDiff ℝ 1 (auxiliaryFunctionalI a b p) := by
  rw [show auxiliaryFunctionalI a b p = fun w : ProductH ↦
      (a / 2) * Real.exp (2 * w.snd) * gradNormSq w.fst +
        (b / 4) * Real.exp (4 * w.snd) * (gradNormSq w.fst) ^ 2 -
        (Real.exp (p * betaP p * w.snd) / p) * lpIntegral p w.fst -
        (Real.exp (6 * w.snd) / 6) * lpIntegral 6 w.fst from
      funext (auxiliaryFunctionalI_def a b p)]
  have hfst : ContDiff ℝ 1 (fun w : ProductH ↦ w.fst) := (WithLp.fstL 2 ℝ H1R3 ℝ).contDiff
  have hsnd : ContDiff ℝ 1 (fun w : ProductH ↦ w.snd) := (WithLp.sndL 2 ℝ H1R3 ℝ).contDiff
  have hexp (k : ℝ) : ContDiff ℝ 1 (fun w : ProductH ↦ Real.exp (k * w.snd)) :=
    (contDiff_const.mul hsnd).exp
  have hg : ContDiff ℝ 1 (fun w : ProductH ↦ gradNormSq w.fst) := contDiff_gradNormSq.comp hfst
  exact ((((contDiff_const.mul (hexp 2)).mul hg).add
    ((contDiff_const.mul (hexp 4)).mul (hg.pow 2))).sub
    (((hexp (p * betaP p)).div_const p).mul ((contDiff_lpIntegral hp2 hp6).comp hfst))).sub
    (((hexp 6).div_const 6).mul ((contDiff_lpIntegral (by norm_num) le_rfl).comp hfst))

end FrechetDerivatives

end Papers.arxiv_2103_07174
