module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Krunić, Marko Nedeljkov, "Shadow wave
   solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit",
   arXiv:2105.14297 (v1), https://arxiv.org/abs/2105.14297. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14297.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone

/-!
# Stationary Shadow Waves in the Overcompressive Two-Flux Regime

This module establishes, under standard Lean axioms, the analytical theory of stationary shadow
wave solutions on $\mathbb{R} \times (0, \infty)$ for $\partial_t u + \partial_x (H(x) f_r(u) +
(1 - H(x)) f_l(u)) = 0$ with positive Rankine--Hugoniot deficit $\kappa = f_l(u_0) - f_r(u_1) > 0$.

## Main declarations

* `lineDeriv_time_shadowProfile_apply`, `lineDeriv_space_twoFlux_shadowProfile_apply`,
  `conservationResidual_shadowProfile_apply`, `conservationResidual_shadowProfile_eq_integral`:
  exact distributional integration-by-parts identities on `upperHalfPlane`.
* `isDistributionalNetSolution_shadowProfile_of_limits`,
  `isDistributionalNetSolution_stationary_shadowWave`: asymptotic PDE sufficiency for stationary
  shadow wave nets.
* `tendsto_mass_of_isDistributionalNetSolution`,
  `rhDeficit_nonneg_of_stationary_shadowWave_solution`,
  `not_exists_stationary_shadowWave_of_rhDeficit_neg`,
  `tendsto_strength_of_stationary_shadowWave_solution`,
  `hasDeltaLimit_of_stationary_shadowWave_solution`, `weak_unique_stationary_shadowWave`:
  unconditional mass convergence, deficit nonnegativity, and weak uniqueness.
* `exists_deltaShockWave_of_min_lt_one`, `exists_deltaShockWave_of_eq_exponent_lt_two`,
  `exists_singularShockWave_of_left_lt_right`, `exists_singularShockWave_of_right_lt_left`,
  `exists_stationary_shadowWave_of_pos_deficit`, `exists_stationary_shadowWave_overcompressive`,
  `exists_stationary_shadowWave_of_uniformSeparation`,
  `exists_stationary_shadowWave_full_classification`: existence and asymptotic classification.
* `example1LeftFlux`, `example1RightFlux`, `example1_deltaShockWave`, `example2LeftFlux`,
  `example2RightFlux`, `example2_deltaShockWave`, `singularWitnessLeftFlux`,
  `singularWitnessRightFlux`, `exists_concrete_singularShockWave_solution`: verified benchmarks.

## Source correspondence

Source: `KrunicNedeljkovShadowWaves.tex` (`arXiv:2105.14297v1`,
Section 1.1 lines 371--374 and Section 2.1 ``): Theorem 2.1 (``),
Equations (9)--(18), Table 1 (``), Example 2.1 (``), Example 2.2
(``).

## Formalization Notes

1. In `arXiv:2105.14297v1`, Theorem 2.1 (``), Equation (9) assumes $f_l(u) \sim
   u^{\nu_1}$ and $f_r(u) \sim \chi u^{\nu_2}$, while the proof substitutes pure monomials
   $u_{0,\varepsilon} = u_0 + \xi_0 \varepsilon^{-\alpha}$, $u_{1,\varepsilon} = u_1 + \xi_1
   \varepsilon^{-\beta}$. For $\chi = -1$ and $\nu_1 \ge 1$, $o(u^{\nu_1})$ terms need not vanish
   after multiplication by $\varepsilon$ along pure monomials; intermediate-value root selection
   $s_\varepsilon \to \xi_*$ with $f_l(u_{0,\varepsilon}) + f_r(u_{1,\varepsilon}) = 0$ recovers
   Theorem 2.1 under continuity of $f_l, f_r$.
2. In `arXiv:2105.14297v1`, Table 1 (``), rows 4--5 list $\nu_1 = 1, \nu_2 \ge 1$ and
   $\nu_1 \ge 1, \nu_2 = 1$ as singular shock waves; $\nu_1 = \nu_2 = 1$ gives $\alpha = \beta = 1$
   (delta shock wave), whereas strict inequality gives singular shock waves for all $1 \le \nu_1 <
   2$ and $\nu_2 > \nu_1$. Row 6 prints $(1 + c_2 / c_1)^{1 / \nu_1}$ for $1 + (c_2 / c_1)^{1 /
   \nu_1}$, and rows 1 and 4 print $\xi_1 + \xi_2 = \kappa$ for $\xi_0 + \xi_1 = \kappa$.
-/

public section
noncomputable section
namespace Papers.arxiv_2105_14297

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

/-! ### 1. Exact Integration-by-Parts Identities on the Upper Half-Plane -/

private lemma exists_support_radius_testFunction {ω : Opens (ℝ × ℝ)} (φ : TestFunction ω ℝ ⊤) : ∃ R
    : ℝ, 0 < R ∧ ∀ x t : ℝ, (R < |x| ∨ R < |t|) → φ (x, t) = 0 := by
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x t hxt ↦ ?_⟩
  by_contra hne
  have hle := Metric.mem_closedBall.mp (hR₀ (subset_tsupport φ (Function.mem_support.mpr hne)))
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hle
  have hle' : max |x| |t| ≤ max R₀ 1 := hle.trans (le_max_left _ _)
  exact hxt.elim (not_lt_of_ge ((le_max_left _ _).trans hle'))
    (not_lt_of_ge ((le_max_right _ _).trans hle'))
private lemma bounded_abs_testFunction {ω : Opens (ℝ × ℝ)} (φ : TestFunction ω ℝ ⊤) : ∃ M : ℝ, 0 ≤
    M ∧ ∀ p : ℝ × ℝ, |φ p| ≤ M := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact ⟨max M 0, le_max_right _ _,
    fun p ↦ le_trans (by simpa [Real.norm_eq_abs] using hM p) (le_max_left _ _)⟩
private lemma hasDerivAt_fst_testFunction {ω : Opens (ℝ × ℝ)} (φ : TestFunction ω ℝ ⊤) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ φ (y, t)) ((TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ :
    TestFunction ω ℝ ⊤) (x, t)) x := by
  have hf := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := (x, t))).hasFDerivAt
  rw [TestFunction.lineDerivCLM_apply_of_le le_top,
    ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv]
  exact hf.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
private lemma hasDerivAt_snd_testFunction {ω : Opens (ℝ × ℝ)} (φ : TestFunction ω ℝ ⊤) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (x, s)) ((TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ :
    TestFunction ω ℝ ⊤) (x, t)) t := by
  have hf := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := (x, t))).hasFDerivAt
  rw [TestFunction.lineDerivCLM_apply_of_le le_top,
    ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv]
  exact hf.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
private lemma setIntegral_Ioc_deriv_mul_const {g g' w : ℝ → ℝ} {p q c : ℝ} (hpq : p ≤ q) (hg : ∀ x
    : ℝ, HasDerivAt g (g' x) x) (hg'_cont : Continuous g') (hw_eq : ∀ x ∈ Ioo p q, w x = c) : ∫ x
    in Ioc p q, g' x * w x = c * (g q - g p) := by
  rw [(setIntegral_congr_set Ioo_ae_eq_Ioc).symm,
    setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ by rw [hw_eq x hx, mul_comm]),
    setIntegral_congr_set Ioo_ae_eq_Ioc, integral_const_mul, ← intervalIntegral.integral_of_le hpq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg x)
      (hg'_cont.intervalIntegrable p q)]
private lemma neg_integral_deriv_mul_piecewiseFour {g g' w : ℝ → ℝ} {x₁ x₂ x₃ c₀ c₁ c₂ c₃ R : ℝ}
    (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hRx₁ : -R < x₁) (hx₃R : x₃ < R) (hg : ∀ x : ℝ, HasDerivAt g
    (g' x) x) (hg'_cont : Continuous g') (hg_out : ∀ x : ℝ, R < |x| → g x = 0) (hg'_out : ∀ x : ℝ,
    R < |x| → g' x = 0) (hw_meas : Measurable w) (hw_bdd : ∃ B : ℝ, ∀ x : ℝ, |w x| ≤ B) (hw₀ : ∀ x
    < x₁, w x = c₀) (hw₁ : ∀ x ∈ Ioo x₁ x₂, w x = c₁) (hw₂ : ∀ x ∈ Ioo x₂ x₃, w x = c₂) (hw₃ : ∀ x
    > x₃, w x = c₃) : -(∫ x : ℝ, g' x * w x) = (c₁ - c₀) * g x₁ + (c₂ - c₁) * g x₂ + (c₃ - c₂) * g
    x₃ := by
  set M : ℝ := R + 1; have hMx₁ : -M ≤ x₁ := by dsimp [M]; linarith
  have hx₃M : x₃ ≤ M := by dsimp [M]; linarith
  have hM_gt : R < M := by dsimp [M]; linarith
  have hg_negM : g (-M) = 0 := hg_out (-M) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hM_gt)
  have hg_posM : g M = 0 := hg_out M (by rw [abs_of_pos (by linarith)]; exact hM_gt)
  have hsupp_eq : ∫ x : ℝ, g' x * w x = ∫ x in Ioc (-M) M, g' x * w x := by
    symm; refine setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun x hx ↦ ?_)
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hgt : R < |x| := hx.elim
      (fun hle ↦ by rw [abs_of_neg (by dsimp [M] at hle; linarith)]; dsimp [M] at hle; linarith)
      (fun hgt ↦ hM_gt.trans_le (hgt.le.trans (le_abs_self x)))
    rw [hg'_out x hgt, zero_mul]
  obtain ⟨B, hB⟩ := hw_bdd
  have hint_on : ∀ p q : ℝ, IntegrableOn (fun x : ℝ ↦ g' x * w x) (Ioc p q) := fun p q ↦
    (hg'_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Ioc_subset_Icc_self).mul_bdd (c := max B 0) hw_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hB x).trans (le_max_left _ _))
  rw [hsupp_eq, ← Ioc_union_Ioc_eq_Ioc (hMx₁.trans (hx₁₂.trans hx₂₃)) hx₃M,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint_on (-M) x₃)
      (hint_on x₃ M), ← Ioc_union_Ioc_eq_Ioc (hMx₁.trans hx₁₂) hx₂₃,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint_on (-M) x₂)
      (hint_on x₂ x₃), ← Ioc_union_Ioc_eq_Ioc hMx₁ hx₁₂,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint_on (-M) x₁)
      (hint_on x₁ x₂), setIntegral_Ioc_deriv_mul_const hMx₁ hg hg'_cont (fun x hx ↦ hw₀ x hx.2),
    setIntegral_Ioc_deriv_mul_const hx₁₂ hg hg'_cont hw₁,
    setIntegral_Ioc_deriv_mul_const hx₂₃ hg hg'_cont hw₂,
    setIntegral_Ioc_deriv_mul_const hx₃M hg hg'_cont (fun x hx ↦ hw₃ x hx.1), hg_negM, hg_posM]
  ring
private lemma neg_integral_Ioi_time_twoPiece {v : ℝ → ℝ} (φ : TestFunction upperHalfPlane ℝ ⊤) (x
    tStar c₀ c₁ : ℝ) (hv₀ : ∀ t > (0 : ℝ), t < tStar → v t = c₀) (hv₁ : ∀ t > (0 : ℝ), tStar < t →
    v t = c₁) : -(∫ t in Ioi (0 : ℝ), v t * ((TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ :
    TestFunction upperHalfPlane ℝ ⊤) (x, t))) = (c₁ - c₀) * φ (x, tStar) := by
  set ψ : TestFunction upperHalfPlane ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ
  obtain ⟨R₁, _, hR₁⟩ := exists_support_radius_testFunction φ
  obtain ⟨R₂, _, hR₂⟩ := exists_support_radius_testFunction ψ
  set w : ℝ → ℝ := fun t ↦ if t < tStar then c₀ else c₁
  have hw_bdd : ∃ B : ℝ, ∀ t : ℝ, |w t| ≤ B := ⟨max |c₀| |c₁|, fun t ↦ by
    dsimp [w]; by_cases ht : t < tStar <;> [rw [ite_eq_left ht]; rw [ite_eq_right ht]]
    · exact le_max_left _ _
    · exact le_max_right _ _⟩
  have hae : ∀ᵐ t ∂volume, t ∈ ({tStar} : Set ℝ)ᶜ := by rw [ae_iff]; simp
  have h1 : (∫ t in Ioi (0 : ℝ), v t * ψ (x, t)) = ∫ t in Ioi (0 : ℝ), ψ (x, t) * w t := by
    refine setIntegral_congr_ae measurableSet_Ioi (hae.mono fun t ht (hpos : 0 < t) ↦ ?_)
    rw [mul_comm]; rcases lt_or_gt_of_ne (ht : t ≠ tStar) with hlt | hgt
    · simp [w, ite_eq_left hlt, hv₀ t hpos hlt]
    · simp [w, ite_eq_right (not_lt.mpr hgt.le), hv₁ t hpos hgt]
  rw [h1, setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ by
    have hnot : (x, t) ∉ (upperHalfPlane : Set (ℝ × ℝ)) := by simpa [mem_upperHalfPlane] using ht
    simp [ψ.zero_on_compl hnot])]
  set R : ℝ := max (max R₁ R₂) (|tStar| + 1)
  have htStar_lt : |tStar| < R := by dsimp [R]; linarith [le_max_right (max R₁ R₂) (|tStar| + 1)]
  rw [neg_integral_deriv_mul_piecewiseFour (g := fun t ↦ φ (x, t)) (g' := fun t ↦ ψ (x, t)) (w := w)
    (x₁ := tStar) (x₂ := tStar) (x₃ := tStar) (c₀ := c₀) (c₁ := c₁) (c₂ := c₁) (c₃ := c₁) (R := R)
    le_rfl le_rfl (by linarith [neg_abs_le tStar]) ((le_abs_self tStar).trans_lt htStar_lt)
    (fun t ↦ hasDerivAt_snd_testFunction φ x t)
    (ψ.continuous.comp (continuous_const.prodMk continuous_id))
    (fun t ht ↦ hR₁ x t (Or.inr (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans_lt ht)))
    (fun t ht ↦ hR₂ x t (Or.inr (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans_lt ht)))
    (measurable_const.ite measurableSet_Iio measurable_const) hw_bdd (fun t ht ↦ ite_eq_left ht)
    (fun _ ht ↦ absurd (ht.1.trans ht.2) (lt_irrefl _))
    (fun _ ht ↦ absurd (ht.1.trans ht.2) (lt_irrefl _))
    (fun t ht ↦ ite_eq_right (not_lt.mpr ht.le))]; ring
private lemma slice_fst_integral (g : ℝ × ℝ → ℝ) (ψ : TestFunction upperHalfPlane ℝ ⊤) (x : ℝ) : (∫
    t : ℝ, ψ (x, t) • g (x, t)) = ∫ t in Ioi (0 : ℝ), g (x, t) * ψ (x, t) := by
  have hc : (∫ t : ℝ, ψ (x, t) • g (x, t)) = ∫ t : ℝ, g (x, t) * ψ (x, t) :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by simp [smul_eq_mul, mul_comm])
  rw [hc]; symm; exact setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ by
    have hnot : (x, t) ∉ (upperHalfPlane : Set (ℝ × ℝ)) := by simpa [mem_upperHalfPlane] using ht
    simp [ψ.zero_on_compl hnot])
private lemma ofFun_upperHalfPlane_apply_iterated_fst {g : ℝ × ℝ → ℝ} (hg : LocallyIntegrableOn g
    upperHalfPlane volume) (ψ : TestFunction upperHalfPlane ℝ ⊤) : Distribution.ofFun
    upperHalfPlane g volume ⊤ ψ = ∫ x : ℝ, ∫ t in Ioi (0 : ℝ), g (x, t) * ψ (x, t) := by
  rw [Distribution.ofFun_apply hg]
  have hint : Integrable (fun p : ℝ × ℝ ↦ ψ p • g p) volume := ψ.integrable_smul hg
  rw [Measure.volume_eq_prod] at hint ⊢; rw [integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ (slice_fst_integral g ψ))
private lemma integrableOn_ray_testFunction {ω : Opens (ℝ × ℝ)} (φ : TestFunction ω ℝ ⊤) (c : ℝ) (k
    : ℕ) : IntegrableOn (fun t : ℝ ↦ t ^ k * φ (c * t, t)) (Ioi (0 : ℝ)) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_support_radius_testFunction φ
  refine (((continuous_pow k).mul (φ.continuous.comp
    ((continuous_const.mul continuous_id).prodMk continuous_id))).integrable_of_hasCompactSupport
    ?_).integrableOn
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun t ht ↦ ?_
  by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have hgt : R < |t| := hnot.elim
    (fun hl ↦ by rw [abs_of_neg (hl.trans_le (neg_nonpos.mpr hR_pos.le))]; linarith)
    (fun hr ↦ hr.trans_le (le_abs_self t))
  exact ht (by change t ^ k * φ (c * t, t) = 0; rw [hR (c * t) t (Or.inr hgt), mul_zero])

/-- Exact distributional time-derivative identity on `upperHalfPlane` for a stationary four-state
shadow profile `shadowProfile 0 ε u₀ u₁ a b` ($\varepsilon > 0$). -/
theorem lineDeriv_time_shadowProfile_apply {ε u₀ u₁ a b : ℝ} (hε : 0 < ε)
    (φ : TestFunction upperHalfPlane ℝ ⊤) :
    Distribution.lineDerivCLM (0, 1) (Distribution.ofFun upperHalfPlane (shadowProfile 0 ε u₀ u₁ a
      b) MeasureTheory.volume ⊤) φ = ε * (a - u₀) * (∫ t in Set.Ioi (0 : ℝ), φ (-ε * t, t)) + ε *
      (b - u₁) * (∫ t in Set.Ioi (0 : ℝ), φ (ε * t, t)) := by
  set ψ : TestFunction upperHalfPlane ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ
  rw [Distribution.lineDerivCLM_apply, ofFun_upperHalfPlane_apply_iterated_fst
    (locallyIntegrableOn_shadowProfile upperHalfPlane 0 ε u₀ u₁ a b) ψ]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      ψ p • shadowProfile 0 ε u₀ u₁ a b p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ψ.integrable_smul (locallyIntegrableOn_shadowProfile upperHalfPlane 0 ε u₀ u₁ a b)
  have hint_outer := hint_prod.integral_prod_left.congr
    (ae_of_all _ (slice_fst_integral (shadowProfile 0 ε u₀ u₁ a b) ψ))
  have hsplit : -(∫ x : ℝ, ∫ t in Ioi (0 : ℝ), shadowProfile 0 ε u₀ u₁ a b (x, t) * ψ (x, t)) =
      (∫ x in Iio (0 : ℝ), -(∫ t in Ioi (0 : ℝ), shadowProfile 0 ε u₀ u₁ a b (x, t) * ψ (x, t))) +
        ∫ x in Ioi (0 : ℝ),
          -(∫ t in Ioi (0 : ℝ), shadowProfile 0 ε u₀ u₁ a b (x, t) * ψ (x, t)) := by
    rw [← integral_neg]
    have hadd := (integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_outer.neg).symm
    rw [compl_Iic, setIntegral_congr_set Iio_ae_eq_Iic.symm] at hadd; exact hadd
  rw [hsplit, setIntegral_congr_fun measurableSet_Iio (fun x (hx : x < 0) ↦
      neg_integral_Ioi_time_twoPiece φ x (-x / ε) u₀ a
        (fun t _ hlt ↦ shadowProfile_of_lt_left (by have := (lt_div_iff₀ hε).mp hlt; linarith))
        (fun t _ hgt ↦ shadowProfile_of_mem_midLeft
          (by have := (div_lt_iff₀ hε).mp hgt; linarith) (by dsimp only; linarith))),
    setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) ↦
      neg_integral_Ioi_time_twoPiece φ x (x / ε) u₁ b
        (fun t hpos hlt ↦ shadowProfile_of_ge_right hε.le hpos.le
          (by have := (lt_div_iff₀ hε).mp hlt; linarith))
        (fun t _ hgt ↦ shadowProfile_of_mem_midRight (by dsimp only; linarith)
          (by have := (div_lt_iff₀ hε).mp hgt; linarith))), integral_const_mul, integral_const_mul]
  have hchg_left : (∫ x in Iio (0 : ℝ), φ (x, -x / ε)) = ε * ∫ t in Ioi (0 : ℝ), φ (-ε * t, t) := by
    let k : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun t ↦ φ (-ε * t, t))
    have hfun : (Iio (0 : ℝ)).indicator (fun x ↦ φ (x, -x / ε)) = fun x ↦ k (x / (-ε)) := by
      ext x; by_cases hx : x < 0
      · simp only [k, indicator_of_mem (mem_Iio.mpr hx),
          indicator_of_mem (mem_Ioi.mpr (div_pos_of_neg_of_neg hx (neg_lt_zero.mpr hε)))]
        rw [mul_div_cancel₀ x (neg_ne_zero.mpr hε.ne'), show -x / ε = x / -ε by ring]
      · have hnp : ¬ (0 < x / (-ε)) := fun hpos ↦ by
          have hn := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε) hpos
          rw [mul_div_cancel₀ x (neg_ne_zero.mpr hε.ne')] at hn; exact hx hn
        simp [k, indicator_of_notMem (mem_Iio.not.mpr hx),
          indicator_of_notMem (mem_Ioi.not.mpr hnp)]
    rw [← integral_indicator measurableSet_Iio, hfun]
    have hcomp := Measure.integral_comp_div k (-ε)
    rwa [abs_neg, abs_of_pos hε, smul_eq_mul, integral_indicator measurableSet_Ioi] at hcomp
  have hchg_right : (∫ x in Ioi (0 : ℝ), φ (x, x / ε)) = ε * ∫ t in Ioi (0 : ℝ), φ (ε * t, t) := by
    let k : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun t ↦ φ (ε * t, t))
    have hfun : (Ioi (0 : ℝ)).indicator (fun x ↦ φ (x, x / ε)) = fun x ↦ k (x / ε) := by
      ext x; by_cases hx : 0 < x
      · simp [k, indicator_of_mem (mem_Ioi.mpr hx), indicator_of_mem (mem_Ioi.mpr (div_pos hx hε)),
          mul_div_cancel₀ x hε.ne']
      · have hnp : ¬ (0 < x / ε) := fun hpos ↦ hx ((div_pos_iff_of_pos_right hε).mp hpos)
        simp [k, indicator_of_notMem (mem_Ioi.not.mpr hx),
          indicator_of_notMem (mem_Ioi.not.mpr hnp)]
    rw [← integral_indicator measurableSet_Ioi, hfun]; have hcomp := Measure.integral_comp_div k ε
    rwa [abs_of_pos hε, smul_eq_mul, integral_indicator measurableSet_Ioi] at hcomp
  rw [hchg_left, hchg_right]; ring

/-- Exact distributional space-derivative identity on `upperHalfPlane` for the composite two-flux
of a stationary four-state shadow profile `shadowProfile 0 ε u₀ u₁ a b` ($\varepsilon > 0$). -/
theorem lineDeriv_space_twoFlux_shadowProfile_apply {ε u₀ u₁ a b : ℝ} (hε : 0 < ε) (fₗ fᵣ : ℝ → ℝ)
    (φ : TestFunction upperHalfPlane ℝ ⊤) :
    Distribution.lineDerivCLM (1, 0) (Distribution.ofFun upperHalfPlane (fun p ↦ twoFlux fₗ fᵣ p.1
      (shadowProfile 0 ε u₀ u₁ a b p)) MeasureTheory.volume ⊤) φ = ∫ t in Set.Ioi (0 : ℝ), ((fₗ a -
      fₗ u₀) * φ (-ε * t, t) + (fᵣ b - fₗ a) * φ (0, t) + (fᵣ u₁ - fᵣ b) * φ (ε * t, t)) := by
  set ψ : TestFunction upperHalfPlane ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ
  rw [Distribution.lineDerivCLM_apply, ofFun_upperHalfPlane_apply_iterated
    (locallyIntegrableOn_twoFlux_shadowProfile upperHalfPlane fₗ fᵣ 0 ε u₀ u₁ a b) ψ,
    ← integral_neg]
  obtain ⟨R₁, _, hR₁⟩ := exists_support_radius_testFunction φ
  obtain ⟨R₂, _, hR₂⟩ := exists_support_radius_testFunction ψ
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  set w : ℝ → ℝ := fun x ↦ twoFlux fₗ fᵣ x (shadowProfile 0 ε u₀ u₁ a b (x, t))
  have heq : (fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (shadowProfile 0 ε u₀ u₁ a b p)) = fun p ↦
      if p.1 < 0 then shadowProfile 0 ε (fₗ u₀) (fₗ u₁) (fₗ a) (fₗ b) p
      else shadowProfile 0 ε (fᵣ u₀) (fᵣ u₁) (fᵣ a) (fᵣ b) p := by
    ext p; rw [twoFlux_eq_ite, shadowProfile_def, shadowProfile_def, shadowProfile_def]
    split_ifs <;> rfl
  have hw_meas : Measurable w := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (shadowProfile 0 ε u₀ u₁ a b p)) := by
      rw [heq]; exact Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet
        (measurable_shadowProfile 0 ε (fₗ u₀) (fₗ u₁) (fₗ a) (fₗ b))
        (measurable_shadowProfile 0 ε (fᵣ u₀) (fᵣ u₁) (fᵣ a) (fᵣ b))
    exact hm.comp (measurable_id.prodMk measurable_const)
  have hw_bdd : ∃ B : ℝ, ∀ x : ℝ, |w x| ≤ B :=
    ⟨max (max (max |fₗ u₀| |fₗ a|) (max |fₗ b| |fₗ u₁|))
      (max (max |fᵣ u₀| |fᵣ a|) (max |fᵣ b| |fᵣ u₁|)), fun x ↦ by
      change |(fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (shadowProfile 0 ε u₀ u₁ a b p)) (x, t)| ≤ _
      rw [heq]; dsimp only; split_ifs
      · exact (abs_shadowProfile_le 0 ε (fₗ u₀) (fₗ u₁) (fₗ a) (fₗ b) (x, t)).trans
          (le_max_left _ _)
      · exact (abs_shadowProfile_le 0 ε (fᵣ u₀) (fᵣ u₁) (fᵣ a) (fᵣ b) (x, t)).trans
          (le_max_right _ _)⟩
  rw [integral_congr_ae (ae_of_all _ fun x ↦ mul_comm (w x) (ψ (x, t)))]
  have hεt : 0 < ε * t := mul_pos hε ht; set R : ℝ := max (max R₁ R₂) (ε * t + 1)
  exact neg_integral_deriv_mul_piecewiseFour (g := fun x ↦ φ (x, t)) (g' := fun x ↦ ψ (x, t))
    (w := w) (x₁ := -ε * t) (x₂ := 0) (x₃ := ε * t) (c₀ := fₗ u₀) (c₁ := fₗ a) (c₂ := fᵣ b)
    (c₃ := fᵣ u₁) (R := R) (by linarith) (by linarith)
    (by dsimp [R]; linarith [le_max_right (max R₁ R₂) (ε * t + 1)])
    (by dsimp [R]; linarith [le_max_right (max R₁ R₂) (ε * t + 1)])
    (fun x ↦ hasDerivAt_fst_testFunction φ x t)
    (ψ.continuous.comp (continuous_id.prodMk continuous_const))
    (fun x hx ↦ hR₁ x t (Or.inl (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans_lt hx)))
    (fun x hx ↦ hR₂ x t (Or.inl (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans_lt hx)))
    hw_meas hw_bdd
    (fun x hx ↦ by
      dsimp [w]; rw [twoFlux_of_lt (by linarith), shadowProfile_of_lt_left (by linarith)])
    (fun x hx ↦ by
      dsimp [w]; rw [twoFlux_of_lt hx.2,
        shadowProfile_of_mem_midLeft (by linarith [hx.1]) (by linarith [hx.2])])
    (fun x hx ↦ by
      dsimp [w]; rw [twoFlux_of_ge hx.1.le,
        shadowProfile_of_mem_midRight (by linarith [hx.1]) (by linarith [hx.2])])
    (fun x hx ↦ by
      dsimp [w]
      rw [twoFlux_of_ge (by linarith), shadowProfile_of_ge_right hε.le ht.le (by linarith)])

/-- Exact evaluation of `conservationResidual upperHalfPlane fₗ fᵣ (shadowProfile 0 ε u₀ u₁ a b)`
on any test function $\varphi \in \mathcal{D}(\mathbb{R} \times (0, \infty))$ for $\varepsilon >
0$. -/
theorem conservationResidual_shadowProfile_apply {ε u₀ u₁ a b : ℝ} (hε : 0 < ε) (fₗ fᵣ : ℝ → ℝ)
    (φ : TestFunction upperHalfPlane ℝ ⊤) :
    conservationResidual upperHalfPlane fₗ fᵣ (shadowProfile 0 ε u₀ u₁ a b) φ = ε * (a - u₀) * (∫ t
      in Set.Ioi (0 : ℝ), φ (-ε * t, t)) + ε * (b - u₁) * (∫ t in Set.Ioi (0 : ℝ), φ (ε * t, t)) +
      ∫ t in Set.Ioi (0 : ℝ), ((fₗ a - fₗ u₀) * φ (-ε * t, t) + (fᵣ b - fₗ a) * φ (0, t) + (fᵣ u₁ -
      fᵣ b) * φ (ε * t, t)) := by
  rw [conservationResidual_def, add_apply, lineDeriv_time_shadowProfile_apply hε φ,
    lineDeriv_space_twoFlux_shadowProfile_apply hε fₗ fᵣ φ]

/-- Combined positive-time ray integral representation of `conservationResidual` for a stationary
shadow profile ($\varepsilon > 0$). -/
theorem conservationResidual_shadowProfile_eq_integral {ε u₀ u₁ a b : ℝ} (hε : 0 < ε)
    (fₗ fᵣ : ℝ → ℝ) (φ : TestFunction upperHalfPlane ℝ ⊤) :
    conservationResidual upperHalfPlane fₗ fᵣ (shadowProfile 0 ε u₀ u₁ a b) φ = ∫ t in Set.Ioi (0 :
      ℝ), ((ε * (a - u₀) + fₗ a - fₗ u₀) * φ (-ε * t, t) + (fᵣ b - fₗ a) * φ (0, t) + (ε * (b - u₁)
      + fᵣ u₁ - fᵣ b) * φ (ε * t, t)) := by
  rw [conservationResidual_shadowProfile_apply hε fₗ fᵣ φ]
  have hr : ∀ c : ℝ, IntegrableOn (fun t : ℝ ↦ φ (c * t, t)) (Ioi 0) := fun c ↦ by
    simpa using integrableOn_ray_testFunction φ c 0
  have h0 : IntegrableOn (fun t : ℝ ↦ φ (0, t)) (Ioi 0) := by simpa using hr 0
  have hadd1 := (integral_add ((hr (-ε)).const_mul (ε * (a - u₀)))
    ((hr ε).const_mul (ε * (b - u₁)))).symm
  have hadd2 := (integral_add (((hr (-ε)).const_mul (ε * (a - u₀))).add
    ((hr ε).const_mul (ε * (b - u₁))))
    ((((hr (-ε)).const_mul (fₗ a - fₗ u₀)).add (h0.const_mul (fᵣ b - fₗ a))).add
      ((hr ε).const_mul (fᵣ u₁ - fᵣ b)))).symm
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [← integral_const_mul, ← integral_const_mul, hadd1, hadd2]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-! ### 2. Taylor Asymptotic Sufficiency & Signed Stationary Delta Convergence -/

private lemma taylor_first_order_bound_testFunction {ω : Opens (ℝ × ℝ)} (φ : TestFunction ω ℝ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h t : ℝ, |φ (h, t) - φ (0, t) - ((TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 :
    ℝ)) φ : TestFunction ω ℝ ⊤) (0, t)) * h| ≤ M * h ^ 2 := by
  set φ₁ : TestFunction ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ
  set φ₂ : TestFunction ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ₁
  obtain ⟨M, hM_nonneg, hM⟩ := bounded_abs_testFunction φ₂
  refine ⟨M, hM_nonneg, fun h t ↦ ?_⟩
  set s : Set ℝ := Icc (-|h|) |h|; have hs_conv : Convex ℝ s := convex_Icc (-|h|) |h|
  have h0_mem : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg h), abs_nonneg h⟩
  have hh_mem : h ∈ s := ⟨neg_abs_le h, le_abs_self h⟩
  have hstep1 : ∀ y ∈ s, |φ₁ (y, t) - φ₁ (0, t)| ≤ M * |h| := fun y hy ↦ by
    have hmvt := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z ↦ φ₁ (z, t)) (f' := fun z ↦ φ₂ (z, t)) (C := M)
      (fun z _ ↦ (hasDerivAt_fst_testFunction φ₁ z t).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using hM (z, t)) h0_mem hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hy) hM_nonneg)
  set G : ℝ → ℝ := fun z ↦ φ (z, t) - φ (0, t) - φ₁ (0, t) * z
  have hG_deriv : ∀ z : ℝ, HasDerivAt G (φ₁ (z, t) - φ₁ (0, t)) z := fun z ↦ by
    have hd1 := (hasDerivAt_fst_testFunction φ z t).sub_const (φ (0, t))
    have hd2 := (hasDerivAt_id z).const_mul (φ₁ (0, t))
    have hd : HasDerivAt (fun x ↦ (φ (x, t) - φ (0, t)) - φ₁ (0, t) * x)
        (φ₁ (z, t) - φ₁ (0, t) * 1) z := hd1.sub hd2
    simpa [G, mul_one] using hd
  have hmvt := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := fun z ↦ φ₁ (z, t) - φ₁ (0, t)) (C := M * |h|)
    (fun z _ ↦ (hG_deriv z).hasDerivWithinAt)
    (fun z hz ↦ by simpa [Real.norm_eq_abs] using hstep1 z hz) h0_mem hh_mem
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  exact hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

/-- Distributional PDE solution sufficiency for a general (possibly signed) stationary shadow
profile net under four asymptotic moment limits as $\varepsilon \to 0^+$. -/
theorem isDistributionalNetSolution_shadowProfile_of_limits {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ : ℝ}
    {u₀ε u₁ε : ℝ → ℝ}
    (h₁ : Tendsto (fun ε ↦ ε * (u₀ε ε + u₁ε ε)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ u₀ u₁)))
    (h₂ : Tendsto (fun ε ↦ ε * (fₗ (u₀ε ε) + fᵣ (u₁ε ε)) - ε ^ 2 * (u₀ε ε - u₁ε ε)) (𝓝[>] 0) (𝓝 0))
    (h₃ : Tendsto (fun ε ↦ ε ^ 2 * (fₗ (u₀ε ε) - fᵣ (u₁ε ε))) (𝓝[>] 0) (𝓝 0))
    (h₄ : Tendsto (fun ε ↦ ε ^ 2 * (|u₀ε ε| + |u₁ε ε|)) (𝓝[>] 0) (𝓝 0)) :
    IsDistributionalNetSolution upperHalfPlane fₗ fᵣ (fun ε ↦ shadowProfile 0 ε u₀ u₁ (u₀ε ε) (u₁ε
      ε)) := by
  rw [isDistributionalNetSolution_iff]; intro φ
  set φ₁ : TestFunction upperHalfPlane ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ
  obtain ⟨M, hM_nonneg, hTay⟩ := taylor_first_order_bound_testFunction φ
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_support_radius_testFunction φ
  obtain ⟨R₁, _, hR₁⟩ := exists_support_radius_testFunction φ₁
  set R : ℝ := max R₀ R₁; have hR_pos : 0 < R := hR₀_pos.trans_le (le_max_left _ _)
  set rem : ℝ → ℝ → ℝ := fun h t ↦ φ (h, t) - φ (0, t) - φ₁ (0, t) * h
  have hrem_int : ∀ c : ℝ, IntegrableOn (fun t : ℝ ↦ rem (c * t) t) (Ioi 0) := fun c ↦ by
    have hi_c : IntegrableOn (fun t : ℝ ↦ φ (c * t, t)) (Ioi 0) := by
      simpa using integrableOn_ray_testFunction φ c 0
    have hi_0 : IntegrableOn (fun t : ℝ ↦ φ (0, t)) (Ioi 0) := by
      simpa using integrableOn_ray_testFunction φ 0 0
    have hi_1 : IntegrableOn (fun t : ℝ ↦ φ₁ (0, t) * (c * t)) (Ioi 0) :=
      IntegrableOn.congr_fun ((integrableOn_ray_testFunction φ₁ 0 1).const_mul c)
        (fun t _ ↦ by simp only [zero_mul, pow_one]; ring) measurableSet_Ioi
    exact (hi_c.sub hi_0).sub hi_1
  have hrem_bound : ∀ c : ℝ, |∫ t in Ioi (0 : ℝ), rem (c * t) t| ≤ M * R ^ 3 * c ^ 2 := fun c ↦ by
    have hz : (∫ t in Ioi R, rem (c * t) t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t (ht : R < t) ↦ by
        have hgt : R < |t| := ht.trans_le (le_abs_self t)
        simp [rem, hR₀ _ t (Or.inr ((le_max_left _ _).trans_lt hgt)),
          hR₁ 0 t (Or.inr ((le_max_right _ _).trans_lt hgt))]
    rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi ((hrem_int c).mono_set Ioc_subset_Ioi_self)
      ((hrem_int c).mono_set (Ioi_subset_Ioi hR_pos.le)), hz, add_zero]
    have hnorm : |∫ t in Ioc 0 R, rem (c * t) t| ≤ ∫ t in Ioc 0 R, |rem (c * t) t| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun t : ℝ ↦ rem (c * t) t) (μ := volume.restrict (Ioc 0 R))
    refine hnorm.trans ((setIntegral_mono_on ((hrem_int c).mono_set Ioc_subset_Ioi_self).norm
      (integrableOn_const (C := M * R ^ 2 * c ^ 2) (by simp [Real.volume_Ioc])) measurableSet_Ioc
      fun t ht ↦ (hTay (c * t) t).trans ((by ring : M * (c * t) ^ 2 = M * c ^ 2 * t ^ 2) ▸
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2)
          (mul_nonneg hM_nonneg (sq_nonneg c))).trans_eq (by ring))).trans_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hR_pos.le]; ring
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hε_sq_lim : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using hε_lim.pow 2
  have h_diff_sq : Tendsto (fun ε ↦ ε ^ 2 * (u₀ε ε - u₁ε ε)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm (fun ε ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [abs_nonneg (u₀ε ε), abs_nonneg (u₁ε ε)]))
        (sq_nonneg ε)) h₄
  have h_flux_sum_sq : Tendsto (fun ε ↦ ε ^ 2 * (fₗ (u₀ε ε) + fᵣ (u₁ε ε))) (𝓝[>] 0) (𝓝 0) := by
    have hp := hε_lim.mul (by simpa using h₂.add h_diff_sq)
    rw [zero_mul] at hp; exact hp.congr fun _ ↦ by ring
  have h_fl_sq : Tendsto (fun ε ↦ ε ^ 2 * |fₗ (u₀ε ε)|) (𝓝[>] 0) (𝓝 0) := by
    have ha := ((h_flux_sum_sq.add h₃).const_mul (1 / 2 : ℝ)).abs; norm_num at ha
    exact ha.congr fun ε ↦ by
      rw [show ε ^ 2 * (fₗ (u₀ε ε) + fᵣ (u₁ε ε)) + ε ^ 2 * (fₗ (u₀ε ε) - fᵣ (u₁ε ε)) =
        2 * (ε ^ 2 * fₗ (u₀ε ε)) by ring, abs_mul, abs_of_pos zero_lt_two,
        abs_mul, abs_pow, sq_abs]; ring
  have h_fr_sq : Tendsto (fun ε ↦ ε ^ 2 * |fᵣ (u₁ε ε)|) (𝓝[>] 0) (𝓝 0) := by
    have hs := ((h_flux_sum_sq.sub h₃).const_mul (1 / 2 : ℝ)).abs; norm_num at hs
    exact hs.congr fun ε ↦ by
      rw [show ε ^ 2 * (fₗ (u₀ε ε) + fᵣ (u₁ε ε)) - ε ^ 2 * (fₗ (u₀ε ε) - fᵣ (u₁ε ε)) =
        2 * (ε ^ 2 * fᵣ (u₁ε ε)) by ring, abs_mul, abs_of_pos zero_lt_two,
        abs_mul, abs_pow, sq_abs]; ring
  have h_u3 : Tendsto (fun ε ↦ ε ^ 3 * (|u₀ε ε| + |u₁ε ε|)) (𝓝[>] 0) (𝓝 0) := by
    have hp := hε_lim.mul h₄; rw [zero_mul] at hp; exact hp.congr fun _ ↦ by ring
  have h_rem_side : ∀ (w g : ℝ → ℝ) (u_c g_c : ℝ) (c : ℝ → ℝ),
      (∀ ε, (c ε) ^ 2 = ε ^ 2) → (∀ ε, |w ε| ≤ |u₀ε ε| + |u₁ε ε|) →
      Tendsto (fun ε ↦ ε ^ 2 * |g ε|) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun ε ↦ (ε * (w ε - u_c) + g ε - g_c) *
        ∫ t in Ioi (0 : ℝ), rem (c ε * t) t) (𝓝[>] 0) (𝓝 0) := fun w g u_c g_c c hc hw hg ↦ by
    have hq : Tendsto (fun ε ↦ ε ^ 2 * |ε * (w ε - u_c) + g ε - g_c|) (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun ε ↦ ε ^ 3 * (|u₀ε ε| + |u₁ε ε|) + ε ^ 3 * |u_c| +
          ε ^ 2 * |g ε| + ε ^ 2 * |g_c|) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((h_u3.add ((hε_lim.pow 3).mul_const |u_c|)).add hg).add
          (hε_sq_lim.mul_const |g_c|)
      refine squeeze_zero_norm' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_) hdom
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := abs_add_le (ε * (w ε - u_c) + g ε) (-g_c); rw [← sub_eq_add_neg, abs_neg] at h1
      have h2 := abs_add_le (ε * (w ε - u_c)) (g ε)
      have h3 : |ε * (w ε - u_c)| ≤ ε * (|u₀ε ε| + |u₁ε ε|) + ε * |u_c| := by
        rw [abs_mul, abs_of_pos hε, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hw ε) le_rfl)) hε.le
      exact (mul_le_mul_of_nonneg_left (by linarith : |ε * (w ε - u_c) + g ε - g_c| ≤
        ε * (|u₀ε ε| + |u₁ε ε|) + ε * |u_c| + |g ε| + |g_c|) (sq_nonneg ε)).trans_eq (by ring)
    refine squeeze_zero_norm (fun ε ↦ ?_) (by simpa [mul_zero] using hq.const_mul (M * R ^ 3))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hrem_bound (c ε)) (abs_nonneg _)).trans_eq
      (by rw [hc ε]; ring)
  have h_rem_neg := h_rem_side u₀ε (fun ε ↦ fₗ (u₀ε ε)) u₀ (fₗ u₀) (fun ε ↦ -ε)
    (fun _ ↦ by ring) (fun _ ↦ le_add_of_nonneg_right (abs_nonneg _)) h_fl_sq
  have h_rem_pos : Tendsto (fun ε ↦ (ε * (u₁ε ε - u₁) + fᵣ u₁ - fᵣ (u₁ε ε)) *
      ∫ t in Ioi (0 : ℝ), rem (ε * t) t) (𝓝[>] 0) (𝓝 0) :=
    (h_rem_side u₁ε (fun ε ↦ -fᵣ (u₁ε ε)) u₁ (-fᵣ u₁) (fun ε ↦ ε) (fun _ ↦ rfl)
      (fun _ ↦ le_add_of_nonneg_left (abs_nonneg _))
      (by simpa [abs_neg] using h_fr_sq)).congr (fun _ ↦ by ring)
  set I₀ : ℝ := ∫ t in Ioi (0 : ℝ), φ (0, t); set I₁ : ℝ := ∫ t in Ioi (0 : ℝ), t * φ₁ (0, t)
  have hI₀_int : IntegrableOn (fun t : ℝ ↦ φ (0, t)) (Ioi 0) := by
    simpa using integrableOn_ray_testFunction φ 0 0
  have hI₁_int : IntegrableOn (fun t : ℝ ↦ t * φ₁ (0, t)) (Ioi 0) := by
    simpa using integrableOn_ray_testFunction φ₁ 0 1
  have hc0 : Tendsto (fun ε ↦ (ε * (u₀ε ε + u₁ε ε) - ε * (u₀ + u₁) - rhDeficit fₗ fᵣ u₀ u₁) * I₀)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((h₁.sub (hε_lim.mul_const (u₀ + u₁))).sub_const
      (rhDeficit fₗ fᵣ u₀ u₁)).mul_const I₀
  have hc1 : Tendsto (fun ε ↦ ((ε * (fₗ (u₀ε ε) + fᵣ (u₁ε ε)) + ε ^ 2 * (u₀ε ε - u₁ε ε)) -
      ε * (fₗ u₀ + fᵣ u₁) - ε ^ 2 * (u₀ - u₁)) * I₁) (𝓝[>] 0) (𝓝 0) := by
    have h₂p : Tendsto (fun ε ↦ ε * (fₗ (u₀ε ε) + fᵣ (u₁ε ε)) + ε ^ 2 * (u₀ε ε - u₁ε ε))
        (𝓝[>] 0) (𝓝 0) := by simpa using (h₂.add (h_diff_sq.const_mul 2)).congr fun _ ↦ by ring
    simpa using ((h₂p.sub (hε_lim.mul_const (fₗ u₀ + fᵣ u₁))).sub
      (hε_sq_lim.mul_const (u₀ - u₁))).mul_const I₁
  have h_tot := ((hc0.sub hc1).add h_rem_neg).add h_rem_pos
  simp only [sub_zero, add_zero] at h_tot
  refine h_tot.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only; rw [conservationResidual_shadowProfile_eq_integral hε]
  have expand_int : ∀ c : ℝ, (∫ t in Ioi (0 : ℝ), φ (c * t, t)) =
      I₀ + c * I₁ + ∫ t in Ioi (0 : ℝ), rem (c * t) t := fun c ↦ by
    have ha1 := integral_add (hI₀_int.add (hI₁_int.const_mul c)) (hrem_int c)
    have ha2 := integral_add hI₀_int (hI₁_int.const_mul c)
    simp only [Pi.add_apply] at ha1 ha2
    rw [setIntegral_congr_fun (g := fun t ↦ (φ (0, t) + c * (t * φ₁ (0, t))) + rem (c * t) t)
      measurableSet_Ioi (fun _ _ ↦ by dsimp [rem]; ring), ha1, ha2, integral_const_mul]
  have hint_neg : IntegrableOn (fun t : ℝ ↦ φ (-ε * t, t)) (Ioi 0) := by
    simpa using integrableOn_ray_testFunction φ (-ε) 0
  have hint_pos : IntegrableOn (fun t : ℝ ↦ φ (ε * t, t)) (Ioi 0) := by
    simpa using integrableOn_ray_testFunction φ ε 0
  set A : ℝ := ε * (u₀ε ε - u₀) + fₗ (u₀ε ε) - fₗ u₀; set B : ℝ := fᵣ (u₁ε ε) - fₗ (u₀ε ε)
  set C : ℝ := ε * (u₁ε ε - u₁) + fᵣ u₁ - fᵣ (u₁ε ε)
  have hs1 := integral_add ((hint_neg.const_mul A).add (hI₀_int.const_mul B)) (hint_pos.const_mul C)
  have hs2 := integral_add (hint_neg.const_mul A) (hI₀_int.const_mul B)
  simp only [Pi.add_apply] at hs1 hs2
  rw [hs1, hs2, integral_const_mul, integral_const_mul, integral_const_mul, expand_int (-ε),
    expand_int ε, rhDeficit_def]; dsimp [A, B, C, I₀]; ring

private lemma eval_eq_stationary {W : ShadowWaveNet} (hc : W.IsStationary) : W.eval = fun ε ↦
    shadowProfile 0 ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε) := by
  ext ε p; rw [ShadowWaveNet.eval_def, ShadowWaveNet.isStationary_iff.mp hc]

/-- Simplified PDE sufficiency for a stationary `ShadowWaveNet` $W$: positivity of
$u_{0,\varepsilon}$ and $u_{1,\varepsilon}$ combined with mass convergence yields $\varepsilon^2
(|u_{0,\varepsilon}| + |u_{1,\varepsilon}|) \to 0$ automatically. -/
theorem isDistributionalNetSolution_stationary_shadowWave {fₗ fᵣ : ℝ → ℝ} {W : ShadowWaveNet}
    (hc : W.IsStationary)
    (h₁ : Tendsto (fun ε ↦ ε * (W.u₀ε ε + W.u₁ε ε)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ W.u₀ W.u₁)))
    (h₂ : Tendsto (fun ε ↦ ε * (fₗ (W.u₀ε ε) + fᵣ (W.u₁ε ε))) (𝓝[>] 0) (𝓝 0))
    (h₃ : Tendsto (fun ε ↦ ε ^ 2 * (fₗ (W.u₀ε ε) - fᵣ (W.u₁ε ε))) (𝓝[>] 0) (𝓝 0)) :
    IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval := by
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h_abs_eq : (fun ε : ℝ ↦ ε ^ 2 * (|W.u₀ε ε| + |W.u₁ε ε|)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ε * (ε * (W.u₀ε ε + W.u₁ε ε))) := by
    filter_upwards [W.scale_left.eventually_pos, W.scale_right.eventually_pos] with ε h0 h1
    rw [abs_of_pos h0, abs_of_pos h1]; ring
  have h₄ : Tendsto (fun ε ↦ ε ^ 2 * (|W.u₀ε ε| + |W.u₁ε ε|)) (𝓝[>] 0) (𝓝 0) :=
    ((hε_lim.mul h₁).congr' h_abs_eq.symm).trans (by simp)
  have h_diff_sq : Tendsto (fun ε ↦ ε ^ 2 * (W.u₀ε ε - W.u₁ε ε)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm (fun ε ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [abs_nonneg (W.u₀ε ε), abs_nonneg (W.u₁ε ε)]))
        (sq_nonneg ε)) h₄
  rw [eval_eq_stationary hc]
  exact isDistributionalNetSolution_shadowProfile_of_limits h₁ (by simpa using h₂.sub h_diff_sq)
    h₃ h₄

/-! ### 3. Necessary Mass Limit & Weak Uniqueness of Stationary Shadow Waves -/

private def stationaryProbeTestFunction : TestFunction upperHalfPlane ℝ ⊤ :=
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  { toFun := fun p : ℝ × ℝ ↦ ψ p.1 * η p.2
    contDiff' := (ψ.contDiff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)
    hasCompactSupport' := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := ((-2 : ℝ), (1 / 4 : ℝ))) (b := ((2 : ℝ), (3 / 4 : ℝ)))) fun p hp ↦ ?_
      have hp1 : p.1 ∈ Function.support ψ := fun hz ↦ hp (by simp [hz])
      have hp2 : p.2 ∈ Function.support η := fun hz ↦ hp (by simp [hz])
      rw [ψ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hp1
      rw [η.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hp2; norm_num at hp2
      exact ⟨⟨hp1.1.le, by linarith⟩, ⟨hp1.2.le, by linarith⟩⟩
    tsupport_subset' := by
      intro p hp; have hp2 : p.2 ∈ tsupport η := by
        by_contra hnot
        have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, ψ q.1 * η q.2 = 0 := by
          have hm : (tsupport η)ᶜ ∈ 𝓝 p.2 := (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
          filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hm] with q hq
          simp [image_eq_zero_of_notMem_tsupport hq]
        exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hp
      rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hp2
      change 0 < p.2; norm_num at hp2; linarith }

private lemma stationaryProbeTestFunction_zero_outside {ε x t : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hx :
    x = -ε * t ∨ x = 0 ∨ x = ε * t) : stationaryProbeTestFunction (x, t) = (⟨1 / 16, 1 / 8, by
    norm_num, by norm_num⟩ : ContDiffBump ((1 : ℝ) / 2)) t := by
  set ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set η : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  change ψ x * η t = η t
  by_cases ht : t ∈ Metric.closedBall ((1 : ℝ) / 2) (1 / 8 : ℝ)
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht; norm_num at ht
    have ht_nonneg : 0 ≤ t := by linarith
    have ht_le_one : t ≤ 1 := by linarith
    have hx_abs : |x| ≤ 1 := by
      rcases hx with rfl | rfl | rfl
      · rw [abs_mul, abs_neg, abs_of_pos hε, abs_of_nonneg ht_nonneg]; nlinarith
      · norm_num
      · rw [abs_mul, abs_of_pos hε, abs_of_nonneg ht_nonneg]; nlinarith
    have hx_ball : x ∈ Metric.closedBall (0 : ℝ) ψ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx_abs
    rw [ψ.one_of_mem_closedBall hx_ball, one_mul]
  · simp [image_eq_zero_of_notMem_tsupport (by rwa [η.tsupport_eq] : t ∉ tsupport η)]

private lemma stationaryProbeTestFunction_integral_pos : 0 < ∫ t in Ioi (0 : ℝ),
    stationaryProbeTestFunction (0, t) := by
  set ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set η : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have h1 : ψ 0 = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by change ψ 0 * η t = η t; rw [h1, one_mul]]
  have hint : IntegrableOn η (Ioi 0) :=
    (η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport).integrableOn
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun _ _ ↦ η.nonneg)) hint).mpr ?_
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have hsub : Metric.ball ((1 : ℝ) / 2) (1 / 8 : ℝ) ⊆ Function.support η ∩ Ioi (0 : ℝ) :=
    fun t ht ↦ by
      have hdist := Metric.mem_ball.mp ht; rw [Real.dist_eq, abs_lt] at hdist; norm_num at hdist
      exact ⟨(η.pos_of_mem_ball ht).ne', by rw [mem_Ioi]; linarith⟩
  have hvol : 0 < volume (Metric.ball ((1 : ℝ) / 2) (1 / 8 : ℝ)) := by
    rw [Real.volume_ball]; positivity
  exact hvol.trans_le (measure_mono hsub)

/-- Unconditional necessity of mass convergence $\varepsilon (u_{0,\varepsilon} +
u_{1,\varepsilon}) \to \kappa$ for any distributional net solution of the form `shadowProfile 0 ε
u₀ u₁ (u₀ε ε) (u₁ε ε)`. -/
theorem tendsto_mass_of_isDistributionalNetSolution {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ : ℝ} {u₀ε u₁ε : ℝ → ℝ}
    (hsol : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ (fun ε ↦ shadowProfile 0 ε u₀ u₁ (u₀ε
    ε) (u₁ε ε))) :
    Tendsto (fun ε ↦ ε * (u₀ε ε + u₁ε ε)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ u₀ u₁)) := by
  set φ := stationaryProbeTestFunction; set I := ∫ t in Ioi (0 : ℝ), φ (0, t)
  have hI_pos : 0 < I := stationaryProbeTestFunction_integral_pos
  have hres := isDistributionalNetSolution_iff.mp hsol φ
  have h_eq : (fun ε ↦ conservationResidual upperHalfPlane fₗ fᵣ
      (shadowProfile 0 ε u₀ u₁ (u₀ε ε) (u₁ε ε)) φ) =ᶠ[𝓝[>] 0]
      fun ε ↦ (ε * (u₀ε ε + u₁ε ε) - ε * (u₀ + u₁) - rhDeficit fₗ fᵣ u₀ u₁) * I := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)]
      with ε (hε : 0 < ε) (hε_mem : ε ∈ Ioo (0 : ℝ) 1)
    rw [conservationResidual_shadowProfile_eq_integral hε]
    have hcongr : EqOn (fun t : ℝ ↦ (ε * (u₀ε ε - u₀) + fₗ (u₀ε ε) - fₗ u₀) * φ (-ε * t, t) +
          (fᵣ (u₁ε ε) - fₗ (u₀ε ε)) * φ (0, t) +
          (ε * (u₁ε ε - u₁) + fᵣ u₁ - fᵣ (u₁ε ε)) * φ (ε * t, t))
        (fun t : ℝ ↦ (ε * (u₀ε ε + u₁ε ε) - ε * (u₀ + u₁) - rhDeficit fₗ fᵣ u₀ u₁) * φ (0, t))
        (Ioi 0) := fun t _ ↦ by
      dsimp only; rw [stationaryProbeTestFunction_zero_outside hε hε_mem.2 (Or.inl rfl),
        stationaryProbeTestFunction_zero_outside hε hε_mem.2 (Or.inr (Or.inl rfl)),
        stationaryProbeTestFunction_zero_outside hε hε_mem.2 (Or.inr (Or.inr rfl)),
        rhDeficit_def]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hdiv : Tendsto (fun ε ↦ ε * (u₀ε ε + u₁ε ε) - ε * (u₀ + u₁) - rhDeficit fₗ fᵣ u₀ u₁)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hres.congr' h_eq).div_const I; rw [zero_div] at h0
    exact h0.congr fun _ ↦ mul_div_cancel_right₀ _ hI_pos.ne'
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using ((hdiv.add_const (rhDeficit fₗ fᵣ u₀ u₁)).add
    (hε_lim.mul_const (u₀ + u₁))).congr fun _ ↦ by ring

/-- Nonnegativity $0 \le \kappa$ of the Rankine--Hugoniot deficit whenever a stationary
`ShadowWaveNet` solves the conservation law. -/
theorem rhDeficit_nonneg_of_stationary_shadowWave_solution {fₗ fᵣ : ℝ → ℝ} {W : ShadowWaveNet}
    (hc : W.IsStationary) (hsol : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval) :
    0 ≤ rhDeficit fₗ fᵣ W.u₀ W.u₁ := by
  rw [eval_eq_stationary hc] at hsol
  refine ge_of_tendsto (tendsto_mass_of_isDistributionalNetSolution hsol) ?_
  filter_upwards [self_mem_nhdsWithin, W.scale_left.eventually_pos, W.scale_right.eventually_pos]
    with ε (hε : 0 < ε) h0 h1; positivity

/-- Nonexistence of stationary `ShadowWaveNet` solutions when $\kappa < 0$. -/
theorem not_exists_stationary_shadowWave_of_rhDeficit_neg {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ : ℝ}
    (hκ : rhDeficit fₗ fᵣ u₀ u₁ < 0) :
    ¬ ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ IsDistributionalNetSolution
      upperHalfPlane fₗ fᵣ W.eval := by
  rintro ⟨W, hc, hu₀, hu₁, hsol⟩
  have hnn := rhDeficit_nonneg_of_stationary_shadowWave_solution hc hsol
  rw [hu₀, hu₁] at hnn; linarith

/-- Convergence of the shadow wave strength $k_\varepsilon(t) \to \kappa t$ for every stationary
`ShadowWaveNet` solving the PDE. -/
theorem tendsto_strength_of_stationary_shadowWave_solution {fₗ fᵣ : ℝ → ℝ} {W : ShadowWaveNet}
    (hc : W.IsStationary) (hsol : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval)
    (t : ℝ) :
    Tendsto (fun ε ↦ W.strength ε t) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ W.u₀ W.u₁ * t)) := by
  rw [eval_eq_stationary hc] at hsol
  exact ((tendsto_mass_of_isDistributionalNetSolution hsol).mul_const t).congr fun _ ↦ by
    rw [ShadowWaveNet.strength_def, shadowStrength_def]; ring

/-- Every stationary `ShadowWaveNet` solving the PDE satisfies `W.HasDeltaLimit (fun t ↦ κ * t)`.
-/
theorem hasDeltaLimit_of_stationary_shadowWave_solution {fₗ fᵣ : ℝ → ℝ} {W : ShadowWaveNet}
    (hc : W.IsStationary) (hsol : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval) :
    W.HasDeltaLimit (fun t ↦ rhDeficit fₗ fᵣ W.u₀ W.u₁ * t) := by
  have hsol' : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ
      (fun ε ↦ shadowProfile 0 ε W.u₀ W.u₁ (W.u₀ε ε) (W.u₁ε ε)) := by rwa [← eval_eq_stationary hc]
  exact W.hasDeltaLimit_of_stationary hc
    ((tendsto_mass_of_isDistributionalNetSolution hsol').congr fun _ ↦ by ring)

/-- Weak uniqueness of stationary shadow waves: any two stationary `ShadowWaveNet` solutions with
outer states $(u_0, u_1)$ are distributionally equivalent as $\varepsilon \to 0^+$. -/
theorem weak_unique_stationary_shadowWave {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ : ℝ} {W₁ W₂ : ShadowWaveNet}
    (hc₁ : W₁.IsStationary) (hc₂ : W₂.IsStationary) (hu₀₁ : W₁.u₀ = u₀) (hu₁₁ : W₁.u₁ = u₁)
    (hu₀₂ : W₂.u₀ = u₀) (hu₁₂ : W₂.u₁ = u₁)
    (hsol₁ : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W₁.eval)
    (hsol₂ : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W₂.eval) :
    DistEquiv (fun ε ↦ Distribution.ofFun upperHalfPlane (W₁.eval ε) MeasureTheory.volume ⊤) (fun ε
      ↦ Distribution.ofFun upperHalfPlane (W₂.eval ε) MeasureTheory.volume ⊤) := by
  have h₁ := hasDeltaLimit_of_stationary_shadowWave_solution hc₁ hsol₁
  have h₂ := hasDeltaLimit_of_stationary_shadowWave_solution hc₂ hsol₂
  rw [ShadowWaveNet.hasDeltaLimit_def, ShadowWaveNet.isStationary_iff.mp hc₁, hu₀₁, hu₁₁] at h₁
  rw [ShadowWaveNet.hasDeltaLimit_def, ShadowWaveNet.isStationary_iff.mp hc₂, hu₀₂, hu₁₂] at h₂
  exact (distEquiv_iff_same_limit h₁ h₂).mpr rfl

/-! ### 4. Existence Theorem and Delta vs. Singular Shock Classification -/

private lemma tendsto_rpow_pos_zero {β : ℝ} (hβ : 0 < β) : Tendsto (fun ε : ℝ ↦ ε ^ β) (𝓝[>] 0) (𝓝
    0) :=
  (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hβ)).inv_tendsto_atTop.congr'
    (Eventually.mono self_mem_nhdsWithin fun _ (hε : 0 < _) ↦ by
      dsimp only [Pi.inv_apply]; rw [Real.rpow_neg hε.le, inv_inv])
private lemma tendsto_mul_rpow_div_self {s : ℝ → ℝ} {ξ : ℝ} (α : ℝ) (hs : Tendsto s (𝓝[>] 0) (𝓝 ξ))
    : Tendsto (fun ε : ℝ ↦ s ε * ε ^ (-α) / ε ^ (-α)) (𝓝[>] 0) (𝓝 ξ) :=
  hs.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
    (mul_div_cancel_right₀ (s ε) (Real.rpow_pos_of_pos hε (-α)).ne').symm)
private lemma tendsto_mul_const_rpow_neg_one (κ : ℝ) : Tendsto (fun ε : ℝ ↦ ε * (κ * ε ^ (-1 : ℝ)))
    (𝓝[>] 0) (𝓝 κ) :=
  (tendsto_const_nhds (x := κ)).congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
    dsimp only; rw [Real.rpow_neg_one]; field_simp [hε.ne'])
private lemma tendsto_flux_div_rpow_of_scale {f w : ℝ → ℝ} {χ ν α c_f ξ : ℝ} (hcf : Tendsto (fun u
    : ℝ ↦ f u / (χ * u ^ ν)) atTop (𝓝 c_f)) (hχ : χ ≠ 0) (hα : 0 < α) (hξ : 0 < ξ) (hw_lim :
    Tendsto (fun ε : ℝ ↦ w ε / ε ^ (-α)) (𝓝[>] 0) (𝓝 ξ)) : Tendsto (fun ε : ℝ ↦ f (w ε) / ε ^ (-(ν
    * α))) (𝓝[>] 0) (𝓝 (χ * c_f * ξ ^ ν)) := by
  have hw_scale : HasFilterPowerScale w α := hasFilterPowerScale_iff.mpr ⟨ξ, hξ, hw_lim⟩
  have h1 : Tendsto (fun ε : ℝ ↦ f (w ε) / (χ * (w ε) ^ ν)) (𝓝[>] 0) (𝓝 c_f) :=
    hcf.comp (hw_scale.tendsto_atTop_of_pos hα)
  have h2 : Tendsto (fun ε : ℝ ↦ (w ε / ε ^ (-α)) ^ ν) (𝓝[>] 0) (𝓝 (ξ ^ ν)) :=
    hw_lim.rpow_const (Or.inl hξ.ne')
  refine ((h1.const_mul χ).mul h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hw_scale.eventually_pos]
    with ε (hε : 0 < ε) (hw_pos : 0 < w ε)
  have hrpow_pos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  have hw_rpow_ne : (w ε) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hw_pos ν).ne'
  rw [Real.div_rpow hw_pos.le hrpow_pos.le ν, ← Real.rpow_mul hε.le, show -α * ν = -(ν * α) by ring]
  field_simp [hχ, hw_rpow_ne, (Real.rpow_pos_of_pos hε (-(ν * α))).ne']
private lemma tendsto_rpow_mul_flux_zero_of_lt {f w : ℝ → ℝ} {χ ν α : ℝ} (γ : ℝ) (hf :
    HasSignedPowerGrowthAtTop f χ ν) (hχ : χ = 1 ∨ χ = -1) (hw : HasFilterPowerScale w α) (hα : 0 <
    α) (hγ : ν * α < γ) : Tendsto (fun ε : ℝ ↦ ε ^ γ * f (w ε)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c_f, _, hcf⟩ := hasSignedPowerGrowthAtTop_iff.mp hf
  obtain ⟨ξ, hξ, hw_lim⟩ := hasFilterPowerScale_iff.mp hw
  have hχ_ne : χ ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
  have hprod := (tendsto_rpow_pos_zero (sub_pos.mpr hγ)).mul
    (tendsto_flux_div_rpow_of_scale hcf hχ_ne hα hξ hw_lim); rw [zero_mul] at hprod
  refine hprod.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_); dsimp only
  have hpos : 0 < ε ^ (-(ν * α)) := Real.rpow_pos_of_pos hε (-(ν * α))
  rw [sub_eq_add_neg, Real.rpow_add hε]
  calc
    ε ^ γ * ε ^ (-(ν * α)) * (f (w ε) / ε ^ (-(ν * α)))
        = ε ^ γ * (f (w ε) / ε ^ (-(ν * α)) * ε ^ (-(ν * α))) := by ring
    _ = ε ^ γ * f (w ε) := by rw [div_mul_cancel₀ _ hpos.ne']
private lemma tendstoUniformlyOn_rpow_scale {f : ℝ → ℝ} {ν c a b γ : ℝ} (hlim : Tendsto (fun u : ℝ
    ↦ f u / u ^ ν) atTop (𝓝 c)) (ha : 0 < a) (hγ : 0 < γ) {μ : ℝ} (hμ : 0 < μ) : ∀ᶠ ε : ℝ in 𝓝[>]
    0, ∀ y ∈ Icc a b, |ε ^ (ν * γ) * f (y * ε ^ (-γ)) - c * y ^ ν| < μ := by
  set B : ℝ := max (a ^ ν) (b ^ ν) + 1
  have hB_pos : 0 < B := by
    dsimp [B]; linarith [Real.rpow_pos_of_pos ha ν, le_max_left (a ^ ν) (b ^ ν)]
  have hy_pow_lt : ∀ y ∈ Icc a b, y ^ ν < B := fun y hy ↦ by
    rcases le_or_gt 0 ν with hν | hν
    · have hle := Real.rpow_le_rpow (ha.trans_le hy.1).le hy.2 hν
      dsimp [B]; linarith [le_max_right (a ^ ν) (b ^ ν)]
    · have hle := Real.rpow_le_rpow_of_nonpos ha hy.1 hν.le
      dsimp [B]; linarith [le_max_left (a ^ ν) (b ^ ν)]
  obtain ⟨U, hU⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (μ / B) (div_pos hμ hB_pos))
  have hatTop := (hasFilterPowerScale_const_mul_rpow (α := γ) ha).tendsto_atTop_of_pos hγ
  filter_upwards [self_mem_nhdsWithin, hatTop.eventually_ge_atTop U] with ε (hε : 0 < ε) hεU y hy
  have hy_pos : 0 < y := ha.trans_le hy.1
  have hrpow_pos : 0 < ε ^ (-γ) := Real.rpow_pos_of_pos hε (-γ); set u : ℝ := y * ε ^ (-γ)
  have hu_dist : |f u / u ^ ν - c| < μ / B :=
    by simpa [Real.dist_eq] using hU u (hεU.trans (mul_le_mul_of_nonneg_right hy.1 hrpow_pos.le))
  have hu_rpow : u ^ ν = y ^ ν * ε ^ (-(ν * γ)) := by
    dsimp [u]; rw [Real.mul_rpow hy_pos.le hrpow_pos.le, ← Real.rpow_mul hε.le,
      show -γ * ν = -(ν * γ) by ring]
  have hcancel : ε ^ (ν * γ) * ε ^ (-(ν * γ)) = 1 := by
    rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  have hne : u ^ ν ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hy_pos hrpow_pos) ν).ne'
  have hident : ε ^ (ν * γ) * f u - c * y ^ ν = y ^ ν * (f u / u ^ ν - c) := by
    calc
      ε ^ (ν * γ) * f u - c * y ^ ν = ε ^ (ν * γ) * (f u / u ^ ν * u ^ ν) - c * y ^ ν := by
        rw [div_mul_cancel₀ _ hne]
      _ = y ^ ν * (f u / u ^ ν) * (ε ^ (ν * γ) * ε ^ (-(ν * γ))) - c * y ^ ν := by
        rw [hu_rpow]; ring
      _ = y ^ ν * (f u / u ^ ν - c) := by rw [hcancel]; ring
  rw [hident, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy_pos ν)]
  exact (mul_le_mul_of_nonneg_right (hy_pow_lt y hy).le (abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hu_dist hB_pos).trans_eq (mul_div_cancel₀ μ hB_pos.ne'))
private lemma exists_root_net_of_tendstoUniformlyOn {G : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {a b sStar : ℝ}
    (has : a < sStar) (hsb : sStar < b) (hL_mono : StrictMonoOn L (Icc a b)) (hL_zero : L sStar =
    0) (hG_cont : ∀ᶠ ε : ℝ in 𝓝[>] 0, Continuous (G ε)) (hunif : ∀ μ : ℝ, 0 < μ → ∀ᶠ ε : ℝ in 𝓝[>]
    0, ∀ s ∈ Icc a b, |G ε s - L s| < μ) : ∃ s : ℝ → ℝ, Tendsto s (𝓝[>] 0) (𝓝 sStar) ∧ ∀ᶠ ε : ℝ in
    𝓝[>] 0, s ε ∈ Icc a b ∧ G ε (s ε) = 0 := by
  classical
  set S : ℝ → Set ℝ := fun ε ↦ {x ∈ Icc a b | 0 ≤ G ε x}
  set s : ℝ → ℝ := fun ε ↦ if Continuous (G ε) ∧ G ε a < 0 ∧ 0 < G ε b then sInf (S ε) else sStar
  have hab : a ≤ b := (has.trans hsb).le; have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hs_mem : sStar ∈ Icc a b := ⟨has.le, hsb.le⟩; have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hLa : L a < 0 := by rw [← hL_zero]; exact hL_mono ha_mem hs_mem has
  have hLb : 0 < L b := by rw [← hL_zero]; exact hL_mono hs_mem hb_mem hsb
  have hev_good : ∀ᶠ ε : ℝ in 𝓝[>] 0, Continuous (G ε) ∧ G ε a < 0 ∧ 0 < G ε b := by
    filter_upwards [hG_cont, hunif (-L a / 2) (by linarith), hunif (L b / 2) (by linarith)]
      with ε hc ha_u hb_u
    exact ⟨hc, by linarith [(abs_lt.mp (ha_u a ha_mem)).2],
      by linarith [(abs_lt.mp (hb_u b hb_mem)).1]⟩
  have hroot : ∀ ε : ℝ, Continuous (G ε) ∧ G ε a < 0 ∧ 0 < G ε b →
      s ε ∈ Icc a b ∧ G ε (s ε) = 0 := fun ε hgood ↦ by
    rw [show s ε = sInf (S ε) from ite_eq_left hgood]
    have hclosed : IsClosed (S ε) := isClosed_Icc.inter (isClosed_Ici.preimage hgood.1)
    have hne : (S ε).Nonempty := ⟨b, hb_mem, hgood.2.2.le⟩
    have hbdd : BddBelow (S ε) := ⟨a, fun _ hx ↦ hx.1.1⟩
    have hmem : sInf (S ε) ∈ S ε := hclosed.csInf_mem hne hbdd
    refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩; by_contra hgt; push Not at hgt
    have ha_lt : a < sInf (S ε) := lt_of_le_of_ne hmem.1.1 fun heq ↦ by
      rw [← heq] at hmem; linarith [hgood.2.1, hmem.2]
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      (hgood.1.continuousAt.eventually (Ioi_mem_nhds hgt))
    set y : ℝ := max a (sInf (S ε) - r / 2)
    have hy_lt : y < sInf (S ε) := max_lt ha_lt (by linarith)
    have hy_dist : dist y (sInf (S ε)) < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
      linarith [le_max_right a (sInf (S ε) - r / 2)]
    exact not_lt_of_ge (csInf_le hbdd ⟨⟨le_max_left _ _, hy_lt.le.trans hmem.1.2⟩,
      (hr hy_dist).le⟩) hy_lt
  refine ⟨s, Metric.tendsto_nhds.mpr fun η hη ↦ ?_, hev_good.mono hroot⟩
  set δ : ℝ := min (η / 2) (min (sStar - a) (b - sStar))
  have hδ_pos : 0 < δ := lt_min (half_pos hη) (lt_min (sub_pos.mpr has) (sub_pos.mpr hsb))
  have hδ_lt : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hδ_a : δ ≤ sStar - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_b : δ ≤ b - sStar := (min_le_right _ _).trans (min_le_right _ _)
  set p : ℝ := sStar - δ; set q : ℝ := sStar + δ
  have hp_mem : p ∈ Icc a b := ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hq_mem : q ∈ Icc a b := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hLp : L p < 0 := by rw [← hL_zero]; exact hL_mono hp_mem hs_mem (by dsimp [p]; linarith)
  have hLq : 0 < L q := by rw [← hL_zero]; exact hL_mono hs_mem hq_mem (by dsimp [q]; linarith)
  filter_upwards [hev_good, hunif (-L p / 2) (by linarith), hunif (L q / 2) (by linarith)]
    with ε hgood hp_u hq_u
  rw [show s ε = sInf (S ε) from ite_eq_left hgood, Real.dist_eq]
  have hne : (S ε).Nonempty := ⟨b, hb_mem, hgood.2.2.le⟩
  have hbdd : BddBelow (S ε) := ⟨a, fun _ hx ↦ hx.1.1⟩
  have hle_q : sInf (S ε) ≤ q := csInf_le hbdd ⟨hq_mem, by linarith [(abs_lt.mp (hq_u q hq_mem)).1]⟩
  have hge_p : p ≤ sInf (S ε) := le_csInf hne fun x hx ↦ by
    by_contra hlt; push Not at hlt
    linarith [hx.2, hL_mono.monotoneOn hx.1 hp_mem hlt.le, (abs_lt.mp (hp_u x hx.1)).2]
  exact (abs_le.mpr ⟨by dsimp [p] at hge_p; linarith, by dsimp [q] at hle_q; linarith⟩).trans_lt
    hδ_lt
private lemma mkStationaryDeltaShock {fₗ fᵣ : ℝ → ℝ} (W : ShadowWaveNet) (hc : W.IsStationary) (hnα
    : ¬ IsMinorExponent W.α) (hnβ : ¬ IsMinorExponent W.β) (hmass : Tendsto (fun ε ↦ ε * (W.u₀ε ε +
    W.u₁ε ε)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ W.u₀ W.u₁))) (hfl : Tendsto (fun ε ↦ ε * fₗ (W.u₀ε ε))
    (𝓝[>] 0) (𝓝 0)) (hfr : Tendsto (fun ε ↦ ε * fᵣ (W.u₁ε ε)) (𝓝[>] 0) (𝓝 0)) :
    IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval ∧ W.IsDeltaShockWave (fun t ↦ rhDeficit
    fₗ fᵣ W.u₀ W.u₁ * t) := by
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hfl2 : Tendsto (fun ε ↦ ε ^ 2 * fₗ (W.u₀ε ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hε_lim.mul hfl).congr fun _ ↦ by ring
  have hfr2 : Tendsto (fun ε ↦ ε ^ 2 * fᵣ (W.u₁ε ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hε_lim.mul hfr).congr fun _ ↦ by ring
  have hsol : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval :=
    isDistributionalNetSolution_stationary_shadowWave hc hmass
      (by simpa [mul_add] using hfl.add hfr) (by simpa [mul_sub] using hfl2.sub hfr2)
  exact ⟨hsol, ShadowWaveNet.isDeltaShockWave_iff_not_minor.mpr
    ⟨hasDeltaLimit_of_stationary_shadowWave_solution hc hsol, hnα, hnβ⟩⟩
private lemma rpow_one_flux_zero {f w : ℝ → ℝ} {χ ν : ℝ} (hf : HasSignedPowerGrowthAtTop f χ ν) (hχ
    : χ = 1 ∨ χ = -1) (hw : HasFilterPowerScale w 1) (hν : ν < 1) : Tendsto (fun ε ↦ ε * f (w ε))
    (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_mul_flux_zero_of_lt 1 hf hχ hw zero_lt_one (by linarith)).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ _ ↦ by dsimp only; rw [Real.rpow_one])

/-- Sublinear-exponent delta shock wave existence and asymptotic classification ($\min(\nu_1,
\nu_2) < 1$, $\chi \in \{1, -1\}$, arbitrary $\nu_1, \nu_2 \in \mathbb{R}$, $\kappa > 0$). -/
theorem exists_deltaShockWave_of_min_lt_one {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ χ ν₁ ν₂ : ℝ}
    (hκ : 0 < rhDeficit fₗ fᵣ u₀ u₁) (hχ : χ = 1 ∨ χ = -1) (hfₗ : HasPowerGrowthAtTop fₗ ν₁)
    (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂) (hmin : min ν₁ ν₂ < 1) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ IsDistributionalNetSolution
      upperHalfPlane fₗ fᵣ W.eval ∧ W.IsDeltaShockWave (fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) ∧ ((ν₁ <
      1 ∧ ν₂ < 1 → W.α = 1 ∧ W.β = 1 ∧ Tendsto (fun ε ↦ W.u₀ε ε / ε ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝
      (rhDeficit fₗ fᵣ u₀ u₁ / 2)) ∧ Tendsto (fun ε ↦ W.u₁ε ε / ε ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝
      (rhDeficit fₗ fᵣ u₀ u₁ / 2))) ∧ (ν₁ < 1 ∧ 1 ≤ ν₂ → W.α = 1 ∧ W.β = 0 ∧ Tendsto (fun ε ↦ W.u₀ε
      ε / ε ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ u₀ u₁)) ∧ Tendsto (fun ε ↦ ε * W.u₁ε ε) (𝓝[>]
      0) (𝓝 0)) ∧ (1 ≤ ν₁ ∧ ν₂ < 1 → W.α = 0 ∧ W.β = 1 ∧ Tendsto (fun ε ↦ ε * W.u₀ε ε) (𝓝[>] 0) (𝓝
      0) ∧ Tendsto (fun ε ↦ W.u₁ε ε / ε ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ u₀ u₁)))) := by
  set κ := rhDeficit fₗ fᵣ u₀ u₁
  have hfₗ_s : HasSignedPowerGrowthAtTop fₗ 1 ν₁ := hasSignedPowerGrowthAtTop_one_iff.mpr hfₗ
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hscale_one : HasFilterPowerScale (fun _ : ℝ ↦ (1 : ℝ)) 0 := by
    simpa only [Real.rpow_eq_pow, Real.rpow_zero, mul_one, neg_zero] using
      hasFilterPowerScale_const_mul_rpow (ξ := 1) (α := 0) zero_lt_one
  by_cases h1 : ν₁ < 1
  · by_cases h2 : ν₂ < 1
    · have hs_half : HasFilterPowerScale (fun ε ↦ (κ / 2) * ε ^ (-1 : ℝ)) 1 := by
        simpa only [Real.rpow_eq_pow] using
          hasFilterPowerScale_const_mul_rpow (ξ := κ / 2) (α := 1) (half_pos hκ)
      let W : ShadowWaveNet := ⟨0, u₀, u₁, fun ε ↦ (κ / 2) * ε ^ (-1 : ℝ),
        fun ε ↦ (κ / 2) * ε ^ (-1 : ℝ), 1, 1, zero_le_one, zero_le_one, hs_half, hs_half⟩
      have ⟨hsol, hdelta⟩ := mkStationaryDeltaShock W (ShadowWaveNet.isStationary_iff.mpr rfl)
        (by simp [W, isMinorExponent_iff]) (by simp [W, isMinorExponent_iff])
        ((tendsto_mul_const_rpow_neg_one κ).congr fun _ ↦ by dsimp [W]; ring)
        (rpow_one_flux_zero hfₗ_s (Or.inl rfl) hs_half h1) (rpow_one_flux_zero hfᵣ hχ hs_half h2)
      have hquot := tendsto_mul_rpow_div_self 1 (tendsto_const_nhds (x := κ / 2))
      exact ⟨W, ShadowWaveNet.isStationary_iff.mpr rfl, rfl, rfl, hsol, hdelta,
        ⟨fun _ ↦ ⟨rfl, rfl, hquot, hquot⟩, fun h ↦ absurd h2 (not_lt.mpr h.2),
          fun h ↦ absurd h1 (not_lt.mpr h.1)⟩⟩
    · have hs_κ : HasFilterPowerScale (fun ε ↦ κ * ε ^ (-1 : ℝ)) 1 := by
        simpa only [Real.rpow_eq_pow] using hasFilterPowerScale_const_mul_rpow (ξ := κ) (α := 1) hκ
      let W : ShadowWaveNet := ⟨0, u₀, u₁, fun ε ↦ κ * ε ^ (-1 : ℝ), fun _ ↦ 1,
        1, 0, zero_le_one, le_rfl, hs_κ, hscale_one⟩
      have hm : Tendsto (fun ε ↦ ε * (κ * ε ^ (-1 : ℝ)) + ε) (𝓝[>] 0) (𝓝 κ) := by
        simpa using (tendsto_mul_const_rpow_neg_one κ).add hε_lim
      have ⟨hsol, hdelta⟩ := mkStationaryDeltaShock W (ShadowWaveNet.isStationary_iff.mpr rfl)
        (by simp [W, isMinorExponent_iff]) (by simp [W, isMinorExponent_iff])
        (hm.congr fun _ ↦ by dsimp [W]; ring)
        (rpow_one_flux_zero hfₗ_s (Or.inl rfl) hs_κ h1) (by simpa [W] using hε_lim.mul_const (fᵣ 1))
      exact ⟨W, ShadowWaveNet.isStationary_iff.mpr rfl, rfl, rfl, hsol, hdelta,
        ⟨fun h ↦ absurd h.2 h2, fun _ ↦ ⟨rfl, rfl, tendsto_mul_rpow_div_self 1 tendsto_const_nhds,
          by simpa [W] using hε_lim⟩, fun h ↦ absurd h1 (not_lt.mpr h.1)⟩⟩
  · have h2 : ν₂ < 1 := by rcases min_lt_iff.mp hmin with h | h <;> [exact absurd h h1; exact h]
    have hs_κ : HasFilterPowerScale (fun ε ↦ κ * ε ^ (-1 : ℝ)) 1 := by
      simpa only [Real.rpow_eq_pow] using hasFilterPowerScale_const_mul_rpow (ξ := κ) (α := 1) hκ
    let W : ShadowWaveNet := ⟨0, u₀, u₁, fun _ ↦ 1, fun ε ↦ κ * ε ^ (-1 : ℝ),
      0, 1, le_rfl, zero_le_one, hscale_one, hs_κ⟩
    have hm : Tendsto (fun ε ↦ ε + ε * (κ * ε ^ (-1 : ℝ))) (𝓝[>] 0) (𝓝 κ) := by
      simpa using hε_lim.add (tendsto_mul_const_rpow_neg_one κ)
    have ⟨hsol, hdelta⟩ := mkStationaryDeltaShock W (ShadowWaveNet.isStationary_iff.mpr rfl)
      (by simp [W, isMinorExponent_iff]) (by simp [W, isMinorExponent_iff])
      (hm.congr fun _ ↦ by dsimp [W]; ring)
      (by simpa [W] using hε_lim.mul_const (fₗ 1)) (rpow_one_flux_zero hfᵣ hχ hs_κ h2)
    exact ⟨W, ShadowWaveNet.isStationary_iff.mpr rfl, rfl, rfl, hsol, hdelta,
      ⟨fun h ↦ absurd h.1 h1, fun h ↦ absurd h.1 h1,
        fun _ ↦ ⟨rfl, rfl, by simpa [W] using hε_lim,
          tendsto_mul_rpow_div_self 1 tendsto_const_nhds⟩⟩⟩
private lemma mkRootSolvedStationaryWave {fₗ fᵣ : ℝ → ℝ} (W : ShadowWaveNet) (hc : W.IsStationary)
    (hmass : Tendsto (fun ε ↦ ε * (W.u₀ε ε + W.u₁ε ε)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ W.u₀ W.u₁)))
    (hf_zero : ∀ᶠ ε : ℝ in 𝓝[>] 0, fₗ (W.u₀ε ε) + fᵣ (W.u₁ε ε) = 0) (hsq : Tendsto (fun ε ↦ ε ^ (2
    : ℝ) * fₗ (W.u₀ε ε)) (𝓝[>] 0) (𝓝 0) ∨ Tendsto (fun ε ↦ ε ^ (2 : ℝ) * fᵣ (W.u₁ε ε)) (𝓝[>] 0) (𝓝
    0)) : IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval ∧ W.HasDeltaLimit (fun t ↦
    rhDeficit fₗ fᵣ W.u₀ W.u₁ * t) := by
  have h₂ : Tendsto (fun ε ↦ ε * (fₗ (W.u₀ε ε) + fᵣ (W.u₁ε ε))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hf_zero.mono fun _ h0 ↦ by dsimp only; rw [h0, mul_zero])
  have h₃ : Tendsto (fun ε ↦ ε ^ 2 * (fₗ (W.u₀ε ε) - fᵣ (W.u₁ε ε))) (𝓝[>] 0) (𝓝 0) := by
    rcases hsq with hfl | hfr
    · have hm : Tendsto (fun ε ↦ 2 * (ε ^ (2 : ℝ) * fₗ (W.u₀ε ε))) (𝓝[>] 0) (𝓝 0) := by
        simpa using hfl.const_mul 2
      refine hm.congr' (hf_zero.mono fun _ h0 ↦ ?_)
      dsimp only; rw [Real.rpow_ofNat, eq_neg_of_add_eq_zero_right h0]; ring
    · have hm : Tendsto (fun ε ↦ -2 * (ε ^ (2 : ℝ) * fᵣ (W.u₁ε ε))) (𝓝[>] 0) (𝓝 0) := by
        simpa using hfr.const_mul (-2)
      refine hm.congr' (hf_zero.mono fun _ h0 ↦ ?_)
      dsimp only; rw [Real.rpow_ofNat, eq_neg_of_add_eq_zero_left h0]; ring
  have hsol := isDistributionalNetSolution_stationary_shadowWave hc hmass h₂ h₃
  exact ⟨hsol, hasDeltaLimit_of_stationary_shadowWave_solution hc hsol⟩

/-- Equal-exponent opposite-sign delta shock wave existence and exact prefactor asymptotics ($\chi
= -1$, $0 < \nu < 2$, $\kappa > 0$) via intermediate-value root selection. -/
theorem exists_deltaShockWave_of_eq_exponent_lt_two {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ ν c₁ c₂ : ℝ}
    (hfₗ_cont : Continuous fₗ) (hfᵣ_cont : Continuous fᵣ) (hκ : 0 < rhDeficit fₗ fᵣ u₀ u₁)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hfₗ_lim : Tendsto (fun u : ℝ ↦ fₗ u / u ^ ν) atTop (𝓝 c₁))
    (hfᵣ_lim : Tendsto (fun u : ℝ ↦ fᵣ u / (-1 * u ^ ν)) atTop (𝓝 c₂)) (hν_pos : 0 < ν)
    (hν_lt : ν < 2) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ W.α = 1 ∧ W.β = 1 ∧
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval ∧ W.IsDeltaShockWave (fun t ↦
      rhDeficit fₗ fᵣ u₀ u₁ * t) ∧ Tendsto (fun ε ↦ W.u₀ε ε / ε ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (rhDeficit
      fₗ fᵣ u₀ u₁ * (c₂ / c₁) ^ (1 / ν) / (1 + (c₂ / c₁) ^ (1 / ν)))) ∧ Tendsto (fun ε ↦ W.u₁ε ε /
      ε ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ u₀ u₁ / (1 + (c₂ / c₁) ^ (1 / ν)))) := by
  set κ := rhDeficit fₗ fᵣ u₀ u₁; set r := (c₂ / c₁) ^ (1 / ν)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hc₂ hc₁) (1 / ν)
  set ξ₀ := κ * r / (1 + r); set ξ₁ := κ / (1 + r)
  have hξ₀_pos : 0 < ξ₀ := by positivity
  have hξ₁_pos : 0 < ξ₁ := by positivity
  have hξ_sum : ξ₀ + ξ₁ = κ := by dsimp [ξ₀, ξ₁]; field_simp [show 1 + r ≠ 0 by positivity]; ring
  set a := ξ₀ / 2; set b := (ξ₀ + κ) / 2
  have ha_pos : 0 < a := half_pos hξ₀_pos; have has : a < ξ₀ := half_lt_self hξ₀_pos
  have hsb : ξ₀ < b := by dsimp [b]; linarith
  have hb_lt_κ : b < κ := by dsimp [b]; linarith
  set G : ℝ → ℝ → ℝ := fun ε y ↦ ε ^ ν * (fₗ (y * ε ^ (-1 : ℝ)) + fᵣ ((κ - y) * ε ^ (-1 : ℝ)))
  set L : ℝ → ℝ := fun y ↦ c₁ * y ^ ν - c₂ * (κ - y) ^ ν
  have hL_mono : StrictMonoOn L (Icc a b) := fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ by
    have h1 := Real.rpow_lt_rpow (ha_pos.trans_le hy₁.1).le hy₁₂ hν_pos
    have h2 := Real.rpow_lt_rpow (sub_pos.mpr (hy₂.2.trans_lt hb_lt_κ)).le
      (by linarith : κ - y₂ < κ - y₁) hν_pos
    dsimp [L]; nlinarith
  have hL_zero : L ξ₀ = 0 := by
    have hr_pow : r ^ ν = c₂ / c₁ := by
      dsimp [r]; rw [← Real.rpow_mul (div_pos hc₂ hc₁).le, one_div_mul_cancel hν_pos.ne',
        Real.rpow_one]
    dsimp [L]; rw [show κ - ξ₀ = ξ₁ by linarith, show ξ₀ = r * ξ₁ by dsimp [ξ₀, ξ₁]; ring,
      Real.mul_rpow hr_pos.le hξ₁_pos.le, hr_pow]; field_simp [hc₁.ne']; ring
  have hneg_fr : Tendsto (fun u : ℝ ↦ (-fᵣ) u / u ^ ν) atTop (𝓝 c₂) :=
    hfᵣ_lim.congr fun _ ↦ by dsimp; ring
  have hunif : ∀ μ : ℝ, 0 < μ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ Icc a b, |G ε y - L y| < μ :=
      fun μ hμ ↦ by
    have hu₁ := tendstoUniformlyOn_rpow_scale (b := b) hfₗ_lim ha_pos zero_lt_one (half_pos hμ)
    have hu₂ := tendstoUniformlyOn_rpow_scale (b := κ - a) hneg_fr (sub_pos.mpr hb_lt_κ)
      zero_lt_one (half_pos hμ)
    filter_upwards [hu₁, hu₂] with ε h₁ε h₂ε y hy
    have h1 := h₁ε y hy; have h2 := h₂ε (κ - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [mul_one] at h1 h2; dsimp only [Pi.neg_apply] at h2
    rw [show G ε y - L y = (ε ^ ν * fₗ (y * ε ^ (-1 : ℝ)) - c₁ * y ^ ν) -
      (ε ^ ν * -fᵣ ((κ - y) * ε ^ (-1 : ℝ)) - c₂ * (κ - y) ^ ν) by dsimp [G, L]; ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  obtain ⟨s, hs_lim, hs_root⟩ := exists_root_net_of_tendstoUniformlyOn has hsb hL_mono hL_zero
    (Eventually.of_forall fun _ ↦ continuous_const.mul
      ((hfₗ_cont.comp (continuous_id.mul continuous_const)).add
        (hfᵣ_cont.comp ((continuous_const.sub continuous_id).mul continuous_const)))) hunif
  have hquot₀ := tendsto_mul_rpow_div_self 1 hs_lim
  have hquot₁ := tendsto_mul_rpow_div_self 1
    (by simpa [show κ - ξ₀ = ξ₁ by linarith] using (tendsto_const_nhds (x := κ)).sub hs_lim :
      Tendsto (fun ε ↦ κ - s ε) (𝓝[>] 0) (𝓝 ξ₁))
  have hs_left := hasFilterPowerScale_iff.mpr ⟨ξ₀, hξ₀_pos, hquot₀⟩
  have hs_right := hasFilterPowerScale_iff.mpr ⟨ξ₁, hξ₁_pos, hquot₁⟩
  let W : ShadowWaveNet := ⟨0, u₀, u₁, fun ε ↦ s ε * ε ^ (-1 : ℝ),
    fun ε ↦ (κ - s ε) * ε ^ (-1 : ℝ), 1, 1, zero_le_one, zero_le_one, hs_left, hs_right⟩
  have hmass : Tendsto (fun ε ↦ ε * (W.u₀ε ε + W.u₁ε ε)) (𝓝[>] 0) (𝓝 κ) :=
    (tendsto_mul_const_rpow_neg_one κ).congr fun _ ↦ by dsimp [W]; ring
  have hf_sum_zero : ∀ᶠ ε : ℝ in 𝓝[>] 0, fₗ (W.u₀ε ε) + fᵣ (W.u₁ε ε) = 0 := by
    filter_upwards [self_mem_nhdsWithin, hs_root] with ε (hε : 0 < ε) ⟨_, hzero⟩
    have h : G ε (s ε) = 0 := hzero
    exact (mul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos hε ν).ne'
  have hfₗ_signed : HasSignedPowerGrowthAtTop fₗ 1 ν :=
    hasSignedPowerGrowthAtTop_one_iff.mpr (hasPowerGrowthAtTop_iff.mpr ⟨c₁, hc₁, hfₗ_lim⟩)
  have ⟨hsol, hdl⟩ := mkRootSolvedStationaryWave W (ShadowWaveNet.isStationary_iff.mpr rfl) hmass
    hf_sum_zero (Or.inl (tendsto_rpow_mul_flux_zero_of_lt 2 hfₗ_signed (Or.inl rfl) hs_left
      zero_lt_one (by linarith)))
  exact ⟨W, ShadowWaveNet.isStationary_iff.mpr rfl, rfl, rfl, rfl, rfl, hsol,
    ShadowWaveNet.isDeltaShockWave_iff_not_minor.mpr
      ⟨hdl, by simp [W, isMinorExponent_iff], by simp [W, isMinorExponent_iff]⟩, hquot₀, hquot₁⟩
private lemma exists_asymmetric_root_net {g₁ g₂ : ℝ → ℝ} {κ ν₁ ν₂ c₁ c₂ : ℝ}
    (hg₂_cont : Continuous g₂) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hg₁_lim : Tendsto (fun u : ℝ ↦ g₁ u / u ^ ν₁) atTop (𝓝 c₁))
    (hg₂_lim : Tendsto (fun u : ℝ ↦ g₂ u / u ^ ν₂) atTop (𝓝 c₂))
    (hν₁_pos : 0 < ν₁) (hν_lt : ν₁ < ν₂) :
    ∃ w : ℝ → ℝ, 0 ≤ ν₁ / ν₂ ∧ IsMinorExponent (ν₁ / ν₂) ∧ HasFilterPowerScale w (ν₁ / ν₂) ∧
      Tendsto (fun ε ↦ w ε / ε ^ (-(ν₁ / ν₂))) (𝓝[>] 0) (𝓝 ((c₁ / c₂ * κ ^ ν₁) ^ (1 / ν₂))) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, g₁ (κ * ε ^ (-1 : ℝ)) = g₂ (w ε) := by
  have hν₂_pos : 0 < ν₂ := hν₁_pos.trans hν_lt
  set γ := ν₁ / ν₂; have hγ_pos : 0 < γ := div_pos hν₁_pos hν₂_pos
  have hγ_lt : γ < 1 := (div_lt_one hν₂_pos).mpr hν_lt; set ξ := (c₁ / c₂ * κ ^ ν₁) ^ (1 / ν₂)
  have hξ_pos : 0 < ξ :=
    Real.rpow_pos_of_pos (mul_pos (div_pos hc₁ hc₂) (Real.rpow_pos_of_pos hκ ν₁)) (1 / ν₂)
  set a := ξ / 2; set b := 2 * ξ
  have ha_pos : 0 < a := half_pos hξ_pos; have has : a < ξ := half_lt_self hξ_pos
  have hsb : ξ < b := by dsimp [b]; linarith
  set G : ℝ → ℝ → ℝ := fun ε y ↦ ε ^ ν₁ * (g₂ (y * ε ^ (-γ)) - g₁ (κ * ε ^ (-1 : ℝ)))
  set L : ℝ → ℝ := fun y ↦ c₂ * y ^ ν₂ - c₁ * κ ^ ν₁
  have hL_mono : StrictMonoOn L (Icc a b) := fun y₁ hy₁ y₂ _ hy₁₂ ↦ by
    have h1 := Real.rpow_lt_rpow (ha_pos.trans_le hy₁.1).le hy₁₂ hν₂_pos; dsimp [L]; nlinarith
  have hL_zero : L ξ = 0 := by
    have hbase_pos : 0 < c₁ / c₂ * κ ^ ν₁ := mul_pos (div_pos hc₁ hc₂) (Real.rpow_pos_of_pos hκ ν₁)
    have hpow : ξ ^ ν₂ = c₁ / c₂ * κ ^ ν₁ := by
      dsimp [ξ]; rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hν₂_pos.ne', Real.rpow_one]
    dsimp [L]; rw [hpow]; field_simp [hc₂.ne']; ring
  have hg₁_pt : Tendsto (fun ε : ℝ ↦ ε ^ ν₁ * g₁ (κ * ε ^ (-1 : ℝ))) (𝓝[>] 0)
      (𝓝 (c₁ * κ ^ ν₁)) := by
    have hq := tendsto_flux_div_rpow_of_scale (χ := 1) (α := 1) (by simpa using hg₁_lim)
      one_ne_zero zero_lt_one hκ (tendsto_mul_rpow_div_self 1 tendsto_const_nhds)
    rw [one_mul, mul_one] at hq
    exact hq.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [Real.rpow_neg hε.le ν₁, div_inv_eq_mul, mul_comm])
  have hunif : ∀ μ : ℝ, 0 < μ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ Icc a b, |G ε y - L y| < μ :=
      fun μ hμ ↦ by
    have hu₂ := tendstoUniformlyOn_rpow_scale (b := b) hg₂_lim ha_pos hγ_pos (half_pos hμ)
    have hmul_γ : ν₂ * γ = ν₁ := mul_div_cancel₀ ν₁ hν₂_pos.ne'
    have hu₁ := Metric.tendsto_nhds.mp hg₁_pt (μ / 2) (half_pos hμ)
    filter_upwards [hu₂, hu₁] with ε h₂ε h₁ε y hy
    have h2 := h₂ε y hy; rw [hmul_γ] at h2; rw [Real.dist_eq] at h₁ε
    rw [show G ε y - L y = (ε ^ ν₁ * g₂ (y * ε ^ (-γ)) - c₂ * y ^ ν₂) -
      (ε ^ ν₁ * g₁ (κ * ε ^ (-1 : ℝ)) - c₁ * κ ^ ν₁) by dsimp [G, L]; ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  obtain ⟨s, hs_lim, hs_root⟩ := exists_root_net_of_tendstoUniformlyOn has hsb hL_mono hL_zero
    (Eventually.of_forall fun _ ↦ continuous_const.mul
      ((hg₂_cont.comp (continuous_id.mul continuous_const)).sub continuous_const)) hunif
  have hquot := tendsto_mul_rpow_div_self γ hs_lim
  refine ⟨fun ε ↦ s ε * ε ^ (-γ), hγ_pos.le, isMinorExponent_iff.mpr ⟨hγ_pos, hγ_lt⟩,
    hasFilterPowerScale_iff.mpr ⟨ξ, hξ_pos, hquot⟩, hquot, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hs_root] with ε (hε : 0 < ε) ⟨_, hzero⟩
  have h : G ε (s ε) = 0 := hzero
  have hsub := (mul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos hε ν₁).ne'; linarith

/-- Singular shock wave existence and exact prefactor asymptotics for $\chi = -1$ and $1 \le \nu_1
< 2$, $\nu_1 < \nu_2$ ($\alpha = 1$, $\beta = \nu_1 / \nu_2 \in (0, 1)$). -/
theorem exists_singularShockWave_of_left_lt_right {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ ν₁ ν₂ c₁ c₂ : ℝ}
    (hfᵣ_cont : Continuous fᵣ) (hκ : 0 < rhDeficit fₗ fᵣ u₀ u₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hfₗ_lim : Tendsto (fun u : ℝ ↦ fₗ u / u ^ ν₁) atTop (𝓝 c₁))
    (hfᵣ_lim : Tendsto (fun u : ℝ ↦ fᵣ u / (-1 * u ^ ν₂)) atTop (𝓝 c₂)) (hν₁_ge : 1 ≤ ν₁)
    (hν₁_lt_two : ν₁ < 2) (hν_lt : ν₁ < ν₂) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ W.α = 1 ∧ W.β = ν₁ / ν₂ ∧
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval ∧ W.IsSingularShockWave ∧
      W.HasDeltaLimit (fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) ∧ Tendsto (fun ε ↦ W.u₀ε ε / ε ^ (-1 :
      ℝ)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ u₀ u₁)) ∧ Tendsto (fun ε ↦ W.u₁ε ε / ε ^ (-(ν₁ / ν₂))) (𝓝[>]
      0) (𝓝 ((c₁ / c₂ * rhDeficit fₗ fᵣ u₀ u₁ ^ ν₁) ^ (1 / ν₂))) := by
  set κ := rhDeficit fₗ fᵣ u₀ u₁
  obtain ⟨w, hβ_nn, hβ_min, hs_right, hquot₁, hs_eq⟩ := exists_asymmetric_root_net (g₁ := fₗ)
    (g₂ := -fᵣ) hfᵣ_cont.neg hκ hc₁ hc₂ hfₗ_lim (hfᵣ_lim.congr fun _ ↦ by dsimp; ring)
    (zero_lt_one.trans_le hν₁_ge) hν_lt
  have hquot₀ := tendsto_mul_rpow_div_self 1 (tendsto_const_nhds (x := κ))
  have hs_left := hasFilterPowerScale_iff.mpr ⟨κ, hκ, hquot₀⟩
  let W : ShadowWaveNet :=
    ⟨0, u₀, u₁, fun ε ↦ κ * ε ^ (-1 : ℝ), w, 1, ν₁ / ν₂, zero_le_one, hβ_nn, hs_left, hs_right⟩
  have hmass : Tendsto (fun ε ↦ ε * (W.u₀ε ε + W.u₁ε ε)) (𝓝[>] 0) (𝓝 κ) := by
    simpa [W, mul_add] using (tendsto_mul_const_rpow_neg_one κ).add
      (hs_right.tendsto_mul_zero_of_lt_one (isMinorExponent_iff.mp hβ_min).2)
  have hfₗ_s :=
    hasSignedPowerGrowthAtTop_one_iff.mpr (hasPowerGrowthAtTop_iff.mpr ⟨c₁, hc₁, hfₗ_lim⟩)
  have ⟨hsol, hdl⟩ := mkRootSolvedStationaryWave W (ShadowWaveNet.isStationary_iff.mpr rfl) hmass
    (hs_eq.mono fun _ h ↦ by dsimp [W] at h ⊢; linarith) (Or.inl
      (tendsto_rpow_mul_flux_zero_of_lt 2 hfₗ_s (Or.inl rfl) hs_left zero_lt_one (by linarith)))
  exact ⟨W, ShadowWaveNet.isStationary_iff.mpr rfl, rfl, rfl, rfl, rfl, hsol,
    W.isSingularShockWave_of_minor (Or.inr hβ_min), hdl, hquot₀, hquot₁⟩

/-- Singular shock wave existence and exact prefactor asymptotics for $\chi = -1$ and $1 \le \nu_2
< 2$, $\nu_2 < \nu_1$ ($\alpha = \nu_2 / \nu_1 \in (0, 1)$, $\beta = 1$). -/
theorem exists_singularShockWave_of_right_lt_left {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ ν₁ ν₂ c₁ c₂ : ℝ}
    (hfₗ_cont : Continuous fₗ) (hκ : 0 < rhDeficit fₗ fᵣ u₀ u₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hfₗ_lim : Tendsto (fun u : ℝ ↦ fₗ u / u ^ ν₁) atTop (𝓝 c₁))
    (hfᵣ_lim : Tendsto (fun u : ℝ ↦ fᵣ u / (-1 * u ^ ν₂)) atTop (𝓝 c₂)) (hν₂_ge : 1 ≤ ν₂)
    (hν₂_lt_two : ν₂ < 2) (hν_lt : ν₂ < ν₁) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ W.α = ν₂ / ν₁ ∧ W.β = 1 ∧
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval ∧ W.IsSingularShockWave ∧
      W.HasDeltaLimit (fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) ∧ Tendsto (fun ε ↦ W.u₀ε ε / ε ^ (-(ν₂ /
      ν₁))) (𝓝[>] 0) (𝓝 ((c₂ / c₁ * rhDeficit fₗ fᵣ u₀ u₁ ^ ν₂) ^ (1 / ν₁))) ∧ Tendsto (fun ε ↦
      W.u₁ε ε / ε ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (rhDeficit fₗ fᵣ u₀ u₁)) := by
  set κ := rhDeficit fₗ fᵣ u₀ u₁
  obtain ⟨w, hα_nn, hα_min, hs_left, hquot₀, hs_eq⟩ := exists_asymmetric_root_net (g₁ := -fᵣ)
    (g₂ := fₗ) hfₗ_cont hκ hc₂ hc₁ (hfᵣ_lim.congr fun _ ↦ by dsimp; ring) hfₗ_lim
    (zero_lt_one.trans_le hν₂_ge) hν_lt
  have hquot₁ := tendsto_mul_rpow_div_self 1 (tendsto_const_nhds (x := κ))
  have hs_right := hasFilterPowerScale_iff.mpr ⟨κ, hκ, hquot₁⟩
  let W : ShadowWaveNet :=
    ⟨0, u₀, u₁, w, fun ε ↦ κ * ε ^ (-1 : ℝ), ν₂ / ν₁, 1, hα_nn, zero_le_one, hs_left, hs_right⟩
  have hmass : Tendsto (fun ε ↦ ε * (W.u₀ε ε + W.u₁ε ε)) (𝓝[>] 0) (𝓝 κ) := by
    simpa [W, mul_add] using (hs_left.tendsto_mul_zero_of_lt_one
      (isMinorExponent_iff.mp hα_min).2).add (tendsto_mul_const_rpow_neg_one κ)
  have hfᵣ_s : HasSignedPowerGrowthAtTop fᵣ (-1) ν₂ :=
    hasSignedPowerGrowthAtTop_iff.mpr ⟨c₂, hc₂, hfᵣ_lim⟩
  have ⟨hsol, hdl⟩ := mkRootSolvedStationaryWave W (ShadowWaveNet.isStationary_iff.mpr rfl) hmass
    (hs_eq.mono fun _ h ↦ by dsimp [W] at h ⊢; linarith) (Or.inr
      (tendsto_rpow_mul_flux_zero_of_lt 2 hfᵣ_s (Or.inr rfl) hs_right zero_lt_one (by linarith)))
  exact ⟨W, ShadowWaveNet.isStationary_iff.mpr rfl, rfl, rfl, rfl, rfl, hsol,
    W.isSingularShockWave_of_minor (Or.inl hα_min), hdl, hquot₀, hquot₁⟩

/-- Stationary delta shock wave existence for positive Rankine--Hugoniot deficit under either
($\chi = 1$ and $\min(\nu_1, \nu_2) < 1$) or ($\chi = -1$, $\nu_1 = \nu_2$, and $\nu_1 < 2$). -/
theorem exists_stationary_shadowWave_of_pos_deficit {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ χ ν₁ ν₂ : ℝ}
    (hfₗ_cont : Continuous fₗ) (hfᵣ_cont : Continuous fᵣ) (hκ : 0 < rhDeficit fₗ fᵣ u₀ u₁)
    (hfₗ : HasPowerGrowthAtTop fₗ ν₁) (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ ν₁ = ν₂ ∧ ν₁ < 2)) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ IsDistributionalNetSolution
      upperHalfPlane fₗ fᵣ W.eval ∧ W.IsDeltaShockWave (fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) := by
  rcases hexp with ⟨rfl, hmin⟩ | ⟨rfl, rfl, hlt⟩
  · obtain ⟨W, hc, hu₀, hu₁, hsol, hdelta, _⟩ :=
      exists_deltaShockWave_of_min_lt_one hκ (Or.inl rfl) hfₗ hfᵣ hmin
    exact ⟨W, hc, hu₀, hu₁, hsol, hdelta⟩
  · rcases lt_or_ge ν₁ 1 with hlt1 | hge1
    · obtain ⟨W, hc, hu₀, hu₁, hsol, hdelta, _⟩ :=
        exists_deltaShockWave_of_min_lt_one hκ (Or.inr rfl) hfₗ hfᵣ (by simp [hlt1])
      exact ⟨W, hc, hu₀, hu₁, hsol, hdelta⟩
    · obtain ⟨c₁, hc₁, hf₁⟩ := hasPowerGrowthAtTop_iff.mp hfₗ
      obtain ⟨c₂, hc₂, hf₂⟩ := hasSignedPowerGrowthAtTop_iff.mp hfᵣ
      obtain ⟨W, hc, hu₀, hu₁, _, _, hsol, hdelta, _, _⟩ :=
        exists_deltaShockWave_of_eq_exponent_lt_two hfₗ_cont hfᵣ_cont hκ hc₁ hc₂ hf₁ hf₂
          (zero_lt_one.trans_le hge1) hlt
      exact ⟨W, hc, hu₀, hu₁, hsol, hdelta⟩

/-- Overcompressive stationary shadow wave existence for $C^1$ fluxes with positive deficit. -/
theorem exists_stationary_shadowWave_overcompressive {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ χ ν₁ ν₂ : ℝ}
    (hfₗ_diff : ContDiff ℝ 1 fₗ) (hfᵣ_diff : ContDiff ℝ 1 fᵣ)
    (hover : IsOvercompressive fₗ fᵣ u₀ u₁) (hκ : 0 < rhDeficit fₗ fᵣ u₀ u₁)
    (hfₗ : HasPowerGrowthAtTop fₗ ν₁) (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ ν₁ = ν₂ ∧ ν₁ < 2)) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ IsOvercompressive fₗ fᵣ W.u₀ W.u₁
      ∧ IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval ∧ W.IsDeltaShockWave (fun t ↦
      rhDeficit fₗ fᵣ u₀ u₁ * t) := by
  obtain ⟨W, hc, hu₀, hu₁, hsol, hdelta⟩ := exists_stationary_shadowWave_of_pos_deficit
    hfₗ_diff.continuous hfᵣ_diff.continuous hκ hfₗ hfᵣ hexp
  exact ⟨W, hc, hu₀, hu₁, by rwa [hu₀, hu₁], hsol, hdelta⟩

/-- Stationary shadow wave existence under `IsUniformlySeparatedFluxPair`. -/
theorem exists_stationary_shadowWave_of_uniformSeparation {fₗ fᵣ : ℝ → ℝ} (u₀ u₁ : ℝ) {χ ν₁ ν₂ : ℝ}
    (hsep : IsUniformlySeparatedFluxPair fₗ fᵣ) (hfₗ : HasPowerGrowthAtTop fₗ ν₁)
    (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ ν₁ = ν₂ ∧ ν₁ < 2)) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ IsDistributionalNetSolution
      upperHalfPlane fₗ fᵣ W.eval ∧ W.IsDeltaShockWave (fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) :=
  exists_stationary_shadowWave_of_pos_deficit hsep.1.continuous hsep.2.1.continuous
    (hsep.rhDeficit_pos u₀ u₁) hfₗ hfᵣ hexp

/-- Complete stationary shadow wave existence across all subquadratic-minimum power-growth regimes
($\chi = 1$ with $\min(\nu_1, \nu_2) < 1$, or $\chi = -1$ with $\min(\nu_1, \nu_2) < 2$). -/
theorem exists_stationary_shadowWave_full_classification {fₗ fᵣ : ℝ → ℝ} {u₀ u₁ χ ν₁ ν₂ : ℝ}
    (hfₗ_cont : Continuous fₗ) (hfᵣ_cont : Continuous fᵣ) (hκ : 0 < rhDeficit fₗ fᵣ u₀ u₁)
    (hfₗ : HasPowerGrowthAtTop fₗ ν₁) (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ min ν₁ ν₂ < 2)) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧ IsDistributionalNetSolution
      upperHalfPlane fₗ fᵣ W.eval ∧ W.HasDeltaLimit (fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) ∧
      (W.IsDeltaShockWave (fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) ∨ W.IsSingularShockWave) := by
  rcases hexp with ⟨rfl, hmin⟩ | ⟨rfl, hmin2⟩
  · obtain ⟨W, hc, hu₀, hu₁, hsol, hdelta, _⟩ :=
      exists_deltaShockWave_of_min_lt_one hκ (Or.inl rfl) hfₗ hfᵣ hmin
    exact ⟨W, hc, hu₀, hu₁, hsol, hdelta.1, Or.inl hdelta⟩
  · by_cases hmin1 : min ν₁ ν₂ < 1
    · obtain ⟨W, hc, hu₀, hu₁, hsol, hdelta, _⟩ :=
        exists_deltaShockWave_of_min_lt_one hκ (Or.inr rfl) hfₗ hfᵣ hmin1
      exact ⟨W, hc, hu₀, hu₁, hsol, hdelta.1, Or.inl hdelta⟩
    · have hge1 : 1 ≤ min ν₁ ν₂ := not_lt.mp hmin1
      obtain ⟨c₁, hc₁, hf₁⟩ := hasPowerGrowthAtTop_iff.mp hfₗ
      obtain ⟨c₂, hc₂, hf₂⟩ := hasSignedPowerGrowthAtTop_iff.mp hfᵣ
      rcases lt_trichotomy ν₁ ν₂ with hlt | rfl | hgt
      · obtain ⟨W, hc, hu₀, hu₁, _, _, hsol, hsing, hdl, _, _⟩ :=
          exists_singularShockWave_of_left_lt_right hfᵣ_cont hκ hc₁ hc₂ hf₁ hf₂
            (le_min_iff.mp hge1).1 (by rwa [min_eq_left hlt.le] at hmin2) hlt
        exact ⟨W, hc, hu₀, hu₁, hsol, hdl, Or.inr hsing⟩
      · obtain ⟨W, hc, hu₀, hu₁, _, _, hsol, hdelta, _, _⟩ :=
          exists_deltaShockWave_of_eq_exponent_lt_two hfₗ_cont hfᵣ_cont hκ hc₁ hc₂ hf₁ hf₂
            (zero_lt_one.trans_le (le_min_iff.mp hge1).1) (by simpa using hmin2)
        exact ⟨W, hc, hu₀, hu₁, hsol, hdelta.1, Or.inl hdelta⟩
      · obtain ⟨W, hc, hu₀, hu₁, _, _, hsol, hsing, hdl, _, _⟩ :=
          exists_singularShockWave_of_right_lt_left hfₗ_cont hκ hc₁ hc₂ hf₁ hf₂
            (le_min_iff.mp hge1).2 (by rwa [min_eq_right hgt.le] at hmin2) hgt
        exact ⟨W, hc, hu₀, hu₁, hsol, hdl, Or.inr hsing⟩

/-! ### 5. Concrete Delta-Shock and Singular-Shock Examples -/

private lemma sep_and_overcompressive_of_deriv_sign (fₗ fᵣ : ℝ → ℝ) (hcd_l : ContDiff ℝ 1 fₗ)
    (hcd_r : ContDiff ℝ 1 fᵣ) (hl_neg : ∀ u < 0, deriv fₗ u < 0) (hl_pos : ∀ u > 0, 0 < deriv fₗ u)
    (hr_pos : ∀ u < 0, 0 < deriv fᵣ u) (hr_neg : ∀ u > 0, deriv fᵣ u < 0) (h0 : fᵣ 0 < fₗ 0) :
    IsUniformlySeparatedFluxPair fₗ fᵣ ∧ IsOvercompressive fₗ fᵣ 1 1 := by
  have hconv := isConvexTypeFlux_of_deriv_sign hcd_l 0 hl_neg hl_pos
  have hmin := convexFluxMin_eq_of_deriv_sign hcd_l 0 hl_neg hl_pos
  have hconc := isConcaveTypeFlux_of_deriv_sign hcd_r 0 hr_pos hr_neg
  have hmax := concaveFluxMax_eq_of_deriv_sign hcd_r 0 hr_pos hr_neg
  exact ⟨isUniformlySeparatedFluxPair_iff.mpr ⟨hconv, hconc, by rwa [hmin, hmax]⟩,
    isOvercompressive_of_ge_extrema hconv hconc (by rw [hmin]; norm_num) (by rw [hmax]; norm_num)⟩

/-- Rational convex-type left flux $f_l(u) = (1 + 2 u^2) / (1 + u^2)$. -/
def example1LeftFlux (u : ℝ) : ℝ := (1 + 2 * u ^ 2) / (1 + u ^ 2)
/-- Unfolding identity for `example1LeftFlux`. -/
theorem example1LeftFlux_def (u : ℝ) : example1LeftFlux u = (1 + 2 * u ^ 2) / (1 + u ^ 2) := by rfl
/-- Rational concave-type right flux $f_r(u) = -(1 + 2 u^2) / (1 + u^2)$. -/
def example1RightFlux (u : ℝ) : ℝ := -(1 + 2 * u ^ 2) / (1 + u ^ 2)
/-- Unfolding identity for `example1RightFlux`. -/
theorem example1RightFlux_def (u : ℝ) :
    example1RightFlux u = -(1 + 2 * u ^ 2) / (1 + u ^ 2) := by rfl
private lemma hasDerivAt_example1LeftFlux (u : ℝ) : HasDerivAt example1LeftFlux (2 * u / (1 + u ^
    2) ^ 2) u := by
  have hpos : 1 + u ^ 2 ≠ 0 := by positivity
  have heq : example1LeftFlux = fun x : ℝ ↦ 2 - (1 + x ^ 2)⁻¹ := by
    ext x; rw [example1LeftFlux_def]; field_simp [show 1 + x ^ 2 ≠ 0 by positivity]; ring
  rw [heq]; have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_add (1 : ℝ)
  exact ((hd.inv hpos).const_sub (2 : ℝ)).congr_deriv (by field_simp [hpos])

/-- Complete verification of the rational bounded-flux benchmark ($\nu_1 = \nu_2 = 0$, $\chi = -1$,
$u_0 = u_1 = 1$, $\kappa = 3$), yielding a stationary delta shock wave of strength $3 t$. -/
theorem example1_deltaShockWave :
    IsUniformlySeparatedFluxPair example1LeftFlux example1RightFlux ∧ IsOvercompressive
      example1LeftFlux example1RightFlux 1 1 ∧ rhDeficit example1LeftFlux example1RightFlux 1 1 = 3
      ∧ HasPowerGrowthAtTop example1LeftFlux 0 ∧ HasSignedPowerGrowthAtTop example1RightFlux (-1) 0
      ∧ ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = 1 ∧ W.u₁ = 1 ∧ IsDistributionalNetSolution
      upperHalfPlane example1LeftFlux example1RightFlux W.eval ∧ W.IsDeltaShockWave (fun t ↦ 3 * t)
      ∧ ∀ t : ℝ, Tendsto (fun ε ↦ W.strength ε t) (𝓝[>] 0) (𝓝 (3 * t)) := by
  have hcd_l : ContDiff ℝ 1 example1LeftFlux :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).div
      (contDiff_const.add (contDiff_id.pow 2)) (fun _ ↦ by positivity)
  have hr_eq : example1RightFlux = -example1LeftFlux := by
    ext u; rw [Pi.neg_apply, example1RightFlux_def, example1LeftFlux_def]; ring
  have ⟨hsep, hover⟩ := sep_and_overcompressive_of_deriv_sign example1LeftFlux example1RightFlux
    hcd_l (by rw [hr_eq]; exact hcd_l.neg)
    (fun u hu ↦ by
      rw [(hasDerivAt_example1LeftFlux u).deriv]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity))
    (fun u hu ↦ by rw [(hasDerivAt_example1LeftFlux u).deriv]; positivity)
    (fun u hu ↦ by
      rw [hr_eq, ((hasDerivAt_example1LeftFlux u).neg).deriv]
      linarith [div_neg_of_neg_of_pos (by linarith : 2 * u < 0)
        (by positivity : 0 < (1 + u ^ 2) ^ 2)])
    (fun u hu ↦ by
      rw [hr_eq, ((hasDerivAt_example1LeftFlux u).neg).deriv]
      linarith [show 0 < 2 * u / (1 + u ^ 2) ^ 2 by positivity])
    (by rw [example1LeftFlux_def, example1RightFlux_def]; norm_num)
  have hdef : rhDeficit example1LeftFlux example1RightFlux 1 1 = 3 := by
    rw [rhDeficit_def, example1LeftFlux_def, example1RightFlux_def]; norm_num
  have hpg_l : HasPowerGrowthAtTop example1LeftFlux 0 := by
    refine hasPowerGrowthAtTop_iff.mpr ⟨2, by norm_num, ?_⟩
    have hinv : Tendsto (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ _ ↦ by positivity)
        (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ (hu : 0 < _) ↦
          inv_anti₀ hu (by nlinarith)) tendsto_inv_atTop_zero
    exact (by simpa using tendsto_const_nhds.sub hinv :
      Tendsto (fun u : ℝ ↦ 2 - (1 + u ^ 2)⁻¹) atTop (𝓝 2)).congr fun u ↦ by
        rw [Real.rpow_eq_pow, Real.rpow_zero, div_one, example1LeftFlux_def]
        field_simp [show 1 + u ^ 2 ≠ 0 by positivity]; ring
  have hpg_r : HasSignedPowerGrowthAtTop example1RightFlux (-1) 0 := by
    rw [hasSignedPowerGrowthAtTop_neg_one_iff, hr_eq, neg_neg]; exact hpg_l
  obtain ⟨W, hc, hu₀, hu₁, hsol, hdelta⟩ := exists_stationary_shadowWave_of_uniformSeparation 1 1
    hsep hpg_l hpg_r (Or.inr ⟨rfl, rfl, by norm_num⟩)
  rw [hdef] at hdelta
  refine ⟨hsep, hover, hdef, hpg_l, hpg_r, W, hc, hu₀, hu₁, hsol, hdelta, fun t ↦ ?_⟩
  have hstr := tendsto_strength_of_stationary_shadowWave_solution hc hsol t
  rwa [hu₀, hu₁, hdef] at hstr

/-- Irrational convex-type left flux $f_l(u) = \sqrt{u^2 + 1} + 1$. -/
def example2LeftFlux (u : ℝ) : ℝ := Real.sqrt (u ^ 2 + 1) + 1
/-- Unfolding identity for `example2LeftFlux`. -/
theorem example2LeftFlux_def (u : ℝ) : example2LeftFlux u = Real.sqrt (u ^ 2 + 1) + 1 := by rfl
/-- Irrational concave-type right flux $f_r(u) = 1 / \sqrt{u^2 + 1}$. -/
def example2RightFlux (u : ℝ) : ℝ := 1 / Real.sqrt (u ^ 2 + 1)
/-- Unfolding identity for `example2RightFlux`. -/
theorem example2RightFlux_def (u : ℝ) : example2RightFlux u = 1 / Real.sqrt (u ^ 2 + 1) := by rfl
private lemma hasDerivAt_sqrt_sq_add_one (u : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 1))
    (u / Real.sqrt (u ^ 2 + 1)) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).add_const (1 : ℝ)
  exact (hd.sqrt (by positivity)).congr_deriv
    (by field_simp [show Real.sqrt (u ^ 2 + 1) ≠ 0 by positivity])
private lemma tendsto_sqrt_sq_add_one_div_atTop : Tendsto (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1) / u)
    atTop (𝓝 1) := by
  have h_inv : Tendsto (fun u : ℝ ↦ 1 + (u ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
  have h_sqrt : Tendsto (fun u : ℝ ↦ Real.sqrt (1 + (u ^ 2)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h_inv
  refine h_sqrt.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun u (hu : 0 < u) ↦ ?_)
  dsimp only; have hdiv : 1 + (u ^ 2)⁻¹ = (u ^ 2 + 1) / u ^ 2 := by field_simp [hu.ne']
  rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq hu.le]
private lemma tendsto_sqrt_add_const_div (c : ℝ) : Tendsto (fun u : ℝ ↦ (Real.sqrt (u ^ 2 + 1) + c)
    / u ^ (1 : ℝ)) atTop (𝓝 1) :=
  (by simpa using tendsto_sqrt_sq_add_one_div_atTop.add (tendsto_inv_atTop_zero.const_mul c) :
    Tendsto (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1) / u + c * u⁻¹) atTop (𝓝 1)).congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ _ ↦ by
      dsimp only; rw [Real.rpow_one, add_div]; ring)

/-- Complete verification of the irrational sublinear-decay benchmark ($\nu_1 = 1$, $\nu_2 = -1$,
$\chi = 1$, $u_0 = u_1 = 1$, $\kappa = (2 + \sqrt{2}) / 2$), yielding a stationary delta shock. -/
theorem example2_deltaShockWave :
    IsUniformlySeparatedFluxPair example2LeftFlux example2RightFlux ∧ IsOvercompressive
      example2LeftFlux example2RightFlux 1 1 ∧ rhDeficit example2LeftFlux example2RightFlux 1 1 =
      (2 + Real.sqrt 2) / 2 ∧ HasPowerGrowthAtTop example2LeftFlux 1 ∧ HasSignedPowerGrowthAtTop
      example2RightFlux 1 (-1) ∧ ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = 1 ∧ W.u₁ = 1 ∧
      IsDistributionalNetSolution upperHalfPlane example2LeftFlux example2RightFlux W.eval ∧
      W.IsDeltaShockWave (fun t ↦ (2 + Real.sqrt 2) / 2 * t) ∧ ∀ t : ℝ, Tendsto (fun ε ↦ W.strength
      ε t) (𝓝[>] 0) (𝓝 ((2 + Real.sqrt 2) / 2 * t)) := by
  have hcd_sqrt : ContDiff ℝ 1 (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun _ ↦ by positivity)
  have hd_l : ∀ u : ℝ, deriv example2LeftFlux u = u / Real.sqrt (u ^ 2 + 1) := fun u ↦
    ((hasDerivAt_sqrt_sq_add_one u).add_const (1 : ℝ)).deriv
  have hd_r : ∀ u : ℝ, deriv example2RightFlux u =
      -u / (Real.sqrt (u ^ 2 + 1) * (u ^ 2 + 1)) := fun u ↦ by
    have hd := (hasDerivAt_sqrt_sq_add_one u).inv (by positivity : Real.sqrt (u ^ 2 + 1) ≠ 0)
    have hfun : example2RightFlux = (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 1))⁻¹ := by
      ext x; rw [Pi.inv_apply, example2RightFlux_def, one_div]
    rw [hfun, hd.deriv]
    field_simp [show Real.sqrt (u ^ 2 + 1) ≠ 0 by positivity, show u ^ 2 + 1 ≠ 0 by positivity]
    rw [Real.sq_sqrt (by positivity)]
  have ⟨hsep, hover⟩ := sep_and_overcompressive_of_deriv_sign example2LeftFlux example2RightFlux
    (hcd_sqrt.add contDiff_const) (contDiff_const.div hcd_sqrt (fun _ ↦ by positivity))
    (fun u hu ↦ by rw [hd_l]; exact div_neg_of_neg_of_pos hu (by positivity))
    (fun u hu ↦ by rw [hd_l]; positivity)
    (fun u hu ↦ by rw [hd_r]; exact div_pos (neg_pos.mpr hu) (by positivity))
    (fun u hu ↦ by rw [hd_r]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hu) (by positivity))
    (by rw [example2LeftFlux_def, example2RightFlux_def]; norm_num)
  have hdef : rhDeficit example2LeftFlux example2RightFlux 1 1 = (2 + Real.sqrt 2) / 2 := by
    rw [rhDeficit_def, example2LeftFlux_def, example2RightFlux_def]
    norm_num; field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hpg_l : HasPowerGrowthAtTop example2LeftFlux 1 := hasPowerGrowthAtTop_iff.mpr
    ⟨1, zero_lt_one, (tendsto_sqrt_add_const_div 1).congr
      fun u ↦ by rw [example2LeftFlux_def, Real.rpow_eq_pow]⟩
  have hpg_r : HasSignedPowerGrowthAtTop example2RightFlux 1 (-1) := by
    rw [hasSignedPowerGrowthAtTop_one_iff]; refine hasPowerGrowthAtTop_iff.mpr ⟨1, zero_lt_one, ?_⟩
    exact (by simpa using tendsto_sqrt_sq_add_one_div_atTop.inv₀ one_ne_zero :
      Tendsto (fun u : ℝ ↦ (Real.sqrt (u ^ 2 + 1) / u)⁻¹) atTop (𝓝 1)).congr'
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun u (hu : 0 < u) ↦ by
        dsimp only; rw [example2RightFlux_def, Real.rpow_eq_pow, Real.rpow_neg_one]
        field_simp [hu.ne', show Real.sqrt (u ^ 2 + 1) ≠ 0 by positivity])
  obtain ⟨W, hc, hu₀, hu₁, hsol, hdelta⟩ := exists_stationary_shadowWave_of_uniformSeparation 1 1
    hsep hpg_l hpg_r (Or.inl ⟨rfl, by norm_num⟩)
  rw [hdef] at hdelta
  refine ⟨hsep, hover, hdef, hpg_l, hpg_r, W, hc, hu₀, hu₁, hsol, hdelta, fun t ↦ ?_⟩
  have hstr := tendsto_strength_of_stationary_shadowWave_solution hc hsol t
  rwa [hu₀, hu₁, hdef] at hstr

/-- Smooth convex-type left flux $f_l(u) = \sqrt{u^2 + 1} + 2$ ($\nu_1 = 1$). -/
def singularWitnessLeftFlux (u : ℝ) : ℝ := Real.sqrt (u ^ 2 + 1) + 2
/-- Unfolding identity for `singularWitnessLeftFlux`. -/
theorem singularWitnessLeftFlux_def (u : ℝ) :
    singularWitnessLeftFlux u = Real.sqrt (u ^ 2 + 1) + 2 := by rfl
/-- Smooth concave-type right flux $f_r(u) = -(u^2 + 1)^{3/4}$ ($\nu_2 = 3/2$, $\chi = -1$). -/
def singularWitnessRightFlux (u : ℝ) : ℝ := -(u ^ 2 + 1) ^ (3 / 4 : ℝ)
/-- Unfolding identity for `singularWitnessRightFlux`. -/
theorem singularWitnessRightFlux_def (u : ℝ) :
    singularWitnessRightFlux u = -(u ^ 2 + 1) ^ (3 / 4 : ℝ) := by rfl

/-- Concrete overcompressive uniformly separated $C^1$ flux pair ($\nu_1 = 1$, $\nu_2 = 3/2$, $\chi
= -1$) admitting a genuine stationary singular shock wave PDE solution ($\alpha = 1$, $\beta =
2/3$). -/
theorem exists_concrete_singularShockWave_solution :
    IsUniformlySeparatedFluxPair singularWitnessLeftFlux singularWitnessRightFlux ∧
      IsOvercompressive singularWitnessLeftFlux singularWitnessRightFlux 1 1 ∧ HasPowerGrowthAtTop
      singularWitnessLeftFlux 1 ∧ HasSignedPowerGrowthAtTop singularWitnessRightFlux (-1) (3 / 2) ∧
      ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = 1 ∧ W.u₁ = 1 ∧ W.α = 1 ∧ W.β = 2 / 3 ∧
      IsDistributionalNetSolution upperHalfPlane singularWitnessLeftFlux singularWitnessRightFlux
      W.eval ∧ W.IsSingularShockWave ∧ W.HasDeltaLimit (fun t ↦ rhDeficit singularWitnessLeftFlux
      singularWitnessRightFlux 1 1 * t) := by
  have hcd_l : ContDiff ℝ 1 singularWitnessLeftFlux :=
    (((contDiff_id.pow 2).add contDiff_const).sqrt (fun _ ↦ by positivity)).add contDiff_const
  have hcd_r : ContDiff ℝ 1 singularWitnessRightFlux :=
    (((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne (fun _ ↦ by positivity)).neg
  have hd_l : ∀ u : ℝ, deriv singularWitnessLeftFlux u = u / Real.sqrt (u ^ 2 + 1) := fun u ↦
    ((hasDerivAt_sqrt_sq_add_one u).add_const (2 : ℝ)).deriv
  have hd_r : ∀ u : ℝ, deriv singularWitnessRightFlux u =
      -(3 / 2 : ℝ) * u * (u ^ 2 + 1) ^ (-1 / 4 : ℝ) := fun u ↦ by
    have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * u) u := by
      simpa using ((hasDerivAt_id u).pow 2).add_const (1 : ℝ)
    have hd := (hbase.rpow_const (p := (3 / 4 : ℝ)) (Or.inl (by positivity))).neg
    change HasDerivAt singularWitnessRightFlux _ u at hd
    rw [hd.deriv, show (3 / 4 - 1 : ℝ) = -1 / 4 by norm_num]; ring
  have ⟨hsep, hover⟩ := sep_and_overcompressive_of_deriv_sign singularWitnessLeftFlux
    singularWitnessRightFlux hcd_l hcd_r
    (fun u hu ↦ by rw [hd_l]; exact div_neg_of_neg_of_pos hu (by positivity))
    (fun u hu ↦ by rw [hd_l]; positivity)
    (fun u hu ↦ by
      rw [hd_r]; nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < u ^ 2 + 1) (-1 / 4 : ℝ)])
    (fun u hu ↦ by
      rw [hd_r]; nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < u ^ 2 + 1) (-1 / 4 : ℝ)])
    (by rw [singularWitnessLeftFlux_def, singularWitnessRightFlux_def]; norm_num)
  have hf_l : Tendsto (fun u : ℝ ↦ singularWitnessLeftFlux u / u ^ (1 : ℝ)) atTop (𝓝 1) :=
    (tendsto_sqrt_add_const_div 2).congr fun u ↦ by rw [singularWitnessLeftFlux_def]
  have hf_r : Tendsto (fun u : ℝ ↦ singularWitnessRightFlux u / (-1 * u ^ (3 / 2 : ℝ)))
      atTop (𝓝 1) := by
    have h_inv : Tendsto (fun u : ℝ ↦ 1 + (u ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
    have h_pow : Tendsto (fun u : ℝ ↦ (1 + (u ^ 2)⁻¹) ^ (3 / 4 : ℝ)) atTop (𝓝 1) := by
      simpa using h_inv.rpow_const (p := (3 / 4 : ℝ)) (Or.inl one_ne_zero)
    refine h_pow.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun u (hu : 0 < u) ↦ ?_)
    dsimp only; rw [singularWitnessRightFlux_def]
    have hu_pow : u ^ (3 / 2 : ℝ) = (u ^ 2) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]; norm_num
    rw [hu_pow, show -(u ^ 2 + 1) ^ (3 / 4 : ℝ) / (-1 * (u ^ 2) ^ (3 / 4 : ℝ)) =
      (u ^ 2 + 1) ^ (3 / 4 : ℝ) / (u ^ 2) ^ (3 / 4 : ℝ) by ring,
      ← Real.div_rpow (by positivity) (by positivity), add_div, div_self (pow_ne_zero 2 hu.ne'),
      one_div]
  obtain ⟨W, hc, hu₀, hu₁, hα, hβ, hsol, hsing, hdl, _, _⟩ :=
    exists_singularShockWave_of_left_lt_right hcd_r.continuous (hsep.rhDeficit_pos 1 1)
      zero_lt_one zero_lt_one hf_l hf_r le_rfl (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hβ
  exact ⟨hsep, hover,
    hasPowerGrowthAtTop_iff.mpr ⟨1, zero_lt_one, by simpa only [Real.rpow_eq_pow] using hf_l⟩,
    hasSignedPowerGrowthAtTop_iff.mpr ⟨1, zero_lt_one, by simpa only [Real.rpow_eq_pow] using hf_r⟩,
    W, hc, hu₀, hu₁, hα, hβ, hsol, hsing, hdl⟩

end Papers.arxiv_2105_14297
end
