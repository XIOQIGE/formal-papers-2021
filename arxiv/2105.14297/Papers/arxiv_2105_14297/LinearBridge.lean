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

public import Papers.arxiv_2105_14297.Overcompressive
public import Papers.arxiv_2105_14297.Rarefaction
public import Papers.arxiv_2105_14297.RoeGodunov

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Two-Flux Conservation Laws and Analytical-Numerical Delta-Shock Bridge

This module develops, under standard Lean axioms, the affine/linear two-flux conservation law
$f_l(u) = p_l u + q_l$, $f_r(u) = p_r u + q_r$ ($p_l \ge 0$, $p_r \le 0$) and the exact
cross-section bridge connecting the analytical rational delta-shock benchmark to the discrete
Godunov--Roe finite-volume method.

## Main declarations

* `Papers.arxiv_2105_14297.affineFlux`,
  `Papers.arxiv_2105_14297.deriv_affineFlux`,
  `Papers.arxiv_2105_14297.not_exists_classical_rh_connection_affine`,
  `Papers.arxiv_2105_14297.affine_twoFlux_centered_solution`,
  `Papers.arxiv_2105_14297.affine_twoFlux_deltaShockWave`,
  `Papers.arxiv_2105_14297.example23_linear_deltaShockWave`: affine two-flux conservation law,
  classical impossibility, centered signed solution, delta shock wave, and linear benchmark.
* `Papers.arxiv_2105_14297.augmentedTwoFlux_example1_eq_roeRationalFlux`,
  `Papers.arxiv_2105_14297.discreteSingularSurface_godunovIter_eq_example1_deficit`,
  `Papers.arxiv_2105_14297.tendsto_example1_strength_eq_discreteSingularSurface`: cross-section
  identification between the analytical rational delta shock and the discrete Godunov--Roe scheme.

## Source correspondence

Source file: `KrunicNedeljkovShadowWaves.tex` (`arXiv:2105.14297v1`):
* Section 2.3 (``, lines 765--825): Figure 4 (``), Equation (19)
  (``), and Example 2.3 (``).
* Cross-section bridge connecting Section 2.1 Example 2.1 (``) and Section 2.4
  (``).

## Formalization Notes

In `arXiv:2105.14297v1`, Section 2.3 (``, lines 784--804), for affine fluxes
$f_l(u) = p_l u + q_l$ and $f_r(u) = p_r u + q_r$ with $p_l \ge 0$ and $p_r \le 0$, the text cites
Case $\chi = 1$, $\nu_1 = \nu_2 \in [1, 2)$ of Table 1 (whereas $p_r < 0$ corresponds to
$\chi = -1$) and states Equation (19) (``) for arbitrary states $(u_0, u_1)$ as a
consequence of Theorem 2.1 (``). When $\kappa = p_l u_0 - p_r u_1 + q_l - q_r \le 0$,
no positive-amplitude `ShadowWaveNet` satisfying Definition 1.2 ($u_{0,\varepsilon},
u_{1,\varepsilon} > 0$) solves the PDE when $\kappa < 0$. Allowing signed $O(\varepsilon^{-1})$
intermediate states $u_0 + \xi_0 / \varepsilon$ and $u_1 + \xi_1 / \varepsilon$ yields Equation (19)
unconditionally for all $p_l \ge 0$, $p_r \le 0$, and $q_l, q_r, u_0, u_1 \in \mathbb{R}$
(`affine_twoFlux_centered_solution`), while for $p_l > 0$, $p_r < 0$, and $\kappa > 0$ a genuine
positive-amplitude stationary delta shock `ShadowWaveNet` is obtained
(`affine_twoFlux_deltaShockWave`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2105_14297

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
/-! ### 4. Affine and Linear Two-Flux Conservation Laws (Section 2.3) -/

/-- Affine flux function $f(u) = p u + q$. -/
def affineFlux (p q u : ℝ) : ℝ := p * u + q

/-- Unfolding identity for `affineFlux`. -/
theorem affineFlux_def (p q u : ℝ) : affineFlux p q u = p * u + q := rfl

/-- Derivative of `affineFlux p q` at any $u \in \mathbb{R}$. -/
@[simp, grind =]
theorem deriv_affineFlux (p q u : ℝ) : deriv (affineFlux p q) u = p := by
  have h : HasDerivAt (fun x : ℝ ↦ p * x + q) p u :=
    (((hasDerivAt_id u).const_mul p).add_const q).congr_deriv (mul_one p)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (affineFlux_def p q x).symm)).deriv

/-- Impossibility of a classical bounded Rankine--Hugoniot shock connection across $x = 0$ when
$p_l > 0$, $p_r < 0$, and $p_l u_l + q_l \neq p_r u_r + q_r$ (no state pair $(u_0, u_1)$ can solve
both the left/right classical admissibility relations and zero stationary flux jump). -/
theorem not_exists_classical_rh_connection_affine {pₗ qₗ pᵣ qᵣ uₗ uᵣ : ℝ}
    (hpₗ : 0 < pₗ) (hpᵣ : pᵣ < 0) (hne : affineFlux pₗ qₗ uₗ ≠ affineFlux pᵣ qᵣ uᵣ) :
    ¬ ∃ u₀ u₁ : ℝ,
      IsLeftShockAdmissible (affineFlux pₗ qₗ) uₗ u₀ ∧
      IsRightShockAdmissible (affineFlux pᵣ qᵣ) u₁ uᵣ ∧
      affineFlux pₗ qₗ u₀ = affineFlux pᵣ qᵣ u₁ := by
  rintro ⟨u₀, u₁, hadm_l, hadm_r, hflux⟩
  have hu₀ : u₀ = uₗ := by
    rcases isLeftShockAdmissible_iff.mp hadm_l with rfl | ⟨hne0, hle⟩
    · rfl
    · have hspeed : (affineFlux pₗ qₗ u₀ - affineFlux pₗ qₗ uₗ) / (u₀ - uₗ) = pₗ := by
        simp only [affineFlux_def]
        have hsub : u₀ - uₗ ≠ 0 := sub_ne_zero.mpr hne0
        field_simp [hsub]; ring
      linarith
  have hu₁ : u₁ = uᵣ := by
    rcases isRightShockAdmissible_iff.mp hadm_r with rfl | ⟨hne1, hge⟩
    · rfl
    · have hspeed : (affineFlux pᵣ qᵣ uᵣ - affineFlux pᵣ qᵣ u₁) / (uᵣ - u₁) = pᵣ := by
        simp only [affineFlux_def]
        have hsub : uᵣ - u₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
        field_simp [hsub]; ring
      linarith
  rw [hu₀, hu₁] at hflux
  exact hne hflux

/-- Signed-amplitude centered piecewise solution (Equation (19), ``) for the
affine two-flux conservation law with $f_l(u) = p_l u + q_l$, $f_r(u) = p_r u + q_r$,
$p_l \ge 0$, $p_r \le 0$, and arbitrary states $(u_0, u_1) \in \mathbb{R}^2$. Using signed
$O(\varepsilon^{-1})$ intermediate amplitudes $u_{0,\varepsilon} = u_0 + \xi_0 / \varepsilon$
and $u_{1,\varepsilon} = u_1 + \xi_1 / \varepsilon$, the distributional PDE and delta-shock limit
of strength $(p_l u_0 - p_r u_1 + q_l - q_r) t$ hold unconditionally whenever
$p_l \xi_0 + p_r \xi_1 = 0$ and $\xi_0 + \xi_1 = p_l u_0 - p_r u_1 + q_l - q_r$. -/
theorem affine_twoFlux_centered_solution (pₗ qₗ pᵣ qᵣ u₀ u₁ ξ₀ ξ₁ : ℝ)
    (hflux_bal : pₗ * ξ₀ + pᵣ * ξ₁ = 0)
    (hmass_bal : ξ₀ + ξ₁ = pₗ * u₀ - pᵣ * u₁ + qₗ - qᵣ) :
    let uNet : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
      shadowProfile 0 ε u₀ u₁ (u₀ + ξ₀ / ε) (u₁ + ξ₁ / ε) p
    IsDistributionalNetSolution upperHalfPlane (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) uNet ∧
      TendstoDist (fun ε ↦ Distribution.ofFun upperHalfPlane (uNet ε) volume ⊤)
        (Distribution.ofFun upperHalfPlane (fun p ↦ riemannInitial u₀ u₁ p.1) volume ⊤ +
          rayDirac upperHalfPlane 0
            (fun t ↦ rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁ * t)) := by
  intro uNet
  have hκ_eq : rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁ = ξ₀ + ξ₁ := by
    rw [rhDeficit_def, affineFlux_def, affineFlux_def]; linarith
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun ε : ℝ ↦ ε * (u₀ + ξ₀ / ε) + ε * (u₁ + ξ₁ / ε)) (𝓝[>] 0)
      (𝓝 (rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁)) := by
    rw [hκ_eq]
    have hlin : Tendsto (fun ε : ℝ ↦ ε * (u₀ + u₁) + (ξ₀ + ξ₁)) (𝓝[>] 0)
        (𝓝 (0 * (u₀ + u₁) + (ξ₀ + ξ₁))) := (hid.mul_const (u₀ + u₁)).add_const _
    rw [zero_mul, zero_add] at hlin
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']; ring
  have h₁' : Tendsto (fun ε : ℝ ↦ ε * ((u₀ + ξ₀ / ε) + (u₁ + ξ₁ / ε))) (𝓝[>] 0)
      (𝓝 (rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁)) :=
    h₁.congr fun ε ↦ (mul_add ε (u₀ + ξ₀ / ε) (u₁ + ξ₁ / ε)).symm
  have h₂ : Tendsto (fun ε : ℝ ↦
      ε * (affineFlux pₗ qₗ (u₀ + ξ₀ / ε) + affineFlux pᵣ qᵣ (u₁ + ξ₁ / ε)) -
        ε ^ 2 * ((u₀ + ξ₀ / ε) - (u₁ + ξ₁ / ε))) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun ε : ℝ ↦
        ε * (pₗ * u₀ + qₗ + pᵣ * u₁ + qᵣ) - ε ^ 2 * (u₀ - u₁) - ε * (ξ₀ - ξ₁))
        (𝓝[>] 0) (𝓝 (0 * (pₗ * u₀ + qₗ + pᵣ * u₁ + qᵣ) - 0 ^ 2 * (u₀ - u₁) - 0 * (ξ₀ - ξ₁))) :=
      ((hid.mul_const _).sub ((hid.pow 2).mul_const _)).sub (hid.mul_const _)
    simp only [zero_mul, zero_pow two_ne_zero, sub_zero] at hlin
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [affineFlux_def]
    have h0 : ε * (pₗ * (u₀ + ξ₀ / ε) + qₗ + (pᵣ * (u₁ + ξ₁ / ε) + qᵣ)) -
        ε ^ 2 * (u₀ + ξ₀ / ε - (u₁ + ξ₁ / ε)) =
        (pₗ * ξ₀ + pᵣ * ξ₁) + (ε * (pₗ * u₀ + qₗ + pᵣ * u₁ + qᵣ) -
          ε ^ 2 * (u₀ - u₁) - ε * (ξ₀ - ξ₁)) := by
      field_simp [hε.ne']; ring
    rw [h0, hflux_bal, zero_add]
  have h₃ : Tendsto (fun ε : ℝ ↦
      ε ^ 2 * (affineFlux pₗ qₗ (u₀ + ξ₀ / ε) - affineFlux pᵣ qᵣ (u₁ + ξ₁ / ε)))
      (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun ε : ℝ ↦
        ε ^ 2 * (pₗ * u₀ + qₗ - (pᵣ * u₁ + qᵣ)) + ε * (pₗ * ξ₀ - pᵣ * ξ₁))
        (𝓝[>] 0) (𝓝 (0 ^ 2 * (pₗ * u₀ + qₗ - (pᵣ * u₁ + qᵣ)) + 0 * (pₗ * ξ₀ - pᵣ * ξ₁))) :=
      ((hid.pow 2).mul_const _).add (hid.mul_const _)
    simp only [zero_mul, zero_pow two_ne_zero, add_zero] at hlin
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [affineFlux_def]
    field_simp [hε.ne']; ring
  have h₄ : Tendsto (fun ε : ℝ ↦ ε ^ 2 * (|u₀ + ξ₀ / ε| + |u₁ + ξ₁ / ε|)) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun ε : ℝ ↦ ε ^ 2 * (|u₀| + |u₁|) + ε * (|ξ₀| + |ξ₁|))
        (𝓝[>] 0) (𝓝 (0 ^ 2 * (|u₀| + |u₁|) + 0 * (|ξ₀| + |ξ₁|))) :=
      ((hid.pow 2).mul_const _).add (hid.mul_const _)
    simp only [zero_mul, zero_pow two_ne_zero, add_zero] at hlin
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle₀ : |u₀ + ξ₀ / ε| ≤ |u₀| + |ξ₀| / ε :=
      (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hε])
    have hle₁ : |u₁ + ξ₁ / ε| ≤ |u₁| + |ξ₁| / ε :=
      (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hε])
    calc ε ^ 2 * (|u₀ + ξ₀ / ε| + |u₁ + ξ₁ / ε|)
        ≤ ε ^ 2 * ((|u₀| + |ξ₀| / ε) + (|u₁| + |ξ₁| / ε)) :=
          mul_le_mul_of_nonneg_left (add_le_add hle₀ hle₁) (sq_nonneg ε)
      _ = ε ^ 2 * (|u₀| + |u₁|) + ε * (|ξ₀| + |ξ₁|) := by field_simp [hε.ne']; ring
  refine ⟨isDistributionalNetSolution_shadowProfile_of_limits h₁' h₂ h₃ h₄, ?_⟩
  intro φ
  set w : ℝ → ℝ → ℝ := fun ε ζ ↦ shadowProfile 0 ε u₀ u₁ (u₀ + ξ₀ / ε) (u₁ + ξ₁ / ε) (ζ, 1)
  have hw_meas : ∀ ε : ℝ, Measurable (w ε) := fun ε ↦
    (measurable_shadowProfile 0 ε u₀ u₁ (u₀ + ξ₀ / ε) (u₁ + ξ₁ / ε)).comp
      (measurable_id.prodMk measurable_const)
  have hw_int : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn (w ε) (Set.Ioc (-ε) ε) :=
    Filter.Eventually.of_forall fun ε ↦
      (integrableOn_const (C := max (max |u₀| |u₀ + ξ₀ / ε|) (max |u₁ + ξ₁ / ε| |u₁|))
        (by simp [Real.volume_Ioc])).mono' (hw_meas ε).aestronglyMeasurable
        (ae_of_all _ fun ζ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_shadowProfile_le 0 ε u₀ u₁ (u₀ + ξ₀ / ε) (u₁ + ξ₁ / ε) (ζ, 1))
  have hw_int_eq : (fun ε : ℝ ↦ ∫ ζ in Set.Ioc (-ε) ε, w ε ζ) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ε * (u₀ + ξ₀ / ε) + ε * (u₁ + ξ₁ / ε) := by
    filter_upwards [self_mem_nhdsWithin, hw_int] with ε (hε : 0 < ε) hint_w
    have hsplit_ioc : Set.Ioc (-ε) 0 ∪ Set.Ioc 0 ε = Set.Ioc (-ε) ε :=
      Ioc_union_Ioc_eq_Ioc (by linarith) hε.le
    rw [← hsplit_ioc, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (IntegrableOn.mono_set hint_w (Ioc_subset_Ioc_right hε.le))
      (IntegrableOn.mono_set hint_w (Ioc_subset_Ioc_left (by linarith)))]
    have hL : ∫ ζ in Set.Ioc (-ε) 0, w ε ζ = ε * (u₀ + ξ₀ / ε) := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have h_eq : ∫ ζ in Set.Ioo (-ε) 0, w ε ζ = ∫ _ in Set.Ioo (-ε) 0, u₀ + ξ₀ / ε :=
        setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦
          shadowProfile_of_mem_midLeft (by linarith [hζ.1]) (by linarith [hζ.2])
      rw [h_eq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_neg_eq_add,
        zero_add, ENNReal.toReal_ofReal hε.le]
    have hR : ∫ ζ in Set.Ioc 0 ε, w ε ζ = ε * (u₁ + ξ₁ / ε) := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have h_eq : ∫ ζ in Set.Ioo 0 ε, w ε ζ = ∫ _ in Set.Ioo 0 ε, u₁ + ξ₁ / ε :=
        setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦
          shadowProfile_of_mem_midRight (by linarith [hζ.1]) (by linarith [hζ.2])
      rw [h_eq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hε.le]
    rw [hL, hR]
  have hw_l1_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ ζ in Set.Ioc (-ε) ε, |w ε ζ| ≤ ε * (|u₀| + |u₁|) + (|ξ₀| + |ξ₁|) := by
    filter_upwards [self_mem_nhdsWithin, hw_int] with ε (hε : 0 < ε) hint_w
    have hsplit_ioc : Set.Ioc (-ε) 0 ∪ Set.Ioc 0 ε = Set.Ioc (-ε) ε :=
      Ioc_union_Ioc_eq_Ioc (by linarith) hε.le
    rw [← hsplit_ioc, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (IntegrableOn.mono_set hint_w.abs (Ioc_subset_Ioc_right hε.le))
      (IntegrableOn.mono_set hint_w.abs (Ioc_subset_Ioc_left (by linarith)))]
    have hL : ∫ ζ in Set.Ioc (-ε) 0, |w ε ζ| ≤ ε * |u₀| + |ξ₀| := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have h_eq : ∫ ζ in Set.Ioo (-ε) 0, |w ε ζ| = ∫ _ in Set.Ioo (-ε) 0, |u₀ + ξ₀ / ε| :=
        setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦ by
          rw [show w ε ζ = u₀ + ξ₀ / ε from shadowProfile_of_mem_midLeft
            (by linarith [hζ.1]) (by linarith [hζ.2])]
      rw [h_eq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_neg_eq_add,
        zero_add, ENNReal.toReal_ofReal hε.le]
      calc ε * |u₀ + ξ₀ / ε| ≤ ε * (|u₀| + |ξ₀| / ε) :=
            mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hε])) hε.le
        _ = ε * |u₀| + |ξ₀| := by field_simp [hε.ne']
    have hR : ∫ ζ in Set.Ioc 0 ε, |w ε ζ| ≤ ε * |u₁| + |ξ₁| := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have h_eq : ∫ ζ in Set.Ioo 0 ε, |w ε ζ| = ∫ _ in Set.Ioo 0 ε, |u₁ + ξ₁ / ε| :=
        setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦ by
          rw [show w ε ζ = u₁ + ξ₁ / ε from shadowProfile_of_mem_midRight
            (by linarith [hζ.1]) (by linarith [hζ.2])]
      rw [h_eq, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hε.le]
      calc ε * |u₁ + ξ₁ / ε| ≤ ε * (|u₁| + |ξ₁| / ε) :=
            mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hε])) hε.le
        _ = ε * |u₁| + |ξ₁| := by field_simp [hε.ne']
    linarith
  have hL1_bnd : ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∫ ζ in Set.Ioc (-ε) ε, |w ε ζ| ≤ C := by
    refine ⟨(|u₀| + |u₁|) + (|ξ₀| + |ξ₁|) + 1, ?_⟩
    filter_upwards [hw_l1_eq, Ioo_mem_nhdsGT (zero_lt_one)] with ε hle ⟨hε0, hε1⟩
    nlinarith [abs_nonneg u₀, abs_nonneg u₁, abs_nonneg ξ₀, abs_nonneg ξ₁]
  have hlim_neg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.neg
  have hmain := ConservationLaw.tendsto_spacetime_selfSimilar_delta_testFunction
    (l := 𝓝[>] (0 : ℝ)) (w := w) (α := fun ε ↦ -ε) (β := fun ε ↦ ε)
    (aₗ := u₀) (aᵣ := u₁) (σ := 0) (W := rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁)
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); linarith) hlim_neg hid
    (by
      filter_upwards [self_mem_nhdsWithin] with ε _ ζ hζ
      exact shadowProfile_of_lt_left (by linarith))
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) ζ hζ
      exact shadowProfile_of_ge_right hε.le zero_le_one (by linarith))
    hw_int hL1_bnd (h₁.congr' hw_int_eq.symm) φ
  have hk_cont : Continuous
      (fun t : ℝ ↦ rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁ * t) :=
    continuous_const.mul continuous_id'
  have hrhs : (Distribution.ofFun upperHalfPlane (fun p ↦ riemannInitial u₀ u₁ p.1) volume ⊤ +
      rayDirac upperHalfPlane 0
        (fun t ↦ rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁ * t)) φ =
      (∫ t in Set.Ioi (0 : ℝ),
          ∫ x : ℝ, ConservationLaw.heavisideStep u₀ u₁ (x - 0 * t) * φ (x, t)) +
        ∫ t in Set.Ioi (0 : ℝ),
          rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁ * t * φ (0 * t, t) := by
    rw [add_apply, ofFun_upperHalfPlane_apply_iterated
        (locallyIntegrableOn_riemannInitial_fst upperHalfPlane u₀ u₁) φ,
      rayDirac_upperHalfPlane_apply hk_cont φ]
    simp [riemannInitial_def]
  rw [hrhs]
  refine hmain.congr' ?_
  filter_upwards with ε
  rw [ofFun_upperHalfPlane_apply_iterated
    (locallyIntegrableOn_shadowProfile upperHalfPlane 0 ε u₀ u₁ (u₀ + ξ₀ / ε) (u₁ + ξ₁ / ε)) φ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
    integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [w]; rw [shadowProfile_scale ht]

/-- Exact positive-amplitude `ShadowWaveNet` solution for affine fluxes $f_l(u) = p_l u + q_l$,
$f_r(u) = p_r u + q_r$ with $p_l > 0$, $p_r < 0$, and positive Rankine--Hugoniot deficit
$\kappa = p_l u_0 - p_r u_1 + q_l - q_r > 0$. The unique scaling exponents are $\alpha = \beta = 1$,
with $\xi_0 = -\kappa p_r / (p_l - p_r) > 0$ and $\xi_1 = \kappa p_l / (p_l - p_r) > 0$. -/
theorem affine_twoFlux_deltaShockWave {pₗ qₗ pᵣ qᵣ u₀ u₁ : ℝ}
    (hpₗ : 0 < pₗ) (hpᵣ : pᵣ < 0)
    (hκ : 0 < rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁) :
    let κ := rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁
    let ξ₀ := -κ * pᵣ / (pₗ - pᵣ)
    let ξ₁ := κ * pₗ / (pₗ - pᵣ)
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧
      W.α = 1 ∧ W.β = 1 ∧
      W.u₀ε = (fun ε ↦ u₀ + ξ₀ / ε) ∧ W.u₁ε = (fun ε ↦ u₁ + ξ₁ / ε) ∧
      IsDistributionalNetSolution upperHalfPlane (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) W.eval ∧
      W.IsDeltaShockWave (fun t ↦ κ * t) := by
  set κ := rhDeficit (affineFlux pₗ qₗ) (affineFlux pᵣ qᵣ) u₀ u₁
  set ξ₀ := -κ * pᵣ / (pₗ - pᵣ)
  set ξ₁ := κ * pₗ / (pₗ - pᵣ)
  have hden : 0 < pₗ - pᵣ := sub_pos.mpr (hpᵣ.trans hpₗ)
  have hξ₀_pos : 0 < ξ₀ := div_pos (by nlinarith) hden
  have hξ₁_pos : 0 < ξ₁ := div_pos (mul_pos hκ hpₗ) hden
  have hs₀ : HasFilterPowerScale (fun ε ↦ u₀ + ξ₀ / ε) 1 := by
    have heq : (fun ε : ℝ ↦ u₀ + ξ₀ / ε) = fun ε ↦ u₀ + ξ₀ * Real.rpow ε (-1) := by
      ext ε; simp only [Real.rpow_eq_pow, Real.rpow_neg_one, div_eq_mul_inv]
    rw [heq]; exact hasFilterPowerScale_add_const_mul_rpow u₀ hξ₀_pos zero_lt_one
  have hs₁ : HasFilterPowerScale (fun ε ↦ u₁ + ξ₁ / ε) 1 := by
    have heq : (fun ε : ℝ ↦ u₁ + ξ₁ / ε) = fun ε ↦ u₁ + ξ₁ * Real.rpow ε (-1) := by
      ext ε; simp only [Real.rpow_eq_pow, Real.rpow_neg_one, div_eq_mul_inv]
    rw [heq]; exact hasFilterPowerScale_add_const_mul_rpow u₁ hξ₁_pos zero_lt_one
  let W : ShadowWaveNet :=
    ⟨0, u₀, u₁, fun ε ↦ u₀ + ξ₀ / ε, fun ε ↦ u₁ + ξ₁ / ε, 1, 1, zero_le_one, zero_le_one,
      hs₀, hs₁⟩
  have hflux_bal : pₗ * ξ₀ + pᵣ * ξ₁ = 0 := by
    dsimp [ξ₀, ξ₁]; field_simp [hden.ne']; ring
  have hmass_bal : ξ₀ + ξ₁ = pₗ * u₀ - pᵣ * u₁ + qₗ - qᵣ := by
    have hκ_def : κ = pₗ * u₀ + qₗ - (pᵣ * u₁ + qᵣ) := by
      dsimp [κ]; rw [rhDeficit_def, affineFlux_def, affineFlux_def]
    dsimp [ξ₀, ξ₁]; rw [hκ_def]; field_simp [hden.ne']; ring
  obtain ⟨hsol, hdl⟩ := affine_twoFlux_centered_solution pₗ qₗ pᵣ qᵣ u₀ u₁ ξ₀ ξ₁ hflux_bal hmass_bal
  have heval_eq : W.eval = fun ε p ↦ shadowProfile 0 ε u₀ u₁ (u₀ + ξ₀ / ε) (u₁ + ξ₁ / ε) p := by
    funext ε p; simp [W, ShadowWaveNet.eval_def]
  refine ⟨W, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rwa [heval_eq]
  · rw [ShadowWaveNet.isDeltaShockWave_iff_not_minor]
    refine ⟨?_, by simp [W, isMinorExponent_iff], by simp [W, isMinorExponent_iff]⟩
    rw [ShadowWaveNet.hasDeltaLimit_def, heval_eq]
    exact hdl

/-- Example 2.3 (``): concrete linear two-flux system $f_l(u) = u$,
$f_r(u) = -u$ with initial data $(u_0, u_1) = (1, 1)$. The exact Rankine--Hugoniot deficit is
$\kappa = f_l(1) - f_r(1) = 2$, and the stationary delta shock wave $SDW^0(1, 1)$ has
intermediate states $u_{0,\varepsilon} = 1 + 1/\varepsilon$ and
$u_{1,\varepsilon} = 1 + 1/\varepsilon$ ($\alpha = \beta = 1$, $\xi_0 = \xi_1 = 1$) and strength
$\kappa t = 2 t$. -/
theorem example23_linear_deltaShockWave :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = 1 ∧ W.u₁ = 1 ∧ W.α = 1 ∧ W.β = 1 ∧
      W.u₀ε = (fun ε ↦ 1 + 1 / ε) ∧ W.u₁ε = (fun ε ↦ 1 + 1 / ε) ∧
      IsDistributionalNetSolution upperHalfPlane (affineFlux 1 0) (affineFlux (-1) 0) W.eval ∧
      W.IsDeltaShockWave (fun t ↦ 2 * t) := by
  have hκ : 0 < rhDeficit (affineFlux 1 0) (affineFlux (-1) 0) 1 1 := by
    norm_num [rhDeficit_def, affineFlux_def]
  have hmain := affine_twoFlux_deltaShockWave (pₗ := 1) (qₗ := 0) (pᵣ := -1) (qᵣ := 0)
    (u₀ := 1) (u₁ := 1) (by norm_num) (by norm_num) hκ
  dsimp only at hmain
  have hκ_eq : rhDeficit (affineFlux 1 0) (affineFlux (-1) 0) 1 1 = 2 := by
    norm_num [rhDeficit_def, affineFlux_def]
  have h0 : (fun ε : ℝ ↦ 1 + -rhDeficit (affineFlux 1 0) (affineFlux (-1) 0) 1 1 * (-1) /
      (1 - -1) / ε) = fun ε ↦ 1 + 1 / ε := by
    funext ε; rw [hκ_eq]; norm_num
  have h1 : (fun ε : ℝ ↦ 1 + rhDeficit (affineFlux 1 0) (affineFlux (-1) 0) 1 1 * 1 /
      (1 - -1) / ε) = fun ε ↦ 1 + 1 / ε := by
    funext ε; rw [hκ_eq]; norm_num
  rw [h0, h1, hκ_eq] at hmain
  exact hmain

/-! ### 5. Cross-Section Bridge: Rational Analytical Benchmark and Godunov--Roe Numerics -/

/-- Exact pointwise flux identification: `augmentedTwoFlux example1LeftFlux example1RightFlux`
coincides with the Roe numerical flux `roeRationalFlux` on every state pair $(u, h)$. -/
theorem augmentedTwoFlux_example1_eq_roeRationalFlux :
    augmentedTwoFlux example1LeftFlux example1RightFlux = roeRationalFlux := by
  ext v i
  fin_cases i <;>
    simp [roeRationalFlux_def, example1LeftFlux_def, example1RightFlux_def]

/-- Exact equality between the analytical Rankine--Hugoniot deficit of Example 2.1 (`κ = 3`) and
the discrete Godunov--Roe `discreteSingularSurface` area on $[-M, M]$ for every $n \in \mathbb{N}$,
$\Delta t \ge 0$, $\Delta x > 0$, and $M \in \mathbb{N}$. -/
theorem discreteSingularSurface_godunovIter_eq_example1_deficit {dt dx : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (n M : ℕ) :
    discreteSingularSurface (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n)
      1 dx (-(M : ℤ)) (M : ℤ) =
      rhDeficit example1LeftFlux example1RightFlux 1 1 * ((n : ℝ) * dt) := by
  have hκ : rhDeficit example1LeftFlux example1RightFlux 1 1 = 3 := by
    norm_num [rhDeficit_def, example1LeftFlux_def, example1RightFlux_def]
  rw [hκ, discreteSingularSurface_godunovIter_Icc hdt hdx n (by omega) (by omega)]

/-- Exact analytical-numerical bridge at fixed physical time $t_n = n \Delta t$: the continuous
stationary shadow wave strength $W.\mathrm{strength}\,\varepsilon\,t_n$ of Example 2.1 converges as
$\varepsilon \to 0^+$ to the exact mesh-independent discrete Godunov--Roe `discreteSingularSurface`
sum $\sum_{j=-M}^M (u_j^n - 1)\,\Delta x = 3 n \Delta t$. -/
theorem tendsto_example1_strength_eq_discreteSingularSurface {dt dx : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (n M : ℕ) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = 1 ∧ W.u₁ = 1 ∧
      IsDistributionalNetSolution upperHalfPlane example1LeftFlux example1RightFlux W.eval ∧
      W.IsDeltaShockWave (fun t ↦ rhDeficit example1LeftFlux example1RightFlux 1 1 * t) ∧
      Tendsto (fun ε : ℝ ↦ W.strength ε ((n : ℝ) * dt)) (𝓝[>] 0)
        (𝓝 (discreteSingularSurface
          (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n)
          1 dx (-(M : ℤ)) (M : ℤ))) := by
  obtain ⟨_, _, hdef, _, _, W, hc, hu₀, hu₁, hsol, hdelta, hstr⟩ := example1_deltaShockWave
  refine ⟨W, hc, hu₀, hu₁, hsol, by simpa [hdef] using hdelta, ?_⟩
  rw [discreteSingularSurface_godunovIter_eq_example1_deficit hdt hdx n M, hdef]
  exact hstr ((n : ℝ) * dt)

end Papers.arxiv_2105_14297

end
