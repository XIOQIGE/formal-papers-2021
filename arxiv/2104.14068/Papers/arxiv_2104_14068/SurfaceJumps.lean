module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.SpectralTheorems

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Continuous-Density Unit-Sphere Layer Continuity and Double-Layer Jumps

Establishes radial unit-sphere singular-kernel estimates, a dominated-convergence limit lemma for
vanishing-at-`u` continuous densities, continuity of `unitSL` across `S²`, and the exterior/interior
double-layer jump formulas `DL⁺_λ` and `DL⁻_λ` on `S²` for `0 ≤ lam`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ContDiff Pointwise Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Constant-Density (`n = 0`) Unit-Sphere Layer Values -/

section ConstantDensity

private def oneHarmonic : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 0 :=
  ⟨MvPolynomial.sphereEval (1 : MvPolynomial (Fin 3) ℝ),
    MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule (by
      rw [MvPolynomial.harmonicSubmodule_eq_of_le_one (by decide : 0 ≤ 1)]
      exact MvPolynomial.isHomogeneous_one (Fin 3) ℝ)⟩

private lemma oneHarmonic_apply (y : S²) : (oneHarmonic : C(S², ℝ)) y = 1 := by
  simp [oneHarmonic]

/-- Evaluation of `unitSL` on a constant density off the unit sphere (`r ≠ 1`). -/
theorem unitSL_const_eq (lam c : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1)
    (u : S²) : unitSL lam (fun _ ↦ c) (r • (u : ℝ³)) = c * slRad 0 lam r := by
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 0 := c • oneHarmonic
  have hY : ∀ y : S², (fun _ : ℝ³ ↦ c) (y : ℝ³) = (Y : C(S², ℝ)) y := fun y ↦ by
    change c = c * (oneHarmonic : C(S², ℝ)) y
    rw [oneHarmonic_apply, mul_one]
  rw [unitSL_sphericalHarmonic_eq 0 Y lam hr hr1 hY u]
  change slRad 0 lam r * (c * (oneHarmonic : C(S², ℝ)) u) = c * slRad 0 lam r
  rw [oneHarmonic_apply, mul_one, mul_comm]

/-- Evaluation of `unitSL` on a constant density at `r = 1`. -/
theorem unitSL_const_one_eq (lam c : ℝ) (hlam : 0 ≤ lam) (u : S²) :
    unitSL lam (fun _ ↦ c) (u : ℝ³) = c * slRad 0 lam 1 := by
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 0 := c • oneHarmonic
  have hY : ∀ y : S², (fun _ : ℝ³ ↦ c) (y : ℝ³) = (Y : C(S², ℝ)) y := fun y ↦ by
    change c = c * (oneHarmonic : C(S², ℝ)) y
    rw [oneHarmonic_apply, mul_one]
  rw [unitSL_sphericalHarmonic_eq_one 0 Y hlam hY u]
  change slRad 0 lam 1 * (c * (oneHarmonic : C(S², ℝ)) u) = c * slRad 0 lam 1
  rw [oneHarmonic_apply, mul_one, mul_comm]

/-- Evaluation of `unitDL` on a constant density off the unit sphere (`r ≠ 1`). -/
theorem unitDL_const_eq (lam c : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1)
    (u : S²) : unitDL lam (fun _ ↦ c) (r • (u : ℝ³)) = c * dlRad 0 lam r := by
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 0 := c • oneHarmonic
  have hY : ∀ y : S², (fun _ : ℝ³ ↦ c) (y : ℝ³) = (Y : C(S², ℝ)) y := fun y ↦ by
    change c = c * (oneHarmonic : C(S², ℝ)) y
    rw [oneHarmonic_apply, mul_one]
  rw [unitDL_sphericalHarmonic_eq 0 Y lam hr hr1 hY u]
  change dlRad 0 lam r * (c * (oneHarmonic : C(S², ℝ)) u) = c * dlRad 0 lam r
  rw [oneHarmonic_apply, mul_one, mul_comm]

/-- Evaluation of `unitDL` on a constant density at `r = 1`. -/
theorem unitDL_const_one_eq (lam c : ℝ) (hlam : 0 ≤ lam) (u : S²) :
    unitDL lam (fun _ ↦ c) (u : ℝ³) = c * dlRad 0 lam 1 := by
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 0 := c • oneHarmonic
  have hY : ∀ y : S², (fun _ : ℝ³ ↦ c) (y : ℝ³) = (Y : C(S², ℝ)) y := fun y ↦ by
    change c = c * (oneHarmonic : C(S², ℝ)) y
    rw [oneHarmonic_apply, mul_one]
  rw [unitDL_sphericalHarmonic_eq_one 0 Y hlam hY u]
  change dlRad 0 lam 1 * (c * (oneHarmonic : C(S², ℝ)) u) = c * dlRad 0 lam 1
  rw [oneHarmonic_apply, mul_one, mul_comm]

end ConstantDensity

/-! ### Unit-Sphere Singular Kernel Bounds and Dominated-Convergence Limit -/

section UnitSphereBounds

/-- Any singleton `{u}` on `S²` has `toSphere`-measure zero. -/
theorem ae_ne_toSphere (u : S²) :
    ∀ᵐ y ∂(volume : Measure ℝ³).toSphere, y ≠ u := by
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' ({u} : Set S²)) ⊆
      (Submodule.span ℝ {(u : ℝ³)} : Set ℝ³) := by
    rintro x ⟨a, _, y, hy, rfl⟩
    simp only [Set.mem_image, Set.mem_singleton_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hw]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
  have hne_top : Submodule.span ℝ {(u : ℝ³)} ≠ ⊤ := by
    intro htop
    have hfr := congrArg (fun S : Submodule ℝ ℝ³ ↦ Module.finrank ℝ S) htop
    have hne0 : (u : ℝ³) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_eq_of_mem_sphere u]; exact one_ne_zero
    have hle := finrank_span_singleton (K := ℝ) hne0
    have h3 : Module.finrank ℝ ℝ³ = 3 := finrank_euclideanSpace_fin
    simp only [finrank_top] at hfr
    linarith
  have hvol0 : (volume : Measure ℝ³) (Submodule.span ℝ {(u : ℝ³)} : Set ℝ³) = 0 :=
    Measure.addHaar_submodule volume _ hne_top
  have hsph0 : (volume : Measure ℝ³).toSphere ({u} : Set S²) = 0 := by
    rw [Measure.toSphere_apply' (volume : Measure ℝ³) (measurableSet_singleton u)]
    have hm := measure_mono_null hsub hvol0
    rw [hm, mul_zero]
  rw [ae_iff]
  simpa [Set.compl_def, Set.mem_singleton_iff] using hsph0

/-- Squared distance identity `‖r • u - y‖² = (r - 1)² + r ‖u - y‖²` on `S²`. -/
theorem norm_smul_sub_unit_sq (r : ℝ) (u y : S²) :
    ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 = (r - 1) ^ 2 + r * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y, real_inner_smul_left]
  ring

/-- Uniform comparability `‖u - y‖ ≤ √2 ‖r • u - y‖` for `1 / 2 ≤ r` on `S²`. -/
theorem norm_unit_sub_le_sqrt_two_mul_smul_sub {r : ℝ} (hr : 1 / 2 ≤ r) (u y : S²) :
    ‖(u : ℝ³) - (y : ℝ³)‖ ≤ Real.sqrt 2 * ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
  have hsq : ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 ≤ 2 * ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
    rw [norm_smul_sub_unit_sq]
    nlinarith [sq_nonneg (r - 1), sq_nonneg ‖(u : ℝ³) - (y : ℝ³)‖]
  calc ‖(u : ℝ³) - (y : ℝ³)‖ = Real.sqrt (‖(u : ℝ³) - (y : ℝ³)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-- Positivity of `‖r • u - y‖` for `0 < r` and `y ≠ u` on `S²`. -/
theorem norm_smul_sub_pos_of_ne {r : ℝ} (hr : 0 < r) {u y : S²} (huy : y ≠ u) :
    0 < ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
  have hd1 : 0 < ‖(u : ℝ³) - (y : ℝ³)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ huy (Subtype.ext h.symm)))
  have hsq : 0 < ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
    rw [norm_smul_sub_unit_sq]; nlinarith [sq_nonneg (r - 1), sq_pos_of_pos hd1]
  exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
    rw [← h, zero_pow two_ne_zero] at hsq
    exact lt_irrefl (0 : ℝ) hsq

/-- Inverse distance bound `‖r • u - y‖⁻¹ ≤ √2 ‖u - y‖⁻¹` for `1 / 2 ≤ r` and `y ≠ u`. -/
theorem inv_norm_smul_sub_le_of_ne {r : ℝ} (hr : 1 / 2 ≤ r) {u y : S²} (huy : y ≠ u) :
    ‖r • (u : ℝ³) - (y : ℝ³)‖⁻¹ ≤ Real.sqrt 2 * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ := by
  have hd1 : 0 < ‖(u : ℝ³) - (y : ℝ³)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ huy (Subtype.ext h.symm)))
  calc ‖r • (u : ℝ³) - (y : ℝ³)‖⁻¹
      ≤ (‖(u : ℝ³) - (y : ℝ³)‖ / Real.sqrt 2)⁻¹ := by
        refine inv_anti₀ (div_pos hd1 (by positivity)) ?_
        rw [div_le_iff₀ (by positivity), mul_comm]
        exact norm_unit_sub_le_sqrt_two_mul_smul_sub hr u y
    _ = Real.sqrt 2 * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ := by rw [inv_div]; ring

/-- Quadratic bound `|r - 1| / ‖r • u - y‖² ≤ ‖u - y‖⁻¹` for `1 / 2 ≤ r` and `y ≠ u`. -/
theorem abs_r_sub_one_div_sq_le_of_ne {r : ℝ} (hr : 1 / 2 ≤ r) {u y : S²} (huy : y ≠ u) :
    |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 ≤ ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ := by
  have hd1 : 0 < ‖(u : ℝ³) - (y : ℝ³)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ huy (Subtype.ext h.symm)))
  have hdr_sq : 0 < ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 :=
    sq_pos_of_pos (norm_smul_sub_pos_of_ne (by linarith) huy)
  have ham : Real.sqrt 2 * (|r - 1| * ‖(u : ℝ³) - (y : ℝ³)‖) ≤
      ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
    have hsq : 0 ≤ (|r - 1| - Real.sqrt r * ‖(u : ℝ³) - (y : ℝ³)‖) ^ 2 := sq_nonneg _
    have h2 : 2 * (|r - 1| * (Real.sqrt r * ‖(u : ℝ³) - (y : ℝ³)‖)) ≤
        (r - 1) ^ 2 + r * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
      have hsq_eq : (Real.sqrt r * ‖(u : ℝ³) - (y : ℝ³)‖) ^ 2 =
          r * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [sq_abs (r - 1)]
    have hsr : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt r := Real.sqrt_le_sqrt hr
    have h2r : Real.sqrt 2 ≤ 2 * Real.sqrt r := by
      rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsr
      linarith
    rw [norm_smul_sub_unit_sq]
    calc Real.sqrt 2 * (|r - 1| * ‖(u : ℝ³) - (y : ℝ³)‖)
        ≤ (2 * Real.sqrt r) * (|r - 1| * ‖(u : ℝ³) - (y : ℝ³)‖) := by gcongr
      _ = 2 * (|r - 1| * (Real.sqrt r * ‖(u : ℝ³) - (y : ℝ³)‖)) := by ring
      _ ≤ (r - 1) ^ 2 + r * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := h2
  calc |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2
      ≤ (Real.sqrt 2 * ‖(u : ℝ³) - (y : ℝ³)‖)⁻¹ := by
        rw [div_le_iff₀ hdr_sq]
        calc |r - 1| = (Real.sqrt 2 * |r - 1| * ‖(u : ℝ³) - (y : ℝ³)‖) *
              (Real.sqrt 2 * ‖(u : ℝ³) - (y : ℝ³)‖)⁻¹ := by
                field_simp [hd1.ne']
          _ ≤ ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 *
              (Real.sqrt 2 * ‖(u : ℝ³) - (y : ℝ³)‖)⁻¹ := by
                gcongr
                linarith
          _ = (Real.sqrt 2 * ‖(u : ℝ³) - (y : ℝ³)‖)⁻¹ *
              ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 := mul_comm _ _
    _ ≤ ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ := by
        refine inv_anti₀ hd1 ?_
        have : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith

private lemma poisson_integral_toSphere_of_abs_lt_one {s : ℝ} (hs : |s| < 1) (u : S²) :
    ∫ y : S², (1 - s ^ 2) / ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3 ∂(volume : Measure ℝ³).toSphere =
      4 * Real.pi := by
  have h1 : (fun t : ℝ ↦ (Polynomial.legendre 0).eval t * (1 - s ^ 2) /
      (1 - 2 * s * t + s ^ 2) ^ (3 / 2 : ℝ)) =
      fun t ↦ (1 - s ^ 2) / (1 - 2 * s * t + s ^ 2) ^ (3 / 2 : ℝ) := by
    ext t; simp
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 - s ^ 2) / (1 - 2 * s * t + s ^ 2) ^ (3 / 2 : ℝ)) volume (-1) 1 := by
    have hq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 - 2 * s * t + s ^ 2 := fun t ht ↦ by
      have hst : |s * t| ≤ |s| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg s) (abs_le.mpr ht)
      have h2 : 2 * s * t ≤ 2 * |s| := by linarith [le_abs_self (s * t)]
      have hsq : 0 < (1 - |s|) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs.ne')
      linarith [sq_abs s]
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (1 - s ^ 2) / (1 - 2 * s * t + s ^ 2) ^ (3 / 2 : ℝ))
        (Set.Icc (-1) 1) := by
      refine continuousOn_const.div (ContinuousOn.rpow_const (by fun_prop)
        fun t ht ↦ Or.inl (hq t ht).ne') fun t ht ↦
        (Real.rpow_pos_of_pos (hq t ht) _).ne'
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have heq : (fun y : S² ↦ (1 - s ^ 2) / ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3) =
      fun y : S² ↦ (1 - s ^ 2) / (1 - 2 * s * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ + s ^ 2) ^ (3 / 2 : ℝ) := by
    ext y
    have hq : ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 2 = 1 - 2 * s * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ + s ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere u,
        norm_eq_of_mem_sphere y, real_inner_smul_left]
      ring
    have h3 : (1 - 2 * s * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ + s ^ 2) ^ (3 / 2 : ℝ) =
        ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3 := by
      rw [← hq, ← Real.rpow_natCast ‖s • (u : ℝ³) - (y : ℝ³)‖ 2,
        ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h3]
  rw [heq, MvPolynomial.integral_toSphere_comp_inner_fin_three u hint]
  have hL := MvPolynomial.integral_legendre_poisson_kernel 0 hs
  rw [h1] at hL
  rw [hL]; ring

/-- Uniform Poisson-type `L¹(S²)` bound `∫ |r - 1| / ‖r • u - y‖³ ≤ 4π` for `r ∈ [1 / 2, 2]`. -/
theorem integral_toSphere_abs_r_sub_one_div_cube_le {r : ℝ}
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (u : S²) :
    Integrable (fun y : S² ↦ |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3)
        (volume : Measure ℝ³).toSphere ∧
      ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 ∂(volume : Measure ℝ³).toSphere ≤
        4 * Real.pi := by
  by_cases hr1 : r = 1
  · subst hr1; simp [Real.pi_pos.le]
  have hcont : Continuous fun y : S² ↦ |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 := by
    have hnz : ∀ y : S², ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 ≠ 0 := fun y hy ↦ by
      have h0 : ‖r • (u : ℝ³) - (y : ℝ³)‖ = 0 := eq_zero_of_pow_eq_zero hy
      have heq : r • (u : ℝ³) = (y : ℝ³) := sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hn : ‖r • (u : ℝ³)‖ = ‖(y : ℝ³)‖ := congrArg norm heq
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1]), norm_eq_of_mem_sphere u,
        norm_eq_of_mem_sphere y, mul_one] at hn
      exact hr1 hn
    exact continuous_const.div ((continuous_const.sub continuous_subtype_val).norm.pow 3) hnz
  have hint : Integrable (fun y : S² ↦ |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3)
      (volume : Measure ℝ³).toSphere :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint, ?_⟩
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · have hintP : Integrable
        (fun y : S² ↦ (1 - r ^ 2) / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3)
        (volume : Measure ℝ³).toSphere := by
      have hnz : ∀ y : S², ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 ≠ 0 := fun y hy ↦ by
        have h0 : ‖r • (u : ℝ³) - (y : ℝ³)‖ = 0 := eq_zero_of_pow_eq_zero hy
        have hn := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp h0))
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1]), norm_eq_of_mem_sphere u,
          norm_eq_of_mem_sphere y, mul_one] at hn
        exact hr1 hn
      exact (continuous_const.div ((continuous_const.sub continuous_subtype_val).norm.pow 3)
        hnz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle : ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 ∂(volume : Measure ℝ³).toSphere ≤
        ∫ y : S², (1 - r ^ 2) / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3
          ∂(volume : Measure ℝ³).toSphere := by
      refine integral_mono hint hintP fun y ↦ ?_
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have h1r : 1 - r ≤ 1 - r ^ 2 := by nlinarith [hr.1]
      exact div_le_div_of_nonneg_right h1r (pow_nonneg (norm_nonneg _) 3)
    exact hle.trans_eq (poisson_integral_toSphere_of_abs_lt_one (abs_lt.mpr
      ⟨by linarith [hr.1], hlt⟩) u)
  · let s : ℝ := r⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (by linarith [hr.1])
    have hs_lt : s < 1 := inv_lt_one_of_one_lt₀ hgt
    have hintP : Integrable
        (fun y : S² ↦ (1 - s ^ 2) / ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3)
        (volume : Measure ℝ³).toSphere := by
      have hnz : ∀ y : S², ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3 ≠ 0 := fun y hy ↦ by
        have h0 : ‖s • (u : ℝ³) - (y : ℝ³)‖ = 0 := eq_zero_of_pow_eq_zero hy
        have hn := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp h0))
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, norm_eq_of_mem_sphere u,
          norm_eq_of_mem_sphere y, mul_one] at hn
        exact hs_lt.ne hn
      exact (continuous_const.div ((continuous_const.sub continuous_subtype_val).norm.pow 3)
        hnz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle : ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 ∂(volume : Measure ℝ³).toSphere ≤
        ∫ y : S², (1 - s ^ 2) / ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3
          ∂(volume : Measure ℝ³).toSphere := by
      refine integral_mono hint hintP fun y ↦ ?_
      have hnorm : ‖r • (u : ℝ³) - (y : ℝ³)‖ = r * ‖s • (u : ℝ³) - (y : ℝ³)‖ := by
        have hsq : ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 = (r * ‖s • (u : ℝ³) - (y : ℝ³)‖) ^ 2 := by
          rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg (by linarith [hr.1]), Real.norm_of_nonneg hs_pos.le,
            norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y, real_inner_smul_left,
            real_inner_smul_left]
          dsimp [s]; field_simp [hgt.ne']; ring
        have hsq' := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (by linarith [hr.1])
          (norm_nonneg _))] at hsq'
      rw [hnorm, abs_of_pos (sub_pos.mpr hgt), mul_pow]
      have hns : ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3 ≠ 0 := by
        intro hz
        have h0 := eq_zero_of_pow_eq_zero hz
        have hn := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp h0))
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, norm_eq_of_mem_sphere u,
          norm_eq_of_mem_sphere y, mul_one] at hn
        exact hs_lt.ne hn
      have hnum : (r - 1) / r ^ 3 ≤ 1 - s ^ 2 := by
        have hid : (r - 1) / r ^ 3 = (1 - s) / r ^ 2 := by
          dsimp [s]; field_simp [hgt.ne']
        rw [hid]
        calc (1 - s) / r ^ 2 ≤ (1 - s) / 1 :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr hs_lt.le) zero_lt_one (by nlinarith)
          _ = 1 - s := div_one _
          _ ≤ 1 - s ^ 2 := by nlinarith [hs_pos, hs_lt]
      calc (r - 1) / (r ^ 3 * ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3) =
            ((r - 1) / r ^ 3) / ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3 := by ring
        _ ≤ (1 - s ^ 2) / ‖s • (u : ℝ³) - (y : ℝ³)‖ ^ 3 :=
            div_le_div_of_nonneg_right hnum (pow_nonneg (norm_nonneg _) 3)
    exact hle.trans_eq (poisson_integral_toSphere_of_abs_lt_one (abs_lt.mpr
      ⟨by linarith [hs_pos], hs_lt⟩) u)

/-- Product `K * δ` is `L¹(S²)` when `|K|` is `L¹`-bounded and `δ` is continuous on `S²`. -/
theorem integrable_toSphere_mul_of_l1 {K : S² → ℝ} (hKm : Measurable K)
    {M : ℝ} (hM : Integrable (fun y : S² ↦ |K y|) (volume : Measure ℝ³).toSphere ∧
      ∫ y : S², |K y| ∂(volume : Measure ℝ³).toSphere ≤ M)
    {δ : S² → ℝ} (hδ : Continuous δ) :
    Integrable (fun y : S² ↦ K y * δ y) (volume : Measure ℝ³).toSphere := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hδ.continuousOn
  have hm : AEStronglyMeasurable (fun y : S² ↦ K y * δ y) (volume : Measure ℝ³).toSphere :=
    (hKm.mul hδ.measurable).aestronglyMeasurable
  refine (hM.1.const_mul (max B 0)).mono' hm ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  have hy : |δ y| ≤ max B 0 :=
    le_trans (by simpa [Real.norm_eq_abs] using hB y (Set.mem_univ y)) (le_max_left _ _)
  calc |K y| * |δ y| ≤ |K y| * max B 0 := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ = max B 0 * |K y| := mul_comm _ _

/-- General kernel limit theorem on `S²` when `δ(u) = 0`, `‖K r‖_{L¹}` is uniformly bounded,
away-from-`u` values are uniformly bounded, and `K r y → K 1 y` a.e. -/
theorem tendsto_toSphere_kernel_mul_of_zero {u : S²} {K : ℝ → S² → ℝ} {M : ℝ}
    (hKm : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, Measurable (K r))
    (hKL1 : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2,
      Integrable (fun y : S² ↦ |K r y|) (volume : Measure ℝ³).toSphere ∧
        ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M)
    (hK_away : ∀ η > (0 : ℝ), ∃ B : ℝ, ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ y : S²,
      η ≤ ‖(u : ℝ³) - (y : ℝ³)‖ → |K r y| ≤ B)
    (hK_pt : ∀ y : S², y ≠ u → Tendsto (fun r : ℝ ↦ K r y) (𝓝 1) (𝓝 (K 1 y)))
    {δ : S² → ℝ} (hδ_cont : Continuous δ) (hδ_u : δ u = 0) :
    Tendsto (fun r : ℝ ↦ ∫ y : S², K r y * δ y ∂(volume : Measure ℝ³).toSphere) (𝓝 1)
      (𝓝 (∫ y : S², K 1 y * δ y ∂(volume : Measure ℝ³).toSphere)) := by
  have hM_nn : 0 ≤ M := le_trans (integral_nonneg fun _ ↦ abs_nonneg _)
    (hKL1 1 ⟨by norm_num, by norm_num⟩).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Bδ, hBδ⟩ := isCompact_univ.exists_bound_of_continuousOn hδ_cont.continuousOn
  have hBδ_nn : 0 ≤ Bδ :=
    (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hBδ u (mem_univ u))
  let ε₁ : ℝ := ε / (4 * (M + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hδc := (Metric.continuousAt_iff.mp (hδ_cont.continuousAt (x := u))) ε₁ hε₁
  obtain ⟨η, hη_pos, hη⟩ := hδc
  obtain ⟨B_away0, hB_away0⟩ := hK_away η hη_pos
  let B_away : ℝ := max B_away0 0
  have hB_nn : 0 ≤ B_away := le_max_right _ _
  have hB_away : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ y : S²,
      η ≤ ‖(u : ℝ³) - (y : ℝ³)‖ → |K r y| ≤ B_away :=
    fun r hr y hy ↦ (hB_away0 r hr y hy).trans (le_max_left _ _)
  let A : Set S² := {y : S² | ‖(u : ℝ³) - (y : ℝ³)‖ < η}
  have hA_open : IsOpen A :=
    isOpen_lt ((continuous_const.sub continuous_subtype_val).norm) continuous_const
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have htail_lim : Tendsto
      (fun r : ℝ ↦ ∫ y : S², Aᶜ.indicator (fun y ↦ (K r y - K 1 y) * δ y) y
        ∂(volume : Measure ℝ³).toSphere) (𝓝 1) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : S², (0 : ℝ) ∂(volume : Measure ℝ³).toSphere := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ 2 * B_away * Bδ) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      exact (((((hKm r hr).sub (hKm 1 ⟨by norm_num, by norm_num⟩)).mul
        hδ_cont.measurable).indicator hA_meas.compl)).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      filter_upwards with y
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ Aᶜ
      · rw [Set.indicator_of_mem hy, abs_mul]
        have hyn : η ≤ ‖(u : ℝ³) - (y : ℝ³)‖ := by simpa [A, not_lt] using hy
        have hKr := hB_away r hr y hyn
        have hK1 := hB_away 1 ⟨by norm_num, by norm_num⟩ y hyn
        have hd : |δ y| ≤ Bδ := by simpa [Real.norm_eq_abs] using hBδ y (Set.mem_univ y)
        calc |K r y - K 1 y| * |δ y|
            ≤ (|K r y| + |K 1 y|) * Bδ :=
              mul_le_mul ((abs_sub _ _).trans (by linarith [hKr, hK1])) hd
                (abs_nonneg _) (by positivity)
          _ ≤ (B_away + B_away) * Bδ := by gcongr
          _ = 2 * B_away * Bδ := by ring
      · rw [Set.indicator_of_notMem hy, abs_zero]; positivity
    · filter_upwards [ae_ne_toSphere u] with y hy
      by_cases hyc : y ∈ Aᶜ
      · simp only [Set.indicator_of_mem hyc]
        have hpt : Tendsto (fun r : ℝ ↦ (K r y - K 1 y) * δ y) (𝓝 1) (𝓝 ((K 1 y - K 1 y) * δ y)) :=
          ((hK_pt y hy).sub_const _).mul_const _
        simpa using hpt
      · simp [Set.indicator_of_notMem hyc]
  have htail_ev : ∀ᶠ r in 𝓝 (1 : ℝ),
      |∫ y : S², Aᶜ.indicator (fun y ↦ (K r y - K 1 y) * δ y) y
        ∂(volume : Measure ℝ³).toSphere| < ε / 4 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp htail_lim) (ε / 4) (by positivity)
  filter_upwards [Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2),
    htail_ev] with r hr htail
  have hint_r := integrable_toSphere_mul_of_l1 (hKm r hr) (hKL1 r hr) hδ_cont
  have hint_1 := integrable_toSphere_mul_of_l1 (hKm 1 ⟨by norm_num, by norm_num⟩)
    (hKL1 1 ⟨by norm_num, by norm_num⟩) hδ_cont
  have hint_diff : Integrable (fun y : S² ↦ (K r y - K 1 y) * δ y)
      (volume : Measure ℝ³).toSphere := by
    have heq : (fun y : S² ↦ (K r y - K 1 y) * δ y) =
        (fun y ↦ K r y * δ y) - (fun y ↦ K 1 y * δ y) := funext fun y ↦ sub_mul _ _ _
    rw [heq]; exact hint_r.sub hint_1
  have hsplit : (∫ y : S², K r y * δ y ∂(volume : Measure ℝ³).toSphere) -
      (∫ y : S², K 1 y * δ y ∂(volume : Measure ℝ³).toSphere) =
      (∫ y : S², A.indicator (fun y ↦ (K r y - K 1 y) * δ y) y ∂(volume : Measure ℝ³).toSphere) +
      (∫ y : S², Aᶜ.indicator (fun y ↦ (K r y - K 1 y) * δ y) y
        ∂(volume : Measure ℝ³).toSphere) := by
    rw [← integral_sub hint_r hint_1,
      ← integral_add (hint_diff.indicator hA_meas) (hint_diff.indicator hA_meas.compl)]
    congr 1; ext y
    by_cases hy : y ∈ A <;> simp [hy, sub_mul]
  have hhead_bound (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 2) :
      |∫ y : S², A.indicator (fun y ↦ K s y * δ y) y ∂(volume : Measure ℝ³).toSphere| ≤
        ε / 4 := by
    have h1 := abs_integral_le_integral_abs (μ := (volume : Measure ℝ³).toSphere)
      (f := A.indicator (fun y ↦ K s y * δ y))
    have hi_int : Integrable (fun y : S² ↦ |A.indicator (fun y ↦ K s y * δ y) y|)
        (volume : Measure ℝ³).toSphere :=
      ((integrable_toSphere_mul_of_l1 (hKm s hs) (hKL1 s hs) hδ_cont).indicator hA_meas).abs
    have h2 : ∫ y : S², |A.indicator (fun y ↦ K s y * δ y) y| ∂(volume : Measure ℝ³).toSphere ≤
        ∫ y : S², ε₁ * |K s y| ∂(volume : Measure ℝ³).toSphere := by
      refine integral_mono hi_int ((hKL1 s hs).1.const_mul ε₁) fun y ↦ ?_
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy, abs_mul]
        have hdu : dist y u < η := by
          simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev, A] using hy
        have hdy : |δ y| ≤ ε₁ := by
          have h := hη hdu
          rw [hδ_u, Real.dist_eq, sub_zero] at h
          exact h.le
        calc |K s y| * |δ y| ≤ |K s y| * ε₁ := mul_le_mul_of_nonneg_left hdy (abs_nonneg _)
          _ = ε₁ * |K s y| := mul_comm _ _
      · rw [Set.indicator_of_notMem hy, abs_zero]
        exact mul_nonneg hε₁.le (abs_nonneg _)
    calc |∫ y : S², A.indicator (fun y ↦ K s y * δ y) y ∂(volume : Measure ℝ³).toSphere|
        ≤ ∫ y : S², |A.indicator (fun y ↦ K s y * δ y) y| ∂(volume : Measure ℝ³).toSphere := h1
      _ ≤ ∫ y : S², ε₁ * |K s y| ∂(volume : Measure ℝ³).toSphere := h2
      _ = ε₁ * ∫ y : S², |K s y| ∂(volume : Measure ℝ³).toSphere := integral_const_mul _ _
      _ ≤ ε₁ * M := mul_le_mul_of_nonneg_left (hKL1 s hs).2 hε₁.le
      _ ≤ ε / 4 := by
          dsimp [ε₁]
          have : M / (M + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          calc ε / (4 * (M + 1)) * M = (ε / 4) * (M / (M + 1)) := by field_simp
            _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = ε / 4 := mul_one _
  have hhead_split :
      ∫ y : S², A.indicator (fun y ↦ (K r y - K 1 y) * δ y) y ∂(volume : Measure ℝ³).toSphere =
      (∫ y : S², A.indicator (fun y ↦ K r y * δ y) y ∂(volume : Measure ℝ³).toSphere) -
      (∫ y : S², A.indicator (fun y ↦ K 1 y * δ y) y ∂(volume : Measure ℝ³).toSphere) := by
    rw [← integral_sub (hint_r.indicator hA_meas) (hint_1.indicator hA_meas)]
    congr 1; ext y; by_cases hy : y ∈ A <;> simp [hy, sub_mul]
  rw [Real.dist_eq, hsplit, hhead_split]
  have htr : |(∫ y : S², A.indicator (fun y ↦ K r y * δ y) y ∂(volume : Measure ℝ³).toSphere) -
      (∫ y : S², A.indicator (fun y ↦ K 1 y * δ y) y ∂(volume : Measure ℝ³).toSphere) +
      ∫ y : S², Aᶜ.indicator (fun y ↦ (K r y - K 1 y) * δ y) y ∂(volume : Measure ℝ³).toSphere| ≤
      |∫ y : S², A.indicator (fun y ↦ K r y * δ y) y ∂(volume : Measure ℝ³).toSphere| +
      |∫ y : S², A.indicator (fun y ↦ K 1 y * δ y) y ∂(volume : Measure ℝ³).toSphere| +
      |∫ y : S², Aᶜ.indicator (fun y ↦ (K r y - K 1 y) * δ y) y ∂(volume : Measure ℝ³).toSphere| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith [hhead_bound r hr, hhead_bound 1 ⟨by norm_num, by norm_num⟩]

/-- Integrability of `y ↦ ‖u - y‖⁻¹` on `S²`. -/
private lemma integrable_inv_norm_sub_toSphere (u : S²) :
    Integrable (fun y : S² ↦ ‖(u : ℝ³) - (y : ℝ³)‖⁻¹) (volume : Measure ℝ³).toSphere :=
  MvPolynomial.integrable_toSphere_inv_norm_sub u

/-- Continuity of the outward unit normal `particleNormal 0 1` on `S²`. -/
theorem continuous_particleNormal_zero_one :
    Continuous fun z : S² ↦ particleNormal 0 1 (z : ℝ³) := by
  have heq : (fun z : S² ↦ particleNormal 0 1 (z : ℝ³)) = fun z : S² ↦ (z : ℝ³) :=
    funext fun z ↦ by rw [particleNormal_def, sub_zero, inv_one, one_smul]
  rw [heq]; exact continuous_subtype_val

end UnitSphereBounds

/-! ### Continuity of `unitSL` and Jump Formulas for `unitDL` -/

section SLAndDLJumps

/-- Continuity of `unitSL` across `S²` for continuous densities (`0 ≤ lam`). -/
theorem tendsto_unitSL_nhds {lam : ℝ} (hlam : 0 ≤ lam) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere (0 : ℝ³) 1)) (u : S²) :
    Tendsto (fun r : ℝ ↦ unitSL lam σ (r • (u : ℝ³))) (𝓝 1)
      (𝓝 (unitSL lam σ (u : ℝ³))) := by
  have hσc : Continuous fun y : S² ↦ σ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hσ
  let δ : S² → ℝ := fun y ↦ σ (y : ℝ³) - σ (u : ℝ³)
  have hδc : Continuous δ := hσc.sub continuous_const
  have hδu : δ u = 0 := sub_self _
  let K : ℝ → S² → ℝ := fun r y ↦ screenedGreen lam (r • (u : ℝ³)) (y : ℝ³)
  have hKm : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, Measurable (K r) := fun r _ ↦ by
    have hd : Measurable fun y : S² ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖ :=
      (continuous_const.sub continuous_subtype_val).norm.measurable
    have heq : K r = fun y : S² ↦ Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) /
        (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖) := funext fun y ↦ screenedGreen_def _ _ _
    rw [heq]
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul hd)).div
      (measurable_const.mul hd)
  let M : ℝ := (Real.sqrt 2 / (4 * Real.pi)) *
    ∫ y : S², ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ ∂(volume : Measure ℝ³).toSphere
  have hKL1 : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2,
      Integrable (fun y : S² ↦ |K r y|) (volume : Measure ℝ³).toSphere ∧
        ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M := fun r hr ↦ by
    have hae : ∀ᵐ y ∂(volume : Measure ℝ³).toSphere,
        ‖|K r y|‖ ≤ (Real.sqrt 2 / (4 * Real.pi)) * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ := by
      filter_upwards [ae_ne_toSphere u] with y hy
      rw [Real.norm_eq_abs, abs_abs]
      dsimp [K]
      rw [screenedGreen_def, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
      have hdr := norm_smul_sub_pos_of_ne (r := r) (by linarith [hr.1]) hy
      have hexp : Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (norm_nonneg _))
      have hinv := inv_norm_smul_sub_le_of_ne hr.1 hy
      calc Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) /
            (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖)
          ≤ 1 / (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖) := by gcongr
        _ = (4 * Real.pi)⁻¹ * ‖r • (u : ℝ³) - (y : ℝ³)‖⁻¹ := by ring
        _ ≤ (4 * Real.pi)⁻¹ * (Real.sqrt 2 * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹) := by gcongr
        _ = (Real.sqrt 2 / (4 * Real.pi)) * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ := by ring
    have hint : Integrable (fun y : S² ↦ |K r y|) (volume : Measure ℝ³).toSphere :=
      ((integrable_inv_norm_sub_toSphere u).const_mul _).mono'
        ((continuous_abs.measurable.comp (hKm r hr)).aestronglyMeasurable) hae
    have hle : ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M := by
      refine (integral_mono_ae hint ((integrable_inv_norm_sub_toSphere u).const_mul _) ?_).trans_eq
        (integral_const_mul _ _)
      filter_upwards [hae] with y hy
      simpa [Real.norm_eq_abs] using hy
    exact ⟨hint, hle⟩
  have hK_away : ∀ η > (0 : ℝ), ∃ B : ℝ, ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ y : S²,
      η ≤ ‖(u : ℝ³) - (y : ℝ³)‖ → |K r y| ≤ B := fun η hη ↦ by
    refine ⟨Real.sqrt 2 / (4 * Real.pi * η), fun r hr y hy ↦ ?_⟩
    dsimp [K]
    rw [screenedGreen_def, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
    have hdy : η / Real.sqrt 2 ≤ ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hy.trans (norm_unit_sub_le_sqrt_two_mul_smul_sub hr.1 u y)
    have hdp : 0 < ‖r • (u : ℝ³) - (y : ℝ³)‖ := lt_of_lt_of_le (by positivity) hdy
    have hexp : Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (norm_nonneg _))
    calc Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) /
          (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖)
        ≤ 1 / (4 * Real.pi * (η / Real.sqrt 2)) := by gcongr
      _ = Real.sqrt 2 / (4 * Real.pi * η) := by
          field_simp [(by positivity : Real.sqrt 2 ≠ 0), hη.ne', Real.pi_ne_zero]
  have hK_pt : ∀ y : S², y ≠ u → Tendsto (fun r : ℝ ↦ K r y) (𝓝 1) (𝓝 (K 1 y)) := fun y hy ↦ by
    have hnz : ‖(1 : ℝ) • (u : ℝ³) - (y : ℝ³)‖ ≠ 0 := by
      simpa using sub_ne_zero.mpr (fun h ↦ hy (Subtype.ext h.symm))
    have hc : ContinuousAt (fun r : ℝ ↦
        Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) /
          (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖)) 1 := by
      have hnc : Continuous (fun r : ℝ ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖) :=
        ((continuous_id.smul continuous_const).sub continuous_const).norm
      exact (Real.continuous_exp.comp (continuous_const.mul hnc)).continuousAt.div
        (continuous_const.mul hnc).continuousAt (mul_ne_zero (by positivity) hnz)
    simpa only [K, screenedGreen_def] using hc.tendsto
  have hrem := tendsto_toSphere_kernel_mul_of_zero hKm hKL1 hK_away hK_pt hδc hδu
  have hc_lim : Tendsto (fun r : ℝ ↦ unitSL lam (fun _ ↦ σ (u : ℝ³)) (r • (u : ℝ³))) (𝓝 1)
      (𝓝 (unitSL lam (fun _ ↦ σ (u : ℝ³)) (u : ℝ³))) := by
    have hev : (fun r : ℝ ↦ unitSL lam (fun _ ↦ σ (u : ℝ³)) (r • (u : ℝ³))) =ᶠ[𝓝 (1 : ℝ)]
        fun r ↦ σ (u : ℝ³) * slRad 0 lam r := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      by_cases hr1 : r = 1
      · subst hr1; simpa using unitSL_const_one_eq lam (σ (u : ℝ³)) hlam u
      · exact unitSL_const_eq lam (σ (u : ℝ³)) hr.1.le hr1 u
    have h1 := ((tendsto_slRad_nhds 0 hlam).const_mul (σ (u : ℝ³)))
    rw [← unitSL_const_one_eq lam (σ (u : ℝ³)) hlam u] at h1
    exact h1.congr' hev.symm
  have hsplit_ev : (fun r : ℝ ↦ unitSL lam σ (r • (u : ℝ³))) =ᶠ[𝓝 (1 : ℝ)]
      fun r ↦ (∫ y : S², K r y * δ y ∂(volume : Measure ℝ³).toSphere) +
        unitSL lam (fun _ ↦ σ (u : ℝ³)) (r • (u : ℝ³)) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with r hr
    have hi₁ := integrable_toSphere_mul_of_l1 (hKm r hr) (hKL1 r hr) hδc
    have hi₂ := integrable_toSphere_mul_of_l1 (hKm r hr) (hKL1 r hr)
      (continuous_const : Continuous fun _ : S² ↦ σ (u : ℝ³))
    rw [unitSL_def, sphereSL_def, sphereIntegral_unit, unitSL_def, sphereSL_def,
      sphereIntegral_unit, ← integral_add hi₁ hi₂]
    congr 1; ext y; dsimp [K, δ]; ring
  have hsplit_1 : unitSL lam σ (u : ℝ³) =
      (∫ y : S², K 1 y * δ y ∂(volume : Measure ℝ³).toSphere) +
        unitSL lam (fun _ ↦ σ (u : ℝ³)) (u : ℝ³) := by
    have hr : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hi₁ : Integrable (fun y : S² ↦ screenedGreen lam (u : ℝ³) (y : ℝ³) * δ y)
        (volume : Measure ℝ³).toSphere := by
      simpa only [K, one_smul] using integrable_toSphere_mul_of_l1 (hKm 1 hr) (hKL1 1 hr) hδc
    have hi₂ : Integrable (fun y : S² ↦ screenedGreen lam (u : ℝ³) (y : ℝ³) * σ (u : ℝ³))
        (volume : Measure ℝ³).toSphere := by
      simpa only [K, one_smul] using integrable_toSphere_mul_of_l1 (hKm 1 hr) (hKL1 1 hr)
        (continuous_const : Continuous fun _ : S² ↦ σ (u : ℝ³))
    rw [unitSL_def, sphereSL_def, sphereIntegral_unit, unitSL_def, sphereSL_def,
      sphereIntegral_unit, show (∫ y : S², K 1 y * δ y ∂(volume : Measure ℝ³).toSphere) =
        ∫ y : S², screenedGreen lam (u : ℝ³) (y : ℝ³) * δ y ∂(volume : Measure ℝ³).toSphere from
        integral_congr_ae (Eventually.of_forall fun y ↦ by simp [K, one_smul]),
      ← integral_add hi₁ hi₂]
    congr 1; ext y; dsimp [δ]; ring
  rw [hsplit_1]
  exact (hrem.add hc_lim).congr' hsplit_ev.symm

private lemma dl_kernel_abs_le_of_ne {lam r : ℝ} (hlam : 0 ≤ lam) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2)
    {u y : S²} (hy : y ≠ u) :
    |screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))| ≤
      (4 * Real.pi)⁻¹ * (|r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3) +
        ((lam + Real.sqrt 2 / 2) / (4 * Real.pi)) * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ +
        lam / (8 * Real.pi) := by
  have hn : particleNormal 0 1 (y : ℝ³) = (y : ℝ³) := by
    rw [particleNormal_def, sub_zero, inv_one, one_smul]
  have hin : ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ =
      (r - 1) - (r / 2) * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
    have hq := norm_sub_sq_real (u : ℝ³) (y : ℝ³)
    rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y] at hq
    have hcomm : ⟪(y : ℝ³), (u : ℝ³)⟫_ℝ = ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y,
      hcomm, hq]
    ring
  set d₁ : ℝ := ‖(u : ℝ³) - (y : ℝ³)‖
  set dᵣ : ℝ := ‖r • (u : ℝ³) - (y : ℝ³)‖
  have hdᵣ_pos : 0 < dᵣ := norm_smul_sub_pos_of_ne (by linarith [hr.1]) hy
  have hle_in : |⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| ≤ |r - 1| + (r / 2) * d₁ ^ 2 := by
    rw [hin]
    exact (abs_sub _ _).trans (add_le_add le_rfl (by
      rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [hr.1] : 0 ≤ r / 2), abs_norm]))
  have hexp : Real.exp (-lam * dᵣ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hbd_main : |screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (y : ℝ³)| ≤
      (4 * Real.pi)⁻¹ * ((|r - 1| + (r / 2) * d₁ ^ 2) * (lam / dᵣ ^ 2 + 1 / dᵣ ^ 3)) := by
    rw [screenedDLKernel_def, abs_mul, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 4 * Real.pi * dᵣ),
      abs_of_nonneg (by positivity : 0 ≤ lam / dᵣ + 1 / dᵣ ^ 2)]
    calc Real.exp (-lam * dᵣ) * |⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| / (4 * Real.pi * dᵣ) *
          (lam / dᵣ + 1 / dᵣ ^ 2)
        ≤ 1 * (|r - 1| + (r / 2) * d₁ ^ 2) / (4 * Real.pi * dᵣ) *
            (lam / dᵣ + 1 / dᵣ ^ 2) := by gcongr
      _ = (4 * Real.pi)⁻¹ * ((|r - 1| + (r / 2) * d₁ ^ 2) * (lam / dᵣ ^ 2 + 1 / dᵣ ^ 3)) := by
            field_simp [Real.pi_ne_zero, hdᵣ_pos.ne']
  have hr_sq : r * d₁ ^ 2 ≤ dᵣ ^ 2 := by
    dsimp [dᵣ, d₁]; rw [norm_smul_sub_unit_sq]; linarith [sq_nonneg (r - 1)]
  have hd_ratio : (r / 2) * d₁ ^ 2 / dᵣ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hdᵣ_pos)]
    linarith
  have ht1 : lam * (|r - 1| / dᵣ ^ 2) ≤ lam * d₁⁻¹ :=
    mul_le_mul_of_nonneg_left (abs_r_sub_one_div_sq_le_of_ne hr.1 hy) hlam
  have ht2 : lam * ((r / 2) * d₁ ^ 2 / dᵣ ^ 2) ≤ lam / 2 := by
    calc lam * ((r / 2) * d₁ ^ 2 / dᵣ ^ 2) ≤ lam * (1 / 2) :=
          mul_le_mul_of_nonneg_left hd_ratio hlam
      _ = lam / 2 := by ring
  have ht3 : (r / 2) * d₁ ^ 2 / dᵣ ^ 3 ≤ (Real.sqrt 2 / 2) * d₁⁻¹ := by
    have hinv := inv_norm_smul_sub_le_of_ne hr.1 hy
    calc (r / 2) * d₁ ^ 2 / dᵣ ^ 3 = ((r / 2) * d₁ ^ 2 / dᵣ ^ 2) * dᵣ⁻¹ := by
          field_simp [hdᵣ_pos.ne']
      _ ≤ (1 / 2) * (Real.sqrt 2 * d₁⁻¹) :=
          mul_le_mul hd_ratio hinv (inv_nonneg.mpr hdᵣ_pos.le) (by norm_num)
      _ = (Real.sqrt 2 / 2) * d₁⁻¹ := by ring
  rw [hn]
  refine hbd_main.trans ?_
  have hexp_alg : (|r - 1| + (r / 2) * d₁ ^ 2) * (lam / dᵣ ^ 2 + 1 / dᵣ ^ 3) =
      (|r - 1| / dᵣ ^ 3) + lam * (|r - 1| / dᵣ ^ 2) + lam * ((r / 2) * d₁ ^ 2 / dᵣ ^ 2) +
        (r / 2) * d₁ ^ 2 / dᵣ ^ 3 := by
    field_simp [hdᵣ_pos.ne']; ring
  rw [hexp_alg]
  calc (4 * Real.pi)⁻¹ * (|r - 1| / dᵣ ^ 3 + lam * (|r - 1| / dᵣ ^ 2) +
          lam * ((r / 2) * d₁ ^ 2 / dᵣ ^ 2) + (r / 2) * d₁ ^ 2 / dᵣ ^ 3)
      ≤ (4 * Real.pi)⁻¹ * (|r - 1| / dᵣ ^ 3 + lam * d₁⁻¹ + lam / 2 +
          (Real.sqrt 2 / 2) * d₁⁻¹) := by gcongr
    _ = (4 * Real.pi)⁻¹ * (|r - 1| / dᵣ ^ 3) +
          ((lam + Real.sqrt 2 / 2) / (4 * Real.pi)) * d₁⁻¹ + lam / (8 * Real.pi) := by ring

private lemma measurable_dl_kernel_on_sphere (lam : ℝ) (u : S²) (r : ℝ) :
    Measurable fun y : S² ↦
      screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) := by
  have hd : Measurable fun y : S² ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖ :=
    (continuous_const.sub continuous_subtype_val).norm.measurable
  have hn : Continuous fun y : S² ↦ ⟪particleNormal 0 1 (y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ :=
    continuous_particleNormal_zero_one.inner (continuous_const.sub continuous_subtype_val)
  have heq : (fun y : S² ↦
      screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))) =
      fun y : S² ↦ Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) *
        ⟪particleNormal 0 1 (y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ /
        (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖) *
        (lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ + 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) :=
    funext fun y ↦ screenedDLKernel_def lam _ _ _
  rw [heq]
  exact (((Real.continuous_exp.measurable.comp (measurable_const.mul hd)).mul
    hn.measurable).div (measurable_const.mul hd)).mul
    ((measurable_const.div hd).add (measurable_const.div (hd.pow_const 2)))

private lemma integrable_abs_dl_kernel_on_sphere {lam : ℝ} (hlam : 0 ≤ lam) (u : S²)
    {r : ℝ} (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) :
    Integrable (fun y : S² ↦
      |screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))|)
      (volume : Measure ℝ³).toSphere := by
  obtain ⟨hP_int, _⟩ := integral_toSphere_abs_r_sub_one_div_cube_le hr u
  refine (((hP_int.const_mul (4 * Real.pi)⁻¹).add
    ((integrable_inv_norm_sub_toSphere u).const_mul
      ((lam + Real.sqrt 2 / 2) / (4 * Real.pi)))).add
    (integrable_const (lam / (8 * Real.pi)))).mono'
    ((continuous_abs.measurable.comp (measurable_dl_kernel_on_sphere lam u r)).aestronglyMeasurable)
    ?_
  filter_upwards [ae_ne_toSphere u] with y hy
  rw [Real.norm_eq_abs, abs_abs]
  exact dl_kernel_abs_le_of_ne hlam hr hy

private lemma tendsto_unitDL_of_zero {lam : ℝ} (hlam : 0 ≤ lam) {u : S²} {δ : S² → ℝ}
    (hδc : Continuous δ) (hδu : δ u = 0) :
    Tendsto (fun r : ℝ ↦ ∫ y : S²,
        screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) * δ y
        ∂(volume : Measure ℝ³).toSphere) (𝓝 1)
      (𝓝 (∫ y : S²,
        screenedDLKernel lam (u : ℝ³) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) * δ y
        ∂(volume : Measure ℝ³).toSphere)) := by
  let K : ℝ → S² → ℝ := fun r y ↦
    screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³))
  have hKm : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, Measurable (K r) := fun r _ ↦
    measurable_dl_kernel_on_sphere lam u r
  let c₁ : ℝ := (lam + Real.sqrt 2 / 2) / (4 * Real.pi)
  let c₂ : ℝ := lam / (8 * Real.pi)
  let M : ℝ := 1 + c₁ * (∫ y : S², ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ ∂(volume : Measure ℝ³).toSphere) +
    c₂ * (4 * Real.pi)
  have hKL1 : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2,
      Integrable (fun y : S² ↦ |K r y|) (volume : Measure ℝ³).toSphere ∧
        ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M := fun r hr ↦ by
    obtain ⟨hP_int, hP_le⟩ := integral_toSphere_abs_r_sub_one_div_cube_le hr u
    let G₁ : S² → ℝ := fun y ↦ (4 * Real.pi)⁻¹ * (|r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3)
    let G₂ : S² → ℝ := fun y ↦ c₁ * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹
    let G : S² → ℝ := fun y ↦ G₁ y + G₂ y + c₂
    have hG₁ : Integrable G₁ (volume : Measure ℝ³).toSphere := hP_int.const_mul (4 * Real.pi)⁻¹
    have hG₂ : Integrable G₂ (volume : Measure ℝ³).toSphere :=
      (integrable_inv_norm_sub_toSphere u).const_mul c₁
    have hG_int : Integrable G (volume : Measure ℝ³).toSphere :=
      (hG₁.add hG₂).add (integrable_const c₂)
    have hint := integrable_abs_dl_kernel_on_sphere hlam u hr
    have hG_le : ∫ y : S², G y ∂(volume : Measure ℝ³).toSphere ≤ M := by
      have hi_add1 : ∫ y : S², G y ∂(volume : Measure ℝ³).toSphere =
          (∫ y : S², G₁ y + G₂ y ∂(volume : Measure ℝ³).toSphere) +
            ∫ _ : S², c₂ ∂(volume : Measure ℝ³).toSphere :=
        integral_add (hG₁.add hG₂) (integrable_const c₂)
      have hi_add2 : ∫ y : S², G₁ y + G₂ y ∂(volume : Measure ℝ³).toSphere =
          (∫ y : S², G₁ y ∂(volume : Measure ℝ³).toSphere) +
            ∫ y : S², G₂ y ∂(volume : Measure ℝ³).toSphere :=
        integral_add hG₁ hG₂
      have hi_G₁ : ∫ y : S², G₁ y ∂(volume : Measure ℝ³).toSphere =
          (4 * Real.pi)⁻¹ * ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3
            ∂(volume : Measure ℝ³).toSphere :=
        integral_const_mul _ _
      have hi_G₂ : ∫ y : S², G₂ y ∂(volume : Measure ℝ³).toSphere =
          c₁ * ∫ y : S², ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ ∂(volume : Measure ℝ³).toSphere :=
        integral_const_mul _ _
      have hi_c₂ : ∫ _ : S², c₂ ∂(volume : Measure ℝ³).toSphere = c₂ * (4 * Real.pi) := by
        rw [integral_const, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
          ← TauCeti.PDE.unitSphereArea_def, TauCeti.PDE.unitSphereArea_three, smul_eq_mul,
          mul_comm]
      have h1 : (4 * Real.pi)⁻¹ * ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3
          ∂(volume : Measure ℝ³).toSphere ≤ 1 := by
        calc (4 * Real.pi)⁻¹ * ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3
              ∂(volume : Measure ℝ³).toSphere
            ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi) :=
              mul_le_mul_of_nonneg_left hP_le (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      rw [hi_add1, hi_add2, hi_G₁, hi_G₂, hi_c₂]
      linarith
    have hle : ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M := by
      refine (integral_mono_ae hint hG_int ?_).trans hG_le
      filter_upwards [ae_ne_toSphere u] with y hy
      exact dl_kernel_abs_le_of_ne hlam hr hy
    exact ⟨hint, hle⟩
  have hK_away : ∀ η > (0 : ℝ), ∃ B : ℝ, ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ y : S²,
      η ≤ ‖(u : ℝ³) - (y : ℝ³)‖ → |K r y| ≤ B := fun η hη ↦ by
    let d_min : ℝ := η / Real.sqrt 2
    refine ⟨3 / (4 * Real.pi) * (lam / d_min ^ 2 + 1 / d_min ^ 3), fun r hr y hy ↦ ?_⟩
    have hdy : d_min ≤ ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
      dsimp [d_min]; rw [div_le_iff₀ (by positivity), mul_comm]
      exact hy.trans (norm_unit_sub_le_sqrt_two_mul_smul_sub hr.1 u y)
    have hdp : 0 < ‖r • (u : ℝ³) - (y : ℝ³)‖ := lt_of_lt_of_le (by positivity) hdy
    have hn1 : ‖particleNormal 0 1 (y : ℝ³)‖ = 1 := by
      rw [particleNormal_def, sub_zero, inv_one, one_smul, norm_eq_of_mem_sphere y]
    have hcs : |⟪particleNormal 0 1 (y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| ≤
        ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
      simpa [hn1] using abs_real_inner_le_norm (particleNormal 0 1 (y : ℝ³))
        (r • (u : ℝ³) - (y : ℝ³))
    have hle3 : ‖r • (u : ℝ³) - (y : ℝ³)‖ ≤ 3 := by
      calc ‖r • (u : ℝ³) - (y : ℝ³)‖ ≤ ‖r • (u : ℝ³)‖ + ‖(y : ℝ³)‖ := norm_sub_le _ _
        _ = |r| * 1 + 1 := by
            rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y]
        _ ≤ 2 * 1 + 1 := by
            gcongr; rw [abs_of_nonneg (by linarith [hr.1])]; exact hr.2
        _ = 3 := by norm_num
    have hexp : Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (norm_nonneg _))
    dsimp [K]
    rw [screenedDLKernel_def, abs_mul, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖),
      abs_of_nonneg (by positivity :
        0 ≤ lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ + 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2)]
    calc Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) *
          |⟪particleNormal 0 1 (y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| /
            (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖) *
          (lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ + 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2)
        ≤ 1 * ‖r • (u : ℝ³) - (y : ℝ³)‖ / (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖) *
            (lam / d_min + 1 / d_min ^ 2) := by
            gcongr
      _ = 1 / (4 * Real.pi) * (lam / d_min + 1 / d_min ^ 2) := by
            field_simp [Real.pi_ne_zero, hdp.ne']
      _ ≤ 3 / (4 * Real.pi) * (lam / d_min ^ 2 + 1 / d_min ^ 3) := by
            have hdpos : 0 < d_min := by positivity
            have hd3 : d_min ≤ 3 := hdy.trans hle3
            have h1 : lam / d_min ≤ 3 * (lam / d_min ^ 2) := by
              calc lam / d_min = d_min * (lam / d_min ^ 2) := by field_simp [hdpos.ne']
                _ ≤ 3 * (lam / d_min ^ 2) := mul_le_mul_of_nonneg_right hd3 (by positivity)
            have h2 : 1 / d_min ^ 2 ≤ 3 * (1 / d_min ^ 3) := by
              calc 1 / d_min ^ 2 = d_min * (1 / d_min ^ 3) := by field_simp [hdpos.ne']
                _ ≤ 3 * (1 / d_min ^ 3) := by gcongr
            calc 1 / (4 * Real.pi) * (lam / d_min + 1 / d_min ^ 2)
                = (4 * Real.pi)⁻¹ * (lam / d_min + 1 / d_min ^ 2) := by ring
              _ ≤ (4 * Real.pi)⁻¹ * (3 * (lam / d_min ^ 2) + 3 * (1 / d_min ^ 3)) := by gcongr
              _ = 3 / (4 * Real.pi) * (lam / d_min ^ 2 + 1 / d_min ^ 3) := by ring
  have hK_pt : ∀ y : S², y ≠ u → Tendsto (fun r : ℝ ↦ K r y) (𝓝 1) (𝓝 (K 1 y)) := fun y hy ↦ by
    have hnz : ‖(1 : ℝ) • (u : ℝ³) - (y : ℝ³)‖ ≠ 0 := by
      simpa using sub_ne_zero.mpr (fun h ↦ hy (Subtype.ext h.symm))
    have hnc : Continuous (fun r : ℝ ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖) :=
      ((continuous_id.smul continuous_const).sub continuous_const).norm
    have hni : Continuous (fun r : ℝ ↦
        ⟪particleNormal 0 1 (y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ) :=
      continuous_const.inner ((continuous_id.smul continuous_const).sub continuous_const)
    have hc : ContinuousAt (fun r : ℝ ↦
        Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) *
          ⟪particleNormal 0 1 (y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ /
          (4 * Real.pi * ‖r • (u : ℝ³) - (y : ℝ³)‖) *
          (lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ + 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2)) 1 :=
      (((Real.continuous_exp.comp (continuous_const.mul hnc)).mul hni).continuousAt.div
        (continuous_const.mul hnc).continuousAt (mul_ne_zero (by positivity) hnz)).mul
        ((continuousAt_const.div hnc.continuousAt hnz).add
          (continuousAt_const.div (hnc.pow 2).continuousAt (pow_ne_zero 2 hnz)))
    simpa only [K, screenedDLKernel_def] using hc.tendsto
  simpa only [K, one_smul] using tendsto_toSphere_kernel_mul_of_zero hKm hKL1 hK_away hK_pt hδc hδu

private lemma tendsto_unitDL_within {lam : ℝ} (hlam : 0 ≤ lam) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (u : S²) {s : Set ℝ}
    (hs_le : 𝓝[s] (1 : ℝ) ≤ 𝓝 1) (hs_Icc : ∀ᶠ r in 𝓝[s] (1 : ℝ), r ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hs_const : ∀ᶠ r in 𝓝[s] (1 : ℝ), 0 ≤ r ∧ r ≠ 1) {jump : ℝ}
    (hjump : Tendsto (dlRad 0 lam) (𝓝[s] 1) (𝓝 (dlRad 0 lam 1 + jump))) :
    Tendsto (fun r : ℝ ↦ unitDL lam μ (r • (u : ℝ³))) (𝓝[s] 1)
      (𝓝 (unitDL lam μ (u : ℝ³) + μ (u : ℝ³) * jump)) := by
  have hμc : Continuous fun y : S² ↦ μ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hμ
  let δ : S² → ℝ := fun y ↦ μ (y : ℝ³) - μ (u : ℝ³)
  have hδc : Continuous δ := hμc.sub continuous_const
  have hrem := (tendsto_unitDL_of_zero hlam hδc (sub_self _)).mono_left hs_le
  have hc_lim : Tendsto (fun r : ℝ ↦ unitDL lam (fun _ ↦ μ (u : ℝ³)) (r • (u : ℝ³))) (𝓝[s] 1)
      (𝓝 (unitDL lam (fun _ ↦ μ (u : ℝ³)) (u : ℝ³) + μ (u : ℝ³) * jump)) := by
    have hev : (fun r : ℝ ↦ unitDL lam (fun _ ↦ μ (u : ℝ³)) (r • (u : ℝ³))) =ᶠ[𝓝[s] (1 : ℝ)]
        fun r ↦ μ (u : ℝ³) * dlRad 0 lam r := by
      filter_upwards [hs_const] with r hr
      exact unitDL_const_eq lam (μ (u : ℝ³)) hr.1 hr.2 u
    have h1 := hjump.const_mul (μ (u : ℝ³))
    rw [mul_add, ← unitDL_const_one_eq lam (μ (u : ℝ³)) hlam u] at h1
    exact h1.congr' hev.symm
  have hsplit (r : ℝ) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) :
      unitDL lam μ (r • (u : ℝ³)) =
        (∫ y : S², screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) *
          δ y ∂(volume : Measure ℝ³).toSphere) +
        unitDL lam (fun _ ↦ μ (u : ℝ³)) (r • (u : ℝ³)) := by
    have hL1 := integrable_abs_dl_kernel_on_sphere hlam u hr
    have hm := measurable_dl_kernel_on_sphere lam u r
    have hi₁ := integrable_toSphere_mul_of_l1 hm ⟨hL1, le_rfl⟩ hδc
    have hi₂ := integrable_toSphere_mul_of_l1 hm ⟨hL1, le_rfl⟩
      (continuous_const : Continuous fun _ : S² ↦ μ (u : ℝ³))
    rw [unitDL_def, sphereDL_def, sphereIntegral_unit, unitDL_def, sphereDL_def,
      sphereIntegral_unit, ← integral_add hi₁ hi₂]
    congr 1; ext y; dsimp [δ]; ring
  have hsplit_ev : (fun r : ℝ ↦ unitDL lam μ (r • (u : ℝ³))) =ᶠ[𝓝[s] (1 : ℝ)]
      fun r ↦ (∫ y : S²,
        screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) * δ y
        ∂(volume : Measure ℝ³).toSphere) + unitDL lam (fun _ ↦ μ (u : ℝ³)) (r • (u : ℝ³)) := by
    filter_upwards [hs_Icc] with r hr
    exact hsplit r hr
  have hsplit_1 : unitDL lam μ (u : ℝ³) + μ (u : ℝ³) * jump =
      (∫ y : S², screenedDLKernel lam (u : ℝ³) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) * δ y
        ∂(volume : Measure ℝ³).toSphere) +
      (unitDL lam (fun _ ↦ μ (u : ℝ³)) (u : ℝ³) + μ (u : ℝ³) * jump) := by
    have h1 := hsplit 1 ⟨by norm_num, by norm_num⟩
    rw [one_smul] at h1; linarith
  rw [hsplit_1]
  exact (hrem.add hc_lim).congr' hsplit_ev.symm

/-- Exterior normal jump limit `DL⁺_λ` (`unitDL lam μ (r • u) → unitDL lam μ u + μ u / 2` as
`r → 1⁺`) for any continuous density `μ` on `S²`. -/
theorem tendsto_unitDL_nhdsGT {lam : ℝ} (hlam : 0 ≤ lam) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (u : S²) :
    Tendsto (fun r : ℝ ↦ unitDL lam μ (r • (u : ℝ³))) (𝓝[>] 1)
      (𝓝 (unitDL lam μ (u : ℝ³) + μ (u : ℝ³) / 2)) := by
  have h := tendsto_unitDL_within hlam hμ u (nhdsWithin_le_nhds (s := Set.Ioi 1))
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with r hr
        exact ⟨by linarith [hr.1], hr.2.le⟩)
    (by filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
        exact ⟨(zero_lt_one.trans hr).le, hr.ne'⟩)
    (tendsto_dlRad_nhdsGT 0 hlam)
  simpa only [← div_eq_mul_inv, show μ (u : ℝ³) * (1 / 2 : ℝ) = μ (u : ℝ³) / 2 by ring] using h

/-- Interior normal jump limit `DL⁻_λ` (`unitDL lam μ (r • u) → unitDL lam μ u - μ u / 2` as
`r → 1⁻`) for any continuous density `μ` on `S²`. -/
theorem tendsto_unitDL_nhdsLT {lam : ℝ} (hlam : 0 ≤ lam) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (u : S²) :
    Tendsto (fun r : ℝ ↦ unitDL lam μ (r • (u : ℝ³))) (𝓝[<] 1)
      (𝓝 (unitDL lam μ (u : ℝ³) - μ (u : ℝ³) / 2)) := by
  have hjump : Tendsto (dlRad 0 lam) (𝓝[<] 1) (𝓝 (dlRad 0 lam 1 + (-1 / 2 : ℝ))) := by
    simpa only [← sub_eq_add_neg, neg_div] using tendsto_dlRad_nhdsLT 0 hlam
  have h := tendsto_unitDL_within hlam hμ u (nhdsWithin_le_nhds (s := Set.Iio 1))
    (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
        exact ⟨hr.1.le, by linarith [hr.2]⟩)
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact ⟨hr.1.le, hr.2.ne⟩)
    hjump
  simpa only [show μ (u : ℝ³) * (-1 / 2 : ℝ) = -(μ (u : ℝ³) / 2) by ring, ← sub_eq_add_neg]
    using h

end SLAndDLJumps

end Papers.arxiv_2104_14068

end
