module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_00477.ExoticFLRW
public import Papers.arxiv_2109_00477.ExoticFLRWReduction
public import Papers.arxiv_2109_00477.ExoticFLRWMatter
public import Papers.arxiv_2109_00477.ExoticKruskal
public import Papers.arxiv_2109_00477.ConformalSurfaceModel
public import Papers.arxiv_2109_00477.AnisotropicFluidHalo

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Source Discrepancy Witnesses and Verified Repairs for arXiv:2109.00477v1

This module compiles concrete mathematical counterexamples on canonical carriers together with
repaired statements for every verified discrepancy in the compiled LaTeX source
`MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 4 (``, L125–130, `T^n g_{rr}` contour integral)**:
  `flrw_contour_erratum_witness` contrasts the single-pole `½` value against both the inner disk
  (`= 1` at `a = 1, k = 1, n = 0`) and outer annulus (`= 0` due to cancellation between `+1/√k`
  and `-1/√k`).
* **Section 4 (``, L144, monopole solid-angle deficit)**:
  `flrw_monopole_deficit_erratum` pairs `flrwSpatialMetric_monopole_pullback` with the exact
  parameters `1 - Δ = 2 k^{-n/2}` and solid-angle deficit `4π (1 - 2 k^{-n/2})`, contrasting with
  the displayed `π (1 - k^{-n/2})` (e.g., `-4π ≠ 0` at `n = 0, k = 1` and `2π ≠ 3π/4` at
  `n = 2, k = 4`).
* **Section 4 (``, L159–161, mixed vs. lowered perfect-fluid indices)**:
  `flrw_perfectFluid_mixed_index_erratum` contrasts the true mixed Einstein equations against the
  displayed spatial RHS factors `½ a²` and `r² a²`, while confirming isotropic `P_r = P_θ` stays
  inconsistent.
* **Section 5 (``, L183, L190, L204–298, `eq:DivT` & `eq:E00` vs. WEC)**:
  `flrw_paperDivT_vs_true_divBilin_erratum` and `flrw_paperE00_and_wec_erratum` prove that the
  paper's separable `T₀` fails the intrinsic Einstein equation, fails Levi-Civita divergence
  `divBilin = 0`, and violates `WeakEnergyCondition`, whereas `flrwTrueSolT0 = ½ a(t)² T₀`
  satisfies all three on `flrwPhysicalDomain`; `flrwPaperSol_T0_add_T1_erratum` gives the exact
  factorization of `T₀ + T₁`, a `t < 0` counterexample inside `√2 < C₂ < √6, r < k₁`, and the
  nonempty `k₁/√3 < r < k₁` overlap where both `T₀ > 0` and `T₀ + T₁ > 0`.
* **Section 6 (``, L333, `eq:ExoticKruskalMetric`)**:
  `kruskal_exterior_pullback_erratum` records the exact exterior `(t, r)` pullback versus L333.
* **Section 7 (``, L361–364, `eq:SurfaceMetric`)**:
  `conformalSurf_barriolaVilenkin_erratum` shows the un-square-rooted map gives `-4 dt² + 4 dr²`
  at `f ≡ 2, g_n = 1` instead of `-2 dt² + 2 dr²` from `barriolaVilenkinMap`.
* **Section 8 (``, L376, L386, L405, L428–430, `fig:ModelComparison`)**:
  `conformalSurf_scalarCurvature_asymptotic_erratum` shows `R(0, r) → 2 ≠ 0` for `f(t) = t² + 1`;
  `conformalSurf_einstein_T2_typo_erratum` verifies `b ↦ g_n` in the `T₂` denominator;
  `conformalSurf_anisotropic_fluid_erratum` verifies the missing `+ p g_{ab}` in `T_{ab}`;
  `halo_profiles_slope_erratum` contrasts the literal displayed `β`-model (`-3β/2`) and NFW
  (`-1`) exponents against the `β`-model (`-3β`) and standard NFW (`-3` / cusp `-1`) profiles.

## Main declarations

* `Papers.arxiv_2109_00477.flrw_contour_erratum_witness`
* `Papers.arxiv_2109_00477.flrw_monopole_deficit_erratum`
* `Papers.arxiv_2109_00477.flrw_perfectFluid_mixed_index_erratum`
* `Papers.arxiv_2109_00477.flrw_paperDivT_vs_true_divBilin_erratum`
* `Papers.arxiv_2109_00477.flrw_paperE00_and_wec_erratum`
* `Papers.arxiv_2109_00477.flrwPaperSol_T0_add_T1_erratum`
* `Papers.arxiv_2109_00477.kruskal_exterior_pullback_erratum`
* `Papers.arxiv_2109_00477.conformalSurf_barriolaVilenkin_erratum`
* `Papers.arxiv_2109_00477.conformalSurf_scalarCurvature_asymptotic_erratum`
* `Papers.arxiv_2109_00477.conformalSurf_einstein_T2_typo_erratum`
* `Papers.arxiv_2109_00477.conformalSurf_anisotropic_fluid_erratum`
* `Papers.arxiv_2109_00477.halo_profiles_slope_erratum`
-/

public section

namespace Papers.arxiv_2109_00477

open Complex Filter LinearMap MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Manifold Real Topology

noncomputable section

/-- Counterexample witnessing that for `a = 1, k = 1, n = 0`, neither the inner disk `s = 1 / 2`
(value `1`) nor the outer annulus `s = 2` enclosing both simple poles `±1` (value `0`) equals
the single-pole value `1 / 2`. -/
theorem flrw_contour_erratum_witness :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, (1 / 2 : ℝ)), z ^ (-0 - 1 : ℤ) * ((1 : ℂ) ^ 2 / (1 - (1 : ℂ) * z ^ 2))) =
        1 ∧
      (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, (2 : ℝ)), z ^ (-0 - 1 : ℤ) * ((1 : ℂ) ^ 2 / (1 - (1 : ℂ) * z ^ 2))) =
        0 ∧
      (1 : ℂ) ≠ 1 / 2 ∧ (0 : ℂ) ≠ 1 / 2 ∧
      (1 : ℂ) ^ (0 : ℤ) + (-(1 / 2 : ℂ) * (1 : ℂ) ^ (0 : ℤ)) +
        (-(1 / 2 : ℂ) * (1 : ℂ) ^ (0 : ℤ)) = 0 := by
  have hin : (2 * π * I : ℂ)⁻¹ *
      (∮ z in C(0, (1 / 2 : ℝ)), z ^ (-0 - 1 : ℤ) * ((1 : ℂ) ^ 2 / (1 - (1 : ℂ) * z ^ 2))) =
      1 := by
    have h0 := flrwGrr_inner_contour_eq_even 1 1 (s := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (n := 0) le_rfl Even.zero
    simpa [Complex.ofReal_one, Int.zero_ediv, zpow_zero, one_pow, mul_one] using h0
  have hout : (2 * π * I : ℂ)⁻¹ *
      (∮ z in C(0, (2 : ℝ)), z ^ (-0 - 1 : ℤ) * ((1 : ℂ) ^ 2 / (1 - (1 : ℂ) * z ^ 2))) =
      0 := by
    have h0 := flrwGrr_outer_contour_eq_zero_of_nonneg 1 1 one_ne_zero (s := (2 : ℝ))
      (by norm_num) (by norm_num) (n := 0) le_rfl
    simpa [Complex.ofReal_one, one_pow] using h0
  exact ⟨hin, hout, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample witnessing the mixed-vs-lowered index discrepancy in the static perfect-fluid
equations at `a(t) = 2`, `r = 1`, `Λ = 1`: the mixed `(1, 1)` and `(2, 2)` components `G^i_i + Λ`
equal `5 / 4` and `1` rather than the scaled quantities `½ Λ a² + ½ r⁻² = 5 / 2` and
`Λ r² a² = 4`, while isotropic `P_r = P_θ` remains impossible in the repaired mixed system. -/
theorem flrw_perfectFluid_mixed_index_erratum :
    let a : ℝ → ℝ := fun _ ↦ 2
    let g := exoticFLRWMetric a contDiffOn_const (fun _ _ ↦ by norm_num)
    let x := flrwBasePoint
    (coordBasis flrwDomain x).repr (einsteinOp g x (coordFrameVec flrwDomain x 1)) 1 + 1 = 5 / 4 ∧
      (coordBasis flrwDomain x).repr (einsteinOp g x (coordFrameVec flrwDomain x 2)) 2 + 1 = 1 ∧
      ((1 / 2 : ℝ) * 1 * 2 ^ 2 + 1 / (2 * (1 : ℝ) ^ 2) = 5 / 2 ∧
        (1 : ℝ) * 1 ^ 2 * 2 ^ 2 = 4) ∧
      (5 / 4 : ℝ) ≠ 5 / 2 ∧ (1 : ℝ) ≠ 4 ∧
      ∀ {κ Pr Pθ : ℝ},
        (coordBasis flrwDomain x).repr (einsteinOp g x (coordFrameVec flrwDomain x 1)) 1 + 1 =
            κ * Pr →
        (coordBasis flrwDomain x).repr (einsteinOp g x (coordFrameVec flrwDomain x 2)) 2 + 1 =
            κ * Pθ →
        Pr = Pθ → False := by
  intro a g x
  have h11 := exoticFLRW_einsteinOp_eq a contDiffOn_const (fun _ _ ↦ by norm_num) x 1 1
  have h22 := exoticFLRW_einsteinOp_eq a contDiffOn_const (fun _ _ ↦ by norm_num) x 2 2
  have hd : deriv a (x.1 0) = 0 := deriv_const _ _
  have hd2 : deriv (deriv a) (x.1 0) = 0 := by
    have : deriv a = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [this, deriv_const]
  have hx1 : x.1 1 = 1 := rfl
  have ha0 : a (x.1 0) = 2 := rfl
  simp only [↓reduceIte, hd, hd2, hx1, ha0] at h11 h22
  refine ⟨by linarith, by linarith, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  intro κ Pr Pθ hP1 hP2 heq
  exact exoticFLRW_perfectFluid_inconsistent a contDiffOn_const (fun _ _ ↦ by norm_num) x
    hP1 hP2 heq

/-- Concrete witness on `flrwDomain` showing the separable paper solution
(`k = K = k₁ = C₂ = κ = 1`, at `(t, r, θ, φ) = (1 / 2, 2, π / 2, 0)`) has nonzero true
Levi-Civita divergence `divBilin ≠ 0`, while replacing `T₀` by `½ a(t)² T₀` (`flrwTrueSolT0`)
vanishes identically under `divBilin`. -/
theorem flrw_paperDivT_vs_true_divBilin_erratum :
    let a := flrwPaperSolA 1 1
    let ha := contDiffOn_flrwPaperSolA 1 1
    let ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t := fun t ht ↦ by
      simp only [a, flrwPaperSolA_def]; linarith [ht.1]
    let hu : ∀ t ∈ Ioo 0 1, (1 : ℝ) * 1 + t ≠ 0 := fun t ht ↦ by linarith [ht.1]
    let Tpaper := flrwStressBilinOn flrwDomain Subset.rfl a ha
      (flrwPaperSolT0 1 1 1 1) (flrwPaperSolT1 1 1 1 1) (flrwPaperSolT2 1 1 1 1)
      (contDiffOn_uncurry_flrwPaperSolT0 one_ne_zero one_ne_zero hu)
      (contDiffOn_uncurry_flrwPaperSolT1 one_ne_zero one_ne_zero hu)
      (contDiffOn_uncurry_flrwPaperSolT2 one_ne_zero one_ne_zero hu)
    let Ttrue := flrwStressBilinOn flrwDomain Subset.rfl a ha
      (flrwTrueSolT0 1 1 1) (flrwPaperSolT1 1 1 1 1) (flrwPaperSolT2 1 1 1 1)
      (contDiffOn_uncurry_flrwTrueSolT0 one_ne_zero hu)
      (contDiffOn_uncurry_flrwPaperSolT1 one_ne_zero one_ne_zero hu)
      (contDiffOn_uncurry_flrwPaperSolT2 one_ne_zero one_ne_zero hu)
    let x : flrwDomain := ⟨![1 / 2, 2, Real.pi / 2, 0], ⟨by norm_num, by norm_num⟩, by norm_num,
      by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
      by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩
    let g := exoticFLRWMetricOn flrwDomain Subset.rfl a ha ha_pos;
    g.divBilin g.leviCivitaConnection Tpaper x ≠ 0 ∧
      g.divBilin g.leviCivitaConnection Ttrue x = 0 := by
  intro a ha ha_pos hu Tpaper Ttrue x g
  refine ⟨fun h0 ↦ ?_, flrwTrueSol_divBilin_eq_zero flrwDomain Subset.rfl one_ne_zero one_ne_zero
    one_ne_zero ha_pos x⟩
  have hk0 := congrArg (fun α ↦ α (coordFrameVec flrwDomain x 0)) h0
  rw [flrw_divBilin_eq_true, LinearMap.zero_apply] at hk0
  have hda : deriv a (x.1 0) = 1 := by
    simpa using congrFun (deriv_flrwPaperSolA 1 1) (x.1 0)
  have hx0 : x.1 0 = 1 / 2 := rfl
  have hx1 : x.1 1 = 2 := rfl
  have ht0_eq : (fun s : ℝ ↦ flrwPaperSolT0 1 1 1 1 s (x.1 1)) =ᶠ[𝓝 (x.1 0)]
      fun s ↦ (11 / 2 : ℝ) * ((1 + s) ^ 4)⁻¹ := by
    refine Eventually.of_forall fun s ↦ ?_
    simp only [hx1, flrwPaperSolT0_def, flrwPaperSolR0_def, flrwPaperSolT0Small_def]
    ring
  have hd_pow : HasDerivAt (fun s : ℝ ↦ ((1 + s) ^ 4)⁻¹)
      (-(4 * (1 + x.1 0) ^ 3) / ((1 + x.1 0) ^ 4) ^ 2) (x.1 0) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 (x.1 0) := by
      simpa using (hasDerivAt_id (x.1 0)).const_add 1
    have h4 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 4) (4 * (1 + x.1 0) ^ 3) (x.1 0) := by
      refine (h1.pow 4).congr_deriv ?_; norm_num
    exact h4.inv (pow_ne_zero 4 (by simp [x]; norm_num))
  have hdt0 : deriv (fun s ↦ flrwPaperSolT0 1 1 1 1 s (x.1 1)) (x.1 0) =
      -22 / (3 / 2 : ℝ) ^ 5 := by
    rw [ht0_eq.deriv_eq, (hd_pow.const_mul (11 / 2 : ℝ)).deriv]
    simp [x]; norm_num
  rw [hdt0, hda, hx0, hx1] at hk0
  simp only [a, flrwPaperSolA_def, flrwPaperSolT0_def, flrwPaperSolR0_def,
    flrwPaperSolT0Small_def, flrwPaperSolT1_def, flrwPaperSolT1Small_def, flrwPaperSolR1_def,
    flrwPaperSolT2_def, flrwPaperSolT2Small_def] at hk0
  norm_num at hk0

/-- Concrete witness and global repair for the `(0, 0)` Einstein equation and WEC: the paper's
separable solution (`k = K = k₁ = C₂ = κ = 1`) fails `einsteinOp g x = κ • flrwStressOp` and
violates `WeakEnergyCondition` on `flrwDomain`, while the repaired `flrwTrueSolT0` satisfies
the full Einstein + conservation + WEC system on `flrwPhysicalDomain 1`. -/
theorem flrw_paperE00_and_wec_erratum :
    let a := flrwPaperSolA 1 1
    let ha := contDiffOn_flrwPaperSolA 1 1
    let ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t := fun t ht ↦ by
      simp only [a, flrwPaperSolA_def]; linarith [ht.1]
    let hu : ∀ t ∈ Ioo 0 1, (1 : ℝ) * 1 + t ≠ 0 := fun t ht ↦ by linarith [ht.1]
    let x : flrwDomain := ⟨![1 / 2, 2, Real.pi / 2, 0], ⟨by norm_num, by norm_num⟩, by norm_num,
      by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
      by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩
    let g := exoticFLRWMetricOn flrwDomain Subset.rfl a ha ha_pos;
    einsteinOp g x ≠
        (1 : ℝ) • flrwStressOp flrwDomain (flrwPaperSolT0 1 1 1 1)
          (flrwPaperSolT1 1 1 1 1) (flrwPaperSolT2 1 1 1 1) x ∧
      ¬ WeakEnergyCondition (exoticFLRWMetric a ha ha_pos)
        (flrwStressBilin a ha (flrwPaperSolT0 1 1 1 1) (flrwPaperSolT1 1 1 1 1)
          (flrwPaperSolT2 1 1 1 1)
          (contDiffOn_uncurry_flrwPaperSolT0 one_ne_zero one_ne_zero hu)
          (contDiffOn_uncurry_flrwPaperSolT1 one_ne_zero one_ne_zero hu)
          (contDiffOn_uncurry_flrwPaperSolT2 one_ne_zero one_ne_zero hu)) ∧
      ((flrwPhysicalDomain 1 : Set (Fin 4 → ℝ)).Nonempty ∧
        (∀ y : flrwPhysicalDomain 1,
          einsteinOp (exoticFLRWMetricOn (flrwPhysicalDomain 1) (flrwPhysicalDomain_subset 1)
            a ha ha_pos) y =
          (1 : ℝ) • flrwStressOp (flrwPhysicalDomain 1) (flrwTrueSolT0 1 1 1)
            (flrwPaperSolT1 1 1 1 1) (flrwPaperSolT2 1 1 1 1) y) ∧
        WeakEnergyCondition
          (exoticFLRWMetricOn (flrwPhysicalDomain 1) (flrwPhysicalDomain_subset 1) a ha ha_pos)
          (flrwStressBilinOn (flrwPhysicalDomain 1) (flrwPhysicalDomain_subset 1) a ha
            (flrwTrueSolT0 1 1 1) (flrwPaperSolT1 1 1 1 1) (flrwPaperSolT2 1 1 1 1)
            (contDiffOn_uncurry_flrwTrueSolT0 one_ne_zero hu)
            (contDiffOn_uncurry_flrwPaperSolT1 one_ne_zero one_ne_zero hu)
            (contDiffOn_uncurry_flrwPaperSolT2 one_ne_zero one_ne_zero hu))) := by
  intro a ha ha_pos hu x g
  have hwec_fail := flrwPaperSol_violates_wec (k := 1) (K := 1) (k₁ := 1) (C₂ := 1) (κ := 1)
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero ha_pos
  have hrep := flrwTrueSol_selfConsistent_wec_model (K := 1) (k₁ := 1) (C₂ := 1) (κ := 1)
    one_ne_zero zero_lt_one zero_le_one zero_lt_one
  dsimp only at hrep
  refine ⟨fun heq ↦ ?_, hwec_fail, hrep.1, hrep.2.2.1, hrep.2.2.2.2⟩
  rw [flrw_einstein_eq_kappa_stress_iff] at heq
  have he0 := heq.1
  have hda : deriv a (x.1 0) = 1 := by
    simpa using congrFun (deriv_flrwPaperSolA 1 1) (x.1 0)
  have hx0 : x.1 0 = 1 / 2 := rfl
  have hx1 : x.1 1 = 2 := rfl
  rw [hda, hx0, hx1] at he0
  simp only [a, flrwPaperSolA_def, flrwPaperSolT0_def, flrwPaperSolR0_def,
    flrwPaperSolT0Small_def] at he0
  norm_num at he0

/-- Discrepancy and exact repair for the exterior `(t, r)` pullback of the Exotic Kruskal metric:
the pulled-back `g_{tt}` differs everywhere in `r > 2 G m` by `1 / 2`, and both `g_{tt}` and
`g_{rr}` disagree with the paper's displayed formula at `(G, m, b, r) = (1, 1, 1, 4)`. -/
theorem kruskal_exterior_pullback_erratum :
    (∀ G m b r : ℝ, 0 < G → 0 < m → b ≠ 0 → 2 * G * m < r →
        exoticKruskalPullback_gtt G m b r ≠ exoticKruskalPaperExterior_gtt G m b r) ∧
      (exoticKruskalPullback_gtt 1 1 1 4 ≠ exoticKruskalPaperExterior_gtt 1 1 1 4 ∧
        exoticKruskalPullback_grr 1 1 1 4 ≠ exoticKruskalPaperExterior_grr 1 1 1 4) ∧
      (∀ {G m b : ℝ}, 0 < G → 0 < m → b ≠ 0 → ∀ t : ℝ, ∀ {r : ℝ}, 2 * G * m < r →
        ((16 * G ^ 2 * m ^ 2) / b) *
          (-(deriv (fun t' : ℝ ↦ kruskalT G m t' r) t) ^ 2 +
            (deriv (fun t' : ℝ ↦ kruskalR G m t' r) t) ^ 2) = exoticKruskalPullback_gtt G m b r ∧
        ((16 * G ^ 2 * m ^ 2) / b) *
          (-(deriv (fun r' : ℝ ↦ kruskalT G m t r') r) ^ 2 +
            (deriv (fun r' : ℝ ↦ kruskalR G m t r') r) ^ 2) =
          exoticKruskalPullback_grr G m b r) := by
  have hne := exoticKruskal_pullback_ne_paper_eq333
  refine ⟨hne.1, hne.2.2, fun {G m b} hG hm hb t {r} hr ↦ ?_⟩
  have hok := exoticKruskal_pullback_eq hG hm hb t hr
  exact ⟨hok.1, hok.2.1⟩

/-- Concrete witness at constant `f ≡ 2, g_n = 1` comparing the exact Barriola--Vilenkin pullback
under `√(f₀ g_n)` (`barriolaVilenkinMap`, giving `-2 dt² + 2 dr²`) against the un-square-rooted
ansatz (`dt̄ = 2 dt, dr̄ = 2 dr`, giving `-4 dt² + 4 dr²`). -/
theorem conformalSurf_barriolaVilenkin_erratum :
    let Φ := barriolaVilenkinMap (2 * 1) (by norm_num)
    let x : conformalSurfDomain := ⟨![0, 1, Real.pi / 2, 0], zero_lt_one,
      ⟨by simpa using Real.pi_div_two_pos, by simpa using half_lt_self Real.pi_pos⟩⟩
    let u₀ := coordFrameVec conformalSurfDomain x 0
    let u₁ := coordFrameVec conformalSurfDomain x 1
    barriolaVilenkinMetric (1 / 2) (by norm_num) (Φ x)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Φ x u₀)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Φ x u₀) = -2 ∧
      barriolaVilenkinMetric (1 / 2) (by norm_num) (Φ x)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Φ x u₁)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Φ x u₁) = 2 ∧
      (let dtBar : (Fin 4 → ℝ) → ℝ := fun w ↦ (2 : ℝ) * 1 * w 0;
       let drBar : (Fin 4 → ℝ) → ℝ := fun w ↦
         deriv (fun _ : ℝ ↦ (2 : ℝ)) 0 * 1 * 1 * w 0 + 2 * 1 * w 1;
       -(dtBar (Pi.single 0 1) * dtBar (Pi.single 0 1)) +
           drBar (Pi.single 0 1) * drBar (Pi.single 0 1) = -4 ∧
         -(dtBar (Pi.single 1 1) * dtBar (Pi.single 1 1)) +
           drBar (Pi.single 1 1) * drBar (Pi.single 1 1) = 4) ∧
      (-4 : ℝ) ≠ -2 ∧ (4 : ℝ) ≠ 2 := by
  intro Φ x u₀ u₁
  have hpb0 := barriolaVilenkin_pullback_eq (f₀ := 2) (gn := 1) (Δ := 1 / 2)
    (by norm_num) (by norm_num) x u₀ u₀
  have hpb1 := barriolaVilenkin_pullback_eq (f₀ := 2) (gn := 1) (Δ := 1 / 2)
    (by norm_num) (by norm_num) x u₁ u₁
  rw [conformalSurfMetric_coordFrameVec] at hpb0 hpb1
  have hm0 : conformalSurfMat (fun _ : ℝ ↦ (2 : ℝ)) 1 x.1 0 0 = -2 := by
    simp only [conformalSurfMat_apply, ↓reduceIte, conformalSurfDiag_zero]; norm_num
  have hm1 : conformalSurfMat (fun _ : ℝ ↦ (2 : ℝ)) 1 x.1 1 1 = 2 := by
    simp only [conformalSurfMat_apply, ↓reduceIte, conformalSurfDiag_one]; norm_num
  rw [hm0] at hpb0
  rw [hm1] at hpb1
  refine ⟨hpb0, hpb1, ?_, by norm_num, by norm_num⟩
  have hd : deriv (fun _ : ℝ ↦ (2 : ℝ)) 0 = 0 := deriv_const 0 2
  refine ⟨by simp [hd]; norm_num, by simp [hd]; norm_num⟩

/-- Counterexample showing that for non-constant `f(t) = t² + 1`, `g_n = 1` at `t = 0`, the
conformal surface scalar curvature converges to `2 ≠ 0` as `r → ∞`, so asymptotic flatness
`R → 0` requires `f f'' - (f')² = 0` rather than holding for arbitrary `f(t)`. -/
theorem conformalSurf_scalarCurvature_asymptotic_erratum :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 + 1
    have hf : ContDiff ℝ ∞ f := (contDiff_id.pow 2).add contDiff_const
    have hpos : ∀ t : ℝ, 0 < f t * 1 := fun t ↦ by simp only [f, mul_one]; positivity
    let g := conformalSurfMetric f 1 hf hpos
    Tendsto (fun r : ℝ ↦ @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature
      _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) conformalSurfDomain _ _ _ _
      g g.leviCivitaConnection
      (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl)
      ⟨![0, max r 1, Real.pi / 2, 0], by
        refine ⟨by simp only [Matrix.cons_val]; exact lt_of_lt_of_le zero_lt_one (le_max_right r 1),
          ⟨by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
           by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩⟩⟩) atTop (𝓝 2) := by
  intro f hf hpos g
  have hf0 : f 0 = 1 := by norm_num [f]
  have hdf0 : deriv f 0 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * (0 : ℝ)) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const 1)
    change deriv (fun t : ℝ ↦ t ^ 2 + 1) 0 = 0
    rw [h1.deriv]; norm_num
  have hd2f0 : deriv (deriv f) 0 = 2 := by
    have hd : deriv f = fun t : ℝ ↦ 2 * t := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).add_const 1)
      exact h1.deriv
    have h2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    rw [hd]; exact h2.deriv
  have ht := conformalSurf_scalarCurvature_tendsto_atTop (f := f) (gn := 1) (t := 0)
    (by simp [hf0]) one_ne_zero
  rw [hf0, hdf0, hd2f0] at ht
  have ht2 : Tendsto (fun r : ℝ ↦
      (2 * 1 * 1 ^ 3 - r ^ 2 * 0 ^ 2 + r ^ 2 * 1 * 2 - 2 * 1 ^ 2) /
        (1 * r ^ 2 * 1 ^ 3)) atTop (𝓝 2) := by
    simpa using ht
  refine ht2.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hcurv := conformalSurf_scalarCurvature f 1 hf hpos
    ⟨![0, max r 1, Real.pi / 2, 0],
      ⟨by simp only [Matrix.cons_val]; exact lt_of_lt_of_le zero_lt_one (le_max_right r 1),
       ⟨by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
        by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩⟩⟩
  rw [hcurv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_left hr1, hf0, hdf0, hd2f0]

/-- Concrete non-vacuous check of the `(2, 2)` Einstein coefficient for `f(t) = t + 1, g_n = 1` at
`t = 0, r = 1`:
1. The intrinsic `(2, 2)` Einstein component `(einsteinOp g)^2_2` equals `1 / 2`, which is
   genuinely satisfied by `(T0, T1, T2) = (0, 0, fun _ _ ↦ 1 / 2)` (solving both the intrinsic
   `(2, 2)` operator equation and the repaired L386 equation with `2 g_n`), whereas substituting
   `b = 2` into L386 yields `-1 / 4 ≠ 0`.
2. For any `T0, T1, T2` satisfying the intrinsic `(2, 2)` Einstein equation
   `(einsteinOp g)^2_2 = 1 * (surfStressOp)^2_2`, we get `T2 0 1 = 1 / 2`, contrasting with `1 / 4`
   from the printed `b = 2` denominator. -/
theorem conformalSurf_einstein_T2_typo_erratum :
    let U : Opens (Fin 4 → ℝ) := conformalSurfSlab (-1 / 2) 1
    let f : ℝ → ℝ := fun t ↦ t + 1
    have hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 0)) U :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.add
        contDiff_const).contDiffOn
    have hpos : ∀ x ∈ U, 0 < f (x 0) * 1 := fun x hx ↦ by
      have ht := (mem_conformalSurfSlab_iff.mp hx).1
      simp only [f, mul_one]; linarith [ht.1]
    let g := conformalSurfMetricOn U (fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.1)
      (fun _ hx ↦ (mem_conformalSurfSlab_iff.mp hx).2.2) f 1 hf hpos
    let x : U := ⟨![0, 1, Real.pi / 2, 0], mem_conformalSurfSlab_iff.mpr
      ⟨⟨by norm_num, by norm_num⟩, zero_lt_one,
        ⟨by simpa using Real.pi_div_two_pos, by simpa using half_lt_self Real.pi_pos⟩⟩⟩
    (coordBasis U x).repr (einsteinOp g x (coordFrameVec U x 2)) 2 = 1 / 2 ∧
      (let T2w : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2;
       (coordBasis U x).repr (einsteinOp g x (coordFrameVec U x 2)) 2 =
         (1 : ℝ) * (coordBasis U x).repr
           (surfStressOp (fun _ _ ↦ 0) (fun _ _ ↦ 0) T2w U x (coordFrameVec U x 2)) 2 ∧
       -(1 : ℝ) * (x.1 1) ^ 2 * T2w 0 1 +
         (x.1 1) ^ 2 * deriv f 0 ^ 2 / (2 * (1 : ℝ) * f 0 ^ 3) -
         (x.1 1) ^ 2 * deriv (deriv f) 0 / (2 * (1 : ℝ) * f 0 ^ 2) = 0 ∧
       -(1 : ℝ) * (x.1 1) ^ 2 * T2w 0 1 +
         (x.1 1) ^ 2 * deriv f 0 ^ 2 / (2 * (2 : ℝ) * f 0 ^ 3) -
         (x.1 1) ^ 2 * deriv (deriv f) 0 / (2 * (2 : ℝ) * f 0 ^ 2) = -1 / 4 ∧
       (-1 / 4 : ℝ) ≠ 0) ∧
      ∀ T0 T1 T2 : ℝ → ℝ → ℝ,
        (coordBasis U x).repr (einsteinOp g x (coordFrameVec U x 2)) 2 =
          (1 : ℝ) * (coordBasis U x).repr
            (surfStressOp T0 T1 T2 U x (coordFrameVec U x 2)) 2 →
        T2 0 1 = 1 / 2 ∧
          (1 : ℝ) ^ 2 * deriv f 0 ^ 2 / (2 * (2 : ℝ) * f 0 ^ 3) -
            1 ^ 2 * deriv (deriv f) 0 / (2 * (2 : ℝ) * f 0 ^ 2) = 1 / 4 ∧
          (1 / 2 : ℝ) ≠ 1 / 4 := by
  intro U f hf hpos g x
  have hdf : deriv f 0 = 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).add_const 1
    exact h1.deriv
  have hd2f : deriv (deriv f) 0 = 0 := by
    have hd : deriv f = fun _ ↦ 1 := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
        simpa using (hasDerivAt_id t).add_const 1
      exact h1.deriv
    rw [hd, deriv_const]
  have hf0 : f 0 = 1 := by norm_num [f]
  have hx0 : x.1 0 = 0 := rfl
  have hx1 : x.1 1 = 1 := rfl
  have h22 : (coordBasis U x).repr (einsteinOp g x (coordFrameVec U x 2)) 2 = 1 / 2 := by
    rw [conformalSurfOn_einsteinOp_22, hx0, hdf, hd2f, hf0]
    norm_num
  refine ⟨h22, ?_, ?_⟩
  · intro T2w
    refine ⟨?_, ?_, ?_, by norm_num⟩
    · rw [h22, coordBasis_repr_surfStressOp]
      simp [T2w]
    · rw [hx1, hdf, hd2f, hf0]; norm_num [T2w]
    · rw [hx1, hdf, hd2f, hf0]; norm_num [T2w]
  · intro T0 T1 T2 heq
    rw [h22, coordBasis_repr_surfStressOp, hx0, hx1] at heq
    simp at heq
    refine ⟨by linarith, ?_, by norm_num⟩
    rw [hdf, hd2f, hf0]; norm_num

/-- Concrete witness for the omitted `+ p g_{ab}` term in the anisotropic fluid decomposition:
at `F = 1, r = 1, θ = π/2, ρ = 1, p = 1, S = √3`, the full tensor `(ρ + p) u_a u_b + p g_{ab} +
π_{ab}` has `T^2_2 = 0`, whereas `(ρ + p) u_a u_b + π_{ab}` gives `T^2_2 = -1 ≠ 0`. -/
theorem conformalSurf_anisotropic_fluid_erratum :
    let F : ℝ := 1
    let r : ℝ := 1
    let θ : ℝ := Real.pi / 2
    let S : ℝ := Real.sqrt 3
    let TfullMix22 := ∑ c : Fin 4, surfJetInvG F r θ 2 c *
      anisotropicFluidMat F r θ 1 1 S c 2
    let TnoPressureMat (a b : Fin 4) : ℝ :=
      (1 + 1) * comovingTimelikeCovec F a * comovingTimelikeCovec F b +
        anisotropicStressMat F r θ S a b
    let TnoPressureMix22 := ∑ c : Fin 4, surfJetInvG F r θ 2 c * TnoPressureMat c 2
    TfullMix22 = 0 ∧ TnoPressureMix22 = -1 ∧ (-1 : ℝ) ≠ 0 := by
  intro F r θ S TfullMix22 TnoPressureMat TnoPressureMix22
  have hs : Real.sin θ ≠ 0 := by simp [θ]
  have hfull := anisotropicFluidMixed_diag (F := F) (r := r) (θ := θ) (ρ := 1) (p := 1) (S := S)
    zero_lt_one one_ne_zero hs
  dsimp only at hfull
  have hfull0 : TfullMix22 = 0 := hfull.2.2.2.2.mpr (by simp [S])
  have hnoP : TnoPressureMix22 = -1 := by
    simp only [TnoPressureMix22, TnoPressureMat, Fin.sum_univ_four, surfJetInvG_apply,
      anisotropicStressMat_apply, surfJetG_apply, comovingTimelikeCovec_apply,
      comovingRadialCovec_apply, Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      F, r, θ, S]
    norm_num
  exact ⟨hfull0, hnoP, by norm_num⟩

/-- Literal displayed `β`-model formula without the radial square: `ρ₀ (1 + r / r_c)^(-3β/2)`. -/
@[expose] def betaModelDisplayedDen (ρ₀ rc β r : ℝ) : ℝ := ρ₀ * (1 + r / rc) ^ (-3 * β / 2)

/-- Literal displayed NFW formula without the reciprocal power on `r / r_c`:
`ρ₀ (r / r_c) (1 + r / r_c)^(-2)`. -/
@[expose] def nfwDisplayedDen (ρ₀ rc r : ℝ) : ℝ := ρ₀ * ((r / rc) * (1 + r / rc) ^ (-2 : ℝ))

/-- Log-log asymptotic slope witness for halo density profiles:
1. The literal displayed `β`-model without `(r / r_c)^2` has asymptotic slope `-3β / 2`
   (`= -1.2 > -2` at `β = 0.8`), contrasting with the standard `β`-model slope `-3β`
   (`= -2.4 < -2` at `β = 0.8`).
2. The literal displayed NFW formula without `(r / r_c)^(-1)` has outer slope `-1` (and vanishes as
   `r → 0⁺`), contrasting with the standard NFW outer slope `-3` and inner cusp `-1`. -/
theorem halo_profiles_slope_erratum {ρ₀ rc β : ℝ} (hρ₀ : 0 < ρ₀) (hrc : 0 < rc) :
    Tendsto (fun r : ℝ ↦ Real.log (betaModelDisplayedDen ρ₀ rc β r) / Real.log r)
        atTop (𝓝 (-3 * β / 2)) ∧
      Tendsto (fun r : ℝ ↦ Real.log (betaModelDensity ρ₀ rc β r) / Real.log r)
        atTop (𝓝 (-3 * β)) ∧
      (-2 : ℝ) < -3 * (0.8 : ℝ) / 2 ∧ -3 * (0.8 : ℝ) < -2 ∧
      Tendsto (fun r : ℝ ↦ Real.log (nfwDisplayedDen ρ₀ rc r) / Real.log r) atTop (𝓝 (-1)) ∧
      Tendsto (fun r : ℝ ↦ Real.log (nfwDensity ρ₀ rc r) / Real.log r) atTop (𝓝 (-3)) ∧
      Tendsto (fun r : ℝ ↦ nfwDisplayedDen ρ₀ rc r) (𝓝[>] 0) (𝓝 0) := by
  have hbeta_disp :
      Tendsto (fun r : ℝ ↦ Real.log (betaModelDisplayedDen ρ₀ rc β r) / Real.log r)
        atTop (𝓝 (-3 * β / 2)) := by
    have hinner : Tendsto (fun r : ℝ ↦ rc / r + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := rc).div_atTop tendsto_id).add tendsto_const_nhds
    have hlog_inner : Tendsto (fun r : ℝ ↦ Real.log (rc / r + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hinner)
    have hnum : Tendsto (fun r : ℝ ↦
        Real.log ρ₀ + (-3 * β / 2) * (-Real.log rc + Real.log (rc / r + 1)))
        atTop (𝓝 (Real.log ρ₀ + (-3 * β / 2) * (-Real.log rc + 0))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.add hlog_inner).const_mul (-3 * β / 2))
    have hlim : Tendsto (fun r : ℝ ↦
        -3 * β / 2 +
          (Real.log ρ₀ + (-3 * β / 2) * (-Real.log rc + Real.log (rc / r + 1))) / Real.log r)
        atTop (𝓝 (-3 * β / 2)) := by
      simpa using tendsto_const_nhds.add (hnum.div_atTop Real.tendsto_log_atTop)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hlogr : Real.log r ≠ 0 := (Real.log_pos hr1).ne'
    have h1r_pos : 0 < 1 + r / rc := by positivity
    have hfac : 1 + r / rc = (r / rc) * (rc / r + 1) := by field_simp [hrc.ne', hr_pos.ne']
    dsimp only [betaModelDisplayedDen]
    rw [Real.log_mul hρ₀.ne' (Real.rpow_pos_of_pos h1r_pos _).ne', Real.log_rpow h1r_pos, hfac,
      Real.log_mul (div_pos hr_pos hrc).ne' (by positivity), Real.log_div hr_pos.ne' hrc.ne',
      add_div' _ _ _ hlogr]
    congr 1; ring
  have hnfw_disp :
      Tendsto (fun r : ℝ ↦ Real.log (nfwDisplayedDen ρ₀ rc r) / Real.log r) atTop (𝓝 (-1)) := by
    have hinner : Tendsto (fun r : ℝ ↦ rc / r + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := rc).div_atTop tendsto_id).add tendsto_const_nhds
    have hlog_inner : Tendsto (fun r : ℝ ↦ Real.log (rc / r + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hinner)
    have hnum : Tendsto (fun r : ℝ ↦ Real.log ρ₀ + Real.log rc - 2 * Real.log (rc / r + 1))
        atTop (𝓝 (Real.log ρ₀ + Real.log rc - 2 * 0)) :=
      tendsto_const_nhds.sub (hlog_inner.const_mul 2)
    have hlim : Tendsto (fun r : ℝ ↦
        -1 + (Real.log ρ₀ + Real.log rc - 2 * Real.log (rc / r + 1)) / Real.log r)
        atTop (𝓝 (-1)) := by
      simpa using tendsto_const_nhds.add (hnum.div_atTop Real.tendsto_log_atTop)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hlogr : Real.log r ≠ 0 := (Real.log_pos hr1).ne'
    have hrrc_pos : 0 < r / rc := div_pos hr_pos hrc
    have h1r_pos : 0 < 1 + r / rc := by positivity
    have hfac : 1 + r / rc = (r / rc) * (rc / r + 1) := by field_simp [hrc.ne', hr_pos.ne']
    dsimp only [nfwDisplayedDen]
    rw [Real.log_mul hρ₀.ne' (mul_pos hrrc_pos (Real.rpow_pos_of_pos h1r_pos _)).ne',
      Real.log_mul hrrc_pos.ne' (Real.rpow_pos_of_pos h1r_pos _).ne',
      Real.log_rpow h1r_pos, hfac, Real.log_mul hrrc_pos.ne' (by positivity),
      Real.log_div hr_pos.ne' hrc.ne', add_div' _ _ _ hlogr]
    congr 1; ring
  have hnfw_zero : Tendsto (fun r : ℝ ↦ nfwDisplayedDen ρ₀ rc r) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r / rc) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto.div_const rc
    have h1 : Tendsto (fun r : ℝ ↦ (1 + r / rc) ^ (-2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      have hb : Tendsto (fun r : ℝ ↦ 1 + r / rc) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.add h0
      have hc : ContinuousAt (fun u : ℝ ↦ u ^ (-2 : ℝ)) 1 :=
        Real.continuousAt_rpow_const 1 (-2 : ℝ) (Or.inl one_ne_zero)
      simpa [Function.comp_def] using hc.tendsto.comp hb
    simpa [nfwDisplayedDen] using (tendsto_const_nhds (x := ρ₀)).mul (h0.mul h1)
  exact ⟨hbeta_disp, betaModelDensity_log_slope hρ₀ hrc, by norm_num, by norm_num,
    hnfw_disp, nfwDensity_log_slope_atTop hρ₀ hrc, hnfw_zero⟩

/-- Discrepancy and exact pullback repair for the Section 4 (`L144`) monopole solid-angle
deficit: for static `a(t) = a₀ > 0` and `α = ½ k^(n/2)` (`k > 0`), the radial rescaling
`flrwMonopoleMap (a₀ * √α)` pulls `monopoleSpatialMetric Δ` back to `a₀² • flrwSpatialMetric α`
when `1 - Δ = α⁻¹ = 2 k^(-n/2)`, yielding total solid-angle deficit `4π (1 - 2 k^(-n/2))`
rather than the displayed `π (1 - k^(-n/2))` (e.g. `-4π ≠ 0` at `n = 0, k = 1`, and
`2π ≠ 3π/4` at `n = 2, k = 4`). -/
theorem flrw_monopole_deficit_erratum :
    (∀ {a₀ k Δ : ℝ} (ha₀ : 0 < a₀) (hk : 0 < k) (n : ℤ)
      (hΔ_eq : 1 - Δ = ((1 / 2 : ℝ) * k ^ ((n : ℝ) / 2))⁻¹),
      let α := (1 / 2 : ℝ) * k ^ ((n : ℝ) / 2)
      let hα : 0 < α := mul_pos (by norm_num) (Real.rpow_pos_of_pos hk _)
      let hΔ : 0 < 1 - Δ := hΔ_eq ▸ inv_pos.mpr hα
      let Φ := flrwMonopoleMap (a₀ * Real.sqrt α) (mul_pos ha₀ (Real.sqrt_pos.mpr hα))
      (∀ (y : flrwSpatialSlice) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y),
        (monopoleSpatialMetric Δ hΔ).inner (Φ y)
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) Φ y u)
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) Φ y v) =
          a₀ ^ 2 * (flrwSpatialMetric α hα).inner y u v) ∧
      1 - Δ = 2 * k ^ (-(n : ℝ) / 2) ∧
      4 * Real.pi * Δ = 4 * Real.pi * (1 - 2 * k ^ (-(n : ℝ) / 2))) ∧
      4 * Real.pi * (1 - 2 * (1 : ℝ) ^ (-((0 : ℤ) : ℝ) / 2)) = -4 * Real.pi ∧
      Real.pi * (1 - (1 : ℝ) ^ (-((0 : ℤ) : ℝ) / 2)) = 0 ∧
      (-4 * Real.pi : ℝ) ≠ 0 ∧
      4 * Real.pi * (1 - 2 * (4 : ℝ) ^ (-((2 : ℤ) : ℝ) / 2)) = 2 * Real.pi ∧
      Real.pi * (1 - (4 : ℝ) ^ (-((2 : ℤ) : ℝ) / 2)) = (3 / 4 : ℝ) * Real.pi ∧
      (2 * Real.pi : ℝ) ≠ (3 / 4 : ℝ) * Real.pi := by
  refine ⟨fun {a₀ k Δ} ha₀ hk n hΔ_eq ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα hΔ Φ
    have hdef := flrwMonopole_solidAngle_deficit hk n hΔ_eq
    refine ⟨fun y u v ↦ flrwSpatialMetric_monopole_pullback ha₀ hα hΔ_eq y u v,
      hdef.1, hdef.2.2⟩
  · simp; ring
  · simp
  · exact mul_ne_zero (by norm_num) Real.pi_ne_zero
  · rw [show (-((2 : ℤ) : ℝ) / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring
  · rw [show (-((2 : ℤ) : ℝ) / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring
  · intro h; apply Real.pi_ne_zero; linarith

/-- Exact factorization and sign analysis of `T₀ + T₁` in Section 5 (`L289–292`):
1. `flrwPaperSolT0 + flrwPaperSolT1` has factored numerator
   `(k₁² - r²)(t + C₂ k₁)² + 2 k₁² (3 r² - k₁²)`.
2. Contrary to the claim that `T₀ + T₁ > 0` holds everywhere for `√2 < C₂ < √6` and `r < k₁`,
   when `3 r² < k₁²` and `t < 0` is near `-C₂ k₁` (`k = K = k₁ = κ = 1`, `C₂ = 2`, `r = 1/2`,
   `t = -19/10`), `T₀ + T₁ < 0`.
3. Contrary to the claim that `r < k₁` is disjoint from the density-positivity region
   `3 r² > k₁²`, on the nonempty shell `k₁ / √3 < r < k₁` (witnessed by `r = 4/5`, `k₁ = 1`,
   `C₂ = 2`), both `T₀ > 0` and `T₀ + T₁ > 0` hold for every `t ≠ -2`. -/
theorem flrwPaperSol_T0_add_T1_erratum :
    (∀ {k K k₁ C₂ κ t r : ℝ}, k ≠ 0 → K ≠ 0 → κ ≠ 0 → r ≠ 0 →
      flrwPaperSolT0 k k₁ C₂ κ t r + flrwPaperSolT1 K k₁ C₂ κ t r =
        ((k₁ ^ 2 - r ^ 2) * (t + C₂ * k₁) ^ 2 + 2 * k₁ ^ 2 * (3 * r ^ 2 - k₁ ^ 2)) /
          (κ * r ^ 2 * (C₂ * k₁ + t) ^ 4)) ∧
      (Real.sqrt 2 < (2 : ℝ) ∧ (2 : ℝ) < Real.sqrt 6 ∧ (1 / 2 : ℝ) < 1 ∧
        flrwPaperSolT0 1 1 2 1 (-19 / 10) (1 / 2) +
          flrwPaperSolT1 1 1 2 1 (-19 / 10) (1 / 2) < 0) ∧
      (((1 : ℝ) ^ 2 < 3 * (4 / 5 : ℝ) ^ 2 ∧ (4 / 5 : ℝ) < 1) ∧
        ∀ t : ℝ, (2 : ℝ) * 1 + t ≠ 0 →
          0 < flrwPaperSolT0 1 1 2 1 t (4 / 5) ∧
            0 < flrwPaperSolT0 1 1 2 1 t (4 / 5) +
              flrwPaperSolT1 1 1 2 1 t (4 / 5)) := by
  have hfact : ∀ {k K k₁ C₂ κ t r : ℝ}, k ≠ 0 → K ≠ 0 → κ ≠ 0 → r ≠ 0 →
      flrwPaperSolT0 k k₁ C₂ κ t r + flrwPaperSolT1 K k₁ C₂ κ t r =
        ((k₁ ^ 2 - r ^ 2) * (t + C₂ * k₁) ^ 2 + 2 * k₁ ^ 2 * (3 * r ^ 2 - k₁ ^ 2)) /
          (κ * r ^ 2 * (C₂ * k₁ + t) ^ 4) := by
    intro k K k₁ C₂ κ t r hk hK hκ hr
    rw [flrwPaperSol_T0_add_T1 hk hK hκ hr]
    congr 1 <;> ring
  refine ⟨fun {k K k₁ C₂ κ t r} hk hK hκ hr ↦ hfact hk hK hκ hr, ?_, ?_⟩
  · have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt 2 < (2 : ℝ) := by
      rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h6 : (2 : ℝ) < Real.sqrt 6 := by
      rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine ⟨h2, h6, by norm_num, ?_⟩
    rw [hfact one_ne_zero one_ne_zero one_ne_zero (by norm_num)]
    norm_num
  · refine ⟨⟨by norm_num, by norm_num⟩, fun t ht ↦ ?_⟩
    have hT0 : 0 < flrwPaperSolT0 1 1 2 1 t (4 / 5) :=
      (flrwPaperSolT0_pos_iff one_ne_zero one_ne_zero zero_lt_one (by norm_num) ht).mpr
        (by norm_num)
    refine ⟨hT0, ?_⟩
    rw [hfact one_ne_zero one_ne_zero one_ne_zero (by norm_num)]
    have hnum : 0 < ((1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) * (t + 2 * 1) ^ 2 +
        2 * 1 ^ 2 * (3 * (4 / 5 : ℝ) ^ 2 - 1 ^ 2) := by
      have hsq : 0 ≤ (t + 2 * 1) ^ 2 := sq_nonneg _
      nlinarith
    have hden : 0 < (1 : ℝ) * (4 / 5 : ℝ) ^ 2 * (2 * 1 + t) ^ 4 := by
      have hsq : 0 < ((2 * 1 + t) ^ 2) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 2 ht)
      have h4 : 0 < (2 * 1 + t) ^ 4 := by
        linarith [show ((2 * 1 + t) ^ 2) ^ 2 = (2 * 1 + t) ^ 4 by ring]
      positivity
    exact div_pos hnum hden

end

end Papers.arxiv_2109_00477
