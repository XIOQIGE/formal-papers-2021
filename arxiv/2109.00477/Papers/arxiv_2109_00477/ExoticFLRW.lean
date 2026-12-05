module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_00477.EndPeriodicZTransform
public import Papers.arxiv_2109_00477.SpacetimeCurvature
public import PaperLib.Geometry.RobertsonWalker.Spacetime

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Exotic Friedmann–Lemaître–Robertson–Walker Spacetime and Intrinsic Curvature

Formalization of the exotic Friedmann–Lemaître–Robertson–Walker (FLRW) spacetime metric,
Z-transformation contour integrals, intrinsic scalar and Einstein curvature, and perfect-fluid
inconsistency under standard Lean axioms:

* **Z-transform contour integrals**: exact Cauchy contour evaluation of the radial and temporal
  FLRW components on the inner disk (`|k| s² < 1`) and outer annulus (`|k| s² > 1`), together
  with the individual simple-pole residues at `±1/√k` and dimensional reduction `4 → 3` for
  `n ≠ 0`.
* **Canonical Lorentzian & GRW carriers**: `anisotropicFLRWMetric` and `exoticFLRWMetric` on
  `flrwDomain` as `ContMDiffNondegenerateMetric` with signature `(3, 1)` (`IsLorentzianMetric 3`),
  the spatial Riemannian 3-metrics `flrwSpatialMetric` / `monopoleSpatialMetric`, the generalized
  Robertson–Walker warped product `exoticFLRW_grwWarpedMetric` on
  `flrwTimeSlice × flrwSpatialSlice`, and the smooth bijective local isometry
  `isLocalIsometry_flrwSplit`.
* **Intrinsic curvature & non-vacuum**: exact Levi-Civita Christoffel, Ricci, scalar curvature,
  and mixed Einstein operator formulas via `SpacetimeCurvature`, proving `R ≠ 0` and
  `ricciTensor ≠ 0` even for static `a(t) = a₀`.
* **Perfect-fluid inconsistency**: isotropic pressures `P_r = P_θ` force `1 / (r² a(t)²) = 0`,
  contradicting `r > 0, a(t) > 0`, and static density satisfies `8π ρ = -Λ - 1/(r² a₀²) < 0`
  for `Λ ≥ 0`.

## Main declarations

* `Papers.arxiv_2109_00477.flrwGrr_inner_contour_eq_even`,
  `Papers.arxiv_2109_00477.flrwGrr_inner_contour_eq_odd`,
  `Papers.arxiv_2109_00477.flrwGrr_inner_contour_eq_neg`,
  `Papers.arxiv_2109_00477.flrwGrr_outer_contour_eq`,
  `Papers.arxiv_2109_00477.flrwGtt_contour_eq`
* `Papers.arxiv_2109_00477.flrwDomain`,
  `Papers.arxiv_2109_00477.exoticFLRWMetric`,
  `Papers.arxiv_2109_00477.flrwSpatialMetric`,
  `Papers.arxiv_2109_00477.monopoleSpatialMetric`,
  `Papers.arxiv_2109_00477.isLorentzianMetric_exoticFLRWMetric`,
  `Papers.arxiv_2109_00477.exoticFLRW_grwWarpedMetric`,
  `Papers.arxiv_2109_00477.isLocalIsometry_flrwSplit`
* `Papers.arxiv_2109_00477.anisotropicFLRW_scalarCurvature`,
  `Papers.arxiv_2109_00477.exoticFLRW_scalarCurvature`,
  `Papers.arxiv_2109_00477.exoticFLRW_non_vacuum`,
  `Papers.arxiv_2109_00477.exoticFLRW_einsteinOp_eq`
* `Papers.arxiv_2109_00477.exoticFLRW_perfectFluid_inconsistent`,
  `Papers.arxiv_2109_00477.exoticFLRW_static_perfectFluid_neg_density`

## Source correspondence

Corresponds to Section 4 (``, L105–147, L156–166) of
`MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`),
including the radial and temporal contour integrals (L117–135), classical `0 ≤ t < 1` metric
(L138–143), scalar curvature (L145–146), and perfect-fluid Einstein equations (L159–165). The
`t > 1` dimensional reduction and monopole solid-angle deficit (L134, L140, L144) are formalized in
`ExoticFLRWReduction.lean`, and photon geodesics and lensing deflection (L148–154) are formalized in
`ExoticFLRWPhoton.lean`.

## Formalization Notes

On L125–130, the contour evaluation of `T^n g_{rr}` adds the origin residue `k^{n/2}` to only
the single simple pole at `+1/√k` (`-½ k^{n/2}`) to obtain `½ a(t)² k^{n/2}`, omitting the
symmetric simple pole at `-1/√k` (which also has residue `-½ k^{n/2}` for even `n ≥ 0`). Below
we prove both the inner contour value `a² k^{n/2}` (`|k| s² < 1`), the outer contour value `0`
(`|k| s² > 1`, `n ≥ 0`), and the individual simple-pole residues `-½ k^{n/2}` at both `+1/√k`
and `-1/√k`, and then formalize the resulting `α = 1/2` spacetime geometry studied throughout
Sections 4–5. On L144, rescaling `a₀² (½ k^{n/2} dr² + r² dΩ²)` to `dr̄² + (1 - Δ) r̄² dΩ²` gives
`1 - Δ = 2 k^{-n/2}` and solid-angle deficit `4π (1 - 2 k^{-n/2})` rather than `π (1 - k^{-n/2})`.
-/

public section

namespace Papers.arxiv_2109_00477

open Bundle Complex CovariantDerivative Filter Function LinearMap Manifold MeasureTheory
  Metric Module Set TopologicalSpace
open scoped ContDiff Interval Manifold Matrix NNReal Real Topology

noncomputable section

/-! ### 1. Z-Transformation Contour Integrals for the Complexified FLRW Metric -/

section ContourIntegrals

/-- Inner-disk Laurent coefficient sequence of `a² / (1 - k z²)` around `z = 0`. -/
def flrwInnerCoeff (a k : ℝ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ Even n then (a : ℂ) ^ 2 * (k : ℂ) ^ (n / 2) else 0

/-- Outer-annulus Laurent coefficient sequence of `a² / (1 - k z²)` on `|k| |z|² > 1`. -/
def flrwOuterCoeff (a k : ℝ) (n : ℤ) : ℂ :=
  if n ≤ -2 ∧ Even n then -((a : ℂ) ^ 2 * (k : ℂ) ^ (n / 2)) else 0

private lemma flrwInnerCoeff_decay_pos (a k : ℝ) {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hkr : |k| * r₂ ^ 2 ≤ 1) :
    ∃ C₁ : ℝ, ∀ m : ℕ, ‖flrwInnerCoeff a k m‖ ≤ C₁ / r₂ ^ m := by
  refine ⟨|a| ^ 2, fun m ↦ ?_⟩
  by_cases hm : Even (m : ℤ)
  · have ⟨j, hj⟩ := hm
    have hj_nat : m = 2 * j.toNat := by omega
    have hdiv : (m : ℤ) / 2 = j.toNat := by omega
    have hnn : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    simp only [flrwInnerCoeff, hnn, hm, and_self, ↓reduceIte, hdiv, zpow_natCast, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hj_nat, pow_mul, le_div_iff₀ (pow_pos (sq_pos_of_pos hr₂) j.toNat), mul_assoc, ← mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg |a|) (pow_le_one₀ (by positivity) hkr)
  · simp only [flrwInnerCoeff, hm, and_false, ↓reduceIte, norm_zero]; positivity

private lemma flrwInnerCoeff_decay_neg (a k : ℝ) :
    ∃ C₂ : ℝ, ∀ m : ℕ, ‖flrwInnerCoeff a k (-m)‖ ≤ C₂ * (0 : ℝ) ^ m := by
  refine ⟨|a| ^ 2, fun m ↦ ?_⟩
  cases m with
  | zero => simp [flrwInnerCoeff, Complex.norm_real]
  | succ j =>
    have hlt : ¬ (0 : ℤ) ≤ -(((j + 1 : ℕ) : ℤ)) := by omega
    rw [flrwInnerCoeff, ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h.1)]; simp

private lemma zTransform_flrwInnerCoeff_eq {a k : ℝ} {z : ℂ} (hz : |k| * ‖z‖ ^ 2 < 1) :
    zTransform (flrwInnerCoeff a k) z = (a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2) := by
  have hnorm : ‖(k : ℂ) * z ^ 2‖ < 1 := by
    simpa [norm_mul, norm_pow, Complex.norm_real] using hz
  have hgeom : HasSum (fun j : ℕ ↦ (a : ℂ) ^ 2 * ((k : ℂ) * z ^ 2) ^ j)
      ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hnorm).mul_left ((a : ℂ) ^ 2)
  let emb : ℕ → ℤ := fun j ↦ 2 * (j : ℤ)
  have hemb_inj : Function.Injective emb := fun i j hij ↦ by dsimp [emb] at hij; omega
  have hvanish : ∀ n : ℤ, n ∉ Set.range emb → z ^ n • flrwInnerCoeff a k n = 0 := by
    intro n hn; simp only [flrwInnerCoeff, smul_eq_mul]
    split_ifs with h
    · exfalso; obtain ⟨j, rfl⟩ := h.2; exact hn ⟨j.toNat, by dsimp [emb]; omega⟩
    · simp
  have hterm : ((fun x : ℤ ↦ z ^ x • flrwInnerCoeff a k x) ∘ emb) =
      fun j : ℕ ↦ (a : ℂ) ^ 2 * ((k : ℂ) * z ^ 2) ^ j := by
    ext j
    have hnn : (0 : ℤ) ≤ 2 * (j : ℤ) := by omega
    have hev : Even (2 * (j : ℤ)) := ⟨j, by ring⟩
    have hdiv : (2 * (j : ℤ)) / 2 = (j : ℤ) := by omega
    simp only [Function.comp_apply, emb, flrwInnerCoeff, hnn, hev, and_self, ↓reduceIte, hdiv,
      smul_eq_mul]
    rw [show (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast, pow_mul,
      mul_pow]; ring
  rw [← hterm] at hgeom; rw [zTransform_def]
  exact ((hemb_inj.hasSum_iff hvanish).1 hgeom).tsum_eq

/-- Unified inner-disk Cauchy contour evaluation of the radial FLRW component on `|k| s² < 1`. -/
theorem flrwGrr_inner_contour_eq (a k : ℝ) {s : ℝ} (hs : 0 < s) (hks : |k| * s ^ 2 < 1)
    (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2))) =
      flrwInnerCoeff a k n := by
  by_cases hk : k = 0
  · subst hk
    have hinv := zTransform_inversion (c := flrwInnerCoeff a 0) (r₁ := 0) (r₂ := s + 1) (s := s)
      le_rfl (flrwInnerCoeff_decay_pos a 0 (by linarith) (by simp))
      (flrwInnerCoeff_decay_neg a 0) hs (by linarith) n
    simp_rw [smul_eq_mul] at hinv
    have hcongr : (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - ((0 : ℝ) : ℂ) * z ^ 2))) =
        ∮ z in C(0, s), z ^ (-n - 1) * zTransform (flrwInnerCoeff a 0) z :=
      circleIntegral.integral_congr hs.le fun z _ ↦ by rw [zTransform_flrwInnerCoeff_eq (by simp)]
    rwa [hcongr]
  · have hk_pos : 0 < |k| := abs_pos.mpr hk
    set r₂ : ℝ := (Real.sqrt |k|)⁻¹
    have hr₂_pos : 0 < r₂ := inv_pos.mpr (Real.sqrt_pos.mpr hk_pos)
    have hkr₂ : |k| * r₂ ^ 2 ≤ 1 := by
      have h1 : |k| * r₂ ^ 2 = 1 := by
        dsimp [r₂]; rw [inv_pow, Real.sq_sqrt hk_pos.le, mul_inv_cancel₀ hk_pos.ne']
      exact h1.le
    have hs_lt : s < r₂ := by
      have hs2 : s ^ 2 < r₂ ^ 2 := by
        dsimp [r₂]; rw [inv_pow, Real.sq_sqrt hk_pos.le, ← one_div, lt_div_iff₀ hk_pos]; linarith
      nlinarith
    have hinv := zTransform_inversion (c := flrwInnerCoeff a k) (r₁ := 0) (r₂ := r₂) (s := s)
      le_rfl (flrwInnerCoeff_decay_pos a k hr₂_pos hkr₂) (flrwInnerCoeff_decay_neg a k) hs hs_lt n
    simp_rw [smul_eq_mul] at hinv
    have hcongr : (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2))) =
        ∮ z in C(0, s), z ^ (-n - 1) * zTransform (flrwInnerCoeff a k) z :=
      circleIntegral.integral_congr hs.le fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz; rw [zTransform_flrwInnerCoeff_eq (hz.symm ▸ hks)]
    rwa [hcongr]

/-- Inner contour integral of the FLRW radial component for even `n ≥ 0`: equals `a² k^(n/2)`. -/
theorem flrwGrr_inner_contour_eq_even (a k : ℝ) {s : ℝ} (hs : 0 < s) (hks : |k| * s ^ 2 < 1)
    {n : ℤ} (hn : 0 ≤ n) (hev : Even n) :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2))) =
      (a : ℂ) ^ 2 * (k : ℂ) ^ (n / 2) := by
  rw [flrwGrr_inner_contour_eq a k hs hks n, flrwInnerCoeff,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hn, hev⟩)]

/-- Inner contour integral of the FLRW radial component vanishes for odd `n`. -/
theorem flrwGrr_inner_contour_eq_odd (a k : ℝ) {s : ℝ} (hs : 0 < s) (hks : |k| * s ^ 2 < 1)
    {n : ℤ} (hodd : Odd n) :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2))) = 0 := by
  rw [flrwGrr_inner_contour_eq a k hs hks n, flrwInnerCoeff,
    ite_eq_right_iff.mpr fun h ↦ False.elim ((Int.not_even_iff_odd.mpr hodd) h.2)]

/-- Inner contour integral of the FLRW radial component vanishes for `n < 0`. -/
theorem flrwGrr_inner_contour_eq_neg (a k : ℝ) {s : ℝ} (hs : 0 < s) (hks : |k| * s ^ 2 < 1)
    {n : ℤ} (hn : n < 0) :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2))) = 0 := by
  rw [flrwGrr_inner_contour_eq a k hs hks n, flrwInnerCoeff,
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hn h.1)]

private lemma flrwOuterCoeff_decay_pos (a k : ℝ) (r₂ : ℝ) :
    ∃ C₁ : ℝ, ∀ m : ℕ, ‖flrwOuterCoeff a k m‖ ≤ C₁ / r₂ ^ m :=
  ⟨0, fun m ↦ by
    have hlt : ¬ (m : ℤ) ≤ -2 := by omega
    simp [flrwOuterCoeff, hlt]⟩

private lemma flrwOuterCoeff_decay_neg (a k : ℝ) (hk : k ≠ 0) :
    ∃ C₂ : ℝ, ∀ m : ℕ, ‖flrwOuterCoeff a k (-m)‖ ≤ C₂ * ((Real.sqrt |k|)⁻¹) ^ m := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  refine ⟨|a| ^ 2, fun m ↦ ?_⟩
  by_cases hcond : (-(m : ℤ)) ≤ -2 ∧ Even (-(m : ℤ))
  · have ⟨j, hj⟩ := hcond.2
    set p : ℕ := (-j).toNat
    have hm_eq : m = 2 * p := by omega
    have hdiv : (-(m : ℤ)) / 2 = -(p : ℤ) := by omega
    simp only [flrwOuterCoeff, hcond, and_self, ↓reduceIte, hdiv, zpow_neg, zpow_natCast, norm_neg,
      norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hm_eq, pow_mul, inv_pow, Real.sq_sqrt hk_pos.le, inv_pow]
  · simp only [flrwOuterCoeff, hcond, ↓reduceIte, norm_zero]; positivity

private lemma zTransform_flrwOuterCoeff_eq {a k : ℝ} (hk : k ≠ 0) {z : ℂ}
    (hz : 1 < |k| * ‖z‖ ^ 2) :
    zTransform (flrwOuterCoeff a k) z = (a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2) := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz; linarith
  set w : ℂ := ((k : ℂ) * z ^ 2)⁻¹
  have hw_norm : ‖w‖ < 1 := by
    dsimp [w]; rw [norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact inv_lt_one_of_one_lt₀ hz
  have hgeom : HasSum (fun j : ℕ ↦ -((a : ℂ) ^ 2 * w ^ (j + 1)))
      ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2)) := by
    have h1 := ((hasSum_geometric_of_norm_lt_one hw_norm).mul_left (-(a : ℂ) ^ 2 * w))
    have hfun : (fun j : ℕ ↦ (-(a : ℂ) ^ 2 * w) * w ^ j) =
        fun j : ℕ ↦ -((a : ℂ) ^ 2 * w ^ (j + 1)) := by ext j; rw [pow_succ]; ring
    have hval : -(a : ℂ) ^ 2 * w * (1 - w)⁻¹ = (a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2) := by
      have hkz_ne : (k : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero hk_ne (pow_ne_zero 2 hz_ne)
      have h1mkz : 1 - (k : ℂ) * z ^ 2 ≠ 0 := fun hsub ↦ by
        have hn1 : |k| * ‖z‖ ^ 2 = 1 := by
          simpa [norm_mul, norm_pow, Complex.norm_real] using
            congrArg Norm.norm (sub_eq_zero.mp hsub).symm
        linarith
      have h1mw_eq : 1 - w = ((k : ℂ) * z ^ 2 - 1) / ((k : ℂ) * z ^ 2) := by
        dsimp [w]; field_simp [hkz_ne]
      have hkzm1 : (k : ℂ) * z ^ 2 - 1 ≠ 0 := fun h ↦ h1mkz (by linear_combination -h)
      rw [h1mw_eq, inv_div]; dsimp [w]; field_simp [hkz_ne, h1mkz, hkzm1]; ring
    rwa [hfun, hval] at h1
  let emb : ℕ → ℤ := fun j ↦ -2 * ((j : ℤ) + 1)
  have hemb_inj : Function.Injective emb := fun i j hij ↦ by dsimp [emb] at hij; omega
  have hvanish : ∀ n : ℤ, n ∉ Set.range emb → z ^ n • flrwOuterCoeff a k n = 0 := by
    intro n hn; simp only [flrwOuterCoeff, smul_eq_mul]
    split_ifs with h
    · exfalso; obtain ⟨j, rfl⟩ := h.2; exact hn ⟨(-j - 1).toNat, by dsimp [emb]; omega⟩
    · simp
  have hterm : ((fun x : ℤ ↦ z ^ x • flrwOuterCoeff a k x) ∘ emb) =
      fun j : ℕ ↦ -((a : ℂ) ^ 2 * w ^ (j + 1)) := by
    ext j
    have hle : emb j ≤ -2 := by dsimp [emb]; omega
    have hev : Even (emb j) := ⟨-((j : ℤ) + 1), by dsimp [emb]; ring⟩
    have hdiv : emb j / 2 = -((j : ℤ) + 1) := by dsimp [emb]; omega
    simp only [Function.comp_apply, flrwOuterCoeff, hle, hev, and_self, ↓reduceIte, hdiv,
      smul_eq_mul]
    dsimp [emb, w]
    rw [show -2 * ((j : ℤ) + 1) = -((2 * (j + 1) : ℕ) : ℤ) by omega,
      show -((j : ℤ) + 1) = -(((j + 1 : ℕ) : ℤ)) by omega,
      zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_mul, ← inv_pow, ← inv_pow, mul_inv,
      mul_pow]; ring
  rw [← hterm] at hgeom; rw [zTransform_def]
  exact ((hemb_inj.hasSum_iff hvanish).1 hgeom).tsum_eq

/-- Outer-annulus Cauchy contour evaluation of `a² / (1 - k z²)` on `|k| s² > 1` (`k ≠ 0`):
vanishes for all `n ≥ 0` and all odd `n`, and equals `-a² k^(n/2)` for even `n ≤ -2`. -/
theorem flrwGrr_outer_contour_eq (a k : ℝ) (hk : k ≠ 0) {s : ℝ} (hs : 0 < s)
    (hks : 1 < |k| * s ^ 2) (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2))) =
      flrwOuterCoeff a k n := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hr₁_nn : 0 ≤ (Real.sqrt |k|)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg |k|)
  have hs₁ : (Real.sqrt |k|)⁻¹ < s := by
    have hsq : ((Real.sqrt |k|)⁻¹) ^ 2 < s ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hk_pos.le, ← one_div, div_lt_iff₀ hk_pos]; linarith
    nlinarith [Real.sqrt_pos.mpr hk_pos]
  have hinv := zTransform_inversion (c := flrwOuterCoeff a k) (r₁ := (Real.sqrt |k|)⁻¹)
    (r₂ := s + 1) (s := s) hr₁_nn (flrwOuterCoeff_decay_pos a k (s + 1))
    (flrwOuterCoeff_decay_neg a k hk) hs₁ (by linarith) n
  simp_rw [smul_eq_mul] at hinv
  have hcongr : (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2))) =
      ∮ z in C(0, s), z ^ (-n - 1) * zTransform (flrwOuterCoeff a k) z :=
    circleIntegral.integral_congr hs.le fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm] at hz; rw [zTransform_flrwOuterCoeff_eq hk (hz.symm ▸ hks)]
  rwa [hcongr]

/-- For `n ≥ 0`, the outer contour integral enclosing `0` and both simple poles `±1/√k`
vanishes identically. -/
theorem flrwGrr_outer_contour_eq_zero_of_nonneg (a k : ℝ) (hk : k ≠ 0) {s : ℝ} (hs : 0 < s)
    (hks : 1 < |k| * s ^ 2) {n : ℤ} (hn : 0 ≤ n) :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, s), z ^ (-n - 1) * ((a : ℂ) ^ 2 / (1 - (k : ℂ) * z ^ 2))) = 0 := by
  have hnot : ¬ n ≤ -2 := by omega
  rw [flrwGrr_outer_contour_eq a k hk hs hks n, flrwOuterCoeff,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h.1)]

private lemma flrwGrr_pole_residue_of_sq {k : ℝ} (hk : 0 < k) {r₀ : ℂ} (hr₀_ne : r₀ ≠ 0)
    (hk_r0 : (k : ℂ) * r₀ ^ 2 = 1) (m : ℤ) :
    Tendsto (fun z : ℂ ↦ (z - r₀) * (z ^ (-(2 * m) - 1) / (1 - (k : ℂ) * z ^ 2)))
      (𝓝[≠] r₀) (𝓝 (-(1 / 2 : ℂ) * (k : ℂ) ^ m)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hfun : (fun z : ℂ ↦ -(z ^ (-(2 * m) - 1) / ((k : ℂ) * (z + r₀)))) =ᶠ[𝓝[≠] r₀]
      fun z : ℂ ↦ (z - r₀) * (z ^ (-(2 * m) - 1) / (1 - (k : ℂ) * z ^ 2)) := by
    refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
    dsimp only
    have hsub_ne : z - r₀ ≠ 0 := sub_ne_zero.mpr hz
    have hfac : 1 - (k : ℂ) * z ^ 2 = -(k : ℂ) * (z - r₀) * (z + r₀) := by
      calc 1 - (k : ℂ) * z ^ 2 = (k : ℂ) * r₀ ^ 2 - (k : ℂ) * z ^ 2 := by rw [hk_r0]
        _ = -(k : ℂ) * (z - r₀) * (z + r₀) := by ring
    rw [hfac]
    by_cases hsum : z + r₀ = 0
    · simp [hsum]
    · field_simp [hsub_ne, hk_ne, hsum]
  have hden_ne : (k : ℂ) * (r₀ + r₀) ≠ 0 :=
    mul_ne_zero hk_ne (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hr₀_ne)
  have hcont : ContinuousAt (fun z : ℂ ↦ -(z ^ (-(2 * m) - 1) / ((k : ℂ) * (z + r₀)))) r₀ :=
    ContinuousAt.neg (ContinuousAt.div (continuousAt_id.zpow₀ _ (Or.inl hr₀_ne))
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)) hden_ne)
  have hval : -(r₀ ^ (-(2 * m) - 1) / ((k : ℂ) * (r₀ + r₀))) =
      -(1 / 2 : ℂ) * (k : ℂ) ^ m := by
    have hr0_pow : r₀ ^ (-(2 * m) - 1) = (r₀ ^ 2) ^ (-m) * r₀⁻¹ := by
      rw [← zpow_natCast r₀ 2, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ hr₀_ne]
      congr 1; push_cast; ring
    have hr0_sq : r₀ ^ 2 = (k : ℂ)⁻¹ :=
      mul_left_cancel₀ hk_ne (by rw [hk_r0, mul_inv_cancel₀ hk_ne])
    rw [hr0_pow, hr0_sq, inv_zpow, zpow_neg, inv_inv, ← two_mul, ← div_eq_mul_inv, div_div]
    have hden_eq : r₀ * ((k : ℂ) * (2 * r₀)) = 2 * ((k : ℂ) * r₀ ^ 2) := by ring
    rw [hden_eq, hk_r0, mul_one]; ring
  exact (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hfun

/-- Direct simple-pole residue limit at `+1/√k` (`k > 0`) for even `n = 2 m`: equals `-½ k^m`. -/
theorem flrwGrr_pole_residue_pos {k : ℝ} (hk : 0 < k) (m : ℤ) :
    let r₀ : ℂ := ((Real.sqrt k)⁻¹ : ℝ)
    Tendsto (fun z : ℂ ↦ (z - r₀) * (z ^ (-(2 * m) - 1) / (1 - (k : ℂ) * z ^ 2)))
      (𝓝[≠] r₀) (𝓝 (-(1 / 2 : ℂ) * (k : ℂ) ^ m)) :=
  flrwGrr_pole_residue_of_sq hk
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hk).ne'))
    (by norm_cast; rw [inv_pow, Real.sq_sqrt hk.le, mul_inv_cancel₀ hk.ne']) m

/-- Direct simple-pole residue limit at `-1/√k` (`k > 0`) for even `n = 2 m`: also equals
`-½ k^m`, so the two poles sum to `-k^m` and cancel the origin residue `+k^m`. -/
theorem flrwGrr_pole_residue_neg {k : ℝ} (hk : 0 < k) (m : ℤ) :
    let r₀ : ℂ := -(((Real.sqrt k)⁻¹ : ℝ) : ℂ)
    Tendsto (fun z : ℂ ↦ (z - r₀) * (z ^ (-(2 * m) - 1) / (1 - (k : ℂ) * z ^ 2)))
      (𝓝[≠] r₀) (𝓝 (-(1 / 2 : ℂ) * (k : ℂ) ^ m)) :=
  flrwGrr_pole_residue_of_sq hk
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hk).ne')))
    (by rw [neg_sq]; norm_cast; rw [inv_pow, Real.sq_sqrt hk.le, mul_inv_cancel₀ hk.ne']) m

/-- Algebraic comparison of pole-residue sums for even `n = 2 m`: including both simple poles
`±1/√k` cancels the origin residue `k^m` (`k^m - ½ k^m - ½ k^m = 0`), whereas adding only one
pole yields the `½ k^m` factor. -/
theorem flrwGrr_pole_residues_sum_cancel (k : ℝ) (m : ℤ) :
    (k : ℂ) ^ m + (-(1 / 2 : ℂ) * (k : ℂ) ^ m) + (-(1 / 2 : ℂ) * (k : ℂ) ^ m) = 0 ∧
      (k : ℂ) ^ m + (-(1 / 2 : ℂ) * (k : ℂ) ^ m) = (1 / 2 : ℂ) * (k : ℂ) ^ m := by
  constructor <;> ring

/-- Cauchy contour integral of the temporal FLRW component `g_{tt} = -1`: equals `-1` for
`n = 0` (`0 ≤ t < 1`) and `0` for `n ≠ 0` (dimensional reduction `4 → 3`). -/
theorem flrwGtt_contour_eq {s : ℝ} (hs : 0 < s) (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, s), (-1 : ℂ) * z ^ (-n - 1)) =
      if n = 0 then -1 else 0 := by
  rw [circleIntegral.integral_const_mul]
  have h2piI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  split_ifs with hn
  · subst hn
    rw [show (-0 - 1 : ℤ) = -1 by omega,
      show (∮ z in C(0, s), z ^ (-1 : ℤ)) = 2 * π * I by
        simpa using circleIntegral.integral_sub_center_inv 0 hs.ne']
    field_simp [h2piI]
  · have hexp : -n - 1 ≠ -1 := by omega
    have hint : (∮ z in C(0, s), z ^ (-n - 1)) = 0 := by
      simpa using circleIntegral.integral_sub_zpow_of_ne hexp 0 0 s
    simp [hint]

end ContourIntegrals

/-! ### 2. Exotic FLRW Metric on Canonical Lorentzian and GRW Warped-Product Carriers -/

section MetricCarriers

/-- Open spherical-coordinate chart domain `(0, 1) × (0, ∞) × (0, π) × ℝ` for the classical
`0 < t < 1` exotic FLRW spacetime. -/
@[expose] def flrwDomain : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | x 0 ∈ Ioo 0 1 ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 Real.pi}
  is_open' :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioi.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))

@[simp]
theorem mem_flrwDomain (x : Fin 4 → ℝ) :
    x ∈ flrwDomain ↔ x 0 ∈ Ioo 0 1 ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 Real.pi :=
  Iff.rfl

/-- Concrete basepoint `(1/2, 1, π/2, 0)` witnessing nonemptiness of `flrwDomain`. -/
@[expose] def flrwBasePoint : flrwDomain :=
  ⟨![1 / 2, 1, Real.pi / 2, 0], ⟨by norm_num, by norm_num⟩, by norm_num,
    by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
    by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩

private abbrev coordProj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

/-- Diagonal metric entries `(-1, α a(t)², a(t)² r², a(t)² r² sin² θ)` of the radially scaled
FLRW metric (`α = 1/2` for exotic FLRW, `α = 1` for flat FLRW). -/
def flrwDiag (a : ℝ → ℝ) (α : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-1, α * (a (x 0)) ^ 2, (a (x 0)) ^ 2 * (x 1) ^ 2,
    (a (x 0)) ^ 2 * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2]

@[simp] theorem flrwDiag_zero (a : ℝ → ℝ) (α : ℝ) (x : Fin 4 → ℝ) :
    flrwDiag a α x 0 = -1 := by rfl
@[simp] theorem flrwDiag_one (a : ℝ → ℝ) (α : ℝ) (x : Fin 4 → ℝ) :
    flrwDiag a α x 1 = α * (a (x 0)) ^ 2 := by rfl
@[simp] theorem flrwDiag_two (a : ℝ → ℝ) (α : ℝ) (x : Fin 4 → ℝ) :
    flrwDiag a α x 2 = (a (x 0)) ^ 2 * (x 1) ^ 2 := by rfl
@[simp] theorem flrwDiag_three (a : ℝ → ℝ) (α : ℝ) (x : Fin 4 → ℝ) :
    flrwDiag a α x 3 = (a (x 0)) ^ 2 * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 := by rfl

theorem contDiffOn_flrwDiag {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (α : ℝ)
    (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ flrwDiag a α x i) flrwDomain := by
  have ha0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ a (x 0)) flrwDomain :=
    ha.comp (coordProj4 0).contDiff.contDiffOn fun _ hx ↦ hx.1
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) flrwDomain :=
    (coordProj4 1).contDiff.contDiffOn
  have hsin2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 2)) flrwDomain :=
    Real.contDiff_sin.contDiffOn.comp (coordProj4 2).contDiff.contDiffOn (mapsTo_univ _ _)
  fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_const.mul (ha0.pow 2)
  · exact (ha0.pow 2).mul (hx1.pow 2)
  · exact ((ha0.pow 2).mul (hx1.pow 2)).mul (hsin2.pow 2)

theorem flrwDiag_ne_zero {a : ℝ → ℝ} (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) {α : ℝ} (hα : 0 < α) :
    ∀ x ∈ flrwDomain, ∀ i : Fin 4, flrwDiag a α x i ≠ 0 := by
  intro x hx i
  have hat : 0 < a (x 0) := ha_pos (x 0) hx.1
  have hr : 0 < x 1 := hx.2.1
  have hsin : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  fin_cases i
  · change (-1 : ℝ) ≠ 0; norm_num
  · change α * a (x 0) ^ 2 ≠ 0; positivity
  · change a (x 0) ^ 2 * x 1 ^ 2 ≠ 0; positivity
  · change a (x 0) ^ 2 * x 1 ^ 2 * Real.sin (x 2) ^ 2 ≠ 0; positivity

/-- Smooth nondegenerate 4D spacetime metric `ds² = -dt² + a(t)² (α dr² + r² dΩ²)` on
`flrwDomain` for any smooth positive scale factor `a` and radial constant `α > 0`. -/
def anisotropicFLRWMetric (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (α : ℝ) (hα : 0 < α) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := flrwDomain) :=
  coordDiagMetric flrwDomain (flrwDiag a α) (contDiffOn_flrwDiag ha α)
    (flrwDiag_ne_zero ha_pos hα)

theorem anisotropicFLRWMetric_def (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (α : ℝ) (hα : 0 < α) :
    anisotropicFLRWMetric a ha ha_pos α hα =
      coordDiagMetric flrwDomain (flrwDiag a α) (contDiffOn_flrwDiag ha α)
        (flrwDiag_ne_zero ha_pos hα) := by
  rfl

/-- The **Exotic FLRW spacetime metric** `ds² = -dt² + a(t)² (½ dr² + r² dΩ²)` (`α = 1/2`)
on `flrwDomain`. -/
def exoticFLRWMetric (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := flrwDomain) :=
  anisotropicFLRWMetric a ha ha_pos (1 / 2) (by norm_num)

theorem exoticFLRWMetric_def (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    exoticFLRWMetric a ha ha_pos = anisotropicFLRWMetric a ha ha_pos (1 / 2) (by norm_num) := by
  rfl

/-- `anisotropicFLRWMetric` is a Lorentzian metric of signature `(3, 1)` (`IsLorentzianMetric 3`).
-/
theorem isLorentzianMetric_anisotropicFLRWMetric (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (α : ℝ) (hα : 0 < α) :
    TauCeti.Manifold.IsLorentzianMetric 3 (anisotropicFLRWMetric a ha ha_pos α hα) := by
  refine isLorentzianMetric_coordDiagMetric flrwDomain (flrwDiag a α) (contDiffOn_flrwDiag ha α)
    (fun _ _ ↦ by simp) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hat := ha_pos (x 0) hx.1; simp only [flrwDiag_one]; positivity
  · have hat := ha_pos (x 0) hx.1; have hr := hx.2.1; simp only [flrwDiag_two]; positivity
  · have hat := ha_pos (x 0) hx.1; have hr := hx.2.1
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
    simp only [flrwDiag_three]; positivity

/-- `exoticFLRWMetric` is a genuine 4D Lorentzian metric (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_exoticFLRWMetric (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    TauCeti.Manifold.IsLorentzianMetric 3 (exoticFLRWMetric a ha ha_pos) :=
  isLorentzianMetric_anisotropicFLRWMetric a ha ha_pos (1 / 2) (by norm_num)

/-- Open temporal interval `(0, 1)` for the GRW warped-product presentation. -/
def flrwTimeSlice : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

@[simp]
theorem mem_flrwTimeSlice (t : ℝ) : t ∈ flrwTimeSlice ↔ t ∈ Ioo 0 1 := Iff.rfl

/-- Open spatial 3-slice `(0, ∞) × (0, π) × ℝ` in `(r, θ, φ)` coordinates. -/
def flrwSpatialSlice : Opens (Fin 3 → ℝ) where
  carrier := {y : Fin 3 → ℝ | 0 < y 0 ∧ y 1 ∈ Ioo 0 Real.pi}
  is_open' :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter
      (isOpen_Ioo.preimage (continuous_apply 1))

@[simp]
theorem mem_flrwSpatialSlice (y : Fin 3 → ℝ) :
    y ∈ flrwSpatialSlice ↔ 0 < y 0 ∧ y 1 ∈ Ioo 0 Real.pi :=
  Iff.rfl

private abbrev proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

private def spatialDiagBilin3 (α β : ℝ) (y : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  α • ((proj3 0).smulRight (proj3 0)) +
    (β * (y 0) ^ 2) • ((proj3 1).smulRight (proj3 1)) +
    (β * (y 0) ^ 2 * (Real.sin (y 1)) ^ 2) • ((proj3 2).smulRight (proj3 2))

private def ambientSpatialBilin3 (α β : ℝ) (y : Fin 3 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] ℝ :=
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (spatialDiagBilin3 α β y)

private def spatialBilinSection (α β : ℝ) :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
      (fun y : flrwSpatialSlice ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) ℝ ∞ where
  toFun y := TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientSpatialBilin3 α β)
    flrwSpatialSlice y
  contMDiff_toFun y₀ := by
    have hy0 : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ ↦ y 0) := (proj3 0).contDiff
    have hsin1 : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ ↦ Real.sin (y 1)) :=
      Real.contDiff_sin.comp (proj3 1).contDiff
    have hcd : ContDiff ℝ ∞ (spatialDiagBilin3 α β) :=
      (contDiff_const.add ((contDiff_const.mul (hy0.pow 2)).smul contDiff_const)).add
        ((((contDiff_const.mul (hy0.pow 2)).mul (hsin1.pow 2))).smul contDiff_const)
    have hsec : ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ)
        (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ)) ∞
        (fun y : Fin 3 → ℝ ↦
          TotalSpace.mk' ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) y (ambientSpatialBilin3 α β y))
        y₀.1 := by
      rw [contMDiffAt_section_iff]
      refine hcd.contDiffAt.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      ext v w; dsimp only
      simp only [ambientSpatialBilin3, hom_trivializationAt_apply,
        ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
        ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
        hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
        Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Std.le_refl,
        inf_of_le_left, mem_univ, Trivialization.coe_linearMapAt_of_mem,
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]; rfl
    exact TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear hsec

private lemma spatialBilinSection_apply (α β : ℝ) (y : flrwSpatialSlice)
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    spatialBilinSection α β y u v =
      let u' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y u
      let v' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y v
      α * u' 0 * v' 0 + β * (y.1 0) ^ 2 * u' 1 * v' 1 +
        β * (y.1 0) ^ 2 * (Real.sin (y.1 1)) ^ 2 * u' 2 * v' 2 := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientSpatialBilin3 α β)
    flrwSpatialSlice y u v = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  set u' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y u
  set v' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y v
  change spatialDiagBilin3 α β y.1 u' v' = _
  simp only [spatialDiagBilin3, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

/-- Canonical smooth Riemannian 3-metric `α dr² + β r² (dθ² + sin² θ dφ²)` on `flrwSpatialSlice`.
-/
def weightedSpatialMetric (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
      (fun y : flrwSpatialSlice ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) := by
  refine Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection (spatialBilinSection α β)
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun y u v ↦ ?_, fun y v hv ↦ ?_⟩)
  · simp only [spatialBilinSection_apply]; ring
  · rw [spatialBilinSection_apply]; dsimp only
    set v' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y v
    have hv' : v' ≠ 0 :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y).map_ne_zero_iff.mpr hv
    have hr : 0 < y.1 0 := y.2.1
    have hs : 0 < Real.sin (y.1 1) := Real.sin_pos_of_pos_of_lt_pi y.2.2.1 y.2.2.2
    have hnot : ¬ (v' 0 = 0 ∧ v' 1 = 0 ∧ v' 2 = 0) := fun h ↦ hv' (by
      ext i; fin_cases i; exacts [h.1, h.2.1, h.2.2])
    have ht0 : 0 ≤ α * v' 0 * v' 0 := by
      rw [mul_assoc]; exact mul_nonneg hα.le (mul_self_nonneg _)
    have ht1 : 0 ≤ β * (y.1 0) ^ 2 * v' 1 * v' 1 := by
      rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
    have ht2 : 0 ≤ β * (y.1 0) ^ 2 * (Real.sin (y.1 1)) ^ 2 * v' 2 * v' 2 := by
      rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
    rcases ne_or_eq (v' 0) 0 with h0 | h0
    · have : 0 < α * v' 0 * v' 0 := by rw [mul_assoc]; exact mul_pos hα (mul_self_pos.mpr h0)
      linarith
    · rcases ne_or_eq (v' 1) 0 with h1 | h1
      · have : 0 < β * (y.1 0) ^ 2 * v' 1 * v' 1 := by
          rw [mul_assoc]; exact mul_pos (by positivity) (mul_self_pos.mpr h1)
        linarith
      · have h2 : v' 2 ≠ 0 := fun h2 ↦ hnot ⟨h0, h1, h2⟩
        have : 0 < β * (y.1 0) ^ 2 * (Real.sin (y.1 1)) ^ 2 * v' 2 * v' 2 := by
          rw [mul_assoc]; exact mul_pos (by positivity) (mul_self_pos.mpr h2)
        linarith

/-- Canonical smooth Riemannian 3-metric `α dr² + r² dθ² + r² sin² θ dφ²` on `flrwSpatialSlice`. -/
def flrwSpatialMetric (α : ℝ) (hα : 0 < α) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
      (fun y : flrwSpatialSlice ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :=
  weightedSpatialMetric α 1 hα zero_lt_one

/-- Smooth 3D Barriola--Vilenkin monopole spatial metric `dr² + (1 - Δ) r² (dθ² + sin² θ dφ²)` on
`flrwSpatialSlice`. -/
def monopoleSpatialMetric (Δ : ℝ) (hΔ : 0 < 1 - Δ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
      (fun y : flrwSpatialSlice ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :=
  weightedSpatialMetric 1 (1 - Δ) zero_lt_one hΔ

private lemma weightedSpatialMetric_inner (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (y : flrwSpatialSlice) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    (weightedSpatialMetric α β hα hβ).inner y u v = spatialBilinSection α β y u v := by
  rw [weightedSpatialMetric, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]

private lemma flrwSpatialMetric_inner (α : ℝ) (hα : 0 < α) (y : flrwSpatialSlice)
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    (flrwSpatialMetric α hα).inner y u v = spatialBilinSection α 1 y u v :=
  weightedSpatialMetric_inner α 1 hα zero_lt_one y u v

/-- Pointwise evaluation of `weightedSpatialMetric` in `(r, θ, φ)` tangent coordinates. -/
theorem weightedSpatialMetric_apply (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (y : flrwSpatialSlice) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    (weightedSpatialMetric α β hα hβ).inner y u v =
      let u' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y u
      let v' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y v
      α * u' 0 * v' 0 + β * (y.1 0) ^ 2 * u' 1 * v' 1 +
        β * (y.1 0) ^ 2 * (Real.sin (y.1 1)) ^ 2 * u' 2 * v' 2 := by
  rw [weightedSpatialMetric_inner, spatialBilinSection_apply]

/-- Pointwise evaluation of `flrwSpatialMetric` in `(r, θ, φ)` tangent coordinates. -/
theorem flrwSpatialMetric_apply (α : ℝ) (hα : 0 < α) (y : flrwSpatialSlice)
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    (flrwSpatialMetric α hα).inner y u v =
      let u' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y u
      let v' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y v
      α * u' 0 * v' 0 + (y.1 0) ^ 2 * u' 1 * v' 1 +
        (y.1 0) ^ 2 * (Real.sin (y.1 1)) ^ 2 * u' 2 * v' 2 := by
  dsimp only [flrwSpatialMetric]; simpa using weightedSpatialMetric_apply α 1 hα zero_lt_one y u v

/-- Pointwise evaluation of `monopoleSpatialMetric` in `(r, θ, φ)` tangent coordinates. -/
theorem monopoleSpatialMetric_apply (Δ : ℝ) (hΔ : 0 < 1 - Δ) (y : flrwSpatialSlice)
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    (monopoleSpatialMetric Δ hΔ).inner y u v =
      let u' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y u
      let v' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y v
      u' 0 * v' 0 + (1 - Δ) * (y.1 0) ^ 2 * u' 1 * v' 1 +
        (1 - Δ) * (y.1 0) ^ 2 * (Real.sin (y.1 1)) ^ 2 * u' 2 * v' 2 := by
  dsimp only [monopoleSpatialMetric]
  simpa using weightedSpatialMetric_apply 1 (1 - Δ) zero_lt_one hΔ y u v

/-- Smoothness of `t ↦ a t.1` on `flrwTimeSlice`. -/
theorem contMDiff_flrwWarpedScale {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : flrwTimeSlice ↦ a t.1) :=
  fun t₀ ↦ (ha.contDiffAt (isOpen_Ioo.mem_nhds (mem_flrwTimeSlice t₀.1 |>.mp t₀.2))).contMDiffAt
    |>.comp t₀ (contMDiff_subtype_val t₀)

/-- Generalized Robertson–Walker (`grwWarpedMetric`) presentation of the exotic FLRW spacetime on
`flrwTimeSlice × flrwSpatialSlice`. -/
def exoticFLRW_grwWarpedMetric (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := flrwTimeSlice × flrwSpatialSlice) :=
  TauCeti.Manifold.grwWarpedMetric flrwTimeSlice (fun t ↦ a t.1) (contMDiff_flrwWarpedScale ha)
    (fun t ↦ ha_pos t.1 (mem_flrwTimeSlice t.1 |>.mp t.2))
    (flrwSpatialMetric (1 / 2) (by norm_num))

theorem exoticFLRW_grwWarpedMetric_def (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    exoticFLRW_grwWarpedMetric a ha ha_pos =
      TauCeti.Manifold.grwWarpedMetric flrwTimeSlice (fun t ↦ a t.1)
        (contMDiff_flrwWarpedScale ha)
        (fun t ↦ ha_pos t.1 (mem_flrwTimeSlice t.1 |>.mp t.2))
        (flrwSpatialMetric (1 / 2) (by norm_num)) := by
  rfl

/-- Canonical coordinate splitting `x ↦ (x₀, (x₁, x₂, x₃))` from `flrwDomain` onto
`flrwTimeSlice × flrwSpatialSlice`. -/
def flrwSplit (x : flrwDomain) : flrwTimeSlice × flrwSpatialSlice :=
  (⟨x.1 0, x.2.1⟩, ⟨![x.1 1, x.1 2, x.1 3], x.2.2.1, x.2.2.2⟩)

/-- Inverse coordinate reassembly `((t), (r, θ, φ)) ↦ (t, r, θ, φ)` onto `flrwDomain`. -/
def flrwUnsplit (p : flrwTimeSlice × flrwSpatialSlice) : flrwDomain :=
  ⟨![p.1.1, p.2.1 0, p.2.1 1, p.2.1 2], p.1.2, p.2.2.1, p.2.2.2⟩

theorem bijective_flrwSplit : Function.Bijective flrwSplit := by
  refine Function.bijective_iff_has_inverse.mpr ⟨flrwUnsplit, fun x ↦ ?_, fun p ↦ ?_⟩
  · apply Subtype.ext; ext i; fin_cases i <;> rfl
  · refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_); ext i; fin_cases i <;> rfl

private lemma contMDiff_opens_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Opens F}
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, F) ∞ (Subtype.val ∘ f)) :
    ContMDiff I 𝓘(ℝ, F) ∞ f := fun x ↦ by
  have hcont : Continuous f := continuous_induced_rng.mpr hf.continuous
  have hx := (contMDiffAt_iff.mp (hf x)).2
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  have hext : (extChartAt 𝓘(ℝ, F) (f x) : V → F) = Subtype.val := by
    ext y; simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
      TopologicalSpace.Opens.chartAt_eq]; rfl
  rwa [hext]

private lemma contMDiff_flrwSplit_fst :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : flrwDomain ↦ (flrwSplit x).1) :=
  contMDiff_opens_mk ((coordProj4 0).contDiff.contMDiff.comp contMDiff_subtype_val)

private lemma contMDiff_flrwSplit_snd :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x : flrwDomain ↦ (flrwSplit x).2) := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i : Fin 3 ↦ coordProj4 i.succ
  have hfn : (Subtype.val ∘ fun x : flrwDomain ↦ (flrwSplit x).2) = L ∘ Subtype.val := by
    ext x i; fin_cases i <;> rfl
  exact contMDiff_opens_mk (hfn ▸ L.contDiff.contMDiff.comp contMDiff_subtype_val)

private lemma contMDiff_flrwSplit :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) ∞ flrwSplit :=
  contMDiff_flrwSplit_fst.prodMk contMDiff_flrwSplit_snd

private lemma contMDiff_flrwUnsplit :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) ∞ flrwUnsplit := by
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : flrwTimeSlice × flrwSpatialSlice ↦ p.1.1) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have hy : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : flrwTimeSlice × flrwSpatialSlice ↦ p.2.1) :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hcomb : ContDiff ℝ ∞
      (fun q : ℝ × (Fin 3 → ℝ) ↦ (![q.1, q.2 0, q.2 1, q.2 2] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_fst
    · exact (proj3 0).contDiff.comp contDiff_snd
    · exact (proj3 1).contDiff.comp contDiff_snd
    · exact (proj3 2).contDiff.comp contDiff_snd
  exact contMDiff_opens_mk (hcomb.contMDiff.comp (ht.prodMk_space hy))

/-- Smooth bijective **local isometry** identifying `exoticFLRWMetric` on `flrwDomain` with the
canonical GRW warped product `exoticFLRW_grwWarpedMetric` on `flrwTimeSlice × flrwSpatialSlice`. -/
theorem isLocalIsometry_flrwSplit (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) :
    (exoticFLRWMetric a ha ha_pos).IsLocalIsometry
      (exoticFLRW_grwWarpedMetric a ha ha_pos) flrwSplit where
  contMDiff := contMDiff_flrwSplit
  isInvertible_mfderiv x := by
    have hleft : flrwUnsplit ∘ flrwSplit = id := funext fun y ↦ by
      apply Subtype.ext; ext i; fin_cases i <;> rfl
    have hright : flrwSplit ∘ flrwUnsplit = id := funext fun p ↦ by
      refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_); ext i; fin_cases i <;> rfl
    have hd1 : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) flrwSplit x :=
      (contMDiff_flrwSplit x).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) flrwUnsplit
        (flrwSplit x) := (contMDiff_flrwUnsplit (flrwSplit x)).mdifferentiableAt (by simp)
    have hcomp1 : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) flrwUnsplit
        (flrwSplit x)).comp (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
          flrwSplit x) = ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp x hd2 hd1, hleft, mfderiv_id]
    have hux : flrwUnsplit (flrwSplit x) = x := congrFun hleft x
    have hd1' : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) flrwSplit
        (flrwUnsplit (flrwSplit x)) := hux.symm ▸ hd1
    have hcomp2 : (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) flrwSplit x).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) flrwUnsplit (flrwSplit x)) =
        ContinuousLinearMap.id ℝ _ := by
      conv_lhs => arg 1; rw [← hux]
      have hc := mfderiv_comp (flrwSplit x) hd1' hd2
      rw [hright, mfderiv_id] at hc; exact hux ▸ hc.symm
    exact ⟨ContinuousLinearEquiv.equivOfInverse
      (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) flrwSplit x)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) flrwUnsplit (flrwSplit x))
      (fun v ↦ DFunLike.congr_fun hcomp1 v) (fun w ↦ DFunLike.congr_fun hcomp2 w), rfl⟩
  apply_mfderiv x v w := by
    have hd1 : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun y ↦ (flrwSplit y).1) x :=
      (contMDiff_flrwSplit_fst x).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ (flrwSplit y).2) x :=
      (contMDiff_flrwSplit_snd x).mdifferentiableAt (by simp)
    have hprod := mfderiv_prodMk hd1 hd2
    have hsub : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Subtype.val x :=
      (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
    have hfst_coord (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
        NormedSpace.fromTangentSpace (flrwSplit x).1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (flrwSplit x).1
            (TauCeti.Manifold.tangentSpaceProdEquiv (flrwSplit x)
              (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) flrwSplit x u)).1) =
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u : Fin 4 → ℝ) 0 := by
      have hp1 : (TauCeti.Manifold.tangentSpaceProdEquiv (flrwSplit x)
          (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) flrwSplit x u)).1 =
          mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun y ↦ (flrwSplit y).1) x u := by
        rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
        exact congrArg Prod.fst (DFunLike.congr_fun hprod u)
      have hsub1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Subtype.val (flrwSplit x).1 :=
        (contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)
      have hp2 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (flrwSplit x).1
          (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun y ↦ (flrwSplit y).1) x u) =
          mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (Subtype.val ∘ fun y ↦ (flrwSplit y).1) x u := by
        rw [← ContinuousLinearEquiv.coe_coe, ← TauCeti.Manifold.mfderiv_subtype_val,
          ← ContinuousLinearMap.comp_apply, ← mfderiv_comp x hsub1 hd1]
      have hp0 : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (coordProj4 0) x.1 :=
        ((coordProj4 0).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) x.1
      rw [hp1, hp2]
      change mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (coordProj4 0 ∘ Subtype.val) x u = _
      rw [mfderiv_comp x hp0 hsub, TauCeti.Manifold.mfderiv_subtype_val]
      simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
        (coordProj4 0).hasFDerivAt.fderiv]
      rfl
    have hsnd_coord (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) (flrwSplit x).2
          (TauCeti.Manifold.tangentSpaceProdEquiv (flrwSplit x)
            (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) flrwSplit x u)).2 :
            Fin 3 → ℝ) =
          fun i : Fin 3 ↦
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u : Fin 4 → ℝ)
              i.succ := by
      let L : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
        ContinuousLinearMap.pi fun i : Fin 3 ↦ coordProj4 i.succ
      have hp1 : (TauCeti.Manifold.tangentSpaceProdEquiv (flrwSplit x)
          (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) flrwSplit x u)).2 =
          mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ (flrwSplit y).2) x u := by
        rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
        exact congrArg Prod.snd (DFunLike.congr_fun hprod u)
      have hsub2 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) Subtype.val (flrwSplit x).2 :=
        (contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)
      have hp2 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) (flrwSplit x).2
          (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun y ↦ (flrwSplit y).2) x u) =
          mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Subtype.val ∘ fun y ↦ (flrwSplit y).2) x u := by
        rw [← ContinuousLinearEquiv.coe_coe, ← TauCeti.Manifold.mfderiv_subtype_val,
          ← ContinuousLinearMap.comp_apply, ← mfderiv_comp x hsub2 hd2]
      have hfn : (Subtype.val ∘ fun y : flrwDomain ↦ (flrwSplit y).2) = L ∘ Subtype.val := by
        ext y i; fin_cases i <;> rfl
      have hL : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) L x.1 :=
        (L.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) x.1
      rw [hp1, hp2]
      change (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (Subtype.val ∘ fun y : flrwDomain ↦ (flrwSplit y).2) x u : Fin 3 → ℝ) = _
      rw [hfn, mfderiv_comp x hL hsub, TauCeti.Manifold.mfderiv_subtype_val]
      simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
      rfl
    rw [exoticFLRW_grwWarpedMetric_def, TauCeti.Manifold.grwWarpedMetric_apply,
      flrwSpatialMetric_inner, spatialBilinSection_apply, exoticFLRWMetric_def,
      anisotropicFLRWMetric_def, coordDiagMetric_apply]
    dsimp only
    rw [hfst_coord v, hfst_coord w, hsnd_coord v, hsnd_coord w]
    dsimp [flrwSplit, flrwDiag]; ring

end MetricCarriers

/-! ### 3. Scalar Curvature, Non-Vacuum, Einstein Operator, and Perfect-Fluid Inconsistency -/

section CurvatureAndFluid

private lemma fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma fderiv_single_eq_of_hasDerivAt {F : (Fin 4 → ℝ) → ℝ} {z : Fin 4 → ℝ} (k : Fin 4)
    {d : ℝ} (hF : DifferentiableAt ℝ F z)
    (hd : HasDerivAt (fun s : ℝ ↦ F (z + s • Pi.single k 1)) d 0) :
    fderiv ℝ F z (Pi.single k 1) = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • Pi.single k (1 : ℝ)) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add z
  have hfF : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • Pi.single k (1 : ℝ)) := by
    simpa using hF.hasFDerivAt
  exact (hfF.comp_hasDerivAt 0 hline).unique hd

private lemma hasDerivAt_shift {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    HasDerivAt (fun s : ℝ ↦ f (x + s)) d 0 := by
  have hsh : HasDerivAt (fun s : ℝ ↦ x + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hf' : HasDerivAt f d (x + 0) := by simpa using hf
  simpa [Function.comp_def] using hf'.comp (0 : ℝ) hsh

/-- Matrix inverse of `Matrix.diagonal (flrwDiag a α z)` on `flrwDomain`. -/
theorem inv_diagonal_flrwDiag {a : ℝ → ℝ} (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t)
    {α : ℝ} (hα : 0 < α) {z : Fin 4 → ℝ} (hz : z ∈ flrwDomain) :
    (Matrix.diagonal (flrwDiag a α z))⁻¹ =
      Matrix.diagonal (fun i ↦ (flrwDiag a α z i)⁻¹) := by
  have hmul : Matrix.diagonal (flrwDiag a α z) *
      Matrix.diagonal (fun i ↦ (flrwDiag a α z i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (flrwDiag_ne_zero ha_pos hα z hz i)]
    · simp [hij]
  exact Matrix.inv_eq_right_inv hmul

private def flrwDiagPure (a0 r s α : ℝ) : Fin 4 → ℝ :=
  ![-1, α * a0 ^ 2, a0 ^ 2 * r ^ 2, a0 ^ 2 * r ^ 2 * s ^ 2]

private def flrwJetD1Pure (a0 a1 r s c α : ℝ) (k i j : Fin 4) : ℝ :=
  if i = j then
    (![![0, 0, 0, 0],
       ![2 * α * a0 * a1, 0, 0, 0],
       ![2 * a0 * a1 * r ^ 2, 2 * a0 ^ 2 * r, 0, 0],
       ![2 * a0 * a1 * r ^ 2 * s ^ 2, 2 * a0 ^ 2 * r * s ^ 2,
         2 * a0 ^ 2 * r ^ 2 * s * c, 0] ] : Fin 4 → Fin 4 → ℝ) i k
  else 0

/-- Closed-form first partial derivatives `∂_k g_{ij}` of `Matrix.diagonal (flrwDiag a α ·)`. -/
def flrwJetD1Val (a : ℝ → ℝ) (α : ℝ) (z : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  flrwJetD1Pure (a (z 0)) (deriv a (z 0)) (z 1) (Real.sin (z 2)) (Real.cos (z 2)) α

private def flrwJetD2Pure (a0 a1 a2 r s c α : ℝ) (m k i j : Fin 4) : ℝ :=
  if i = j then
    let dd := a1 ^ 2 + a0 * a2
    (![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0] ],
       ![![2 * α * dd, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0] ],
       ![![2 * dd * r ^ 2, 4 * a0 * a1 * r, 0, 0],
         ![4 * a0 * a1 * r, 2 * a0 ^ 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0] ],
       ![![2 * dd * r ^ 2 * s ^ 2, 4 * a0 * a1 * r * s ^ 2, 4 * a0 * a1 * r ^ 2 * s * c, 0],
         ![4 * a0 * a1 * r * s ^ 2, 2 * a0 ^ 2 * s ^ 2, 4 * a0 ^ 2 * r * s * c, 0],
         ![4 * a0 * a1 * r ^ 2 * s * c, 4 * a0 ^ 2 * r * s * c,
           2 * a0 ^ 2 * r ^ 2 * (c ^ 2 - s ^ 2), 0],
         ![0, 0, 0, 0] ] ] : Fin 4 → Fin 4 → Fin 4 → ℝ) i m k
  else 0

/-- Closed-form second partial derivatives `∂_m ∂_k g_{ij}` of `Matrix.diagonal (flrwDiag a α ·)`.
-/
def flrwJetD2Val (a : ℝ → ℝ) (α : ℝ) (z : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  flrwJetD2Pure (a (z 0)) (deriv a (z 0)) (deriv (deriv a) (z 0)) (z 1)
    (Real.sin (z 2)) (Real.cos (z 2)) α

/-- Exact evaluation of `matJetD1` for `Matrix.diagonal (flrwDiag a α ·)` on `flrwDomain`. -/
theorem flrwMatJetD1_eq {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (α : ℝ)
    {z : Fin 4 → ℝ} (hz : z ∈ flrwDomain) :
    matJetD1 (fun y ↦ Matrix.diagonal (flrwDiag a α y)) z = flrwJetD1Val a α z := by
  ext k i j
  rw [matJetD1_apply]
  have hM : DifferentiableAt ℝ (fun y ↦ Matrix.diagonal (flrwDiag a α y) i j) z :=
    ((contDiffOn_diag_matrix flrwDomain (flrwDiag a α) (contDiffOn_flrwDiag ha α) i j).contDiffAt
      (flrwDomain.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hsh1 : HasDerivAt (fun s : ℝ ↦ z 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
  have ha_s : HasDerivAt (fun s : ℝ ↦ a (z 0 + s)) (deriv a (z 0)) 0 :=
    hasDerivAt_shift (((ha.contDiffAt (isOpen_Ioo.mem_nhds hz.1)).differentiableAt
      (by simp)).hasDerivAt)
  have hsin_s : HasDerivAt (fun s : ℝ ↦ Real.sin (z 2 + s)) (Real.cos (z 2)) 0 :=
    hasDerivAt_shift (Real.hasDerivAt_sin (z 2))
  have ha2_s : HasDerivAt (fun s : ℝ ↦ a (z 0 + s) ^ 2) (2 * a (z 0) * deriv a (z 0)) 0 := by
    refine (ha_s.pow 2).congr_deriv ?_; norm_num
  have hr2_s : HasDerivAt (fun s : ℝ ↦ (z 1 + s) ^ 2) (2 * z 1) 0 := by
    refine (hsh1.pow 2).congr_deriv ?_; norm_num
  have hsin2_s : HasDerivAt (fun s : ℝ ↦ Real.sin (z 2 + s) ^ 2)
      (2 * Real.sin (z 2) * Real.cos (z 2)) 0 := by
    refine (hsin_s.pow 2).congr_deriv ?_; norm_num
  by_cases hij : i = j
  · subst hij
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq k with rfl | rfl | rfl | rfl <;>
      refine fderiv_single_eq_of_hasDerivAt _ hM ?_ <;>
      simp only [Matrix.diagonal_apply_eq, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_one, mul_zero, add_zero, flrwDiag_zero, flrwDiag_one, flrwDiag_two,
        flrwDiag_three, flrwJetD1Val, flrwJetD1Pure, Matrix.cons_val, ↓reduceIte, Fin.isValue,
        Fin.reduceEq] <;>
      try exact hasDerivAt_const (0 : ℝ) _
    · refine (ha2_s.const_mul α).congr_deriv ?_; ring
    · refine (ha2_s.mul_const (z 1 ^ 2)).congr_deriv ?_; ring
    · refine (hr2_s.const_mul (a (z 0) ^ 2)).congr_deriv ?_; ring
    · refine ((ha2_s.mul_const (z 1 ^ 2)).mul_const (Real.sin (z 2) ^ 2)).congr_deriv ?_; ring
    · refine ((hr2_s.const_mul (a (z 0) ^ 2)).mul_const (Real.sin (z 2) ^ 2)).congr_deriv ?_; ring
    · refine (hsin2_s.const_mul (a (z 0) ^ 2 * z 1 ^ 2)).congr_deriv ?_; ring
  · simp [flrwJetD1Val, flrwJetD1Pure, hij]

private lemma flrwMatJetD2_eq {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1)) (α : ℝ)
    {z : Fin 4 → ℝ} (hz : z ∈ flrwDomain) :
    matJetD2 (fun y ↦ Matrix.diagonal (flrwDiag a α y)) z = flrwJetD2Val a α z := by
  ext m k i j
  rw [matJetD2_apply]
  have hev : (fun y ↦ fderiv ℝ (fun y' ↦ Matrix.diagonal (flrwDiag a α y') i j) y
      (Pi.single k 1)) =ᶠ[𝓝 z] fun y ↦ flrwJetD1Val a α y k i j := by
    filter_upwards [flrwDomain.isOpen.mem_nhds hz] with y hy
    simpa only [matJetD1_apply] using
      congrFun (congrFun (congrFun (flrwMatJetD1_eq ha α hy) k) i) j
  rw [hev.fderiv_eq]
  have hda_cd : ContDiffOn ℝ ∞ (deriv a) (Ioo 0 1) :=
    ha.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have ha0_cd : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ a (y 0)) flrwDomain :=
    ha.comp (coordProj4 0).contDiff.contDiffOn fun _ hy ↦ hy.1
  have ha1_cd : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ deriv a (y 0)) flrwDomain :=
    hda_cd.comp (coordProj4 0).contDiff.contDiffOn fun _ hy ↦ hy.1
  have hy1_cd : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1) flrwDomain :=
    (coordProj4 1).contDiff.contDiffOn
  have hsin_cd : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ Real.sin (y 2)) flrwDomain :=
    Real.contDiff_sin.contDiffOn.comp (coordProj4 2).contDiff.contDiffOn (mapsTo_univ _ _)
  have hcos_cd : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ ↦ Real.cos (y 2)) flrwDomain :=
    Real.contDiff_cos.contDiffOn.comp (coordProj4 2).contDiff.contDiffOn (mapsTo_univ _ _)
  have hdiff_d1 : DifferentiableAt ℝ (fun y ↦ flrwJetD1Val a α y k i j) z := by
    have hcd : ContDiffOn ℝ ∞ (fun y ↦ flrwJetD1Val a α y k i j) flrwDomain := by
      by_cases hij : i = j
      · subst hij
        rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
          rcases fin4_eq k with rfl | rfl | rfl | rfl <;>
          simp only [flrwJetD1Val, flrwJetD1Pure, Matrix.cons_val, ↓reduceIte] <;>
          try exact contDiffOn_const
        · exact (contDiffOn_const.mul ha0_cd).mul ha1_cd
        · exact ((contDiffOn_const.mul ha0_cd).mul ha1_cd).mul (hy1_cd.pow 2)
        · exact (contDiffOn_const.mul (ha0_cd.pow 2)).mul hy1_cd
        · exact (((contDiffOn_const.mul ha0_cd).mul ha1_cd).mul (hy1_cd.pow 2)).mul
            (hsin_cd.pow 2)
        · exact ((contDiffOn_const.mul (ha0_cd.pow 2)).mul hy1_cd).mul (hsin_cd.pow 2)
        · exact (((contDiffOn_const.mul (ha0_cd.pow 2)).mul (hy1_cd.pow 2)).mul hsin_cd).mul
            hcos_cd
      · simp only [flrwJetD1Val, flrwJetD1Pure, hij, ↓reduceIte]; exact contDiffOn_const
    exact (hcd.contDiffAt (flrwDomain.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hsh1 : HasDerivAt (fun s : ℝ ↦ z 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
  have ha_s : HasDerivAt (fun s : ℝ ↦ a (z 0 + s)) (deriv a (z 0)) 0 :=
    hasDerivAt_shift (((ha.contDiffAt (isOpen_Ioo.mem_nhds hz.1)).differentiableAt
      (by simp)).hasDerivAt)
  have hda_s : HasDerivAt (fun s : ℝ ↦ deriv a (z 0 + s)) (deriv (deriv a) (z 0)) 0 :=
    hasDerivAt_shift (((hda_cd.contDiffAt (isOpen_Ioo.mem_nhds hz.1)).differentiableAt
      (by simp)).hasDerivAt)
  have hprod_a : HasDerivAt (fun s : ℝ ↦ 2 * a (z 0 + s) * deriv a (z 0 + s))
      (2 * (deriv a (z 0) ^ 2 + a (z 0) * deriv (deriv a) (z 0))) 0 := by
    refine ((ha_s.const_mul 2).mul hda_s).congr_deriv ?_; simp only [add_zero]; ring
  have ha2_s : HasDerivAt (fun s : ℝ ↦ 2 * a (z 0 + s) ^ 2) (4 * a (z 0) * deriv a (z 0)) 0 := by
    refine ((ha_s.pow 2).const_mul 2).congr_deriv ?_; norm_num; ring
  have hr2_s : HasDerivAt (fun s : ℝ ↦ (z 1 + s) ^ 2) (2 * z 1) 0 := by
    refine (hsh1.pow 2).congr_deriv ?_; norm_num
  have hsin_s : HasDerivAt (fun s : ℝ ↦ Real.sin (z 2 + s)) (Real.cos (z 2)) 0 :=
    hasDerivAt_shift (Real.hasDerivAt_sin (z 2))
  have hcos_s : HasDerivAt (fun s : ℝ ↦ Real.cos (z 2 + s)) (-Real.sin (z 2)) 0 :=
    hasDerivAt_shift (Real.hasDerivAt_cos (z 2))
  have hsin2_s : HasDerivAt (fun s : ℝ ↦ Real.sin (z 2 + s) ^ 2)
      (2 * Real.sin (z 2) * Real.cos (z 2)) 0 := by
    refine (hsin_s.pow 2).congr_deriv ?_; norm_num
  by_cases hij : i = j
  · subst hij
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq m with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq k with rfl | rfl | rfl | rfl <;>
      refine fderiv_single_eq_of_hasDerivAt _ hdiff_d1 ?_ <;>
      simp only [flrwJetD1Val, flrwJetD1Pure, flrwJetD2Val, flrwJetD2Pure, Matrix.cons_val,
        ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_one, mul_zero,
        add_zero, Fin.isValue, Fin.reduceEq] <;>
      try exact hasDerivAt_const (0 : ℝ) _
    · refine (((ha_s.const_mul (2 * α)).mul hda_s)).congr_deriv ?_; simp only [add_zero]; ring
    · refine (hprod_a.mul_const (z 1 ^ 2)).congr_deriv ?_; ring
    · refine (ha2_s.mul_const (z 1)).congr_deriv ?_; ring
    · refine (hr2_s.const_mul (2 * a (z 0) * deriv a (z 0))).congr_deriv ?_; ring
    · refine (hsh1.const_mul (2 * a (z 0) ^ 2)).congr_deriv ?_; ring
    · refine ((hprod_a.mul_const (z 1 ^ 2)).mul_const (Real.sin (z 2) ^ 2)).congr_deriv ?_; ring
    · refine ((ha2_s.mul_const (z 1)).mul_const (Real.sin (z 2) ^ 2)).congr_deriv ?_; ring
    · refine (((ha2_s.mul_const (z 1 ^ 2)).mul_const (Real.sin (z 2))).mul_const
        (Real.cos (z 2))).congr_deriv ?_; ring
    · refine ((hr2_s.const_mul (2 * a (z 0) * deriv a (z 0))).mul_const
        (Real.sin (z 2) ^ 2)).congr_deriv ?_; ring
    · refine ((hsh1.const_mul (2 * a (z 0) ^ 2)).mul_const (Real.sin (z 2) ^ 2)).congr_deriv ?_
      ring
    · refine (((hr2_s.const_mul (2 * a (z 0) ^ 2)).mul_const (Real.sin (z 2))).mul_const
        (Real.cos (z 2))).congr_deriv ?_; ring
    · refine (hsin2_s.const_mul (2 * a (z 0) * deriv a (z 0) * z 1 ^ 2)).congr_deriv ?_; ring
    · refine (hsin2_s.const_mul (2 * a (z 0) ^ 2 * z 1)).congr_deriv ?_; ring
    · refine (((hsin_s.const_mul (2 * a (z 0) ^ 2 * z 1 ^ 2)).mul hcos_s)).congr_deriv ?_
      simp only [add_zero]; ring
  · simp [flrwJetD1Val, flrwJetD1Pure, flrwJetD2Val, flrwJetD2Pure, hij]

private def flrwChristoffelPure (a0 a1 r s c α : ℝ) (i j k : Fin 4) : ℝ :=
  (![![![0, 0, 0, 0], ![0, α * a0 * a1, 0, 0], ![0, 0, a0 * a1 * r ^ 2, 0],
       ![0, 0, 0, a0 * a1 * r ^ 2 * s ^ 2] ],
     ![![0, a1 / a0, 0, 0], ![a1 / a0, 0, 0, 0], ![0, 0, -r / α, 0],
       ![0, 0, 0, -r * s ^ 2 / α] ],
     ![![0, 0, a1 / a0, 0], ![0, 0, 1 / r, 0], ![a1 / a0, 1 / r, 0, 0],
       ![0, 0, 0, -s * c] ],
     ![![0, 0, 0, a1 / a0], ![0, 0, 0, 1 / r], ![0, 0, 0, c / s],
       ![a1 / a0, 1 / r, c / s, 0] ] ] : Fin 4 → Fin 4 → Fin 4 → ℝ) k i j

/-- Closed-form Christoffel symbols `Γ^k_{ij}` of `flrwDiag a α z`. -/
def flrwChristoffelVal (a : ℝ → ℝ) (α : ℝ) (z : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  flrwChristoffelPure (a (z 0)) (deriv a (z 0)) (z 1) (Real.sin (z 2)) (Real.cos (z 2)) α

/-- Explicit entry formula for `flrwChristoffelVal`. -/
theorem flrwChristoffelVal_apply (a : ℝ → ℝ) (α : ℝ) (z : Fin 4 → ℝ) (i j k : Fin 4) :
    flrwChristoffelVal a α z i j k =
      let a0 := a (z 0); let a1 := deriv a (z 0)
      let r := z 1; let s := Real.sin (z 2); let c := Real.cos (z 2)
      (![![![0, 0, 0, 0], ![0, α * a0 * a1, 0, 0], ![0, 0, a0 * a1 * r ^ 2, 0],
           ![0, 0, 0, a0 * a1 * r ^ 2 * s ^ 2] ],
         ![![0, a1 / a0, 0, 0], ![a1 / a0, 0, 0, 0], ![0, 0, -r / α, 0],
           ![0, 0, 0, -r * s ^ 2 / α] ],
         ![![0, 0, a1 / a0, 0], ![0, 0, 1 / r, 0], ![a1 / a0, 1 / r, 0, 0],
           ![0, 0, 0, -s * c] ],
         ![![0, 0, 0, a1 / a0], ![0, 0, 0, 1 / r], ![0, 0, 0, c / s],
           ![a1 / a0, 1 / r, c / s, 0] ] ] : Fin 4 → Fin 4 → Fin 4 → ℝ) k i j := by
  rfl

private lemma flrwChristoffelPure_eq {a0 a1 r s c α : ℝ} (ha0 : a0 ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) (hα : α ≠ 0) (i j k : Fin 4) :
    2⁻¹ * (∑ l : Fin 4, Matrix.diagonal (fun q ↦ (flrwDiagPure a0 r s α q)⁻¹) k l *
      (flrwJetD1Pure a0 a1 r s c α i j l + flrwJetD1Pure a0 a1 r s c α j i l -
        flrwJetD1Pure a0 a1 r s c α l i j)) =
      flrwChristoffelPure a0 a1 r s c α i j k := by
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq k with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply, flrwDiagPure, flrwJetD1Pure,
      flrwChristoffelPure, Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq] <;>
    field_simp [ha0, hr, hs, hα] <;> ring

/-- Exact evaluation of `christoffelOfJet` for `flrwDiag a α z` on `flrwDomain`. -/
theorem flrwChristoffelOfJet_eq {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) {α : ℝ} (hα : 0 < α) {z : Fin 4 → ℝ}
    (hz : z ∈ flrwDomain) (i j k : Fin 4) :
    TauCeti.Manifold.christoffelOfJet (Matrix.diagonal (flrwDiag a α z))
        (matJetD1 (fun y ↦ Matrix.diagonal (flrwDiag a α y)) z) i j k =
      flrwChristoffelVal a α z i j k := by
  rw [flrwMatJetD1_eq ha α hz, TauCeti.Manifold.christoffelOfJet_def,
    inv_diagonal_flrwDiag ha_pos hα hz]
  exact flrwChristoffelPure_eq (ha_pos (z 0) hz.1).ne' hz.2.1.ne'
    (Real.sin_pos_of_pos_of_lt_pi hz.2.2.1 hz.2.2.2).ne' hα.ne' i j k

private lemma christoffelDerivOfJet_flrw {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) {α : ℝ} (hα : 0 < α) {z : Fin 4 → ℝ}
    (hz : z ∈ flrwDomain) (m i j k : Fin 4) :
    TauCeti.Manifold.christoffelDerivOfJet (Matrix.diagonal (flrwDiag a α z))
        (matJetD1 (fun y ↦ Matrix.diagonal (flrwDiag a α y)) z)
        (matJetD2 (fun y ↦ Matrix.diagonal (flrwDiag a α y)) z) m i j k =
      (flrwDiag a α z k)⁻¹ *
        (2⁻¹ * (flrwJetD2Val a α z m i j k + flrwJetD2Val a α z m j i k -
          flrwJetD2Val a α z m k i j) -
          flrwJetD1Val a α z m k k * flrwChristoffelVal a α z i j k) := by
  have hΓ := flrwChristoffelOfJet_eq ha ha_pos hα hz
  rw [TauCeti.Manifold.christoffelDerivOfJet_def]; simp_rw [hΓ]
  rw [flrwMatJetD1_eq ha α hz, flrwMatJetD2_eq ha α hz, inv_diagonal_flrwDiag ha_pos hα hz,
    Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single k]
    · intro q _ hqk; simp [flrwJetD1Val, flrwJetD1Pure, hqk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  · intro l _ hlk; simp [Matrix.diagonal_apply_ne _ hlk.symm]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private def flrwChrDerivPure (a0 a1 a2 r s c α : ℝ) (m i j k : Fin 4) : ℝ :=
  (flrwDiagPure a0 r s α k)⁻¹ *
    (2⁻¹ * (flrwJetD2Pure a0 a1 a2 r s c α m i j k + flrwJetD2Pure a0 a1 a2 r s c α m j i k -
      flrwJetD2Pure a0 a1 a2 r s c α m k i j) -
      flrwJetD1Pure a0 a1 r s c α m k k * flrwChristoffelPure a0 a1 r s c α i j k)

private def flrwRicciPure (a0 a1 a2 r s α : ℝ) (j k : Fin 4) : ℝ :=
  if j = k then
    ![-3 * (a2 / a0), α * (a0 * a2 + 2 * a1 ^ 2),
      (a0 * a2 + 2 * a1 ^ 2) * r ^ 2 + (1 - 1 / α),
      ((a0 * a2 + 2 * a1 ^ 2) * r ^ 2 + (1 - 1 / α)) * s ^ 2] j
  else 0

private def flrwRicciVal (a : ℝ → ℝ) (α : ℝ) (z : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  flrwRicciPure (a (z 0)) (deriv a (z 0)) (deriv (deriv a) (z 0)) (z 1) (Real.sin (z 2)) α

private lemma flrwRicciPure_eq {a0 a1 a2 r s c α : ℝ} (ha0 : a0 ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) (hα : α ≠ 0) (j k : Fin 4) :
    (∑ i : Fin 4, (flrwChrDerivPure a0 a1 a2 r s c α i j k i -
      flrwChrDerivPure a0 a1 a2 r s c α j i k i +
      ∑ m : Fin 4, (flrwChristoffelPure a0 a1 r s c α j k m *
          flrwChristoffelPure a0 a1 r s c α i m i -
        flrwChristoffelPure a0 a1 r s c α i k m *
          flrwChristoffelPure a0 a1 r s c α j m i))) =
      flrwRicciPure a0 a1 a2 r s α j k := by
  rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq k with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, flrwChrDerivPure, flrwDiagPure, flrwJetD1Pure, flrwJetD2Pure,
      flrwChristoffelPure, flrwRicciPure, Matrix.cons_val, ↓reduceIte, Fin.isValue,
      Fin.reduceEq, sub_zero, add_zero, zero_add, mul_zero, zero_mul] <;>
    field_simp [ha0, hr, hs, hα] <;> ring

private lemma flrwRicciDiag_eq {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) {α : ℝ} (hα : 0 < α) {z : Fin 4 → ℝ}
    (hz : z ∈ flrwDomain) (j k : Fin 4) :
    (∑ i : Fin 4, TauCeti.Manifold.riemannOfJet (Matrix.diagonal (flrwDiag a α z))
        (matJetD1 (fun y ↦ Matrix.diagonal (flrwDiag a α y)) z)
        (matJetD2 (fun y ↦ Matrix.diagonal (flrwDiag a α y)) z) i j k i) =
      flrwRicciVal a α z j k := by
  simp_rw [TauCeti.Manifold.riemannOfJet_def, christoffelDerivOfJet_flrw ha ha_pos hα hz,
    flrwChristoffelOfJet_eq ha ha_pos hα hz]
  exact flrwRicciPure_eq (ha_pos (z 0) hz.1).ne' hz.2.1.ne'
    (Real.sin_pos_of_pos_of_lt_pi hz.2.2.1 hz.2.2.2).ne' hα.ne' j k


/-- Expresses `anisotropicFLRWMetric` directly as `coordMetric` on `flrwDomain`. -/
theorem anisotropicFLRWMetric_eq_coordMetric (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (α : ℝ) (hα : 0 < α) :
    anisotropicFLRWMetric a ha ha_pos α hα =
      coordMetric flrwDomain (fun y ↦ Matrix.diagonal (flrwDiag a α y))
        (contDiffOn_diag_matrix flrwDomain (flrwDiag a α) (contDiffOn_flrwDiag ha α))
        (fun _ _ ↦ Matrix.isSymm_diagonal _)
        (fun y hy ↦ det_diag_ne_zero (flrwDiag a α y) (flrwDiag_ne_zero ha_pos hα y hy)) := by
  rw [anisotropicFLRWMetric_def, coordDiagMetric_def]

private def flrwScAt (x : flrwDomain)
    (m : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := flrwDomain)) : ℝ :=
  @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature
    _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) flrwDomain _ _ _ _ m m.leviCivitaConnection
    (m.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x

/-- **Intrinsic scalar curvature** of `anisotropicFLRWMetric`:
`R = 6 (ȧ / a)² + 6 (ä / a) + 2 (α - 1) / (α r² a²)`. -/
theorem anisotropicFLRW_scalarCurvature (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (α : ℝ) (hα : 0 < α) (x : flrwDomain) :
    let g := anisotropicFLRWMetric a ha ha_pos α hα
    @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature
        _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) flrwDomain _ _ _ _ g g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x =
      6 * (deriv a (x.1 0) / a (x.1 0)) ^ 2 + 6 * (deriv (deriv a) (x.1 0) / a (x.1 0)) +
        2 * (α - 1) / (α * (x.1 1) ^ 2 * (a (x.1 0)) ^ 2) := by
  intro g
  have hat := (ha_pos (x.1 0) x.2.1).ne'; have hr := x.2.2.1.ne'
  have hs := (Real.sin_pos_of_pos_of_lt_pi x.2.2.2.1 x.2.2.2.2).ne'; have hα_ne := hα.ne'
  have hg := anisotropicFLRWMetric_eq_coordMetric a ha ha_pos α hα
  have hsc := scalarCurvature_coordMetric_eq flrwDomain
    (fun y ↦ Matrix.diagonal (flrwDiag a α y))
    (contDiffOn_diag_matrix flrwDomain (flrwDiag a α) (contDiffOn_flrwDiag ha α))
    (fun _ _ ↦ Matrix.isSymm_diagonal _)
    (fun y hy ↦ det_diag_ne_zero (flrwDiag a α y) (flrwDiag_ne_zero ha_pos hα y hy)) x
  dsimp only at hsc
  change flrwScAt x g = _
  rw [(congrArg (flrwScAt x) hg).trans hsc, TauCeti.Manifold.scalarCurvatureOfJet_def]
  simp_rw [flrwRicciDiag_eq ha ha_pos hα x.2]
  rw [inv_diagonal_flrwDiag ha_pos hα x.2]
  simp only [Fin.sum_univ_four, Matrix.diagonal_apply, flrwDiag_zero, flrwDiag_one,
    flrwDiag_two, flrwDiag_three, flrwRicciVal, flrwRicciPure, Matrix.cons_val, ↓reduceIte,
    Fin.isValue, Fin.reduceEq]
  field_simp [hat, hr, hs, hα_ne]; ring

/-- **Intrinsic scalar curvature of the Exotic FLRW metric** (`α = 1/2`):
`R = 6 (ȧ / a)² + 6 (ä / a) - 2 / (r² a²)`. -/
theorem exoticFLRW_scalarCurvature (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (x : flrwDomain) :
    let g := exoticFLRWMetric a ha ha_pos
    @TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature
        _ _ _ _ _ _ 𝓘(ℝ, Fin 4 → ℝ) flrwDomain _ _ _ _ g g.leviCivitaConnection
        (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl) x =
      6 * (deriv a (x.1 0) / a (x.1 0)) ^ 2 + 6 * (deriv (deriv a) (x.1 0) / a (x.1 0)) -
        2 / ((x.1 1) ^ 2 * (a (x.1 0)) ^ 2) := by
  intro g
  have h := anisotropicFLRW_scalarCurvature a ha ha_pos (1 / 2) (by norm_num) x
  dsimp only at h
  have hat := (ha_pos (x.1 0) x.2.1).ne'; have hr := x.2.2.1.ne'
  change flrwScAt x g = _
  rw [(congrArg (flrwScAt x) (exoticFLRWMetric_def a ha ha_pos)).trans h]
  field_simp [hat, hr]; ring

/-- **Non-vacuum theorem for Exotic FLRW**: even when the scale factor is static (`a(t) = a₀ > 0`),
the scalar curvature is strictly negative (`R = -2 / (r² a₀²) < 0`) and the Ricci tensor never
vanishes at any point `x : flrwDomain`. -/
theorem exoticFLRW_non_vacuum {a₀ : ℝ} (ha₀ : 0 < a₀) (x : flrwDomain) :
    let g := exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const (fun _ _ ↦ ha₀)
    have := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g.scalarCurvature g.leviCivitaConnection x = -2 / ((x.1 1) ^ 2 * a₀ ^ 2) ∧
      g.scalarCurvature g.leviCivitaConnection x < 0 ∧
      g.leviCivitaConnection.ricciTensor x ≠ 0 := by
  intro g _
  have hR := exoticFLRW_scalarCurvature (fun _ ↦ a₀) contDiffOn_const (fun _ _ ↦ ha₀) x
  have hd1 : deriv (fun _ : ℝ ↦ a₀) = fun _ ↦ 0 := by ext; exact deriv_const _ a₀
  have hd2 : deriv (deriv (fun _ : ℝ ↦ a₀)) = fun _ ↦ 0 := by rw [hd1]; ext; exact deriv_const _ 0
  dsimp only at hR; rw [hd2, hd1] at hR
  have hR_eq : g.scalarCurvature g.leviCivitaConnection x = -2 / ((x.1 1) ^ 2 * a₀ ^ 2) := by
    linarith [show 6 * ((0 : ℝ) / a₀) ^ 2 + 6 * ((0 : ℝ) / a₀) - 2 / ((x.1 1) ^ 2 * a₀ ^ 2) =
      -2 / ((x.1 1) ^ 2 * a₀ ^ 2) by ring]
  have hr : 0 < x.1 1 := x.2.2.1
  have hR_neg : g.scalarCurvature g.leviCivitaConnection x < 0 := by
    rw [hR_eq, neg_div]; exact neg_lt_zero.mpr (by positivity)
  refine ⟨hR_eq, hR_neg, fun hric ↦ hR_neg.ne ?_⟩
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature_def, hric,
    LinearMap.BilinForm.metricTrace_zero]

/-- **Mixed Einstein operator components** `G^i_j` of `exoticFLRWMetric` in the coordinate basis:
diagonal with `G^0_0 = -3 (ȧ/a)² + 1/(r² a²)`, `G^1_1 = -(ȧ/a)² - 2(ä/a) + 1/(r² a²)`, and
`G^2_2 = G^3_3 = -(ȧ/a)² - 2(ä/a)`. -/
theorem exoticFLRW_einsteinOp_eq (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (x : flrwDomain) (i j : Fin 4) :
    let g := exoticFLRWMetric a ha ha_pos
    (coordBasis flrwDomain x).repr (einsteinOp g x (coordFrameVec flrwDomain x j)) i =
      let h := deriv a (x.1 0) / a (x.1 0)
      let h2 := deriv (deriv a) (x.1 0) / a (x.1 0)
      let rad := 1 / ((x.1 1) ^ 2 * (a (x.1 0)) ^ 2)
      if i = j then
        match i with
        | 0 => -3 * h ^ 2 + rad
        | 1 => -h ^ 2 - 2 * h2 + rad
        | 2 => -h ^ 2 - 2 * h2
        | 3 => -h ^ 2 - 2 * h2
      else 0 := by
  intro g
  have hat := (ha_pos (x.1 0) x.2.1).ne'; have hr := x.2.2.1.ne'
  have hs := (Real.sin_pos_of_pos_of_lt_pi x.2.2.2.1 x.2.2.2.2).ne'
  have hg : g = coordMetric flrwDomain (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
      (contDiffOn_diag_matrix flrwDomain (flrwDiag a (1 / 2)) (contDiffOn_flrwDiag ha (1 / 2)))
      (fun _ _ ↦ Matrix.isSymm_diagonal _)
      (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y hy)) :=
    (exoticFLRWMetric_def a ha ha_pos).trans
      (anisotropicFLRWMetric_eq_coordMetric a ha ha_pos (1 / 2) (by norm_num))
  have heop := einsteinOp_coordMetric_eq flrwDomain
    (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
    (contDiffOn_diag_matrix flrwDomain (flrwDiag a (1 / 2)) (contDiffOn_flrwDiag ha (1 / 2)))
    (fun _ _ ↦ Matrix.isSymm_diagonal _)
    (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y hy)) x i j
  have hsc := scalarCurvature_coordMetric_eq flrwDomain
    (fun y ↦ Matrix.diagonal (flrwDiag a (1 / 2) y))
    (contDiffOn_diag_matrix flrwDomain (flrwDiag a (1 / 2)) (contDiffOn_flrwDiag ha (1 / 2)))
    (fun _ _ ↦ Matrix.isSymm_diagonal _)
    (fun y hy ↦ det_diag_ne_zero _ (flrwDiag_ne_zero ha_pos (by norm_num) y hy)) x
  have hR := exoticFLRW_scalarCurvature a ha ha_pos x
  dsimp only at heop hsc hR
  have hsc_jet := hsc.symm.trans ((congrArg (flrwScAt x) hg).symm.trans hR)
  rw [hg, heop, einsteinMixedOfJet_apply, hsc_jet]
  simp_rw [flrwRicciDiag_eq ha ha_pos (α := 1 / 2) (by norm_num) x.2]
  rw [inv_diagonal_flrwDiag ha_pos (α := 1 / 2) (by norm_num) x.2]
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply, flrwDiag_zero, flrwDiag_one,
      flrwDiag_two, flrwDiag_three, flrwRicciVal, flrwRicciPure, Matrix.cons_val, ↓reduceIte,
      Fin.isValue, Fin.reduceEq] <;>
    field_simp [hat, hr, hs] <;> ring

/-- **Perfect-fluid inconsistency**: no isotropic pressure (`P_r = P_θ`) can solve the mixed
Einstein equations `G^1_1 + Λ = κ P_r` and `G^2_2 + Λ = κ P_θ` at any point `x : flrwDomain`. -/
theorem exoticFLRW_perfectFluid_inconsistent (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo 0 1))
    (ha_pos : ∀ t ∈ Ioo 0 1, 0 < a t) (x : flrwDomain) {Λ κ Pr Pθ : ℝ}
    (h11 : (coordBasis flrwDomain x).repr
      (einsteinOp (exoticFLRWMetric a ha ha_pos) x (coordFrameVec flrwDomain x 1)) 1 + Λ = κ * Pr)
    (h22 : (coordBasis flrwDomain x).repr
      (einsteinOp (exoticFLRWMetric a ha ha_pos) x (coordFrameVec flrwDomain x 2)) 2 + Λ = κ * Pθ)
    (hiso : Pr = Pθ) : False := by
  rw [exoticFLRW_einsteinOp_eq] at h11 h22
  simp only [↓reduceIte] at h11 h22
  have hrad : 1 / ((x.1 1) ^ 2 * (a (x.1 0)) ^ 2) = 0 := by subst hiso; linarith
  have hpos : 0 < 1 / ((x.1 1) ^ 2 * (a (x.1 0)) ^ 2) := by
    have := x.2.2.1; have := ha_pos (x.1 0) x.2.1; positivity
  exact hpos.ne' hrad

/-- **Static exotic-matter density**: for static `a(t) = a₀ > 0` and `Λ ≥ 0`, the `(0, 0)`
Einstein equation `-G^0_0 - Λ = 8π ρ` forces strictly negative energy density `ρ < 0`. -/
theorem exoticFLRW_static_perfectFluid_neg_density {a₀ Λ ρ : ℝ} (ha₀ : 0 < a₀) (hΛ : 0 ≤ Λ)
    (x : flrwDomain)
    (h00 : -(coordBasis flrwDomain x).repr
      (einsteinOp (exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const (fun _ _ ↦ ha₀)) x
        (coordFrameVec flrwDomain x 0)) 0 - Λ = 8 * Real.pi * ρ) :
    ρ < 0 := by
  rw [exoticFLRW_einsteinOp_eq] at h00
  have hd : deriv (fun _ : ℝ ↦ a₀) (x.1 0) = 0 := deriv_const _ a₀
  simp only [↓reduceIte, hd, zero_div] at h00
  have hr : 0 < x.1 1 := x.2.2.1
  have hrad : 0 < 1 / ((x.1 1) ^ 2 * a₀ ^ 2) := by positivity
  have h8pi : 0 < 8 * Real.pi := by positivity
  nlinarith

end CurvatureAndFluid

end

end Papers.arxiv_2109_00477
