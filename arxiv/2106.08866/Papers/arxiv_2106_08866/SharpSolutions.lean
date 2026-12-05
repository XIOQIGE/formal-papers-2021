module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2106_08866.Solutions
public import Papers.arxiv_2106_08866.AlgebraicLemmas
public import Papers.arxiv_2106_08866.Capacity

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sharpness Examples and Counterexamples

This module formalizes the smooth divergence integration-by-parts bridge from classical
pointwise inequalities to `IsEntireSolution`, the explicit sharpness examples (Examples 2, 4, 5,
and 7) of `arXiv:2106.08866v1`, a genuine degenerate rank-one counterexample showing that Theorem 7
under nonstrict `u ≥ v` a.e. fails without additional hypotheses, and counterexamples disproving
the literal claims in Examples 4 and 5 that `α > 0` depends only on `μ`.

## Main declarations

* `Papers.arxiv_2106_08866.isNonnegEllipticCoeff_weightCoeff`: `IsNonnegEllipticCoeff` for the
  radial weight matrix `weightCoeff σ`.
* `Papers.arxiv_2106_08866.isEntireSolution_of_weightedLaplacian_le`: integration-by-parts
  bridge from `L_σ u + |u|^{q-1}u ≤ L_σ v + |v|^{q-1}v` to `IsEntireSolution`.
* `Papers.arxiv_2106_08866.example_2`, `Papers.arxiv_2106_08866.example_4`,
  `Papers.arxiv_2106_08866.example_5`, `Papers.arxiv_2106_08866.example_7`: sharpness
  examples for Theorems 1–8.
* `Papers.arxiv_2106_08866.theorem_7_counterexample_of_ae_le`: explicit rank-one coefficient
  field `a` in every dimension `n ≥ 2` with `q = 1`, `v ≤ u` a.e., vanishing capacity limit
  `cap_{L,2}(B_{R/2}, ℝ^n \ B_R) R^{-n} → 0`, and `u ≠ v` on a set of positive measure.
* `Papers.arxiv_2106_08866.example_4_uniform_alpha_counterexample`,
  `Papers.arxiv_2106_08866.example_5_uniform_alpha_counterexample`: counterexamples showing
  that no uniform `α(μ) > 0` independent of `(q, σ)` works in Examples 4 and 5.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Section 2 (Examples 2, 4,
  5, 7 and Theorem 7).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2106_08866

/-! ### Weight coefficient ellipticity and smooth divergence bridge -/

/-- The radial power-weight matrix field `weightCoeff σ` is a nonnegative elliptic coefficient
field for every dimension `n` and exponent `σ`. -/
theorem isNonnegEllipticCoeff_weightCoeff (n : ℕ) (σ : ℝ) :
    IsNonnegEllipticCoeff (weightCoeff (n := n) σ) :=
  isNonnegEllipticCoeff_smul_id_of_continuous
    (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun _ ↦ Or.inl (by positivity)))
    (fun _ ↦ Real.rpow_nonneg (by positivity) _)

private theorem wLqLoc_zero_eq_ofContDiff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) :
    (0 : WLqLoc a ha q) = WLqLoc.ofContDiff ha q (fun _ ↦ 0) contDiff_const := by
  refine WLqLoc.ext (fun _ ↦ rfl) fun Q hc hb hn ↦ ?_
  apply WLq.ext <;> apply Lp.ext
  · have h0 : ((0 : WLqLoc a ha q).localRep Q hc hb hn) = 0 := rfl
    rw [h0, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ (qHatENN q) (volume.restrict (Q : Set (E n))),
      WLq.val_ofContDiff_ae ha q hb (fun _ ↦ 0) contDiff_const] with x h1 h2
    change ((0 : Lp ℝ (qHatENN q) (volume.restrict (Q : Set (E n)))) : E n → ℝ) x =
      ((WLq.val (WLq.ofContDiff ha q hb (fun _ ↦ 0) contDiff_const) : E n → ℝ)) x
    rw [h1, h2]; rfl
  · have h0 : ((0 : WLqLoc a ha q).localRep Q hc hb hn) = 0 := rfl
    rw [h0, map_zero]
    filter_upwards [Lp.coeFn_zero (E n) 2 (volume.restrict (Q : Set (E n))),
      WLq.weightedGrad_ofContDiff_ae ha q hb (fun _ ↦ 0) contDiff_const] with x h1 h2
    change ((0 : Lp (E n) 2 (volume.restrict (Q : Set (E n)))) : E n → E n) x =
      ((WLq.weightedGrad (WLq.ofContDiff ha q hb (fun _ ↦ 0) contDiff_const) : E n → E n)) x
    rw [h1, h2, weightedGradFun_const]; rfl

private theorem contDiff_weight_mul_fderiv {n : ℕ} (σ : ℝ) {f : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ 1 (fun x : E n ↦
      (1 + ‖x‖ ^ 2) ^ (-σ / 2) * fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  have hw : ContDiff ℝ 1 (fun x : E n ↦ (1 + ‖x‖ ^ 2) ^ (-σ / 2)) :=
    (contDiff_radialPow (-σ / 2)).of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by simp)
  exact hw.mul (hdf.clm_apply contDiff_const)

private theorem energyPairing_weightCoeff_eq_neg_integral {n : ℕ} (σ q : ℝ)
    (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hcpt : HasCompactSupport ζ) :
    energyPairing (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q f hf)
        ζ hζ hcpt =
      -∫ x : E n, weightedLaplacian σ f x * ζ x := by
  rw [energyPairing_ofContDiff]
  let g : Fin n → E n → ℝ := fun i x ↦
    (1 + ‖x‖ ^ 2) ^ (-σ / 2) * fderiv ℝ f x (EuclideanSpace.single i 1)
  have hg_cd : ∀ i : Fin n, ContDiff ℝ 1 (g i) := fun i ↦ contDiff_weight_mul_fderiv σ hf i
  have hsimp : (fun x : E n ↦ ∑ i : Fin n, ∑ j : Fin n,
      weightCoeff σ x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
        (fderiv ℝ ζ x (EuclideanSpace.single j 1))) =
      fun x : E n ↦ ∑ i : Fin n, g i x * fderiv ℝ ζ x (EuclideanSpace.single i 1) := by
    ext x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [g, weightCoeff_apply, ↓reduceIte]
    · intro j _ hji
      simp [weightCoeff_apply, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsimp]
  have hint_g_dζ : ∀ i : Fin n,
      Integrable (fun x : E n ↦ g i x * fderiv ℝ ζ x (EuclideanSpace.single i 1)) := fun i ↦
    ((hg_cd i).continuous.mul
      ((hζ.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      ((hcpt.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] ℝ ↦ T (EuclideanSpace.single i 1))
        rfl).mul_left
  have hint_dg_ζ : ∀ i : Fin n,
      Integrable (fun x : E n ↦ fderiv ℝ (g i) x (EuclideanSpace.single i 1) * ζ x) := fun i ↦
    ((((hg_cd i).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hζ.continuous).integrable_of_hasCompactSupport hcpt.mul_left
  have hint_g_ζ : ∀ i : Fin n, Integrable (fun x : E n ↦ g i x * ζ x) := fun i ↦
    ((hg_cd i).continuous.mul hζ.continuous).integrable_of_hasCompactSupport hcpt.mul_left
  have hibp : ∀ i : Fin n,
      (∫ x : E n, g i x * fderiv ℝ ζ x (EuclideanSpace.single i 1)) =
        -∫ x : E n, fderiv ℝ (g i) x (EuclideanSpace.single i 1) * ζ x := fun i ↦ by
    have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hint_dg_ζ i) (hint_g_dζ i) (hint_g_ζ i)
      (fun x _ ↦ ((hg_cd i).differentiable (by simp)).differentiableAt)
      (fun x _ ↦ (hζ.differentiable (by simp)).differentiableAt)
    linarith
  have hsum_eq : (fun x : E n ↦ weightedLaplacian σ f x * ζ x) =
      fun x : E n ↦ ∑ i : Fin n, fderiv ℝ (g i) x (EuclideanSpace.single i 1) * ζ x := by
    ext x
    simp only [weightedLaplacian_def, Finset.sum_mul, g]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_g_dζ i)]
  simp_rw [hibp, Finset.sum_neg_distrib, hsum_eq,
    integral_finsetSum Finset.univ (fun i _ ↦ hint_dg_ζ i)]

/-- Smooth divergence integration-by-parts bridge: for `q > 0`, smooth functions `u, v ∈ C^∞`
satisfying `L_σ u + |u|^{q-1}u ≤ L_σ v + |v|^{q-1}v` pointwise everywhere on `ℝ^n` form an
entire solution `(u, v)` in `W^{L_σ, q}_{\mathrm{loc}}(ℝ^n)`. -/
theorem isEntireSolution_of_weightedLaplacian_le {n : ℕ} (σ q : ℝ) (hq : 0 < q)
    (u v : E n → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hle : ∀ x : E n,
      weightedLaplacian σ u x + signedRpow q (u x) ≤
        weightedLaplacian σ v x + signedRpow q (v x)) :
    IsEntireSolution (weightCoeff σ) (isNonnegEllipticCoeff_weightCoeff n σ) q
      (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q u hu)
      (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q v hv) := by
  rw [isEntireSolution_iff]
  intro ζ hζ hcpt hζ_nonneg
  simp only [WLqLoc.coe_ofContDiff]
  rw [energyPairing_weightCoeff_eq_neg_integral σ q u hu ζ hζ hcpt,
    energyPairing_weightCoeff_eq_neg_integral σ q v hv ζ hζ hcpt]
  have hint_lap : ∀ (w : E n → ℝ), ContDiff ℝ ∞ w →
      Integrable (fun x : E n ↦ weightedLaplacian σ w x * ζ x) := fun w hw ↦ by
    have h_eq : (fun x : E n ↦ weightedLaplacian σ w x * ζ x) =
        fun x ↦ ∑ i : Fin n, fderiv ℝ (fun y ↦
          (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ w y (EuclideanSpace.single i 1))
          x (EuclideanSpace.single i 1) * ζ x := by
      ext x; simp [weightedLaplacian_def, Finset.sum_mul]
    rw [h_eq]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((((contDiff_weight_mul_fderiv σ hw i).continuous_fderiv (by simp)).clm_apply
      continuous_const).mul hζ.continuous).integrable_of_hasCompactSupport hcpt.mul_left
  have hint_nl : ∀ (w : E n → ℝ), ContDiff ℝ ∞ w →
      Integrable (fun x : E n ↦ (|w x| ^ (q - 1) * w x) * ζ x) := fun w hw ↦
    (((continuous_signedRpow hq).comp hw.continuous).mul
      hζ.continuous).integrable_of_hasCompactSupport hcpt.mul_left
  have hu_lap := hint_lap u hu
  have hv_lap := hint_lap v hv
  have hu_nl := hint_nl u hu
  have hv_nl := hint_nl v hv
  have h_eq : ∀ w : E n → ℝ,
      (fun x : E n ↦ (weightedLaplacian σ w x + signedRpow q (w x)) * ζ x) =
        fun x ↦ weightedLaplacian σ w x * ζ x + (|w x| ^ (q - 1) * w x) * ζ x := fun w ↦ by
    ext x; simp only [add_mul, signedRpow_def]
  have hu_add : Integrable (fun x : E n ↦ (weightedLaplacian σ u x + signedRpow q (u x)) * ζ x)
      volume := by rw [h_eq]; exact hu_lap.add hu_nl
  have hv_add : Integrable (fun x : E n ↦ (weightedLaplacian σ v x + signedRpow q (v x)) * ζ x)
      volume := by rw [h_eq]; exact hv_lap.add hv_nl
  have hmono : ∫ x : E n, (weightedLaplacian σ u x + signedRpow q (u x)) * ζ x ≤
      ∫ x : E n, (weightedLaplacian σ v x + signedRpow q (v x)) * ζ x :=
    integral_mono hu_add hv_add (fun x ↦ mul_le_mul_of_nonneg_right (hle x) (hζ_nonneg x))
  rw [h_eq u, h_eq v, integral_add hu_lap hu_nl, integral_add hv_lap hv_nl] at hmono
  linarith

/-! ### Sharpness Examples 2, 4, 5, and 7 -/

/-- Sharpness Example 2 (`0 < q < 1`, `σ < n - 2`): for any `0 < μ < (n - 2 - σ) / 2`, there
exists `α > 0` such that `u(x) = α (1 + ‖x‖^2)^{(2+σ)/(2(1-q))} + (1 + ‖x‖^2)^{-μ}` and
`v(x) = α (1 + ‖x‖^2)^{(2+σ)/(2(1-q))}` form an entire solution pair for `L_σ` with `v < u`
everywhere on `ℝ^n`. -/
theorem example_2 {n : ℕ} (hn : 2 ≤ n) {q σ μ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (_hσ : σ < (n : ℝ) - 2)
    (hμ0 : 0 < μ) (hμ1 : μ < ((n : ℝ) - 2 - σ) / 2) :
    ∃ α > 0,
      let u : E n → ℝ := fun x ↦ α * radialPow ((2 + σ) / (2 * (1 - q))) x + radialPow (-μ) x
      let v : E n → ℝ := fun x ↦ α * radialPow ((2 + σ) / (2 * (1 - q))) x
      IsEntireSolution (weightCoeff σ) (isNonnegEllipticCoeff_weightCoeff n σ) q
        (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q u
          ((ContDiff.mul contDiff_const (contDiff_radialPow _)).add (contDiff_radialPow _)))
        (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q v
          (ContDiff.mul contDiff_const (contDiff_radialPow _))) ∧
      ∀ x : E n, v x < u x := by
  obtain ⟨α, hα_pos, hineq⟩ := example2_ineq hn hq0 hq1 hμ0 hμ1
  refine ⟨α, hα_pos, ?_, fun x ↦ lt_add_of_pos_right _ (radialPow_pos (-μ) x)⟩
  refine isEntireSolution_of_weightedLaplacian_le σ q hq0 _ _ _ _ fun x ↦ ?_
  have hu_pos : 0 < α * radialPow ((2 + σ) / (2 * (1 - q))) x + radialPow (-μ) x :=
    add_pos (mul_pos hα_pos (radialPow_pos _ x)) (radialPow_pos _ x)
  have hv_pos : 0 < α * radialPow ((2 + σ) / (2 * (1 - q))) x :=
    mul_pos hα_pos (radialPow_pos _ x)
  rw [signedRpow_of_pos q hu_pos, signedRpow_of_pos q hv_pos]
  exact hineq x

/-- Sharpness Example 4 (`q > 1`, `σ ≤ -2`): for any `-(σ + 2) / 2 < μ < (n - σ - 2) / 2`,
there exists `α > 0` such that `u(x) = α (1 + ‖x‖^2)^{-μ}` and `v(x) = 0` form an entire
solution pair for `L_σ` with `0 < u` everywhere on `ℝ^n`. -/
theorem example_4 {n : ℕ} {q σ μ : ℝ}
    (hq : 1 < q) (hσ : σ ≤ -2) (hμ1 : -(σ + 2) / 2 < μ) (hμ2 : μ < ((n : ℝ) - σ - 2) / 2) :
    ∃ α > 0,
      let u : E n → ℝ := fun x ↦ α * radialPow (-μ) x
      IsEntireSolution (weightCoeff σ) (isNonnegEllipticCoeff_weightCoeff n σ) q
        (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q u
          (ContDiff.mul contDiff_const (contDiff_radialPow _)))
        0 ∧
      ∀ x : E n, 0 < u x := by
  obtain ⟨α, hα_pos, hineq⟩ := example4_ineq hq hσ hμ1 hμ2
  refine ⟨α, hα_pos, ?_, fun x ↦ mul_pos hα_pos (radialPow_pos (-μ) x)⟩
  rw [wLqLoc_zero_eq_ofContDiff]
  refine isEntireSolution_of_weightedLaplacian_le σ q (zero_lt_one.trans hq) _ _ _ _ fun x ↦ ?_
  have hu_pos : 0 < α * radialPow (-μ) x := mul_pos hα_pos (radialPow_pos (-μ) x)
  have hzero : weightedLaplacian σ (fun _ : E n ↦ (0 : ℝ)) x + signedRpow q 0 = 0 := by
    simp [weightedLaplacian_def]
  rw [signedRpow_of_pos q hu_pos, hzero]
  exact hineq x

/-- Sharpness Example 5 (`-2 < σ < n - 2`, `q > n / (n - σ - 2)`): for any
`(σ + 2) / (2 * (q - 1)) ≤ μ < (n - 2 - σ) / 2`, there exists `α > 0` such that
`u(x) = α (1 + ‖x‖^2)^{-μ}` and `v(x) = 0` form an entire solution pair for `L_σ` with `0 < u`
everywhere on `ℝ^n`. -/
theorem example_5 {n : ℕ} (_hn : 2 ≤ n) {q σ μ : ℝ}
    (hσ1 : -2 < σ) (hσ2 : σ < (n : ℝ) - 2) (hq : (n : ℝ) / ((n : ℝ) - σ - 2) < q)
    (hμ1 : (σ + 2) / (2 * (q - 1)) ≤ μ) (hμ2 : μ < ((n : ℝ) - 2 - σ) / 2) :
    ∃ α > 0,
      let u : E n → ℝ := fun x ↦ α * radialPow (-μ) x
      IsEntireSolution (weightCoeff σ) (isNonnegEllipticCoeff_weightCoeff n σ) q
        (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q u
          (ContDiff.mul contDiff_const (contDiff_radialPow _)))
        0 ∧
      ∀ x : E n, 0 < u x := by
  have hden : 0 < (n : ℝ) - σ - 2 := by linarith
  have hratio : 1 < (n : ℝ) / ((n : ℝ) - σ - 2) := (one_lt_div hden).2 (by linarith)
  have hq1 : 1 < q := hratio.trans hq
  obtain ⟨α, hα_pos, hineq⟩ := example5_ineq hq1 hσ1 hμ1 hμ2
  refine ⟨α, hα_pos, ?_, fun x ↦ mul_pos hα_pos (radialPow_pos (-μ) x)⟩
  rw [wLqLoc_zero_eq_ofContDiff]
  refine isEntireSolution_of_weightedLaplacian_le σ q (zero_lt_one.trans hq1) _ _ _ _ fun x ↦ ?_
  have hu_pos : 0 < α * radialPow (-μ) x := mul_pos hα_pos (radialPow_pos (-μ) x)
  have hzero : weightedLaplacian σ (fun _ : E n ↦ (0 : ℝ)) x + signedRpow q 0 = 0 := by
    simp [weightedLaplacian_def]
  rw [signedRpow_of_pos q hu_pos, hzero]
  exact hineq x

/-- Sharpness Example 7 (`q = 1`, `σ ≤ -2`): for `μ` in the corresponding admissible range,
`u(x) = (1 + ‖x‖^2)^{-μ}` and `v(x) = 0` form an entire solution pair for `L_σ` with `0 < u`
everywhere on `ℝ^n`. -/
theorem example_7 {n : ℕ} (hn : 2 ≤ n) {σ μ : ℝ} (hσ : σ ≤ -2)
    (hμ : (σ ≤ -2 - 1 / (n : ℝ) ∧ 1 / (2 * (n : ℝ)) ≤ μ ∧ μ ≤ -(σ + 2) / 2) ∨
      (-2 - 1 / (n : ℝ) < σ ∧
        ((n : ℝ) - σ - 2 - Real.sqrt (((n : ℝ) - σ - 2) ^ 2 - 4)) / 4 ≤ μ ∧
        μ ≤ ((n : ℝ) - σ - 2 + Real.sqrt (((n : ℝ) - σ - 2) ^ 2 - 4)) / 4)) :
    let u : E n → ℝ := radialPow (-μ)
    IsEntireSolution (weightCoeff σ) (isNonnegEllipticCoeff_weightCoeff n σ) 1
      (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) 1 u (contDiff_radialPow (-μ)))
      0 ∧
    ∀ x : E n, 0 < u x := by
  refine ⟨?_, fun x ↦ radialPow_pos (-μ) x⟩
  rw [wLqLoc_zero_eq_ofContDiff]
  refine isEntireSolution_of_weightedLaplacian_le σ 1 zero_lt_one _ _ _ _ fun x ↦ ?_
  have hzero : weightedLaplacian σ (fun _ : E n ↦ (0 : ℝ)) x + signedRpow 1 0 = 0 := by
    simp [weightedLaplacian_def]
  rw [signedRpow_one, hzero]
  exact example7_ineq hn hσ hμ x

/-! ### Degenerate rank-one counterexample to Theorem 7 as literally stated -/

private def stripSet {n : ℕ} (i0 : Fin n) : Set (E n) :=
  {x : E n | ∀ k : Fin n, k ≠ i0 → |x k| ≤ 1}

private def stripWeight {n : ℕ} (i0 : Fin n) (x : E n) : ℝ :=
  (stripSet i0).indicator (fun y : E n ↦ 2 * (1 + (y i0) ^ 2) ^ (5 / 4 : ℝ)) x

private def rankOneMat {n : ℕ} (i0 : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if i = i0 ∧ j = i0 then 1 else 0

private def bumpProd {n : ℕ} (i0 : Fin n) (x : E n) : ℝ :=
  ∏ k ∈ Finset.univ.erase i0, expNegInvGlue (1 - (x k) ^ 2)

private def counterexFun {n : ℕ} (i0 : Fin n) (x : E n) : ℝ :=
  (1 + (x i0) ^ 2) ^ (-1 / 4 : ℝ) * bumpProd i0 x

private theorem isNonnegEllipticCoeff_strip {n : ℕ} (i0 : Fin n) :
    IsNonnegEllipticCoeff (fun x : E n ↦ stripWeight i0 x • rankOneMat i0) := by
  have hS_eq : stripSet i0 = ⋂ k ∈ (Finset.univ.erase i0), {x : E n | |x k| ≤ 1} := by
    ext x
    simp only [stripSet, Set.mem_ofPred_eq, mem_iInter, Finset.mem_erase, ne_eq, Finset.mem_univ,
      and_true]
  have hS_closed : IsClosed (stripSet i0) := by
    rw [hS_eq]
    refine isClosed_biInter fun k _ ↦ isClosed_le ?_ continuous_const
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).abs
  have hg_cont : Continuous (fun y : E n ↦ 2 * (1 + (y i0) ^ 2) ^ (5 / 4 : ℝ)) := by
    refine continuous_const.mul (Continuous.rpow_const ?_ (fun _ ↦ Or.inl (by positivity)))
    exact continuous_const.add ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i0).pow 2)
  have hmeas : AEStronglyMeasurable (fun x : E n ↦ stripWeight i0 x • rankOneMat i0) volume :=
    (hg_cont.measurable.indicator hS_closed.measurableSet).aestronglyMeasurable.smul
      aestronglyMeasurable_const
  refine ⟨hmeas, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max M₀ 0, fun x hx i j ↦ ?_⟩
    have hcx : |stripWeight i0 x| ≤ max M₀ 0 := by
      by_cases hxS : x ∈ stripSet i0
      · simp only [stripWeight, Set.indicator_of_mem hxS]
        exact (hM₀ x hx).trans (le_max_left _ _)
      · simp only [stripWeight, Set.indicator_of_notMem hxS, abs_zero]
        exact le_max_right _ _
    have heij : |rankOneMat i0 i j| ≤ 1 := by
      simp only [rankOneMat, Matrix.of_apply]
      split_ifs <;> norm_num
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_mul hcx heij (abs_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
  · intro x
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat,
      Matrix.of_apply]
    by_cases h1 : i = i0 <;> by_cases h2 : j = i0 <;> simp [h1, h2]
  · refine Eventually.of_forall fun x ξ ↦ ?_
    have hc_nonneg : 0 ≤ stripWeight i0 x :=
      Set.indicator_nonneg (fun y _ ↦ by positivity) x
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
        (stripWeight i0 x • rankOneMat i0) i j * ξ i * ξ j) =
        stripWeight i0 x * (ξ i0) ^ 2 := by
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single i0]
        · simp [rankOneMat, sq]; ring
        · intro j _ hj0; simp [rankOneMat, hj0]
        · intro hi0; exact absurd (Finset.mem_univ i0) hi0
      · intro i _ hi0
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [rankOneMat, hi0]
      · intro hi0; exact absurd (Finset.mem_univ i0) hi0
    rw [hsum]
    exact mul_nonneg hc_nonneg (sq_nonneg _)

private theorem contDiff_bumpProd {n : ℕ} (i0 : Fin n) : ContDiff ℝ ∞ (bumpProd i0) := by
  unfold bumpProd
  refine contDiff_prod fun k _ ↦ ?_
  have h1 : ContDiff ℝ ∞ (fun x : E n ↦ 1 - (x k) ^ 2) :=
    contDiff_const.sub (((EuclideanSpace.proj k : E n →L[ℝ] ℝ).contDiff).pow 2)
  exact (expNegInvGlue.contDiff (n := ⊤)).comp h1

private theorem contDiff_counterexFun {n : ℕ} (i0 : Fin n) :
    ContDiff ℝ ∞ (counterexFun i0) := by
  have hbase : ContDiff ℝ ∞ (fun x : E n ↦ (1 + (x i0) ^ 2) ^ (-1 / 4 : ℝ)) :=
    ContDiff.rpow_const_of_ne
      (contDiff_const.add (((EuclideanSpace.proj i0 : E n →L[ℝ] ℝ).contDiff).pow 2))
      (fun _ ↦ by positivity)
  exact hbase.mul (contDiff_bumpProd i0)

private theorem bumpProd_nonneg {n : ℕ} (i0 : Fin n) (x : E n) : 0 ≤ bumpProd i0 x :=
  Finset.prod_nonneg fun _ _ ↦ expNegInvGlue.nonneg _

private theorem counterexFun_nonneg {n : ℕ} (i0 : Fin n) (x : E n) : 0 ≤ counterexFun i0 x :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (bumpProd_nonneg i0 x)

private theorem fderiv_bumpProd_single_self {n : ℕ} (i0 : Fin n) (x : E n) :
    fderiv ℝ (bumpProd i0) x (EuclideanSpace.single i0 1) = 0 := by
  let e : E n := EuclideanSpace.single i0 1
  have hdiff : DifferentiableAt ℝ (bumpProd i0) x :=
    ((contDiff_bumpProd i0).differentiable (by simp)) x
  have hd : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hpt : HasFDerivAt (bumpProd i0) (fderiv ℝ (bumpProd i0) x) (x + (0 : ℝ) • e) := by
    simpa using hdiff.hasFDerivAt
  have hderiv : deriv (bumpProd i0 ∘ fun t : ℝ ↦ x + t • e) 0 =
      fderiv ℝ (bumpProd i0) x e :=
    (hpt.comp_hasDerivAt (0 : ℝ) hd).deriv
  have hconst : (bumpProd i0 ∘ fun t : ℝ ↦ x + t • e) = fun _ ↦ bumpProd i0 x := by
    ext t
    dsimp only [Function.comp_def, bumpProd]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_ne : k ≠ i0 := (Finset.mem_erase.mp hk).1
    have hcoord : (x + t • e) k = x k := by
      simp [e, EuclideanSpace.single, hk_ne]
    rw [hcoord]
  rw [← hderiv, hconst, deriv_const]

private theorem fderiv_counterexFun_single {n : ℕ} (i0 : Fin n) (x : E n) :
    fderiv ℝ (counterexFun i0) x (EuclideanSpace.single i0 1) =
      -(1 / 2 : ℝ) * (x i0) * (1 + (x i0) ^ 2) ^ (-5 / 4 : ℝ) * bumpProd i0 x := by
  let p0 : E n →L[ℝ] ℝ := EuclideanSpace.proj i0
  let g : E n → ℝ := fun y ↦ (1 + (p0 y) ^ 2) ^ (-1 / 4 : ℝ)
  have h1 : HasFDerivAt (fun y : E n ↦ 1 + (p0 y) ^ 2) ((2 * x i0) • p0) x := by
    have hp := (p0.hasFDerivAt (x := x).pow 2).const_add 1
    convert hp using 1
    ext v; simp [p0]
  have hg_fderiv : HasFDerivAt g
      (((-1 / 4 : ℝ) * (1 + (x i0) ^ 2) ^ (-5 / 4 : ℝ) * (2 * x i0)) • p0) x := by
    have hr := h1.rpow_const (p := (-1 / 4 : ℝ)) (Or.inl (by positivity))
    change HasFDerivAt g _ x
    convert hr using 1
    ext v
    simp only [smul_apply, smul_eq_mul, p0, PiLp.proj_apply]
    norm_num; ring
  have hP : DifferentiableAt ℝ (bumpProd i0) x :=
    ((contDiff_bumpProd i0).differentiable (by simp)) x
  have hmul : HasFDerivAt (counterexFun i0)
      (g x • fderiv ℝ (bumpProd i0) x +
        bumpProd i0 x •
          (((-1 / 4 : ℝ) * (1 + (x i0) ^ 2) ^ (-5 / 4 : ℝ) * (2 * x i0)) • p0)) x := by
    change HasFDerivAt (fun y ↦ g y * bumpProd i0 y) _ x
    exact hg_fderiv.mul hP.hasFDerivAt
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_bumpProd_single_self,
    mul_zero, zero_add, p0, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_eq_same]
  ring

private theorem stripWeight_mul_fderiv_counterexFun {n : ℕ} (i0 : Fin n) (x : E n) :
    stripWeight i0 x * fderiv ℝ (counterexFun i0) x (EuclideanSpace.single i0 1) =
      -(x i0) * bumpProd i0 x := by
  rw [fderiv_counterexFun_single]
  by_cases hxS : x ∈ stripSet i0
  · rw [stripWeight, Set.indicator_of_mem hxS]
    have hpos : 0 < 1 + (x i0) ^ 2 := by positivity
    have hpow : (1 + (x i0) ^ 2) ^ (5 / 4 : ℝ) * (1 + (x i0) ^ 2) ^ (-5 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hpos]
      norm_num
    calc 2 * (1 + (x i0) ^ 2) ^ (5 / 4 : ℝ) *
          (-(1 / 2 : ℝ) * x i0 * (1 + (x i0) ^ 2) ^ (-5 / 4 : ℝ) * bumpProd i0 x)
        = -(x i0) * ((1 + (x i0) ^ 2) ^ (5 / 4 : ℝ) * (1 + (x i0) ^ 2) ^ (-5 / 4 : ℝ)) *
            bumpProd i0 x := by ring
      _ = -(x i0) * bumpProd i0 x := by rw [hpow, mul_one]
  · rw [stripWeight, Set.indicator_of_notMem hxS, zero_mul]
    simp only [stripSet, Set.mem_ofPred_eq, not_forall, not_le] at hxS
    obtain ⟨k, hk_ne, hk_gt⟩ := hxS
    have hk_mem : k ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩
    have hsq : 1 ≤ (x k) ^ 2 := by nlinarith [abs_nonneg (x k), sq_abs (x k)]
    have hzero : expNegInvGlue (1 - (x k) ^ 2) = 0 :=
      expNegInvGlue.zero_of_nonpos (by linarith)
    have hP0 : bumpProd i0 x = 0 := Finset.prod_eq_zero hk_mem hzero
    rw [hP0, mul_zero]

private theorem isEntireSolution_counterex {n : ℕ} (i0 : Fin n) :
    let a : E n → Matrix (Fin n) (Fin n) ℝ := fun x ↦ stripWeight i0 x • rankOneMat i0
    let ha : IsNonnegEllipticCoeff a := isNonnegEllipticCoeff_strip i0
    IsEntireSolution a ha 1
      (WLqLoc.ofContDiff ha 1 (counterexFun i0) (contDiff_counterexFun i0)) 0 := by
  intro a ha
  rw [wLqLoc_zero_eq_ofContDiff, isEntireSolution_iff_classical]
  intro ζ hζ hcpt hζ_nonneg
  have hzero : (∫ x : E n, ∑ i : Fin n, ∑ j : Fin n,
      a x i j * (fderiv ℝ (fun _ : E n ↦ (0 : ℝ)) x (EuclideanSpace.single i 1)) *
        (fderiv ℝ ζ x (EuclideanSpace.single j 1))) -
      ∫ x : E n, (|(0 : ℝ)| ^ ((1 : ℝ) - 1) * (0 : ℝ)) * ζ x = 0 := by simp
  rw [hzero]
  let H : E n → ℝ := fun x ↦ -(x i0) * bumpProd i0 x
  have hH_cd : ContDiff ℝ ∞ H :=
    ((EuclideanSpace.proj i0 : E n →L[ℝ] ℝ).contDiff.neg).mul (contDiff_bumpProd i0)
  have hH_deriv : ∀ x : E n, fderiv ℝ H x (EuclideanSpace.single i0 1) = -bumpProd i0 x := by
    intro x
    let p0 : E n →L[ℝ] ℝ := EuclideanSpace.proj i0
    have hP : DifferentiableAt ℝ (bumpProd i0) x :=
      ((contDiff_bumpProd i0).differentiable (by simp)) x
    have hmul : HasFDerivAt H
        ((-x i0) • fderiv ℝ (bumpProd i0) x + bumpProd i0 x • (-p0)) x := by
      change HasFDerivAt (fun y ↦ (-p0 y) * bumpProd i0 y) _ x
      exact (p0.hasFDerivAt (x := x).neg).mul hP.hasFDerivAt
    rw [hmul.fderiv]
    simp [p0, fderiv_bumpProd_single_self]
  have hpair_eq : (fun x : E n ↦ ∑ i : Fin n, ∑ j : Fin n,
      a x i j * (fderiv ℝ (counterexFun i0) x (EuclideanSpace.single i 1)) *
        (fderiv ℝ ζ x (EuclideanSpace.single j 1))) =
      fun x : E n ↦ H x * fderiv ℝ ζ x (EuclideanSpace.single i0 1) := by
    ext x
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · simp only [a, Matrix.smul_apply, smul_eq_mul, rankOneMat, Matrix.of_apply, and_self,
          ↓reduceIte, mul_one]
        rw [stripWeight_mul_fderiv_counterexFun]
      · intro j _ hj0; simp [a, rankOneMat, hj0]
      · intro hi0; exact absurd (Finset.mem_univ i0) hi0
    · intro i _ hi0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [a, rankOneMat, hi0]
    · intro hi0; exact absurd (Finset.mem_univ i0) hi0
  have hint1 : Integrable (fun x : E n ↦ fderiv ℝ H x (EuclideanSpace.single i0 1) * ζ x) :=
    (((hH_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hζ.continuous).integrable_of_hasCompactSupport hcpt.mul_left
  have hint2 : Integrable (fun x : E n ↦ H x * fderiv ℝ ζ x (EuclideanSpace.single i0 1)) :=
    (hH_cd.continuous.mul
      ((hζ.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      ((hcpt.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] ℝ ↦ T (EuclideanSpace.single i0 1))
        rfl).mul_left
  have hint3 : Integrable (fun x : E n ↦ H x * ζ x) :=
    (hH_cd.continuous.mul hζ.continuous).integrable_of_hasCompactSupport hcpt.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint1 hint2 hint3
    (fun x _ ↦ (hH_cd.differentiable (by simp)).differentiableAt)
    (fun x _ ↦ (hζ.differentiable (by simp)).differentiableAt)
  have hpair_val : (∫ x : E n, H x * fderiv ℝ ζ x (EuclideanSpace.single i0 1)) =
      ∫ x : E n, bumpProd i0 x * ζ x := by
    have h_neg : (∫ x : E n, fderiv ℝ H x (EuclideanSpace.single i0 1) * ζ x) =
        -∫ x : E n, bumpProd i0 x * ζ x := by
      simp_rw [hH_deriv, neg_mul, integral_neg]
    linarith
  rw [hpair_eq, hpair_val]
  have hint_P : Integrable (fun x : E n ↦ bumpProd i0 x * ζ x) :=
    ((contDiff_bumpProd i0).continuous.mul hζ.continuous).integrable_of_hasCompactSupport
      hcpt.mul_left
  have hint_f0 : Integrable (fun x : E n ↦ counterexFun i0 x * ζ x) :=
    ((contDiff_counterexFun i0).continuous.mul hζ.continuous).integrable_of_hasCompactSupport
      hcpt.mul_left
  have hint_f : Integrable (fun x : E n ↦
      (|counterexFun i0 x| ^ ((1 : ℝ) - 1) * counterexFun i0 x) * ζ x) := by
    simpa [sub_self, Real.rpow_zero, one_mul] using hint_f0
  refine sub_nonneg.mpr (integral_mono hint_f hint_P fun x ↦ ?_)
  simp only [sub_self, Real.rpow_zero, one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hζ_nonneg x)
  have h1 : (1 + (x i0) ^ 2) ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
  exact (mul_le_mul_of_nonneg_right h1 (bumpProd_nonneg i0 x)).trans_eq (one_mul _)

private noncomputable def radCutoff {n : ℕ} (R : ℝ) (x : E n) : ℝ :=
  max 0 (min 1 ((R - ‖x‖) / (R / 2)))

private theorem isCapAdmissible_radCutoff {n : ℕ} {R : ℝ} (hR : 0 < R) :
    IsCapAdmissible (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ
      (radCutoff (n := n) R) := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hlip : LipschitzWith ⟨(R / 2)⁻¹, inv_nonneg.2 hR2.le⟩ (radCutoff (n := n) R) := by
    refine LipschitzWith.of_dist_le_mul fun (x y : E n) ↦ ?_
    rw [Real.dist_eq]
    set u := (R - ‖x‖) / (R / 2)
    set v := (R - ‖y‖) / (R / 2)
    have hmin : |min (1 : ℝ) u - min (1 : ℝ) v| ≤ |u - v| := by
      rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
      · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (sub_nonneg.2 hv)]
        exact le_trans (sub_le_sub_right hu v) (le_abs_self _)
      · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (sub_nonpos.2 hu), neg_sub]
        exact le_trans (sub_le_sub_right hv u) (abs_sub_comm u v ▸ le_abs_self _)
      · rw [min_eq_right hu, min_eq_right hv]
    have hmax : |radCutoff R x - radCutoff R y| ≤ |min (1 : ℝ) u - min (1 : ℝ) v| := by
      simp only [radCutoff, u, v]
      rw [max_comm (0 : ℝ) (min 1 u), max_comm (0 : ℝ) (min 1 v)]
      exact abs_max_sub_max_le_abs (min 1 u) (min 1 v) (0 : ℝ)
    calc |radCutoff R x - radCutoff R y|
        ≤ |min (1 : ℝ) u - min (1 : ℝ) v| := hmax
      _ ≤ |u - v| := hmin
      _ = (R / 2)⁻¹ * |‖y‖ - ‖x‖| := by
          have heq : u - v = (‖y‖ - ‖x‖) / (R / 2) := by simp only [u, v]; ring
          rw [heq, abs_div, abs_of_pos hR2, div_eq_inv_mul]
      _ ≤ (R / 2)⁻¹ * dist x y :=
          mul_le_mul_of_nonneg_left (dist_comm x y ▸ abs_norm_sub_norm_le y x)
            (inv_nonneg.2 hR2.le)
  refine ⟨fun _ _ ↦ ⟨_, hlip.lipschitzOnWith⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hge : 1 ≤ (R - ‖x‖) / (R / 2) := (one_le_div hR2).2 (by linarith)
    simp [radCutoff, min_eq_left hge]
  · intro x hx
    rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
    have hle : (R - ‖x‖) / (R / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR2.le
    simp [radCutoff, max_eq_left (le_trans (min_le_right _ _) hle)]
  · exact fun x ↦ le_max_left _ _
  · exact fun x ↦ max_le zero_le_one (min_le_left _ _)

private theorem norm_fderiv_norm_le {n : ℕ} {x : E n} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E n ↦ ‖y‖) x‖ ≤ 1 := by
  have h : (fun y : E n ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) := by
    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  have hd : HasFDerivAt (fun y : E n ↦ ‖y‖)
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    h ▸ (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx)).ne'
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg x), one_mul]
  have hcs : |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos (by positivity), abs_of_pos two_pos]
  calc 1 / (2 * ‖x‖) * (2 * |⟪x, v⟫_ℝ|)
      = ‖x‖⁻¹ * |⟪x, v⟫_ℝ| := by field_simp [hx_pos.ne']
    _ ≤ ‖x‖⁻¹ * (‖x‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hx_pos.le)
    _ = ‖v‖ := by field_simp [hx_pos.ne']

private theorem tendsto_eCondenserCap_counterex {n : ℕ} (hn : 2 ≤ n) (i0 : Fin n) :
    Filter.Tendsto (fun R : ℝ ↦
      eCondenserCap (fun x : E n ↦ stripWeight i0 x • rankOneMat i0) 2
        (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ *
        ENNReal.ofReal (R ^ (-(n : ℝ)))) Filter.atTop (𝓝 0) := by
  let a : E n → Matrix (Fin n) (Fin n) ℝ := fun x ↦ stripWeight i0 x • rankOneMat i0
  let C₀ : ℝ := 8 * (2 : ℝ) ^ (5 / 4 : ℝ) * (2 : ℝ) ^ n
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have htend : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (C₀ * R ^ (3 / 2 - (n : ℝ))))
      Filter.atTop (𝓝 (ENNReal.ofReal 0)) := by
    have hneg : 0 < (n : ℝ) - 3 / 2 := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hpow := (tendsto_rpow_neg_atTop hneg).const_mul C₀
    simpa [mul_zero, neg_sub] using ENNReal.tendsto_ofReal hpow
  rw [ENNReal.ofReal_zero] at htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  refine eventually_atTop.2 ⟨1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR2_pos : 0 < R / 2 := half_pos hR_pos
  have hadm := isCapAdmissible_radCutoff (n := n) hR_pos
  let lo : Fin n → ℝ := fun k ↦ if k = i0 then -R else -1
  let hi : Fin n → ℝ := fun k ↦ if k = i0 then R else 1
  let box : Set (E n) := WithLp.ofLp ⁻¹' Set.Icc lo hi
  have hbox_meas : MeasurableSet box :=
    measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hbox_vol : volume box = ENNReal.ofReal ((2 : ℝ) ^ n * R) := by
    have hmp := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (measurableSet_Icc (a := lo) (b := hi)).nullMeasurableSet
    dsimp only [box]
    rw [hmp, Real.volume_Icc_pi]
    have hprod : (∏ i : Fin n, ENNReal.ofReal (hi i - lo i)) =
        ENNReal.ofReal (hi i0 - lo i0) *
          ∏ i ∈ Finset.univ.erase i0, ENNReal.ofReal (hi i - lo i) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ ENNReal.ofReal (hi i - lo i))
        (Finset.mem_univ i0)).symm
    rw [hprod]
    have hfirst : ENNReal.ofReal (hi i0 - lo i0) = ENNReal.ofReal (2 * R) := by
      congr 1; simp [hi, lo]; ring
    have hrest : (∏ i ∈ Finset.univ.erase i0, ENNReal.ofReal (hi i - lo i)) =
        (ENNReal.ofReal 2) ^ (n - 1) := by
      have hconst : ∀ i ∈ Finset.univ.erase i0, ENNReal.ofReal (hi i - lo i) = ENNReal.ofReal 2 :=
        fun i hi_mem ↦ by
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi_mem).1
          simp only [hi, lo, hne, ↓reduceIte]; norm_num
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
    rw [hfirst, hrest, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hn_pow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_rhs => rw [h1, pow_succ']
    calc (2 * R) * (2 : ℝ) ^ (n - 1) = ((2 : ℝ) * (2 : ℝ) ^ (n - 1)) * R := by ring
      _ = (2 : ℝ) ^ n * R := by rw [hn_pow]
  let M : ℝ := 8 * (2 : ℝ) ^ (5 / 4 : ℝ) * R ^ (1 / 2 : ℝ)
  have hM_nonneg : 0 ≤ M := by positivity
  have hcap_le : eCondenserCap a 2 (Metric.closedBall (0 : E n) (R / 2))
      (Metric.ball (0 : E n) R)ᶜ ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ n * R)) := by
    refine le_trans (iInf₂_le (radCutoff (n := n) R) hadm) ?_
    have hint_le : ∫⁻ x, capIntegrand a 2 (radCutoff (n := n) R) x ≤
        ∫⁻ x, box.indicator (fun _ ↦ ENNReal.ofReal M) x := by
      refine lintegral_mono_ae ?_
      have hs1 : (Metric.sphere (0 : E n) (R / 2))ᶜ ∈ ae volume :=
        compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) hR2_pos.ne')
      have hs2 : (Metric.sphere (0 : E n) R)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) hR_pos.ne')
      filter_upwards [hs1, hs2] with x hx_sr hx_sR
      have hed_eq : energyDensity a (radCutoff R) x =
          stripWeight i0 x * (fderiv ℝ (radCutoff R) x (EuclideanSpace.single i0 1)) ^ 2 := by
        rw [energyDensity_def, Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single i0]
          · simp [a, rankOneMat, sq]; ring
          · intro j _ hj0; simp [a, rankOneMat, hj0]
          · intro hi0; exact absurd (Finset.mem_univ i0) hi0
        · intro i _ hi0
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [a, rankOneMat, hi0]
        · intro hi0; exact absurd (Finset.mem_univ i0) hi0
      have hcap_eq : capIntegrand a 2 (radCutoff R) x =
          ENNReal.ofReal (energyDensity a (radCutoff R) x) := by
        simp [capIntegrand_def]
      rw [hcap_eq, hed_eq]
      rcases lt_trichotomy ‖x‖ (R / 2) with hlt_r | heq_r | hgt_r
      · have hev : radCutoff (n := n) R =ᶠ[𝓝 x] fun _ ↦ 1 := Filter.eventuallyEq_iff_exists_mem.2
          ⟨Metric.ball (0 : E n) (R / 2),
            Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt_r),
            fun y hy ↦ hadm.eq_one_on_D y (Metric.ball_subset_closedBall hy)⟩
        simp [hev.fderiv_eq]
      · exact absurd (mem_sphere_zero_iff_norm.2 heq_r) hx_sr
      · rcases lt_trichotomy ‖x‖ R with hlt_R | heq_R | hgt_R
        · by_cases hxS : x ∈ stripSet i0
          · have hx_bound : ∀ k : Fin n, |x k| ≤ hi k := fun k ↦ by
              by_cases hk : k = i0
              · subst hk
                have hk_norm : |x k| ≤ ‖x‖ := by
                  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
                simp only [hi, ↓reduceIte]; exact hk_norm.trans hlt_R.le
              · simp only [hi, hk, ↓reduceIte]; exact hxS k hk
            have hx_box : x ∈ box :=
              ⟨fun k ↦ by
                have hlo : lo k = -hi k := by by_cases hk : k = i0 <;> simp [lo, hi, hk]
                rw [hlo]; linarith [abs_le.mp (hx_bound k)],
              fun k ↦ (abs_le.mp (hx_bound k)).2⟩
            rw [Set.indicator_of_mem hx_box]
            refine ENNReal.ofReal_le_ofReal ?_
            have hx0 : x ≠ 0 := norm_pos_iff.1 (hR2_pos.trans hgt_r)
            let g : E n → ℝ := fun y ↦ (R - ‖y‖) / (R / 2)
            have hev : radCutoff (n := n) R =ᶠ[𝓝 x] g := by
              refine Filter.eventuallyEq_iff_exists_mem.2
                ⟨Metric.ball (0 : E n) R \ Metric.closedBall (0 : E n) (R / 2),
                  (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).mem_nhds
                    ⟨mem_ball_zero_iff.2 hlt_R, by simpa [mem_closedBall_zero_iff] using hgt_r⟩,
                  fun y hy ↦ ?_⟩
              have hy1 : (R - ‖y‖) / (R / 2) ≤ 1 := (div_le_one hR2_pos).2
                (by linarith [show R / 2 < ‖y‖ by simpa [mem_closedBall_zero_iff] using hy.2])
              have hy0 : 0 ≤ (R - ‖y‖) / (R / 2) :=
                div_nonneg (by linarith [mem_ball_zero_iff.1 hy.1]) hR2_pos.le
              simp [radCutoff, g, min_eq_right hy1, max_eq_right hy0]
            have hg_norm : ‖fderiv ℝ g x‖ ≤ (R / 2)⁻¹ := by
              have hderiv : fderiv ℝ g x = (-(R / 2)⁻¹) • fderiv ℝ (fun y : E n ↦ ‖y‖) x := by
                have h1 : g = fun y : E n ↦ (R / 2)⁻¹ * R + (-(R / 2)⁻¹) * ‖y‖ := by
                  ext y; ring
                have hd : DifferentiableAt ℝ (fun y : E n ↦ ‖y‖) x := by
                  have hsq : (fun y : E n ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) := by
                    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
                  rw [hsq]
                  exact (hasStrictFDerivAt_norm_sq x).differentiableAt.sqrt
                    (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx0)).ne'
                rw [h1, fderiv_const_add, fderiv_const_mul hd]
              rw [hderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hR2_pos)]
              exact mul_le_of_le_one_right (inv_nonneg.2 hR2_pos.le) (norm_fderiv_norm_le hx0)
            have hderiv_sq :
                (fderiv ℝ (radCutoff (n := n) R) x (EuclideanSpace.single i0 1)) ^ 2 ≤
                  4 * R ^ (-2 : ℝ) := by
              have hi0 : |fderiv ℝ (radCutoff (n := n) R) x (EuclideanSpace.single i0 1)| ≤
                  (R / 2)⁻¹ := by
                rw [hev.fderiv_eq]
                calc |fderiv ℝ g x (EuclideanSpace.single i0 1)|
                    = ‖fderiv ℝ g x (EuclideanSpace.single i0 1)‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖fderiv ℝ g x‖ * ‖EuclideanSpace.single (𝕜 := ℝ) i0 (1 : ℝ)‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (R / 2)⁻¹ * 1 := mul_le_mul hg_norm (by simp [PiLp.norm_single])
                      (norm_nonneg _) (inv_nonneg.2 hR2_pos.le)
                  _ = (R / 2)⁻¹ := mul_one _
              have hsq : (fderiv ℝ (radCutoff (n := n) R) x (EuclideanSpace.single i0 1)) ^ 2 ≤
                  (R / 2)⁻¹ ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hi0 2
              have hR2_eq : (R / 2)⁻¹ ^ 2 = 4 * R ^ (-2 : ℝ) := by
                rw [inv_div, div_pow, Real.rpow_neg hR_pos.le]; norm_num; ring
              exact hsq.trans_eq hR2_eq
            have hwt_le : stripWeight i0 x ≤ 2 * (2 : ℝ) ^ (5 / 4 : ℝ) * R ^ (5 / 2 : ℝ) := by
              rw [stripWeight, Set.indicator_of_mem hxS]
              have hx0_le : |x i0| ≤ R := by
                have h1 : |x i0| ≤ ‖x‖ := by
                  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i0
                exact h1.trans hlt_R.le
              have hx0_sq : (x i0) ^ 2 ≤ R ^ 2 := by
                rw [← sq_abs (x i0)]
                exact pow_le_pow_left₀ (abs_nonneg _) hx0_le 2
              have h1R : (1 : ℝ) ≤ R ^ 2 := by nlinarith
              have hbase : 1 + (x i0) ^ 2 ≤ 2 * R ^ 2 := by linarith
              have hrpow : (1 + (x i0) ^ 2) ^ (5 / 4 : ℝ) ≤ (2 * R ^ 2) ^ (5 / 4 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hbase (by norm_num)
              have hsplit : (2 * R ^ 2) ^ (5 / 4 : ℝ) =
                  (2 : ℝ) ^ (5 / 4 : ℝ) * R ^ (5 / 2 : ℝ) := by
                rw [Real.mul_rpow zero_le_two (sq_nonneg R),
                  show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hR_pos.le]
                congr 2; norm_num
              rw [hsplit] at hrpow
              linarith
            have hwt_nonneg : 0 ≤ stripWeight i0 x :=
              Set.indicator_nonneg (fun _ _ ↦ by positivity) x
            calc stripWeight i0 x *
                  (fderiv ℝ (radCutoff R) x (EuclideanSpace.single i0 1)) ^ 2
                ≤ (2 * (2 : ℝ) ^ (5 / 4 : ℝ) * R ^ (5 / 2 : ℝ)) * (4 * R ^ (-2 : ℝ)) :=
                  mul_le_mul hwt_le hderiv_sq (sq_nonneg _) (by positivity)
              _ = 8 * (2 : ℝ) ^ (5 / 4 : ℝ) * (R ^ (5 / 2 : ℝ) * R ^ (-2 : ℝ)) := by ring
              _ = M := by
                  rw [← Real.rpow_add hR_pos]
                  norm_num [M]
          · simp only [stripWeight, Set.indicator_of_notMem hxS, zero_mul, ENNReal.ofReal_zero]
            exact bot_le
        · exact absurd (mem_sphere_zero_iff_norm.2 heq_R) hx_sR
        · have hev : radCutoff (n := n) R =ᶠ[𝓝 x] fun _ ↦ 0 :=
            Filter.eventuallyEq_iff_exists_mem.2
              ⟨(Metric.closedBall (0 : E n) R)ᶜ,
              Metric.isClosed_closedBall.isOpen_compl.mem_nhds
                (by simpa [mem_closedBall_zero_iff] using hgt_R),
              fun y hy ↦ hadm.eq_zero_on_G y fun hy' ↦ hy (Metric.ball_subset_closedBall hy')⟩
          simp [hev.fderiv_eq]
    refine hint_le.trans_eq ?_
    rw [lintegral_indicator hbox_meas, setLIntegral_const, hbox_vol,
      ← ENNReal.ofReal_mul hM_nonneg]
  refine (mul_le_mul' hcap_le le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hM_nonneg (by positivity))]
  congr 1
  have h1 : R ^ (1 / 2 : ℝ) * R = R ^ (3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one R]
    rw [← Real.rpow_add hR_pos]
    norm_num
  have h2 : R ^ (3 / 2 : ℝ) * R ^ (-(n : ℝ)) = R ^ (3 / 2 - (n : ℝ)) := by
    rw [← Real.rpow_add hR_pos, sub_eq_add_neg]
  calc (M * ((2 : ℝ) ^ n * R)) * R ^ (-(n : ℝ))
      = C₀ * ((R ^ (1 / 2 : ℝ) * R) * R ^ (-(n : ℝ))) := by dsimp only [M, C₀]; ring
    _ = C₀ * R ^ (3 / 2 - (n : ℝ)) := by rw [h1, h2]

private theorem not_ae_eq_zero_counterexFun {n : ℕ} (i0 : Fin n) :
    ¬ (counterexFun i0 =ᵐ[volume] (0 : E n → ℝ)) := by
  intro hae
  let B₀ : Set (E n) :=
    WithLp.ofLp ⁻¹' Set.Icc (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ 1 / 2)
  have hB₀_vol : volume B₀ = 1 := by
    have hmp := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (measurableSet_Icc (a := fun _ : Fin n ↦ -(1 / 2 : ℝ))
        (b := fun _ : Fin n ↦ (1 / 2 : ℝ))).nullMeasurableSet
    dsimp only [B₀]
    rw [hmp, Real.volume_Icc_pi]
    simp only [sub_neg_eq_add]
    norm_num
  have hpos_on : ∀ x ∈ B₀, 0 < counterexFun i0 x := fun x hx ↦ by
    refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) ?_
    refine Finset.prod_pos fun k _ ↦ expNegInvGlue.pos_of_pos ?_
    have hk : -(1 / 2 : ℝ) ≤ x k ∧ x k ≤ 1 / 2 := ⟨hx.1 k, hx.2 k⟩
    nlinarith
  have hzero_ae : ∀ᵐ x ∂volume, x ∉ B₀ :=
    hae.mono fun x hx hmem ↦ (hpos_on x hmem).ne' hx
  have hB₀_zero : volume B₀ = 0 :=
    measure_mono_null (fun _ h ↦ h) (by simpa using ae_iff.1 hzero_ae)
  rw [hB₀_vol] at hB₀_zero
  exact one_ne_zero hB₀_zero

/-- Genuine degenerate counterexample to Theorem 7 as literally stated (`u ≥ v` a.e. in
`main.tex`): in every dimension `n ≥ 2`, there exist a nonnegative elliptic coefficient field `a`
(supported on the strip `{∀ k ≠ 0, |x_k| ≤ 1}` in `e_0 ⊗ e_0`) and entire solutions `(u, 0)` of
`L u + u ≤ 0` with `0 ≤ u` everywhere and `cap_{L,2}(B_{R/2}, ℝ^n \ B_R) R^{-n} → 0`, yet
`u` does not equal `0` almost everywhere. -/
theorem theorem_7_counterexample_of_ae_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ (a : E n → Matrix (Fin n) (Fin n) ℝ) (ha : IsNonnegEllipticCoeff a) (u v : WLqLoc a ha 1),
      IsEntireSolution a ha 1 u v ∧
      ((v : E n → ℝ) ≤ᵐ[volume] u) ∧
      Filter.Tendsto (fun R : ℝ ↦
        eCondenserCap a 2 (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ *
          ENNReal.ofReal (R ^ (-(n : ℝ)))) Filter.atTop (𝓝 0) ∧
      ¬ ((u : E n → ℝ) =ᵐ[volume] v) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let a : E n → Matrix (Fin n) (Fin n) ℝ := fun x ↦ stripWeight i0 x • rankOneMat i0
  let ha : IsNonnegEllipticCoeff a := isNonnegEllipticCoeff_strip i0
  let u : WLqLoc a ha 1 := WLqLoc.ofContDiff ha 1 (counterexFun i0) (contDiff_counterexFun i0)
  refine ⟨a, ha, u, 0, isEntireSolution_counterex i0, ?_,
    tendsto_eCondenserCap_counterex hn i0, ?_⟩
  · refine Eventually.of_forall fun x ↦ ?_
    simpa [u] using counterexFun_nonneg i0 x
  · simpa [u] using not_ae_eq_zero_counterexFun i0

/-! ### Counterexamples to uniform `α(μ)` claims in Examples 4 and 5 -/

private theorem weightedLaplacian_add_rpow_le_zero_of_isEntireSolution
    {n : ℕ} {σ q : ℝ} (hq : 0 < q) {u : E n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hsol : IsEntireSolution (weightCoeff σ) (isNonnegEllipticCoeff_weightCoeff n σ) q
      (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q u hu) 0) (x₀ : E n) :
    weightedLaplacian σ u x₀ + signedRpow q (u x₀) ≤ 0 := by
  by_contra hlt
  rw [not_le] at hlt
  let g (x : E n) : ℝ := weightedLaplacian σ u x + signedRpow q (u x)
  have hlap_cont : Continuous (weightedLaplacian σ u) := by
    have hsum : weightedLaplacian σ u = fun x : E n ↦ ∑ i : Fin n,
        fderiv ℝ (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-σ / 2) *
          fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
      ext x; simp [weightedLaplacian_def]
    rw [hsum]
    have hterm : ∀ i : Fin n, Continuous (fun x : E n ↦ fderiv ℝ (fun y ↦
        (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ u y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1)) := fun i ↦
      ((contDiff_weight_mul_fderiv σ hu i).continuous_fderiv (by simp)).clm_apply continuous_const
    suffices h : ∀ s : Finset (Fin n), Continuous (fun x : E n ↦ ∑ i ∈ s,
        fderiv ℝ (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ u y (EuclideanSpace.single i 1))
          x (EuclideanSpace.single i 1)) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih => simpa only [Finset.sum_insert hi, Pi.add_def] using (hterm i).add ih
  have hg_cont : Continuous g := hlap_cont.add ((continuous_signedRpow hq).comp hu.continuous)
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.mem_nhds_iff.1 ((isOpen_lt continuous_const hg_cont).mem_nhds hlt)
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  let ζ (x : E n) : ℝ := Real.smoothTransition (1 - ‖x - x₀‖ ^ 2 / r₀ ^ 2)
  have hnorm_cd : ContDiff ℝ ∞ (fun x : E n ↦ ‖x - x₀‖ ^ 2) := by
    have h_eq : (fun x : E n ↦ ‖x - x₀‖ ^ 2) = fun x : E n ↦ ⟪x - x₀, x - x₀⟫_ℝ := by
      ext x; exact (real_inner_self_eq_norm_sq _).symm
    rw [h_eq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  have hζ_cd : ContDiff ℝ ∞ ζ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (hnorm_cd.div_const (r₀ ^ 2)))
  have hζ_supp : Function.support ζ ⊆ closedBall x₀ r₀ := by
    intro x hx
    by_contra hx_not
    have hgt : r₀ < ‖x - x₀‖ := by simpa [mem_closedBall, dist_eq_norm] using hx_not
    have hle0 : 1 - ‖x - x₀‖ ^ 2 / r₀ ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hr₀_pos), one_mul]
      exact pow_le_pow_left₀ hr₀_pos.le hgt.le 2
    exact hx (Real.smoothTransition.zero_of_nonpos hle0)
  have hcpt_ζ : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₀) hζ_supp
  have hζ_nonneg : ∀ x : E n, 0 ≤ ζ x := fun x ↦ Real.smoothTransition.nonneg _
  have hζ_x₀ : ζ x₀ = 1 := by
    simp [ζ, Real.smoothTransition.one_of_one_le le_rfl]
  have hgz_nonneg : ∀ x : E n, 0 ≤ g x * ζ x := fun x ↦ by
    by_cases hx : x ∈ ball x₀ r
    · exact mul_nonneg (le_of_lt (hr hx)) (hζ_nonneg x)
    · have hnot : x ∉ Function.support ζ := fun hs ↦
        hx (closedBall_subset_ball (half_lt_self hr_pos) (hζ_supp hs))
      simp [Function.notMem_support.1 hnot]
  have hgz_cont : Continuous (fun x : E n ↦ g x * ζ x) := hg_cont.mul hζ_cd.continuous
  have hgz_int : Integrable (fun x : E n ↦ g x * ζ x) volume :=
    hgz_cont.integrable_of_hasCompactSupport hcpt_ζ.mul_left
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhds_iff.1 ((isOpen_lt continuous_const hgz_cont).mem_nhds
      (show g x₀ / 2 < g x₀ * ζ x₀ by simpa [hζ_x₀] using half_lt_self hlt))
  have hint_pos : 0 < ∫ x : E n, g x * ζ x := by
    have hball_pos : 0 < (volume (ball x₀ δ)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ hδ_pos).ne' measure_ball_lt_top.ne
    have hfin : Fact (volume (ball x₀ δ) < ⊤) := ⟨measure_ball_lt_top⟩
    have hconst_le : ∫ _x in ball x₀ δ, (g x₀ / 2) ≤ ∫ x in ball x₀ δ, g x * ζ x :=
      setIntegral_mono_on (integrable_const _) hgz_int.integrableOn measurableSet_ball
        fun x hx ↦ (hδ hx).le
    have hc_pos : 0 < ∫ _x in ball x₀ δ, (g x₀ / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      exact mul_pos hball_pos (half_pos hlt)
    exact (hc_pos.trans_le hconst_le).trans_le
      (setIntegral_le_integral hgz_int (Eventually.of_forall hgz_nonneg))
  have htest := (isEntireSolution_iff (q := q)).1 hsol ζ hζ_cd hcpt_ζ hζ_nonneg
  have h0_lap : weightedLaplacian σ (fun _ : E n ↦ (0 : ℝ)) = 0 := by
    ext x; simp [weightedLaplacian_def]
  rw [wLqLoc_zero_eq_ofContDiff, energyPairing_weightCoeff_eq_neg_integral σ q u hu ζ hζ_cd hcpt_ζ,
    energyPairing_weightCoeff_eq_neg_integral σ q _ contDiff_const ζ hζ_cd hcpt_ζ] at htest
  simp only [h0_lap, WLqLoc.coe_ofContDiff, Pi.zero_apply, abs_zero, mul_zero, zero_mul,
    integral_zero, neg_zero, sub_self] at htest
  have hlap_int : Integrable (fun x : E n ↦ weightedLaplacian σ u x * ζ x) volume :=
    (hlap_cont.mul hζ_cd.continuous).integrable_of_hasCompactSupport hcpt_ζ.mul_left
  have hnl_int : Integrable (fun x : E n ↦ signedRpow q (u x) * ζ x) volume :=
    (((continuous_signedRpow hq).comp hu.continuous).mul
      hζ_cd.continuous).integrable_of_hasCompactSupport hcpt_ζ.mul_left
  have hsum_int : ∫ x : E n, g x * ζ x =
      (∫ x : E n, weightedLaplacian σ u x * ζ x) + ∫ x : E n, signedRpow q (u x) * ζ x := by
    rw [← integral_add hlap_int hnl_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]; ring
  have hsub_eq : ∫ x : E n, |u x| ^ (q - 1) * u x * ζ x =
      ∫ x : E n, signedRpow q (u x) * ζ x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [signedRpow_def]
  rw [hsub_eq] at htest
  linarith

/-- Counterexample to the literal statement in Example 4 (`main.tex` line 520) that `α > 0`
depends only on `μ`: for `n = 2` and `μ = 1`, no single constant `α > 0` yields an entire solution
`(α (1 + |x|^2)^{-μ}, 0)` across all valid `(q, σ)` satisfying `1 < q`, `σ ≤ -2`, and
`-(σ + 2) / 2 < μ < (n - σ - 2) / 2`. -/
theorem example_4_uniform_alpha_counterexample :
    ∃ (n : ℕ) (μ : ℝ), 2 ≤ n ∧ ∀ α : ℝ, 0 < α →
      ∃ q σ : ℝ, 1 < q ∧ σ ≤ -2 ∧
        -(σ + 2) / 2 < μ ∧ μ < ((n : ℝ) - σ - 2) / 2 ∧
        ¬ IsEntireSolution (weightCoeff σ) (isNonnegEllipticCoeff_weightCoeff n σ) q
          (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q
            (fun x ↦ α * radialPow (-μ) x)
            (ContDiff.mul contDiff_const (contDiff_radialPow (-μ)))) 0 := by
  refine ⟨2, 1, le_rfl, fun α hα ↦ ?_⟩
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 14)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hα_tend : Tendsto (fun k : ℕ ↦ α ^ δ k) atTop (𝓝 1) := by
    have hexp : (fun k : ℕ ↦ α ^ δ k) = fun k ↦ Real.exp (Real.log α * δ k) := by
      ext k; exact Real.rpow_def_of_pos hα _
    rw [hexp]
    have hmul := (tendsto_const_nhds (x := Real.log α)).mul hδ_tend
    rw [mul_zero] at hmul
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hmul
  obtain ⟨k, hk_gt, hk_ge⟩ :=
    ((hα_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (eventually_ge_atTop 150)).exists
  let d : ℝ := δ k
  have hd_pos : 0 < d := by dsimp only [d, δ]; positivity
  have hk_real : (150 : ℝ) ≤ k := by exact_mod_cast hk_ge
  have hd_le : d ≤ 1 / 164 := by
    dsimp only [d, δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd_lt1 : d < 1 := by linarith
  have hsqrt_lt : 6 * Real.sqrt d < α ^ d := by
    have hsq : Real.sqrt d ≤ 1 / 12 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      linarith [show (1 / 12 : ℝ) ^ 2 = 1 / 144 by norm_num]
    linarith
  let q : ℝ := 1 + d
  let σ : ℝ := -2 - d
  refine ⟨q, σ, by dsimp only [q]; linarith, by dsimp only [σ]; linarith,
    by dsimp only [σ]; linarith, by dsimp only [σ]; norm_num; linarith, fun hsol ↦ ?_⟩
  let x : E 2 := Real.sqrt (d⁻¹ - 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hd_inv : 1 ≤ d⁻¹ := one_le_inv₀ hd_pos |>.mpr hd_lt1.le
  have hx_norm_sq : ‖x‖ ^ 2 = d⁻¹ - 1 := by
    have hnx : ‖x‖ = Real.sqrt (d⁻¹ - 1) := by
      simp [x, norm_smul, PiLp.norm_single, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnx, Real.sq_sqrt (sub_nonneg.2 hd_inv)]
  have hx_base : 1 + ‖x‖ ^ 2 = d⁻¹ := by rw [hx_norm_sq]; ring
  have hpt := weightedLaplacian_add_rpow_le_zero_of_isEntireSolution (by dsimp only [q]; linarith)
    (ContDiff.mul contDiff_const (contDiff_radialPow (-1 : ℝ))) hsol x
  rw [weightedLaplacian_const_mul σ α ((contDiff_radialPow (-1 : ℝ)).of_le (by norm_num)) x,
    weightedLaplacian_radialPow 2 σ (-1) x, radialPow_def, hx_base, Nat.cast_ofNat] at hpt
  have h_inv_rpow (t : ℝ) : (d⁻¹) ^ t = d ^ (-t) := by
    rw [Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
  have h_lap_eq :
      α * (2 * (-1 : ℝ) * (d⁻¹) ^ (-1 - σ / 2 - 2) *
        (((2 : ℝ) - σ + 2 * (-1) - 2) * d⁻¹ + (σ - 2 * (-1) + 2))) =
      -(2 * (3 - d) * α * d ^ (2 - d / 2)) := by
    have hexp1 : -1 - σ / 2 - 2 = -(2 - d / 2) := by dsimp only [σ]; ring
    have hbr : ((2 : ℝ) - σ + 2 * (-1) - 2) * d⁻¹ + (σ - 2 * (-1) + 2) = 3 - d := by
      dsimp only [σ]
      calc (2 - (-2 - d) + 2 * (-1) - 2) * d⁻¹ + (-2 - d - 2 * (-1) + 2)
          = (d * d⁻¹) + (2 - d) := by ring
        _ = 1 + (2 - d) := by rw [mul_inv_cancel₀ hd_pos.ne']
        _ = 3 - d := by ring
    rw [hexp1, h_inv_rpow, neg_neg, hbr]
    ring
  have h_nl_eq : signedRpow q (α * (d⁻¹) ^ (-1 : ℝ)) = α ^ (1 + d) * d ^ (1 + d) := by
    have hpos_arg : 0 < α * (d⁻¹) ^ (-1 : ℝ) :=
      mul_pos hα (Real.rpow_pos_of_pos (inv_pos.2 hd_pos) _)
    rw [signedRpow_of_pos q hpos_arg, Real.rpow_neg_one, inv_inv,
      Real.mul_rpow hα.le hd_pos.le]
  rw [h_lap_eq, h_nl_eq] at hpt
  have hαq : α ^ (1 + d) = α * α ^ d := by
    rw [Real.rpow_add hα, Real.rpow_one]
  have hd_split : d ^ (2 - d / 2) = d ^ (1 + d) * d ^ (1 - 3 * d / 2) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  rw [hαq, hd_split] at hpt
  have hfac_pos : 0 < α * d ^ (1 + d) := mul_pos hα (Real.rpow_pos_of_pos hd_pos _)
  have hbound : α ^ d ≤ 2 * (3 - d) * d ^ (1 - 3 * d / 2) := by
    nlinarith
  have h_exp_ge : (1 / 2 : ℝ) ≤ 1 - 3 * d / 2 := by linarith
  have hd_pow_le : d ^ (1 - 3 * d / 2) ≤ Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt1.le h_exp_ge
  have h6_le : 2 * (3 - d) ≤ 6 := by linarith
  have hfinal : α ^ d ≤ 6 * Real.sqrt d :=
    hbound.trans (mul_le_mul h6_le hd_pow_le (Real.rpow_nonneg hd_pos.le _) (by norm_num))
  linarith

/-- Counterexample to the literal statement in Example 5 (`main.tex` line 572) that `α > 0`
depends only on `μ`: for `n = 3` and `μ = 1 / 4`, no single constant `α > 0` yields an entire
solution `(α (1 + |x|^2)^{-μ}, 0)` across all valid `(q, σ)` satisfying `-2 < σ < n - 2`,
`n / (n - σ - 2) < q`, and `(σ + 2) / (2 * (q - 1)) ≤ μ < (n - 2 - σ) / 2`. -/
theorem example_5_uniform_alpha_counterexample :
    ∃ (n : ℕ) (μ : ℝ), 2 ≤ n ∧ ∀ α : ℝ, 0 < α →
      ∃ q σ : ℝ, -2 < σ ∧ σ < (n : ℝ) - 2 ∧ (n : ℝ) / ((n : ℝ) - σ - 2) < q ∧
        (σ + 2) / (2 * (q - 1)) ≤ μ ∧ μ < ((n : ℝ) - 2 - σ) / 2 ∧
        ¬ IsEntireSolution (weightCoeff σ) (isNonnegEllipticCoeff_weightCoeff n σ) q
          (WLqLoc.ofContDiff (isNonnegEllipticCoeff_weightCoeff n σ) q
            (fun x ↦ α * radialPow (-μ) x)
            (ContDiff.mul contDiff_const (contDiff_radialPow (-μ)))) 0 := by
  refine ⟨3, 1 / 4, by omega, fun α hα ↦ ?_⟩
  let d : ℝ := min (1 / 10 : ℝ) ((α ^ 6 / 4) ^ 2)
  have hd_pos : 0 < d := by positivity
  have hd_le10 : d ≤ 1 / 10 := min_le_left _ _
  have hd_lt1 : d < 1 := by linarith
  have hd_sqrt : Real.sqrt d ≤ α ^ 6 / 4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, min_le_right _ _⟩
  let q : ℝ := 7
  let σ : ℝ := 1 / 2 - d
  refine ⟨q, σ, by dsimp only [σ]; linarith, by dsimp only [σ]; norm_num; linarith, ?_, ?_,
    by dsimp only [σ]; norm_num; linarith, fun hsol ↦ ?_⟩
  · have hden : 0 < ((3 : ℕ) : ℝ) - σ - 2 := by dsimp only [σ]; norm_num; linarith
    rw [div_lt_iff₀ hden]
    dsimp only [q, σ]
    norm_num
    linarith
  · dsimp only [q, σ]
    norm_num
    linarith
  let x : E 3 := Real.sqrt (d⁻¹ - 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hd_inv : 1 ≤ d⁻¹ := one_le_inv₀ hd_pos |>.mpr hd_lt1.le
  have hx_norm_sq : ‖x‖ ^ 2 = d⁻¹ - 1 := by
    have hnx : ‖x‖ = Real.sqrt (d⁻¹ - 1) := by
      simp [x, norm_smul, PiLp.norm_single, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnx, Real.sq_sqrt (sub_nonneg.2 hd_inv)]
  have hx_base : 1 + ‖x‖ ^ 2 = d⁻¹ := by rw [hx_norm_sq]; ring
  have hpt := weightedLaplacian_add_rpow_le_zero_of_isEntireSolution (by norm_num : (0 : ℝ) < q)
    (ContDiff.mul contDiff_const (contDiff_radialPow (-(1 / 4 : ℝ)))) hsol x
  rw [weightedLaplacian_const_mul σ α ((contDiff_radialPow (-(1 / 4 : ℝ))).of_le (by norm_num)) x,
    weightedLaplacian_radialPow 3 σ (-(1 / 4)) x, radialPow_def, hx_base, Nat.cast_ofNat] at hpt
  have h_inv_rpow (t : ℝ) : (d⁻¹) ^ t = d ^ (-t) := by
    rw [Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
  have h_lap_eq :
      α * (2 * (-(1 / 4 : ℝ)) * (d⁻¹) ^ (-(1 / 4) - σ / 2 - 2) *
        (((3 : ℝ) - σ + 2 * (-(1 / 4)) - 2) * d⁻¹ + (σ - 2 * (-(1 / 4)) + 2))) =
      -(((4 - d) / 2) * α * d ^ (5 / 2 - d / 2)) := by
    have hexp1 : -(1 / 4 : ℝ) - σ / 2 - 2 = -(5 / 2 - d / 2) := by dsimp only [σ]; ring
    have hbr : ((3 : ℝ) - σ + 2 * (-(1 / 4)) - 2) * d⁻¹ + (σ - 2 * (-(1 / 4)) + 2) =
        4 - d := by
      dsimp only [σ]
      calc (3 - (1 / 2 - d) + 2 * (-(1 / 4)) - 2) * d⁻¹ + (1 / 2 - d - 2 * (-(1 / 4)) + 2)
          = (d * d⁻¹) + (3 - d) := by ring
        _ = 1 + (3 - d) := by rw [mul_inv_cancel₀ hd_pos.ne']
        _ = 4 - d := by ring
    rw [hexp1, h_inv_rpow, neg_neg, hbr]
    ring
  have h_nl_eq : signedRpow q (α * (d⁻¹) ^ (-(1 / 4 : ℝ))) = α ^ 7 * d ^ (7 / 4 : ℝ) := by
    have hpos_arg : 0 < α * (d⁻¹) ^ (-(1 / 4 : ℝ)) :=
      mul_pos hα (Real.rpow_pos_of_pos (inv_pos.2 hd_pos) _)
    rw [signedRpow_of_pos q hpos_arg, h_inv_rpow, neg_neg,
      Real.mul_rpow hα.le (Real.rpow_nonneg hd_pos.le _)]
    dsimp only [q]
    rw [← Real.rpow_mul hd_pos.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h_lap_eq, h_nl_eq] at hpt
  have hd_split : d ^ (5 / 2 - d / 2) = d ^ (7 / 4 : ℝ) * d ^ (3 / 4 - d / 2) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hα7 : α ^ 7 = α * α ^ 6 := by ring
  rw [hα7, hd_split] at hpt
  have hfac_pos : 0 < α * d ^ (7 / 4 : ℝ) := mul_pos hα (Real.rpow_pos_of_pos hd_pos _)
  have hbound : α ^ 6 ≤ ((4 - d) / 2) * d ^ (3 / 4 - d / 2) := by
    nlinarith
  have hd_pow_le : d ^ (3 / 4 - d / 2) ≤ Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt1.le (by linarith)
  have hcoeff_le : (4 - d) / 2 ≤ 2 := by linarith
  have hfinal : α ^ 6 ≤ 2 * (α ^ 6 / 4) :=
    hbound.trans (mul_le_mul hcoeff_le (hd_pow_le.trans hd_sqrt)
      (Real.rpow_nonneg hd_pos.le _) zero_le_two)
  have hα6 : 0 < α ^ 6 := pow_pos hα 6
  linarith

end Papers.arxiv_2106_08866
