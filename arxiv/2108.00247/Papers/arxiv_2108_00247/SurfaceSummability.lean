module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SurfaceTransBounds
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.Summability

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Cesàro Summability on the Paraboloid Surface and Normalization Discrepancy Witnesses

This module formalizes Section 3.3 Theorems 3.9 and 3.10 (`main.tex:979--1024`) of Yuan Xu,
*Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), together with explicit
normalization discrepancy witnesses for Sections 2--3:

* Theorem 3.9 (`surfaceCesaroMean_tendsto_rim_uniform`, `surfaceCesaroMean_tendsto_rim_sSup`):
  uniform top-rim convergence at `t = 1` for `β + γ + (d + 2) / 2 < δ`, using
  `ParabolicBiangle.castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd`.
* Theorem 3.10 (`surfaceCesaroKernel_nonneg`, `surfaceCesaroMean_nonneg`,
  `surfaceCesaroKernel_l1_bdd`, `surfaceCesaroMean_tendsto_uniform_forall`,
  `surfaceCesaroMean_tendsto_uniform`, `surfaceCesaroMean_tendsto_eLpNorm`,
  `surfaceCesaroMean_joint_nonvacuity_witness`): positivity for `2 * β + γ + d + 3 ≤ δ` and
  uniform/$L^p$ (`1 ≤ p < ∞`) convergence for `β + γ + (d + 2) / 2 < δ` under
  `β + (d - 1) / 2 ≤ γ`, using `ParabolicBiangle.koornwinder_schwartz_parabolic_product` and
  `ParabolicBiangle.castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd`.
* Section 2 exact-degree orthogonal polynomial subspace `parabolicOrthSubmodule`, explicit basis
  `parabolicOrthBasis`, and dimension formula `finrank_parabolicOrthSubmodule` (`= n + 1`,
  `main.tex:314--318`).
* Section 2--3 normalization discrepancy witnesses (`erratum_parabolicNormConst_unprimed_ne`,
  `erratum_parabolicSumKernel_corner_unprimed_ne`, `erratum_zonalDoubleIntegral_unprimed_ne`,
  `erratum_surfaceTransOp_unprimed_const_ne`).

## Formalization Notes

* `main.tex:312`: the inner-product normalization constant `d_{a,b}` is written with unprimed
  `c_{b - 1/2, b - 1/2}` instead of `c'_{b - 1/2, b - 1/2}`; witnessed by
  `erratum_parabolicNormConst_unprimed_ne` (`4 ≠ 1`).
* `main.tex:457, 474` (Theorem 2.3 `(2.14)` and `(2.15)`): corner kernel formulas write unprimed
  `c_{a + b + 1, b}` instead of `c'_{a + b + 1, b}`; witnessed by
  `erratum_parabolicSumKernel_corner_unprimed_ne` (`4 ≠ 1`).
* `main.tex:721` (`(3.12)`): the index-raising identity writes unprimed `c_{λ, σ - 1}` instead of
  `c'_{λ, σ - 1}`; witnessed by `erratum_zonalDoubleIntegral_unprimed_ne` (`2 ≠ 1`).
* `main.tex:795` (Definition 3.5): `T_{β,γ}` writes unprimed `c_{(d - 2)/2, β - 1/2}` instead of
  `c'_{(d - 2)/2, β - 1/2}`; witnessed by `erratum_surfaceTransOp_unprimed_const_ne` (`2 ≠ 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 1. Uniform Top-Rim Cesàro Summability (Theorem 3.9) -/

private lemma exists_surfaceCesaro_N_of_l1_bdd {d : ℕ} (hd : 2 ≤ d) {β γ δ C : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (hδ : 0 < δ) (hC_pos : 0 < C)
    {S : Set (paraboloidSurface d)}
    (hC : ∀ (n : ℕ) {p : paraboloidSurface d}, p ∈ S →
      ∫ q, |surfaceCesaroKernel d β γ δ n p q| ∂(paraboloidSurfaceMeasure d β γ) ≤ C)
    (f : C(paraboloidSurface d, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ S, |surfaceCesaroMean d β γ δ n f p - f p| < ε := by
  let μ := paraboloidSurfaceMeasure d β γ
  have := isProbabilityMeasure_paraboloidSurfaceMeasure hd hβ hγ
  set η : ℝ := ε / (3 * (C + 1))
  have hη : 0 < η := by positivity
  have hf_cl : f ∈ closure ((surfacePolyEval d).range : Set C(paraboloidSurface d, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, surfacePolyEval_range_topologicalClosure]
    exact Algebra.mem_top
  obtain ⟨P₀, hP₀_mem, hP₀_dist⟩ := Metric.mem_closure_iff.mp hf_cl η hη
  obtain ⟨Q, rfl⟩ := hP₀_mem
  have hN := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_surfaceCesaroMean_of_mem_surfacePolyLeSubmodule hd hβ hγ hδ Q.totalDegree
      (mem_surfacePolyLeSubmodule_iff.mpr ⟨Q, le_rfl, rfl⟩)) (ε / 3) (by positivity)
  rw [Filter.eventually_atTop] at hN; obtain ⟨N₀, hN₀⟩ := hN
  refine ⟨N₀, fun n hn p hpS ↦ ?_⟩
  have hk_cont : Continuous (fun q ↦ surfaceCesaroKernel d β γ δ n p q) :=
    (continuous_surfaceCesaroKernel d β γ δ n).comp (continuous_const.prodMk continuous_id)
  have hfi : Integrable (fun q ↦ f q * surfaceCesaroKernel d β γ δ n p q) μ :=
    (f.continuous.mul hk_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPi : Integrable (fun q ↦ surfacePolyEval d Q q * surfaceCesaroKernel d β γ δ n p q) μ :=
    ((surfacePolyEval d Q).continuous.mul hk_cont).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hdiff_q : ∀ q : paraboloidSurface d, |f q - surfacePolyEval d Q q| ≤ η := fun q ↦ by
    rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist q).trans hP₀_dist.le
  have h1 : |surfaceCesaroMean d β γ δ n f p -
      surfaceCesaroMean d β γ δ n (surfacePolyEval d Q) p| ≤ η * C := by
    rw [surfaceCesaroMean_def, surfaceCesaroMean_def, ← integral_sub hfi hPi,
      show (fun q ↦ f q * surfaceCesaroKernel d β γ δ n p q -
          surfacePolyEval d Q q * surfaceCesaroKernel d β γ δ n p q) =
        fun q ↦ (f q - surfacePolyEval d Q q) * surfaceCesaroKernel d β γ δ n p q from
        funext fun _ ↦ by ring]
    calc |∫ q, (f q - surfacePolyEval d Q q) * surfaceCesaroKernel d β γ δ n p q ∂μ|
        ≤ ∫ q, |(f q - surfacePolyEval d Q q) * surfaceCesaroKernel d β γ δ n p q| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q, η * |surfaceCesaroKernel d β γ δ n p q| ∂μ := by
          refine integral_mono
            ((hfi.sub hPi).congr (Filter.Eventually.of_forall fun _ ↦ by
              dsimp only [Pi.sub_apply]; ring)).abs
            ((hk_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).abs.const_mul η)
            fun q ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdiff_q q) (abs_nonneg _)
      _ = η * ∫ q, |surfaceCesaroKernel d β γ δ n p q| ∂μ := integral_const_mul _ _
      _ ≤ η * C := mul_le_mul_of_nonneg_left (hC n hpS) hη.le
  have h2 : |surfaceCesaroMean d β γ δ n (surfacePolyEval d Q) p - surfacePolyEval d Q p| <
      ε / 3 := by
    have h := hN₀ n hn p; rwa [Real.dist_eq, abs_sub_comm] at h
  have h3 : |surfacePolyEval d Q p - f p| < η := by
    rw [← Real.dist_eq, dist_comm]; exact (ContinuousMap.dist_apply_le_dist p).trans_lt hP₀_dist
  calc |surfaceCesaroMean d β γ δ n f p - f p|
      ≤ |surfaceCesaroMean d β γ δ n f p - surfaceCesaroMean d β γ δ n (surfacePolyEval d Q) p| +
        |surfaceCesaroMean d β γ δ n (surfacePolyEval d Q) p - surfacePolyEval d Q p| +
        |surfacePolyEval d Q p - f p| := by
          linarith [abs_sub_le (surfaceCesaroMean d β γ δ n f p)
            (surfaceCesaroMean d β γ δ n (surfacePolyEval d Q) p) (surfacePolyEval d Q p),
            abs_sub_le (surfaceCesaroMean d β γ δ n f p) (surfacePolyEval d Q p) (f p)]
    _ < η * C + ε / 3 + η := by linarith
    _ = 2 * ε / 3 := by dsimp only [η]; field_simp [show C + 1 ≠ 0 by positivity]; ring
    _ < ε := by linarith

private lemma tendsto_sSup_range_abs_zero {ι : Type*} [Nonempty ι] {F : ℕ → ι → ℝ}
    (hF : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ι, |F n x| < ε) :
    Filter.Tendsto (fun n ↦ sSup (Set.range fun x : ι ↦ |F n x|)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := hF (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  let Tn := Set.range fun x : ι ↦ |F n x|
  have hs_nn : 0 ≤ sSup Tn := le_trans (abs_nonneg _)
    (le_csSup ⟨ε / 2, by rintro _ ⟨x, rfl⟩; exact (hN n hn x).le⟩ ⟨Classical.arbitrary _, rfl⟩)
  have hs_le : sSup Tn ≤ ε / 2 :=
    csSup_le ⟨_, Classical.arbitrary _, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact (hN n hn x).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn]; linarith

/-- Uniform convergence of `surfaceCesaroMean d β γ δ n f` on the top rim `t = 1` for
`2 ≤ d`, `-1 / 2 ≤ β`, `-1 < γ`, and `β + γ + (d + 2) / 2 < δ` (Theorem 3.9). -/
theorem surfaceCesaroMean_tendsto_rim_uniform {d : ℕ} (hd : 2 ≤ d) {β γ δ : ℝ}
    (hβ : -1 / 2 ≤ β) (hγ : -1 < γ) (hδ : β + γ + ((d : ℝ) + 2) / 2 < δ)
    (f : C(paraboloidSurface d, ℝ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |surfaceCesaroMean d β γ δ n f (paraboloidSurfaceMk d ξ 1 ⟨zero_le_one, le_rfl⟩) -
        f (paraboloidSurfaceMk d ξ 1 ⟨zero_le_one, le_rfl⟩)| < ε := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ_surf : -(((d : ℝ) + 1) / 2) < β := by linarith
  have hb : -1 / 2 < β + ((d : ℝ) - 1) / 2 := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    ParabolicBiangle.castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd
      hγ hb (by linarith : γ + (β + ((d : ℝ) - 1) / 2) + 3 / 2 < δ)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := surfaceTransOp_l1_bdd hd hβ hγ
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let S : Set (paraboloidSurface d) :=
    Set.range fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ paraboloidSurfaceMk d ξ 1 h1_icc
  have hC_rim : ∀ (n : ℕ) {p : paraboloidSurface d}, p ∈ S →
      ∫ q, |surfaceCesaroKernel d β γ δ n p q| ∂(paraboloidSurfaceMeasure d β γ) ≤ C₂ * C₁ := by
    rintro n _ ⟨ξ, rfl⟩
    have ht1 : (paraboloidSurfaceMk d ξ 1 h1_icc).1.2 = 1 := paraboloidSurfaceMk_snd ξ h1_icc
    have hker_int := ParabolicBiangle.integrable_parabolicMeasure_of_continuousOn hγ hb
      (ParabolicBiangle.continuousOn_parabolicCesaroKernel_right γ (β + ((d : ℝ) - 1) / 2) δ n
        (Real.sqrt (paraboloidSurfaceMk d ξ 1 h1_icc).1.2,
          (paraboloidSurfaceMk d ξ 1 h1_icc).1.2))
    simp_rw [surfaceCesaroKernel_eq_surfaceTransOp hd hβ hγ δ n]
    refine (hC₂ _ _ hker_int).2.trans ?_
    rw [ht1, Real.sqrt_one, ← ParabolicBiangle.parabolicCorner_def]
    exact mul_le_mul_of_nonneg_left (hC₁ n) hC₂_pos.le
  intro ε hε
  obtain ⟨N, hN⟩ := exists_surfaceCesaro_N_of_l1_bdd hd hβ_surf hγ (by linarith)
    (mul_pos hC₂_pos hC₁_pos) hC_rim f hε
  exact ⟨N, fun n hn ξ ↦ hN n hn _ ⟨ξ, rfl⟩⟩

/-- `Filter.Tendsto` `sSup` form of Theorem 3.9 on the top rim `t = 1`. -/
theorem surfaceCesaroMean_tendsto_rim_sSup {d : ℕ} (hd : 2 ≤ d) {β γ δ : ℝ}
    (hβ : -1 / 2 ≤ β) (hγ : -1 < γ) (hδ : β + γ + ((d : ℝ) + 2) / 2 < δ)
    (f : C(paraboloidSurface d, ℝ)) :
    Filter.Tendsto (fun n ↦ sSup (Set.range fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      |surfaceCesaroMean d β γ δ n f (paraboloidSurfaceMk d ξ 1 ⟨zero_le_one, le_rfl⟩) -
        f (paraboloidSurfaceMk d ξ 1 ⟨zero_le_one, le_rfl⟩)|)) Filter.atTop (nhds 0) :=
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  tendsto_sSup_range_abs_zero (surfaceCesaroMean_tendsto_rim_uniform hd hβ hγ hδ f)

/-! ## 2. Global Cesàro Positivity, Convergence, and Non-Vacuity Witness (Theorem 3.10) -/

/-- Nonnegativity of `surfaceCesaroKernel d β γ δ n p q` for `2 ≤ d`, `-1 / 2 ≤ β`,
`β + (d - 1) / 2 ≤ γ`, and `2 * β + γ + d + 3 ≤ δ` (Theorem 3.10, Part 1). -/
theorem surfaceCesaroKernel_nonneg {d : ℕ} (hd : 2 ≤ d) {β γ δ : ℝ} (hβ : -1 / 2 ≤ β)
    (hβγ : β + ((d : ℝ) - 1) / 2 ≤ γ) (hδ : 2 * β + γ + (d : ℝ) + 3 ≤ δ) (n : ℕ)
    (p q : paraboloidSurface d) : 0 ≤ surfaceCesaroKernel d β γ δ n p q := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 ≤ β + ((d : ℝ) - 1) / 2 := by linarith
  have hγ : -1 < γ := by linarith
  have hp_mem : (Real.sqrt p.1.2, p.1.2) ∈ ParabolicBiangle.parabolicBiangle := by
    rw [ParabolicBiangle.mem_parabolicBiangle_iff,
      Real.sq_sqrt (paraboloidSurface_snd_nonneg d p)]
    exact ⟨le_rfl, paraboloidSurface_snd_le_one d p⟩
  rw [surfaceCesaroKernel_eq_surfaceTransOp hd hβ hγ δ n p q]
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt
  · rw [surfaceTransOp_neg_half]
    have hq_mem : (⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2) ∈
        ParabolicBiangle.parabolicBiangle := by
      rw [ParabolicBiangle.mem_parabolicBiangle_iff]
      have hcs := abs_real_inner_le_norm
        (surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)) q.1.1
      rw [norm_eq_of_mem_sphere, one_mul, paraboloidSurface_norm] at hcs
      exact ⟨(sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq
        (Real.sq_sqrt (paraboloidSurface_snd_nonneg d q))), paraboloidSurface_snd_le_one d q⟩
    exact ParabolicBiangle.parabolicCesaroKernel_nonneg (by linarith) hβγ (by linarith) n
      hp_mem hq_mem
  · rw [surfaceTransOp_of_ne d hd hβ_gt.ne']
    refine mul_nonneg (mul_nonneg
      (Polynomial.jacobiWeightNormConst_pos (by linarith) (by linarith)).le
      (Polynomial.gegenbauerWeightConst_pos (by linarith)).le) ?_
    refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun z₁ hz₁ ↦
      intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun z₂ hz₂ ↦ ?_
    let u := ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
      (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))⟫
    have hu : |u| ≤ 1 := by
      have hcs := abs_real_inner_le_norm
        (surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d))
        (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))
      rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one] at hcs
    have hcomb : |((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| ≤ 1 := by
      rcases abs_le.mp hu with ⟨hu1, hu2⟩
      exact abs_le.mpr ⟨by nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2],
        by nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]⟩
    have hq_mem : (Real.sqrt q.1.2 * ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂), q.1.2) ∈
        ParabolicBiangle.parabolicBiangle := by
      rw [ParabolicBiangle.mem_parabolicBiangle_iff, mul_pow,
        Real.sq_sqrt (paraboloidSurface_snd_nonneg d q)]
      have hsq : ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) ^ 2 ≤ 1 :=
        (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hcomb 2).trans_eq (one_pow 2))
      exact ⟨mul_le_of_le_one_right (paraboloidSurface_snd_nonneg d q) hsq,
        paraboloidSurface_snd_le_one d q⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (ParabolicBiangle.parabolicCesaroKernel_nonneg hb0 hβγ (by linarith) n hp_mem hq_mem)
      (Real.rpow_nonneg (by linarith [hz₁.2]) _)) (Real.rpow_nonneg (by linarith [hz₁.1]) _))
      (Real.rpow_nonneg (by nlinarith [hz₂.1, hz₂.2]) _)

/-- Positivity of `surfaceCesaroMean d β γ δ n f` when `0 ≤ᵐ[paraboloidSurfaceMeasure d β γ] f`
(Theorem 3.10, Part 1). -/
theorem surfaceCesaroMean_nonneg {d : ℕ} (hd : 2 ≤ d) {β γ δ : ℝ} (hβ : -1 / 2 ≤ β)
    (hβγ : β + ((d : ℝ) - 1) / 2 ≤ γ) (hδ : 2 * β + γ + (d : ℝ) + 3 ≤ δ) (n : ℕ)
    {f : paraboloidSurface d → ℝ} (hf : 0 ≤ᵐ[paraboloidSurfaceMeasure d β γ] f)
    (p : paraboloidSurface d) : 0 ≤ surfaceCesaroMean d β γ δ n f p := by
  rw [surfaceCesaroMean_def]
  exact MeasureTheory.integral_nonneg_of_ae
    (hf.mono fun q hfq ↦ mul_nonneg hfq (surfaceCesaroKernel_nonneg hd hβ hβγ hδ n p q))

/-- Uniform $L^1$ boundedness of `surfaceCesaroKernel d β γ δ n p` for `2 ≤ d`, `-1 / 2 ≤ β`,
`β + (d - 1) / 2 ≤ γ`, and `β + γ + (d + 2) / 2 < δ`. -/
theorem surfaceCesaroKernel_l1_bdd {d : ℕ} (hd : 2 ≤ d) {β γ δ : ℝ} (hβ : -1 / 2 ≤ β)
    (hβγ : β + ((d : ℝ) - 1) / 2 ≤ γ) (hδ : β + γ + ((d : ℝ) + 2) / 2 < δ) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (p : paraboloidSurface d),
      ∫ q, |surfaceCesaroKernel d β γ δ n p q| ∂(paraboloidSurfaceMeasure d β γ) ≤ C := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 ≤ β + ((d : ℝ) - 1) / 2 := by linarith
  have hγ : -1 < γ := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := ParabolicBiangle.parabolicCesaroKernel_l1_bdd hb0 hβγ
    (by linarith : γ + (β + ((d : ℝ) - 1) / 2) + 3 / 2 < δ)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := surfaceTransOp_l1_bdd hd hβ hγ
  refine ⟨C₂ * C₁, mul_pos hC₂_pos hC₁_pos, fun n p ↦ ?_⟩
  have hp_mem : (Real.sqrt p.1.2, p.1.2) ∈ ParabolicBiangle.parabolicBiangle := by
    rw [ParabolicBiangle.mem_parabolicBiangle_iff,
      Real.sq_sqrt (paraboloidSurface_snd_nonneg d p)]
    exact ⟨le_rfl, paraboloidSurface_snd_le_one d p⟩
  have hker_int := ParabolicBiangle.integrable_parabolicMeasure_of_continuousOn hγ
    (by linarith : -1 / 2 < β + ((d : ℝ) - 1) / 2)
    (ParabolicBiangle.continuousOn_parabolicCesaroKernel_right γ (β + ((d : ℝ) - 1) / 2) δ n
      (Real.sqrt p.1.2, p.1.2))
  simp_rw [surfaceCesaroKernel_eq_surfaceTransOp hd hβ hγ δ n]
  exact (hC₂ p _ hker_int).2.trans (mul_le_mul_of_nonneg_left (hC₁ n hp_mem) hC₂_pos.le)

/-- Pointwise-uniform convergence of `surfaceCesaroMean d β γ δ n f` to `f` on
`paraboloidSurface d` (Theorem 3.10, Part 2). -/
theorem surfaceCesaroMean_tendsto_uniform_forall {d : ℕ} (hd : 2 ≤ d) {β γ δ : ℝ}
    (hβ : -1 / 2 ≤ β) (hβγ : β + ((d : ℝ) - 1) / 2 ≤ γ)
    (hδ : β + γ + ((d : ℝ) + 2) / 2 < δ) (f : C(paraboloidSurface d, ℝ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : paraboloidSurface d,
      |surfaceCesaroMean d β γ δ n f p - f p| < ε := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC_pos, hC⟩ := surfaceCesaroKernel_l1_bdd hd hβ hβγ hδ
  intro ε hε
  obtain ⟨N, hN⟩ := exists_surfaceCesaro_N_of_l1_bdd hd (by linarith) (by linarith) (by linarith)
    hC_pos (S := Set.univ) (fun n p _ ↦ hC n p) f hε
  exact ⟨N, fun n hn p ↦ hN n hn p (Set.mem_univ p)⟩

/-- Uniform `C(paraboloidSurface d, ℝ)` convergence of `surfaceCesaroMean` (Theorem 3.10,
Part 2). -/
theorem surfaceCesaroMean_tendsto_uniform {d : ℕ} (hd : 2 ≤ d) {β γ δ : ℝ}
    (hβ : -1 / 2 ≤ β) (hβγ : β + ((d : ℝ) - 1) / 2 ≤ γ)
    (hδ : β + γ + ((d : ℝ) + 2) / 2 < δ) (f : C(paraboloidSurface d, ℝ)) :
    Filter.Tendsto (fun n ↦ sSup (Set.range fun p : paraboloidSurface d ↦
      |surfaceCesaroMean d β γ δ n f p - f p|)) Filter.atTop (nhds 0) :=
  tendsto_sSup_range_abs_zero (surfaceCesaroMean_tendsto_uniform_forall hd hβ hβγ hδ f)

private lemma continuous_surfaceCesaroMean {d : ℕ} (β γ δ : ℝ) (n : ℕ)
    {h : paraboloidSurface d → ℝ} (hh : Integrable h (paraboloidSurfaceMeasure d β γ)) :
    Continuous (surfaceCesaroMean d β γ δ n h) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_surfaceCesaroKernel d β γ δ n).continuousOn
  rw [show surfaceCesaroMean d β γ δ n h =
    fun p ↦ ∫ q, h q * surfaceCesaroKernel d β γ δ n p q ∂(paraboloidSurfaceMeasure d β γ)
    from funext (surfaceCesaroMean_def d β γ δ n h)]
  refine MeasureTheory.continuous_of_dominated (bound := fun q ↦ max M 0 * ‖h q‖)
    (fun p ↦ hh.aestronglyMeasurable.mul ((continuous_surfaceCesaroKernel d β γ δ n).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun p ↦ Filter.Eventually.of_forall fun q ↦ ?_) (hh.norm.const_mul (max M 0))
    (Filter.Eventually.of_forall fun q ↦ continuous_const.mul
      ((continuous_surfaceCesaroKernel d β γ δ n).comp (continuous_id.prodMk continuous_const)))
  rw [norm_mul, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left ((hM (p, q) (Set.mem_univ _)).trans (le_max_left M 0))
    (norm_nonneg _)

/-- $L^p(\varpi_{\beta,\gamma})$ convergence of `surfaceCesaroMean` for `1 ≤ p < ∞`
(Theorem 3.10, Part 2). -/
theorem surfaceCesaroMean_tendsto_eLpNorm {d : ℕ} (hd : 2 ≤ d) {β γ δ : ℝ} (hβ : -1 / 2 ≤ β)
    (hβγ : β + ((d : ℝ) - 1) / 2 ≤ γ) (hδ : β + γ + ((d : ℝ) + 2) / 2 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : paraboloidSurface d → ℝ}
    (hf : MemLp f p (paraboloidSurfaceMeasure d β γ)) :
    Filter.Tendsto (fun n ↦ eLpNorm (fun q ↦ surfaceCesaroMean d β γ δ n f q - f q) p
      (paraboloidSurfaceMeasure d β γ)) Filter.atTop (nhds 0) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ_surf : -(((d : ℝ) + 1) / 2) < β := by linarith
  have hγ : -1 < γ := by linarith
  let μ := paraboloidSurfaceMeasure d β γ
  have := isProbabilityMeasure_paraboloidSurfaceMeasure hd hβ_surf hγ
  obtain ⟨C, hC_pos, hC⟩ := surfaceCesaroKernel_l1_bdd hd hβ hβγ hδ
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  set ε₁ : ℝ≥0∞ := min ε 1
  have hε₁_top : ε₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have hε₁_real : 0 < ε₁.toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hε₁_top
  set η_real : ℝ := ε₁.toReal / (3 * (C + 1))
  have hη_real : 0 < η_real := by positivity
  set η : ℝ≥0∞ := ENNReal.ofReal η_real
  obtain ⟨g, hg_eLp, hg_mem⟩ := MeasureTheory.MemLp.exists_boundedContinuous_eLpNorm_sub_le
    hp_top hf (ENNReal.ofReal_pos.mpr hη_real).ne'
  let gc : C(paraboloidSurface d, ℝ) := ⟨g, g.continuous⟩
  obtain ⟨N, hN⟩ := surfaceCesaroMean_tendsto_uniform_forall hd hβ hβγ hδ gc η_real hη_real
  rw [Filter.eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
  have hk_cont (q : paraboloidSurface d) :
      Continuous fun r ↦ surfaceCesaroKernel d β γ δ n q r :=
    (continuous_surfaceCesaroKernel d β γ δ n).comp (continuous_const.prodMk continuous_id)
  have hcont_k (q : paraboloidSurface d) :
      Integrable (fun r ↦ surfaceCesaroKernel d β γ δ n q r) μ :=
    (hk_cont q).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk_int (h : paraboloidSurface d → ℝ) (hh : Integrable h μ) (q : paraboloidSurface d) :
      Integrable (fun r ↦ h r * surfaceCesaroKernel d β γ δ n q r) μ := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hk_cont q).continuousOn
    refine (hh.norm.const_mul (max B 0)).mono'
      (hh.aestronglyMeasurable.mul (hk_cont q).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left
      ((by simpa [Real.norm_eq_abs] using hB r (Set.mem_univ r) :
        |surfaceCesaroKernel d β γ δ n q r| ≤ B).trans (le_max_left B 0)) (abs_nonneg _)
  have hsplit : (fun q ↦ surfaceCesaroMean d β γ δ n f q - f q) =
      (fun q ↦ surfaceCesaroMean d β γ δ n (fun r ↦ f r - g r) q) +
        (fun q ↦ (surfaceCesaroMean d β γ δ n gc q - gc q) + (gc q - f q)) := by
    ext q
    have hsub : surfaceCesaroMean d β γ δ n f q - surfaceCesaroMean d β γ δ n gc q =
        surfaceCesaroMean d β γ δ n (fun r ↦ f r - g r) q := by
      rw [surfaceCesaroMean_def, surfaceCesaroMean_def, surfaceCesaroMean_def,
        ← integral_sub (hk_int f (hf.integrable hp) q) (hk_int gc (hg_mem.integrable hp) q)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [gc, ContinuousMap.coe_mk]; ring)
    dsimp only [Pi.add_apply, gc, ContinuousMap.coe_mk] at hsub ⊢
    linarith
  have hfg_sm : AEStronglyMeasurable (surfaceCesaroMean d β γ δ n (fun r ↦ f r - g r)) μ :=
    (continuous_surfaceCesaroMean β γ δ n ((hf.sub hg_mem).integrable hp)).aestronglyMeasurable
  have hk_row : ∀ q, ∫⁻ r, ‖surfaceCesaroKernel d β γ δ n q r‖ₑ ∂μ ≤ ENNReal.ofReal C :=
    fun q ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hcont_k q)]
      simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal (hC n q)
  have hk_col : ∀ r, ∫⁻ q, ‖surfaceCesaroKernel d β γ δ n q r‖ₑ ∂μ ≤ ENNReal.ofReal C :=
    fun r ↦ by simp_rw [surfaceCesaroKernel_symm d β γ δ n _ r]; exact hk_row r
  have hpt : ∀ q, ‖surfaceCesaroMean d β γ δ n (fun r ↦ f r - g r) q‖ₑ ≤
      ∫⁻ r, ‖surfaceCesaroKernel d β γ δ n q r‖ₑ * ‖f r - g r‖ₑ ∂μ := fun q ↦ by
    rw [surfaceCesaroMean_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    dsimp only [μ]; simp_rw [eNorm_mul, mul_comm]
  have h0 : 0 ≤ 1 - p.toReal⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp))
  have hterm1 : eLpNorm (surfaceCesaroMean d β γ δ n (fun r ↦ f r - g r)) p μ ≤
      η * ENNReal.ofReal C := by
    let k : paraboloidSurface d → paraboloidSurface d → ℝ≥0∞ :=
      fun q r ↦ ‖surfaceCesaroKernel d β γ δ n q r‖ₑ
    have hk_meas : Measurable (Function.uncurry k) :=
      (continuous_surfaceCesaroKernel d β γ δ n).measurable.eNorm
    have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := μ) (ν := μ) hk_meas.aemeasurable
      (hf.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable).eNorm hp
      (Filter.Eventually.of_forall hk_row) (Filter.Eventually.of_forall hk_col)
    refine (eLpNorm_mono_eNorm hfg_sm hpt).trans (hschur.trans ?_)
    rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one,
      eLpNorm_eNorm _ (hf.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable), mul_comm]
    exact mul_le_mul' hg_eLp le_rfl
  have hterm2 : eLpNorm (fun q ↦ surfaceCesaroMean d β γ δ n gc q - gc q) p μ ≤ η := by
    have hgc_sm : AEStronglyMeasurable (surfaceCesaroMean d β γ δ n gc) μ :=
      (continuous_surfaceCesaroMean β γ δ n (hg_mem.integrable hp)).aestronglyMeasurable
    exact (eLpNorm_le_of_ae_bound (hgc_sm.sub hg_mem.aestronglyMeasurable) (C := η_real)
      (Filter.Eventually.of_forall fun q ↦ by
        simpa [Real.norm_eq_abs, gc] using (hN n hn q).le)).trans (by simp [η])
  have hterm3 : eLpNorm (fun q ↦ gc q - f q) p μ ≤ η := by
    rwa [show (fun q ↦ gc q - f q) = -(f - (g : paraboloidSurface d → ℝ)) by ext q; simp [gc],
      eLpNorm_neg]
  calc eLpNorm (fun q ↦ surfaceCesaroMean d β γ δ n f q - f q) p μ
      ≤ eLpNorm (surfaceCesaroMean d β γ δ n (fun r ↦ f r - g r)) p μ +
          (eLpNorm (fun q ↦ surfaceCesaroMean d β γ δ n gc q - gc q) p μ +
            eLpNorm (fun q ↦ gc q - f q) p μ) := by
        rw [hsplit]; exact (eLpNorm_add_le hp).trans (add_le_add le_rfl (eLpNorm_add_le hp))
    _ ≤ η * ENNReal.ofReal C + (η + η) := add_le_add hterm1 (add_le_add hterm2 hterm3)
    _ = ENNReal.ofReal (η_real * (C + 2)) := by
        dsimp only [η]
        rw [← ENNReal.ofReal_mul hη_real.le, ← ENNReal.ofReal_add hη_real.le hη_real.le,
          ← ENNReal.ofReal_add (mul_nonneg hη_real.le hC_pos.le) (by linarith)]
        congr 1; ring
    _ ≤ ε₁ := by
        rw [← ENNReal.ofReal_toReal hε₁_top]; refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [η_real]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hε₁_real, hC_pos]
    _ ≤ ε := min_le_left ε 1

/-- Joint intended-domain non-vacuity witness for Theorem 3.10 at `d = 3`, `β = 0`, `γ = 2`,
`δ = 8` and `f (x, t) = Real.exp t + x 0`, satisfying both positivity (Part 1) and
uniform/$L^2$ convergence (Part 2) simultaneously. -/
theorem surfaceCesaroMean_joint_nonvacuity_witness :
    let f : C(paraboloidSurface 3, ℝ) := ⟨fun p ↦ Real.exp p.1.2 + p.1.1 0,
      (Real.continuous_exp.comp (continuous_snd.comp continuous_subtype_val)).add
        ((EuclideanSpace.proj 0).continuous.comp (continuous_fst.comp continuous_subtype_val))⟩
    (∀ p, 0 ≤ f p) ∧ (∃ p q, f p ≠ f q) ∧
      (∀ (n : ℕ) (p : paraboloidSurface 3), 0 ≤ surfaceCesaroMean 3 0 2 8 n f p) ∧
      Filter.Tendsto (fun n ↦ sSup (Set.range fun p : paraboloidSurface 3 ↦
        |surfaceCesaroMean 3 0 2 8 n f p - f p|)) Filter.atTop (nhds 0) ∧
      MemLp (f : paraboloidSurface 3 → ℝ) 2 (paraboloidSurfaceMeasure 3 0 2) ∧
      Filter.Tendsto (fun n ↦ eLpNorm (fun q ↦ surfaceCesaroMean 3 0 2 8 n f q - f q) 2
        (paraboloidSurfaceMeasure 3 0 2)) Filter.atTop (nhds 0) := by
  intro f
  have hβγ : (0 : ℝ) + ((3 : ℕ) - 1 : ℝ) / 2 ≤ 2 := by norm_num
  have hδ₁ : 2 * (0 : ℝ) + 2 + (3 : ℕ) + 3 ≤ 8 := by norm_num
  have hδ₂ : (0 : ℝ) + 2 + ((3 : ℕ) + 2 : ℝ) / 2 < 8 := by norm_num
  have := isProbabilityMeasure_paraboloidSurfaceMeasure (d := 3) (by omega)
    (by norm_num : -(((3 : ℝ) + 1) / 2) < 0) (by norm_num : -1 < (2 : ℝ))
  have hf_nn : ∀ p : paraboloidSurface 3, 0 ≤ f p := fun p ↦ by
    have h0 : |p.1.1 0| ≤ 1 := (PiLp.norm_apply_le p.1.1 0).trans (by
      rw [paraboloidSurface_norm]; exact Real.sqrt_le_one.mpr (paraboloidSurface_snd_le_one 3 p))
    dsimp only [f, ContinuousMap.coe_mk]
    linarith [(abs_le.mp h0).1, Real.one_le_exp (paraboloidSurface_snd_nonneg 3 p)]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have hf_mem2 : MemLp (f : paraboloidSurface 3 → ℝ) 2 (paraboloidSurfaceMeasure 3 0 2) :=
    MemLp.of_bound f.continuous.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ hB p (Set.mem_univ _))
  refine ⟨hf_nn, ?_,
    fun n p ↦ surfaceCesaroMean_nonneg (by omega) (by norm_num) hβγ hδ₁ n
      (Filter.Eventually.of_forall hf_nn) p,
    surfaceCesaroMean_tendsto_uniform (by omega) (by norm_num) hβγ hδ₂ f, hf_mem2,
    surfaceCesaroMean_tendsto_eLpNorm (by omega) (by norm_num) hβγ hδ₂ (by norm_num) (by norm_num)
      hf_mem2⟩
  let ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨paraboloidSurfaceMk 3 ξ 0 h0_icc, paraboloidSurfaceMk 3 ξ 1 h1_icc, ?_⟩
  simp only [f, ContinuousMap.coe_mk, coe_paraboloidSurfaceMk, paraboloidSurfaceMap_apply, ξ,
    Real.sqrt_zero, zero_smul, PiLp.zero_apply, Real.exp_zero, add_zero, Real.sqrt_one, one_smul,
    show (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 from PiLp.single_apply 2 ℝ 0 1 0]
  linarith [Real.exp_pos 1]

/-! ## 3. Section 2--3 Normalization Discrepancy Witnesses -/

/-- Normalization discrepancy witness for `main.tex:312`: at `a = 0`, `b = 1`, normalizing
`parabolicWeight 0 1` by `parabolicNormConst 0 1` yields `1`, whereas using unprimed
`c_{b - 1/2, b - 1/2} * c_{b, a}` yields `4 ≠ 1`. -/
theorem erratum_parabolicNormConst_unprimed_ne :
    (Polynomial.jacobiBetaConst ((1 : ℝ) - 1 / 2) ((1 : ℝ) - 1 / 2) *
        Polynomial.jacobiBetaConst 1 0) *
        ∫ x in ParabolicBiangle.parabolicBiangle, ParabolicBiangle.parabolicWeight 0 1 x = 4 ∧
      ParabolicBiangle.parabolicNormConst 0 1 *
        ∫ x in ParabolicBiangle.parabolicBiangle, ParabolicBiangle.parabolicWeight 0 1 x = 1 ∧
      (4 : ℝ) ≠ 1 := by
  have hint := ParabolicBiangle.integral_parabolicBiangle_parabolicWeight (a := 0) (b := 1)
    (by norm_num) (by norm_num)
  have hpn_pos := ParabolicBiangle.parabolicNormConst_pos (a := 0) (b := 1)
    (by norm_num) (by norm_num)
  have hpn_eq := ParabolicBiangle.parabolicNormConst_eq_jacobiWeightNormConst_mul
    (a := 0) (b := 1) (by norm_num)
  have hjw : Polynomial.jacobiWeightNormConst ((1 : ℝ) - 1 / 2) ((1 : ℝ) - 1 / 2) =
      (1 / 4 : ℝ) * Polynomial.jacobiBetaConst ((1 : ℝ) - 1 / 2) ((1 : ℝ) - 1 / 2) := by
    rw [Polynomial.jacobiWeightNormConst_def]; norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hint, hpn_eq, hjw]
    have hjb1 : Polynomial.jacobiBetaConst (1 / 2 : ℝ) (1 / 2 : ℝ) ≠ 0 :=
      (Polynomial.jacobiBetaConst_pos (α := (1 / 2 : ℝ)) (β := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).ne'
    have hjb2 : Polynomial.jacobiBetaConst (1 : ℝ) 0 ≠ 0 :=
      (Polynomial.jacobiBetaConst_pos (α := (1 : ℝ)) (β := 0) (by norm_num) (by norm_num)).ne'
    norm_num; field_simp [hjb1, hjb2]
  · rw [hint, mul_inv_cancel₀ hpn_pos.ne']

/-- Normalization discrepancy witness for `main.tex:457, 474` (Theorem 2.3 `(2.14)` and `(2.15)`):
at `a = 0, b = 0, δ = 1, n = 0`, replacing `jacobiWeightNormConst (a + b + 1) b` by unprimed
`jacobiBetaConst (a + b + 1) b` yields `4 ≠ 1`. -/
theorem erratum_parabolicSumKernel_corner_unprimed_ne (x : ParabolicBiangle.parabolicBiangle) :
    ((Polynomial.jacobiPoly ℝ (0 + 0 + 1) 0 0).eval 1 /
        Polynomial.normalizedJacobiNormSq (0 + 0 + 1) 0 0) *
      Polynomial.jacobiBetaConst (0 + 0 + 1) 0 *
      ∫ t in (-1 : ℝ)..1,
        (Polynomial.jacobiPoly ℝ (0 + 0 + 1) 0 0).eval
            (ParabolicBiangle.parabolicCornerArg x.1 t) *
          Polynomial.jacobiWeight (0 + 0 + 1) 0 t = 4 ∧
      ((1 : ℝ) / ((0 : ℕ) + 1)) * Polynomial.jacobiBetaConst (0 + 0 + 1) 0 *
        ∫ t in (-1 : ℝ)..1,
          Polynomial.jacobiCesaroKernel (0 + 0 + 1) 0 (1 - 1) 0 1
              (ParabolicBiangle.parabolicCornerArg x.1 t) *
            Polynomial.jacobiWeight (0 + 0 + 1) 0 t = 4 ∧
      ParabolicBiangle.parabolicSumKernel 0 0 0 ParabolicBiangle.parabolicCorner x.1 = 1 ∧
      ParabolicBiangle.parabolicCesaroKernel 0 0 1 0 ParabolicBiangle.parabolicCorner x.1 = 1 ∧
      (4 : ℝ) ≠ 1 := by
  have hint_w : ∫ t in (-1 : ℝ)..1, Polynomial.jacobiWeight 1 0 t =
      (Polynomial.jacobiWeightNormConst 1 0)⁻¹ :=
    Polynomial.intervalIntegral_jacobiWeight (by norm_num) (by norm_num)
  have hjw : Polynomial.jacobiWeightNormConst 1 0 =
      (1 / 4 : ℝ) * Polynomial.jacobiBetaConst 1 0 := by
    rw [Polynomial.jacobiWeightNormConst_def]; norm_num
  have hjb_ne : Polynomial.jacobiBetaConst 1 0 ≠ 0 :=
    (Polynomial.jacobiBetaConst_pos (α := (1 : ℝ)) (β := 0) (by norm_num) (by norm_num)).ne'
  refine ⟨?_, ?_,
    ParabolicBiangle.parabolicSumKernel_zero (by norm_num) (by norm_num) _ x.1,
    ParabolicBiangle.parabolicCesaroKernel_zero (by norm_num) (by norm_num) 1 _ x.1,
    by norm_num⟩
  · norm_num [Polynomial.jacobiPoly_zero,
      Polynomial.normalizedJacobiNormSq_zero (α := 1) (β := 0) (by norm_num) (by norm_num),
      hint_w, hjw]
    field_simp [hjb_ne]
  · simp_rw [show (0 : ℝ) + 0 + 1 = 1 by norm_num,
      Polynomial.jacobiCesaroKernel_zero (α := 1) (β := 0) (by norm_num) (by norm_num), one_mul]
    rw [hint_w, hjw, Nat.cast_zero, zero_add, div_one, one_mul]
    field_simp [hjb_ne]

/-- Normalization discrepancy witness for `(3.12)` (`main.tex:721`): at `m = 0`, `lam = 0`,
`σ = 1`, `(zonalGegenbauerPoly 0 0).eval t = 1`, whereas replacing `jacobiWeightNormConst 0 0`
by unprimed `jacobiBetaConst 0 0` yields `2 ≠ 1`. -/
theorem erratum_zonalDoubleIntegral_unprimed_ne (t : ℝ) :
    Polynomial.jacobiBetaConst 0 (1 - 1) * Polynomial.gegenbauerWeightConst 1 *
        ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          (Polynomial.zonalGegenbauerPoly (0 + 1) 0).eval
              ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ (0 : ℝ) * (1 + z₁) ^ (1 - 1 : ℝ) *
            (1 - z₂ ^ 2) ^ (1 - 1 / 2 : ℝ) = 2 ∧
      (Polynomial.zonalGegenbauerPoly 0 0).eval t = 1 ∧ (2 : ℝ) ≠ 1 := by
  have hint_z₂ : ∫ z₂ in (-1 : ℝ)..1, (1 - z₂ ^ 2) ^ (1 - 1 / 2 : ℝ) =
      (Polynomial.gegenbauerWeightConst 1)⁻¹ :=
    Polynomial.intervalIntegral_one_sub_sq_rpow (lam := 1) (by norm_num)
  have hjb : Polynomial.jacobiBetaConst 0 0 = 1 := by
    rw [Polynomial.jacobiBetaConst_def]; norm_num [Real.Gamma_two, Real.Gamma_one]
  refine ⟨?_, by simp [Polynomial.zonalGegenbauerPoly_zero], by norm_num⟩
  simp only [Polynomial.zonalGegenbauerPoly_zero, Polynomial.eval_one, sub_self, Real.rpow_zero,
    one_mul, mul_one, hint_z₂, intervalIntegral.integral_const, smul_eq_mul]
  rw [hjb, one_mul, mul_left_comm,
    mul_inv_cancel₀ (Polynomial.gegenbauerWeightConst_pos (by norm_num)).ne', mul_one]
  norm_num

/-- Normalization discrepancy witness for Definition 3.5 (`main.tex:795`): at `d = 2`,
`β = 1 / 2`, `γ = 0`, `surfaceTransOp 2 hd (1 / 2) 0 (fun _ _ ↦ 1) p q = 1`, whereas replacing
`jacobiWeightNormConst` with unprimed `jacobiBetaConst` yields `2 ≠ 1`. -/
theorem erratum_surfaceTransOp_unprimed_const_ne (p q : paraboloidSurface 2) :
    Polynomial.jacobiBetaConst ((((2 : ℕ) : ℝ) - 2) / 2) (1 / 2 - 1 / 2) *
        Polynomial.gegenbauerWeightConst (1 / 2 + 1 / 2) *
        ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          (1 : ℝ) * (1 - z₁) ^ ((((2 : ℕ) : ℝ) - 2) / 2) * (1 + z₁) ^ (1 / 2 - 1 / 2 : ℝ) *
            (1 - z₂ ^ 2) ^ (1 / 2 : ℝ) = 2 ∧
      surfaceTransOp 2 (le_refl 2) (1 / 2) 0 (fun _ _ ↦ 1) p q = 1 ∧ (2 : ℝ) ≠ 1 := by
  have hp0 : (1 / 2 : ℝ) ≠ -1 / 2 := by norm_num
  have hint_z₂ : ∫ z₂ in (-1 : ℝ)..1, (1 - z₂ ^ 2) ^ (1 / 2 : ℝ) =
      (Polynomial.gegenbauerWeightConst (1 : ℝ))⁻¹ := by
    rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
    exact Polynomial.intervalIntegral_one_sub_sq_rpow (lam := 1) (by norm_num)
  have hts : surfaceTransOp 2 (le_refl 2) (1 / 2) 0 (fun _ _ ↦ 1) p q = 1 := by
    rw [surfaceTransOp_of_ne 2 (le_refl 2) hp0]
    simp only [show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num, Real.rpow_zero,
      show (1 / 2 - 1 / 2 : ℝ) = 0 by norm_num, one_mul, mul_one,
      show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
    rw [hint_z₂, intervalIntegral.integral_const, smul_eq_mul,
      Polynomial.jacobiWeightNormConst_def, Polynomial.jacobiBetaConst_def]
    norm_num [Real.Gamma_two, Real.Gamma_one]
    field_simp [(Polynomial.gegenbauerWeightConst_pos (by norm_num : (-1 / 2 : ℝ) < 1)).ne']
  refine ⟨?_, hts, by norm_num⟩
  simp only [show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num, Real.rpow_zero,
    show (1 / 2 - 1 / 2 : ℝ) = 0 by norm_num, one_mul, mul_one, hint_z₂,
    intervalIntegral.integral_const, smul_eq_mul]
  rw [Polynomial.jacobiBetaConst_def]
  norm_num [Real.Gamma_two, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
  field_simp [(Polynomial.gegenbauerWeightConst_pos (by norm_num : (-1 / 2 : ℝ) < 1)).ne']

/-! ## 4. Exact-Degree Orthogonal Subspaces on the Parabolic Biangle (`main.tex:314--318`) -/

private lemma continuous_eval_mvPoly2 (q : MvPolynomial (Fin 2) ℝ) :
    Continuous fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] q := by
  rw [show (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] q) =
      fun x : ℝ × ℝ ↦ ∑ s ∈ q.support, q.coeff s * (x.1 ^ s 0 * x.2 ^ s 1) from funext fun x ↦ by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]]
  fun_prop

private lemma integrable_eval_mul_parabolicMeasure {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (p q : MvPolynomial (Fin 2) ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] p *
      MvPolynomial.eval ![x.1, x.2] q) (ParabolicBiangle.parabolicMeasure a b) :=
  ParabolicBiangle.integrable_parabolicMeasure_of_continuousOn ha hb
    ((continuous_eval_mvPoly2 p).continuousOn.mul (continuous_eval_mvPoly2 q).continuousOn)

/-- Linear functional `p ↦ ∫ p(x) q(x) ∂(ParabolicBiangle.parabolicMeasure a b)` on bivariate
polynomials inside the integrable range `-1 < a`, `-1 / 2 < b`, and `0` outside. -/
def parabolicInnerRight (a b : ℝ) (q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := by
  classical
  exact if h : -1 < a ∧ -1 / 2 < b then
    { toFun := fun p ↦ ∫ x, MvPolynomial.eval ![x.1, x.2] p *
        MvPolynomial.eval ![x.1, x.2] q ∂(ParabolicBiangle.parabolicMeasure a b)
      map_add' := fun p₁ p₂ ↦ by
        simp only [map_add, add_mul]
        exact integral_add (integrable_eval_mul_parabolicMeasure h.1 h.2 p₁ q)
          (integrable_eval_mul_parabolicMeasure h.1 h.2 p₂ q)
      map_smul' := fun c p ↦ by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
          mul_assoc, RingHom.id_apply, integral_const_mul]; rfl }
  else 0

@[simp]
theorem parabolicInnerRight_apply {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (q p : MvPolynomial (Fin 2) ℝ) :
    parabolicInnerRight a b q p =
      ∫ x, MvPolynomial.eval ![x.1, x.2] p *
        MvPolynomial.eval ![x.1, x.2] q ∂(ParabolicBiangle.parabolicMeasure a b) := by
  classical
  simp [parabolicInnerRight, ha, hb]

/-- Exact-degree orthogonal polynomial subspace $\mathcal{V}_n(\mathbb{U}, U_{a,b})$ on the
parabolic biangle (`main.tex:314--318`): bivariate polynomials of total degree at most `n`
orthogonal in `ParabolicBiangle.parabolicMeasure a b` to all bivariate polynomials of strictly
smaller total degree. -/
def parabolicOrthSubmodule (a b : ℝ) (n : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin 2) ℝ n ⊓
    ⨅ m < n, ⨅ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m,
      LinearMap.ker (parabolicInnerRight a b q)

/-- Definitional unfolding of `parabolicOrthSubmodule`. -/
theorem parabolicOrthSubmodule_def (a b : ℝ) (n : ℕ) :
    parabolicOrthSubmodule a b n =
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ n ⊓
        ⨅ m < n, ⨅ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m,
          LinearMap.ker (parabolicInnerRight a b q) := by
  rfl

/-- Integral orthogonality characterization of `parabolicOrthSubmodule a b n` for `-1 < a` and
`-1 / 2 < b`. -/
theorem mem_parabolicOrthSubmodule_iff {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) {n : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} :
    p ∈ parabolicOrthSubmodule a b n ↔
      p.totalDegree ≤ n ∧
        ∀ m < n, ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ m →
          ∫ x, MvPolynomial.eval ![x.1, x.2] p *
            MvPolynomial.eval ![x.1, x.2] q ∂(ParabolicBiangle.parabolicMeasure a b) = 0 := by
  rw [parabolicOrthSubmodule_def, Submodule.mem_inf]
  simp [MvPolynomial.mem_restrictTotalDegree, Submodule.mem_iInf, LinearMap.mem_ker,
    parabolicInnerRight_apply ha hb]

private lemma integral_eval_parabolicBasisPoly_mul {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {k n k' n' : ℕ} (hkn : k ≤ n) (hkn' : k' ≤ n') :
    ∫ x, MvPolynomial.eval ![x.1, x.2] (ParabolicBiangle.parabolicBasisPoly a b k n) *
        MvPolynomial.eval ![x.1, x.2] (ParabolicBiangle.parabolicBasisPoly a b k' n')
        ∂(ParabolicBiangle.parabolicMeasure a b) =
      if n = n' ∧ k = k' then ParabolicBiangle.parabolicBasisNormSq a b k n else 0 := by
  rw [← ParabolicBiangle.integral_parabolicBasisFun_mul ha hb hkn hkn']
  refine integral_congr_ae ((ParabolicBiangle.ae_parabolicMeasure_mem a b).mono fun x hx ↦ ?_)
  dsimp only
  rw [ParabolicBiangle.parabolicBasisFun_eq_eval_parabolicBasisPoly a b k n hx,
    ParabolicBiangle.parabolicBasisFun_eq_eval_parabolicBasisPoly a b k' n' hx]

/-- Every Koornwinder polynomial `parabolicBasisPoly a b k n` (`k ≤ n`) belongs to the exact-degree
orthogonal subspace `parabolicOrthSubmodule a b n`. -/
theorem parabolicBasisPoly_mem_parabolicOrthSubmodule {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {k n : ℕ} (hkn : k ≤ n) :
    ParabolicBiangle.parabolicBasisPoly a b k n ∈ parabolicOrthSubmodule a b n := by
  rw [mem_parabolicOrthSubmodule_iff ha hb]
  refine ⟨ParabolicBiangle.totalDegree_parabolicBasisPoly_le a b hkn, fun m hmn q hqm ↦ ?_⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ ihu ihv ↦ by
      simp_rw [map_add, mul_add]
      rw [integral_add (integrable_eval_mul_parabolicMeasure ha hb _ u)
        (integrable_eval_mul_parabolicMeasure ha hb _ v), ihu, ihv, add_zero])
    (fun c u _ ih ↦ by
      simp_rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
        mul_left_comm _ c]
      rw [integral_const_mul, ih, mul_zero])
    (ParabolicBiangle.mem_span_parabolicBasisPoly ha hb m hqm)
  rintro _ ⟨m', hm'm, k', hk'm', rfl⟩
  rw [integral_eval_parabolicBasisPoly_mul ha hb hkn hk'm', ite_eq_right_iff.mpr]
  rintro ⟨rfl, -⟩; omega

/-- Explicit orthogonal basis `{P_{k, n}^{a, b} : 0 ≤ k ≤ n}` of `parabolicOrthSubmodule a b n`
(`main.tex:314--318`). -/
def parabolicOrthBasis {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (parabolicOrthSubmodule a b n) := by
  let v : Fin (n + 1) → parabolicOrthSubmodule a b n := fun k ↦
    ⟨ParabolicBiangle.parabolicBasisPoly a b k.1 n,
      parabolicBasisPoly_mem_parabolicOrthSubmodule ha hb (Nat.lt_succ_iff.mp k.2)⟩
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (parabolicInnerRight a b (v i : MvPolynomial (Fin 2) ℝ))
      (congrArg Subtype.val hc)
    rw [Submodule.coe_sum, map_sum, Submodule.coe_zero, map_zero] at h0
    simp_rw [Submodule.coe_smul] at h0
    have hterm : ∀ k : Fin (n + 1),
        parabolicInnerRight a b (v i : MvPolynomial (Fin 2) ℝ) (c k • (v k : _)) =
          if k = i then c k * ParabolicBiangle.parabolicBasisNormSq a b i.1 n else 0 := by
      intro k
      rw [map_smul, smul_eq_mul, parabolicInnerRight_apply ha hb,
        integral_eval_parabolicBasisPoly_mul ha hb (Nat.lt_succ_iff.mp k.2)
          (Nat.lt_succ_iff.mp i.2)]
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki, Fin.val_ne_of_ne hki]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    exact (mul_eq_zero.mp h0).resolve_right
      (ParabolicBiangle.parabolicBasisNormSq_ne_zero ha hb i.1 n)
  · rintro ⟨p, hp⟩ -
    obtain ⟨hp_le, hp_orth⟩ := (mem_parabolicOrthSubmodule_iff ha hb).mp hp
    obtain ⟨c, hc⟩ := ParabolicBiangle.exists_sum_parabolicBasisPoly_eq ha hb n hp_le
    have hc_lt : ∀ m < n, ∀ k ≤ m, c m k = 0 := by
      intro m hmn k hkm
      have h0 : parabolicInnerRight a b (ParabolicBiangle.parabolicBasisPoly a b k m) p = 0 := by
        rw [parabolicInnerRight_apply ha hb]
        exact hp_orth m hmn _ (ParabolicBiangle.totalDegree_parabolicBasisPoly_le a b hkm)
      rw [hc, map_sum] at h0
      simp_rw [map_sum, map_smul, smul_eq_mul, parabolicInnerRight_apply ha hb] at h0
      have hrow : ∀ m' ∈ Finset.range (n + 1),
          (∑ k' ∈ Finset.range (m' + 1), c m' k' *
            ∫ x, MvPolynomial.eval ![x.1, x.2] (ParabolicBiangle.parabolicBasisPoly a b k' m') *
              MvPolynomial.eval ![x.1, x.2] (ParabolicBiangle.parabolicBasisPoly a b k m)
              ∂(ParabolicBiangle.parabolicMeasure a b)) =
          if m' = m then c m k * ParabolicBiangle.parabolicBasisNormSq a b k m else 0 := by
        intro m' _
        by_cases hm' : m' = m
        · subst hm'; simp only [↓reduceIte]
          rw [Finset.sum_eq_single k]
          · rw [integral_eval_parabolicBasisPoly_mul ha hb hkm hkm]; simp
          · intro k' hk' hne
            rw [integral_eval_parabolicBasisPoly_mul ha hb
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')) hkm]; simp [hne]
          · intro hk_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hk_not
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hm' h).elim)]
          refine Finset.sum_eq_zero fun k' hk' ↦ ?_
          rw [integral_eval_parabolicBasisPoly_mul ha hb
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')) hkm]; simp [hm']
      rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim)] at h0
      exact (mul_eq_zero.mp h0).resolve_right
        (ParabolicBiangle.parabolicBasisNormSq_ne_zero ha hb k m)
    have hp_eq : (⟨p, hp⟩ : parabolicOrthSubmodule a b n) =
        ∑ k : Fin (n + 1), c n k.1 • v k := by
      ext1; rw [Submodule.coe_sum]
      calc p = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
              c m k • ParabolicBiangle.parabolicBasisPoly a b k m := hc
        _ = ∑ k ∈ Finset.range (n + 1), c n k • ParabolicBiangle.parabolicBasisPoly a b k n := by
            rw [Finset.sum_eq_single n]
            · intro m hm hne
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              rw [hc_lt m (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hne) k
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), zero_smul]
            · intro hn_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn_not
        _ = ∑ k : Fin (n + 1), c n k.1 • (v k : MvPolynomial (Fin 2) ℝ) :=
            (Fin.sum_univ_eq_sum_range _ (n + 1)).symm
    rw [hp_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

@[simp]
theorem coe_parabolicOrthBasis_apply {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (n : ℕ)
    (k : Fin (n + 1)) :
    ((parabolicOrthBasis ha hb n k : parabolicOrthSubmodule a b n) : MvPolynomial (Fin 2) ℝ) =
      ParabolicBiangle.parabolicBasisPoly a b k.1 n := by
  rw [parabolicOrthBasis, Module.Basis.mk_apply]

/-- Dimension formula `dim V_n(U, U_{a,b}) = n + 1` (`main.tex:317`) for `-1 < a` and
`-1 / 2 < b`. -/
theorem finrank_parabolicOrthSubmodule {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (n : ℕ) :
    Module.finrank ℝ (parabolicOrthSubmodule a b n) = n + 1 := by
  rw [Module.finrank_eq_card_basis (parabolicOrthBasis ha hb n), Fintype.card_fin]

/-- Concrete dimension witness: `dim V_2(U, U_{0,0}) = 3`. -/
theorem finrank_parabolicOrthSubmodule_zero_zero_two :
    Module.finrank ℝ (parabolicOrthSubmodule 0 0 2) = 3 :=
  finrank_parabolicOrthSubmodule (by norm_num) (by norm_num) 2

end Papers.arxiv_2108_00247
