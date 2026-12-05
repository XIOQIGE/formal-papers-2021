module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Bingham, Tasmin L. Symons, "Integral
   Representations of Ultraspherical Polynomials II", arXiv:2101.11809 (v1),
   https://arxiv.org/abs/2101.11809v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11809.AskeyFitchAsymptotics

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Boundary $r = 1$ Convergence of the Askey–Fitch Series

Formalizes the boundary $r = 1$ clause of Theorem 3.1 and Eq. (2.4) in
`intrep_new.tex` (`arXiv:2101.11809v1`, §2–§3):
for $0 < \nu$, $\nu + 1 < \lambda$, and interior points $x, y \in (-1, 1)$, the $r = 1$
Askey–Fitch series $\sum_{n=0}^\infty \omega_n^\nu W_n^\lambda(x) W_n^\nu(y)$ converges
absolutely to `binghamDensity ν lam x y`, whereas at the endpoint $x = y = 1$ the series diverges
even when $\nu + 1 < \lambda$.

## Main declarations

* `Papers.«arxiv-2101.11809».hasSum_askeyFitch_series_r_one`,
  `Papers.«arxiv-2101.11809».askeyFitch_series_eq_double_integral_r_one`: $r = 1$ equality with
  `binghamDensity ν lam x y` (Theorem 3.1, Eq. (2.4)).
* `Papers.«arxiv-2101.11809».askeyFitch_r_one_endpoint_not_summable_counterexample`: endpoint
  divergence witness at $x = y = 1$ for $\nu + 1 < \lambda$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2101_11809

private lemma integrableOn_ultrasphericalDensity_half {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (ultrasphericalDensity (ν - 1 / 2)) (Ioo (-1 : ℝ) 1) volume := by
  have h0 := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν) hν
  exact IntegrableOn.congr_fun
    (h0.const_mul (Real.Gamma (ν - 1 / 2 + 1) /
      (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))))
    (fun t _ ↦ by
      rw [ultrasphericalDensity_def, show ν - 1 / 2 + 1 / 2 = ν by ring,
        show ν - 1 / 2 - 1 / 2 = ν - 1 by ring]) measurableSet_Ioo

private lemma integrableOn_rpow_mul_one_sub_sq_rpow_loc {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ q * (1 - u ^ 2) ^ (b - 1)) (Ioo 0 1) volume := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = (q + 1) / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; linarith
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨u, ⟨hu0, hu1⟩, hut⟩ ↦ hut ▸ ⟨by positivity, by nlinarith⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
  have hinj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hbeta_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
      ((fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1) volume := by
    rw [himg]; exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
  have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt) hinj
    (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))).mp hbeta_int
  refine IntegrableOn.congr_fun (hcomp.const_mul 2⁻¹) (fun u hu ↦ ?_) measurableSet_Ioo
  have hu0 : 0 < u := hu.1
  have hpow : u * (u ^ 2) ^ (a - 1) = u ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_mul hu0.le]
    nth_rw 1 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]; congr 1; rw [ha_def]; ring
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one, smul_eq_mul,
    abs_of_pos (mul_pos two_pos hu0)]
  linear_combination (1 - u ^ 2) ^ (b - 1) * hpow

private lemma binintDenom_eq_quadratic (r x y u v S w : ℝ) (hS_ne : S ≠ 0)
    (hS2 : S ^ 2 = feldheimQuad x u)
    (hw : w = (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S) :
    binintDenom r x y u v = (1 - r * S) ^ 2 + 2 * r * S * (1 - w) := by
  rw [binintDenom_def, ← hS2, hw]
  field_simp [hS_ne]; ring

private lemma binintDenom_ge_one_sub_mul_sq {x y r u v : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - r * Real.sqrt (feldheimQuad x u)) ^ 2 ≤ binintDenom r x y u v := by
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := by rw [hS_def]; exact Real.sq_sqrt hq.1.le
  obtain ⟨w, hw_def⟩ : ∃ w, w =
      (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S := ⟨_, rfl⟩
  have hw := binint_w_mem_Icc_loc (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hu hv
  rw [← hS_def, ← hw_def] at hw
  have hden := binintDenom_eq_quadratic r x y u v S w hS.1.ne' hS2 hw_def
  rw [hden, ← hS_def]
  have h2 : 0 ≤ 2 * r * S * (1 - w) :=
    mul_nonneg (mul_nonneg (by linarith [hr.1]) hS.1.le) (sub_nonneg.mpr hw.2)
  linarith

private lemma ae_mem_Icc_ultrasphericalMeasure_half (ν : ℝ) :
    ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), v ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (ν - 1 / 2)

private lemma integral_binintIntegrand_v_nonneg {ν x y r u : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2) := by
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := by rw [hS_def]; exact Real.sq_sqrt hq.1.le
  have hrs_lt1 : r * S < 1 := by nlinarith [hr.1, hr.2, hS.1, hS.2]
  have hrs_nn : 0 ≤ r * S := mul_nonneg (by linarith [hr.1]) hS.1.le
  have hnum_nn : 0 ≤ 1 - r ^ 2 * feldheimQuad x u := by
    rw [← hS2, show r ^ 2 * S ^ 2 = (r * S) ^ 2 by ring]
    nlinarith [hrs_lt1, hrs_nn]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem_Icc_ultrasphericalMeasure_half ν] with v hv
  rw [binintIntegrand_def]
  have hden_nn : 0 ≤ binintDenom r x y u v :=
    (sq_nonneg _).trans (binintDenom_ge_one_sub_mul_sq hx hy hr hu hv)
  exact div_nonneg hnum_nn (Real.rpow_nonneg hden_nn _)

private lemma integrable_binintIntegrand_v {ν x y r u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun v ↦ binintIntegrand ν r x y u v)
      (ultrasphericalMeasure (ν - 1 / 2)) := by
  have hμv : -1 / 2 < ν - 1 / 2 := by linarith
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμv
  have hae_v := ae_mem_Icc_ultrasphericalMeasure_half ν
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := by rw [hS_def]; exact Real.sq_sqrt hq.1.le
  have hrs_lt1 : r * S < 1 := by nlinarith [hr.1, hr.2, hS.1, hS.2]
  have hrs_nn : 0 ≤ r * S := mul_nonneg (by linarith [hr.1]) hS.1.le
  obtain ⟨δr, hδr_def⟩ : ∃ δr, δr = 1 - r * S := ⟨_, rfl⟩
  have hδr_pos : 0 < δr := by rw [hδr_def]; linarith
  have hnum_nn : 0 ≤ 1 - r ^ 2 * feldheimQuad x u := by
    rw [← hS2, show r ^ 2 * S ^ 2 = (r * S) ^ 2 by ring]
    nlinarith [hrs_lt1, hrs_nn]
  have hnum_le : 1 - r ^ 2 * feldheimQuad x u ≤ 2 * δr := by
    rw [← hS2, hδr_def, show r ^ 2 * S ^ 2 = (r * S) ^ 2 by ring]
    nlinarith [hrs_lt1, hrs_nn]
  have hm_v : AEStronglyMeasurable (fun v ↦ binintIntegrand ν r x y u v)
      (ultrasphericalMeasure (ν - 1 / 2)) :=
    ((measurable_binintIntegrand ν r x).comp
      ((measurable_const.prodMk measurable_const).prodMk measurable_id)).aestronglyMeasurable
  refine Integrable.of_bound hm_v ((2 * δr) / (δr ^ 2) ^ (ν + 1)) ?_
  filter_upwards [hae_v] with v hv
  have hden_lb : δr ^ 2 ≤ binintDenom r x y u v := by
    rw [hδr_def, hS_def]; exact binintDenom_ge_one_sub_mul_sq hx hy hr hu hv
  have hden_pos : 0 < binintDenom r x y u v := lt_of_lt_of_le (sq_pos_of_pos hδr_pos) hden_lb
  rw [Real.norm_eq_abs, binintIntegrand_def,
    abs_of_nonneg (div_nonneg hnum_nn (Real.rpow_nonneg hden_pos.le _))]
  have hν1 : 0 ≤ ν + 1 := by linarith
  have hstep1 : (1 - r ^ 2 * feldheimQuad x u) / (binintDenom r x y u v) ^ (ν + 1) ≤
      (1 - r ^ 2 * feldheimQuad x u) / (δr ^ 2) ^ (ν + 1) :=
    div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos (sq_pos_of_pos hδr_pos) _)
      (Real.rpow_le_rpow (sq_nonneg _) hden_lb hν1)
  have hstep2 : (1 - r ^ 2 * feldheimQuad x u) / (δr ^ 2) ^ (ν + 1) ≤
      (2 * δr) / (δr ^ 2) ^ (ν + 1) :=
    div_le_div_of_nonneg_right hnum_le (by positivity)
  exact hstep1.trans hstep2

private lemma integral_binintIntegrand_v_le_half {ν x y r u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu_half : u ≤ 1 / 2) :
    ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2) ≤
      2 / (1 - Real.sqrt (1 - (3 / 4) * (1 - x ^ 2))) ^ (2 * (ν + 1)) := by
  have hμv : -1 / 2 < ν - 1 / 2 := by linarith
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμv
  have hae_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), v ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (ν - 1 / 2)
  obtain ⟨a, ha_def⟩ : ∃ a, a = 1 - x ^ 2 := ⟨_, rfl⟩
  have ha_pos : 0 < a := by rw [ha_def]; nlinarith [hx.1, hx.2]
  have ha_le1 : a ≤ 1 := by rw [ha_def]; nlinarith [sq_nonneg x]
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ δ₀, δ₀ = 1 - Real.sqrt (1 - (3 / 4) * a) := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := by
    rw [hδ₀_def, sub_pos]
    calc Real.sqrt (1 - (3 / 4) * a) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS_le_half : S ≤ Real.sqrt (1 - (3 / 4) * a) := by
    rw [hS_def]
    refine Real.sqrt_le_sqrt ?_
    rw [feldheimQuad_eq, ha_def]
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1]
    nlinarith
  have hδ₀_le : δ₀ ≤ 1 - r * S := by rw [hδ₀_def]; nlinarith [hr.2, hS.1]
  have hbd_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2),
      binintIntegrand ν r x y u v ≤ 2 / δ₀ ^ (2 * (ν + 1)) := by
    filter_upwards [hae_v] with v hv
    have hden_lb0 : δ₀ ^ 2 ≤ binintDenom r x y u v := by
      have hsq : δ₀ ^ 2 ≤ (1 - r * S) ^ 2 := by nlinarith
      rw [hS_def] at hsq
      exact hsq.trans (binintDenom_ge_one_sub_mul_sq hx hy hr hu hv)
    rw [binintIntegrand_def]
    have hν1 : 0 ≤ ν + 1 := by linarith
    calc (1 - r ^ 2 * feldheimQuad x u) / (binintDenom r x y u v) ^ (ν + 1)
        ≤ 2 / (δ₀ ^ 2) ^ (ν + 1) := by
          refine div_le_div₀ (by positivity) (by nlinarith [hr.1, hq.1])
            (Real.rpow_pos_of_pos (sq_pos_of_pos hδ₀_pos) _)
            (Real.rpow_le_rpow (sq_nonneg _) hden_lb0 hν1)
      _ = 2 / δ₀ ^ (2 * (ν + 1)) := by
          rw [← Real.rpow_natCast δ₀ 2, ← Real.rpow_mul hδ₀_pos.le]
          push_cast; rfl
  have hmono := integral_mono_ae (integrable_binintIntegrand_v hν hx hy hr hu)
    (integrable_const _) hbd_v
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
    one_mul, hδ₀_def, ha_def] at hmono
  exact hmono

private lemma binintDenom_ge_sub_quad {x y r u v : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu_gt : 1 / 2 < u)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - r * Real.sqrt (feldheimQuad x u)) ^ 2 +
        2 * r * (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) * (1 - v) ≤
      binintDenom r x y u v := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = 1 - x ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = 1 - y ^ 2 := ⟨_, rfl⟩
  have ha_pos : 0 < a := by rw [ha_def]; nlinarith [hx.1, hx.2]
  have hb_pos : 0 < b := by rw [hb_def]; nlinarith [hy.1, hy.2]
  obtain ⟨c₁, hc₁_def⟩ : ∃ c₁, c₁ = Real.sqrt a * Real.sqrt b := ⟨_, rfl⟩
  have hc₁_pos : 0 < c₁ := by rw [hc₁_def]; positivity
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := by rw [hS_def]; exact Real.sq_sqrt hq.1.le
  rw [← ha_def, ← hb_def, ← hc₁_def, ← hS_def]
  have hcs_sq : (x * y + u * Real.sqrt a * Real.sqrt b) ^ 2 ≤ S ^ 2 := by
    rw [hS2, feldheimQuad_eq]
    have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
    have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_pos.le
    have h2 : (x * y + u * Real.sqrt a * Real.sqrt b) ^ 2 +
        (x * Real.sqrt b - y * u * Real.sqrt a) ^ 2 =
        (x ^ 2 + u ^ 2 * a) * (y ^ 2 + b) := by
      calc (x * y + u * Real.sqrt a * Real.sqrt b) ^ 2 +
            (x * Real.sqrt b - y * u * Real.sqrt a) ^ 2
          = (x ^ 2 + u ^ 2 * Real.sqrt a ^ 2) * (y ^ 2 + Real.sqrt b ^ 2) := by ring
        _ = (x ^ 2 + u ^ 2 * a) * (y ^ 2 + b) := by rw [hsa, hsb]
    have hyb : y ^ 2 + b = 1 := by rw [hb_def]; ring
    have hxa : x ^ 2 + u ^ 2 * a = x ^ 2 - x ^ 2 * u ^ 2 + u ^ 2 := by rw [ha_def]; ring
    rw [hyb, mul_one, hxa] at h2
    nlinarith [sq_nonneg (x * Real.sqrt b - y * u * Real.sqrt a)]
  have hcs_le : x * y + u * Real.sqrt a * Real.sqrt b ≤ S := by
    nlinarith [sq_nonneg (x * y + u * Real.sqrt a * Real.sqrt b - S), hS.1]
  have hden : binintDenom r x y u v =
      (1 - r * S) ^ 2 + 2 * r * (S - (x * y + u * v * Real.sqrt a * Real.sqrt b)) := by
    rw [binintDenom_def, ← hS2, ha_def, hb_def]; ring
  rw [hden]
  have hdiff : u * c₁ * (1 - v) ≤ S - (x * y + u * v * Real.sqrt a * Real.sqrt b) := by
    rw [hc₁_def]; nlinarith
  have huc : c₁ / 2 ≤ u * c₁ := by linarith [mul_le_mul_of_nonneg_right hu_gt.le hc₁_pos.le]
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2.le
  have h1 : (c₁ / 2) * (1 - v) ≤ S - (x * y + u * v * Real.sqrt a * Real.sqrt b) :=
    (mul_le_mul_of_nonneg_right huc h1v).trans hdiff
  nlinarith [hr.1]

private lemma binint_num_bounds {x r u : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - r * Real.sqrt (feldheimQuad x u) ∧
      1 - r * Real.sqrt (feldheimQuad x u) < 1 ∧
      0 ≤ 1 - r ^ 2 * feldheimQuad x u ∧
      1 - r ^ 2 * feldheimQuad x u ≤ 2 * (1 - r * Real.sqrt (feldheimQuad x u)) := by
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := by rw [hS_def]; exact Real.sq_sqrt hq.1.le
  rw [← hS_def]
  have hrs_lt1 : r * S < 1 := by nlinarith [hr.1, hr.2, hS.1, hS.2]
  have hrs_pos : 0 < r * S := mul_pos (by linarith [hr.1]) hS.1
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [← hS2, show r ^ 2 * S ^ 2 = (r * S) ^ 2 by ring]; nlinarith
  · rw [← hS2, show r ^ 2 * S ^ 2 = (r * S) ^ 2 by ring]; nlinarith

private lemma binintIntegrand_v_le_pointwise_pos {ν x y r u v : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu_gt : 1 / 2 < u)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v ≤
      (2 * (1 - r * Real.sqrt (feldheimQuad x u)) *
        (Real.Gamma (ν - 1 / 2 + 1) /
          (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))) *
        max 1 ((2 : ℝ) ^ (ν - 1))) *
        ((1 - v) ^ (ν - 1) *
          ((1 - r * Real.sqrt (feldheimQuad x u)) ^ 2 +
            (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) * (1 - v)) ^ (-(ν + 1))) := by
  have ha_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hb_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  obtain ⟨cv, hcv_def⟩ : ∃ cv, cv =
      Real.Gamma (ν - 1 / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2)) :=
    ⟨_, rfl⟩
  have hcv_pos : 0 < cv := by
    rw [hcv_def]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ν - 1 / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ν - 1 / 2 + 1 / 2)
    have := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  obtain ⟨Mv, hMv_def⟩ : ∃ Mv, Mv = max 1 ((2 : ℝ) ^ (ν - 1)) := ⟨_, rfl⟩
  have hMv_pos : 0 < Mv := by rw [hMv_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨c₂, hc₂_def⟩ : ∃ c₂, c₂ = Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2 := ⟨_, rfl⟩
  have hc₂_pos : 0 < c₂ := by rw [hc₂_def]; positivity
  obtain ⟨δr, hδr_def⟩ : ∃ δr, δr = 1 - r * Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  obtain ⟨hδr_pos0, _, hnum_nn, hnum_le0⟩ := binint_num_bounds hx hr hu
  have hδr_pos : 0 < δr := by rw [hδr_def]; exact hδr_pos0
  have hnum_le : 1 - r ^ 2 * feldheimQuad x u ≤ 2 * δr := by rw [hδr_def]; exact hnum_le0
  rw [← hcv_def, ← hMv_def, ← hc₂_def, ← hδr_def]
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have hden_v : δr ^ 2 + c₂ * (1 - v) ≤ binintDenom r x y u v := by
    have h0 := binintDenom_ge_sub_quad hx hy hr hu hu_gt ⟨by linarith [hv.1], hv.2⟩
    rw [← hδr_def, ← hc₂_def] at h0
    have h1 : 1 * (c₂ * (1 - v)) ≤ (2 * r) * (c₂ * (1 - v)) :=
      mul_le_mul_of_nonneg_right (by linarith [hr.1]) (mul_nonneg hc₂_pos.le h1v.le)
    linarith
  have hdens_le : ultrasphericalDensity (ν - 1 / 2) v ≤ (cv * Mv) * (1 - v) ^ (ν - 1) := by
    rw [ultrasphericalDensity_def, ← hcv_def, show ν - 1 / 2 - 1 / 2 = ν - 1 by ring,
      show 1 - v ^ 2 = (1 - v) * (1 + v) by ring,
      Real.mul_rpow h1v.le (by linarith [hv.1])]
    have h1pv : (1 + v) ^ (ν - 1) ≤ Mv := by
      rw [hMv_def]
      by_cases hν1 : 0 ≤ ν - 1
      · exact (Real.rpow_le_rpow (by linarith [hv.1]) (by linarith [hv.2]) hν1).trans
          (le_max_right _ _)
      · push Not at hν1
        exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hv.1])
          hν1.le).trans_eq (Real.one_rpow _) |>.trans (le_max_left _ _)
    calc cv * ((1 - v) ^ (ν - 1) * (1 + v) ^ (ν - 1))
        = (cv * (1 - v) ^ (ν - 1)) * (1 + v) ^ (ν - 1) := by ring
      _ ≤ (cv * (1 - v) ^ (ν - 1)) * Mv := mul_le_mul_of_nonneg_left h1pv (by positivity)
      _ = cv * Mv * (1 - v) ^ (ν - 1) := by ring
  have hdenom_pos : 0 < δr ^ 2 + c₂ * (1 - v) := by positivity
  have hdiv_le : (1 - r ^ 2 * feldheimQuad x u) / (binintDenom r x y u v) ^ (ν + 1) ≤
      (2 * δr) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) := by
    rw [Real.rpow_neg hdenom_pos.le, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos hdenom_pos _)
      (Real.rpow_le_rpow hdenom_pos.le hden_v (by linarith))
  rw [binintIntegrand_def]
  have h1v_nn : 0 ≤ 1 - v := h1v.le
  have hden_pos_v : 0 < binintDenom r x y u v := by
    have : 0 < δr ^ 2 + c₂ * (1 - v) := by positivity
    linarith
  calc ultrasphericalDensity (ν - 1 / 2) v *
        ((1 - r ^ 2 * feldheimQuad x u) / (binintDenom r x y u v) ^ (ν + 1))
      ≤ ((cv * Mv) * (1 - v) ^ (ν - 1)) *
          ((2 * δr) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1))) :=
        mul_le_mul hdens_le hdiv_le
          (div_nonneg hnum_nn (Real.rpow_nonneg hden_pos_v.le _))
          (mul_nonneg (by positivity) (Real.rpow_nonneg h1v_nn _))
    _ = (2 * δr * cv * Mv) *
          ((1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1))) := by ring

private lemma binintIntegrand_v_le_neg {ν x y r u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu_gt : 1 / 2 < u) :
    ∫ v in Set.Ioo (-1 : ℝ) 0,
        ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v ≤
      2 * (1 - r * Real.sqrt (feldheimQuad x u)) *
        (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1)) := by
  have hμv : -1 / 2 < ν - 1 / 2 := by linarith
  have ha_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hb_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  obtain ⟨c₂, hc₂_def⟩ : ∃ c₂, c₂ = Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2 := ⟨_, rfl⟩
  have hc₂_pos : 0 < c₂ := by rw [hc₂_def]; positivity
  obtain ⟨δr, hδr_def⟩ : ∃ δr, δr = 1 - r * Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  obtain ⟨hδr_pos0, _, hnum_nn, hnum_le0⟩ := binint_num_bounds hx hr hu
  have hδr_pos : 0 < δr := by rw [hδr_def]; exact hδr_pos0
  have hnum_le : 1 - r ^ 2 * feldheimQuad x u ≤ 2 * δr := by rw [hδr_def]; exact hnum_le0
  rw [← hc₂_def, ← hδr_def]
  have hpt : ∀ v ∈ Ioo (-1 : ℝ) 0,
      ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v ≤
        (2 * δr * c₂ ^ (-(ν + 1))) * ultrasphericalDensity (ν - 1 / 2) v := by
    intro v hv
    have hv_ioo : v ∈ Ioo (-1 : ℝ) 1 := ⟨hv.1, by linarith [hv.2]⟩
    have hden_v : c₂ ≤ binintDenom r x y u v := by
      have h0 := binintDenom_ge_sub_quad hx hy hr hu hu_gt hv_ioo
      rw [← hδr_def, ← hc₂_def] at h0
      have h1v : 1 ≤ 1 - v := by linarith [hv.2]
      have h1 : 1 * c₂ ≤ (2 * r * (1 - v)) * c₂ :=
        mul_le_mul_of_nonneg_right (by nlinarith [hr.1]) hc₂_pos.le
      nlinarith [sq_nonneg δr]
    have hker_le : binintIntegrand ν r x y u v ≤ 2 * δr * c₂ ^ (-(ν + 1)) := by
      rw [binintIntegrand_def, Real.rpow_neg hc₂_pos.le, ← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos hc₂_pos _)
        (Real.rpow_le_rpow hc₂_pos.le hden_v (by linarith))
    calc ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v
        ≤ ultrasphericalDensity (ν - 1 / 2) v * (2 * δr * c₂ ^ (-(ν + 1))) :=
          mul_le_mul_of_nonneg_left hker_le (ultrasphericalDensity_nonneg hμv hv_ioo)
      _ = (2 * δr * c₂ ^ (-(ν + 1))) * ultrasphericalDensity (ν - 1 / 2) v := by ring
  have hdens_int := integrableOn_ultrasphericalDensity_half hν
  have hsub_ioo : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1 : ℝ) 1 := Set.Ioo_subset_Ioo_right zero_le_one
  have hdens_sub : IntegrableOn (ultrasphericalDensity (ν - 1 / 2)) (Ioo (-1 : ℝ) 0) volume :=
    hdens_int.mono_set hsub_ioo
  have hmeas_dens : Measurable (fun v : ℝ ↦ ultrasphericalDensity (ν - 1 / 2) v) := by
    simp_rw [ultrasphericalDensity_def]
    exact measurable_const.mul ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _)
  have hmono : ∫ v in Ioo (-1 : ℝ) 0,
        ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v ≤
      ∫ v in Ioo (-1 : ℝ) 0, (2 * δr * c₂ ^ (-(ν + 1))) * ultrasphericalDensity (ν - 1 / 2) v := by
    refine setIntegral_mono_on ?_ (hdens_sub.const_mul _) measurableSet_Ioo hpt
    refine (hdens_sub.const_mul (2 * δr * c₂ ^ (-(ν + 1)))).mono' ?_ ?_
    · exact (hmeas_dens.mul ((measurable_binintIntegrand ν r x).comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hw_ioo : w ∈ Ioo (-1 : ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
      have hden_lb_w : δr ^ 2 ≤ binintDenom r x y u w := by
        rw [hδr_def]
        exact binintDenom_ge_one_sub_mul_sq hx hy hr hu (Set.Ioo_subset_Icc_self hw_ioo)
      have hden_pos_w : 0 < binintDenom r x y u w :=
        lt_of_lt_of_le (sq_pos_of_pos hδr_pos) hden_lb_w
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ultrasphericalDensity_nonneg hμv hw_ioo), binintIntegrand_def,
        abs_of_nonneg (div_nonneg hnum_nn (Real.rpow_nonneg hden_pos_w.le _)),
        ← binintIntegrand_def]
      exact hpt w hw
  rw [integral_const_mul] at hmono
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμv
  have hint_one : ∫ v in Ioo (-1 : ℝ) 1, ultrasphericalDensity (ν - 1 / 2) v = 1 := by
    have h1 := integral_ultrasphericalMeasure_eq_setIntegral hμv (fun _ : ℝ ↦ (1 : ℝ))
    simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      mul_one] at h1
    exact h1.symm
  have hprob_le : ∫ v in Ioo (-1 : ℝ) 0, ultrasphericalDensity (ν - 1 / 2) v ≤ 1 := by
    calc ∫ v in Ioo (-1 : ℝ) 0, ultrasphericalDensity (ν - 1 / 2) v
        ≤ ∫ v in Ioo (-1 : ℝ) 1, ultrasphericalDensity (ν - 1 / 2) v :=
          setIntegral_mono_set hdens_int
            (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
              ultrasphericalDensity_nonneg hμv hv)
            (Eventually.of_forall fun _ hv ↦ hsub_ioo hv)
      _ = 1 := hint_one
  exact hmono.trans (mul_le_of_le_one_right (by positivity) hprob_le)

private lemma integral_rpow_one_sub_mul_add_rpow_Ioo_zero_one_le {ν δr c₂ : ℝ} (hν : 0 < ν)
    (hδr_pos : 0 < δr) (hδr_lt1 : δr < 1) (hc₂_pos : 0 < c₂) :
    ∫ v in Set.Ioo (0 : ℝ) 1,
        (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) ≤
      (1 / ν + c₂ ^ (-(ν + 1))) * δr ^ (-2 : ℝ) := by
  have hae_ioo : ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) 1), v ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hGv_int : IntegrableOn
      (fun v ↦ (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)))
      (Ioo (0 : ℝ) 1) volume := by
    have h0 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨zero_lt_one, hν⟩
    have h1s : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (ν - 1)) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.congr_fun h0 (fun v _ ↦ by simp) measurableSet_Ioo
    refine (h1s.const_mul ((δr ^ 2) ^ (-(ν + 1)))).mono' ?_ ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).mul
        ((measurable_const.add (measurable_const.mul
          (measurable_const.sub measurable_id))).pow_const _)).aestronglyMeasurable
    · filter_upwards [hae_ioo] with v hv
      have h1v : 0 < 1 - v := sub_pos.mpr hv.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpow : (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) ≤ (δr ^ 2) ^ (-(ν + 1)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδr_pos)
          (by linarith [mul_pos hc₂_pos h1v]) (by linarith)
      calc (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1))
          ≤ (1 - v) ^ (ν - 1) * (δr ^ 2) ^ (-(ν + 1)) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg h1v.le _)
        _ = (δr ^ 2) ^ (-(ν + 1)) * (1 - v) ^ (ν - 1) := by ring
  have hsplit_pt : 1 - δr ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith, by nlinarith [sq_pos_of_pos hδr_pos]⟩
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hGv_iv1 : IntervalIntegrable
      (fun v ↦ (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)))
      volume 0 (1 - δr ^ 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hsplit_pt.1.le]
    exact hGv_int.mono_set (Set.Ioo_subset_Ioo_right hsplit_pt.2.le)
  have hGv_iv2 : IntervalIntegrable
      (fun v ↦ (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)))
      volume (1 - δr ^ 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hsplit_pt.2.le]
    exact hGv_int.mono_set (Set.Ioo_subset_Ioo_left hsplit_pt.1.le)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hGv_iv1 hGv_iv2
  rw [intervalIntegral.integral_of_le h01, integral_Ioc_eq_integral_Ioo] at hadd
  rw [← hadd]
  have hleft_le : ∫ v in (0 : ℝ)..(1 - δr ^ 2),
        (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) ≤
      c₂ ^ (-(ν + 1)) * δr ^ (-2 : ℝ) := by
    rw [intervalIntegral.integral_of_le hsplit_pt.1.le, integral_Ioc_eq_integral_Ioo]
    have hftc : ∫ v in Ioo (0 : ℝ) (1 - δr ^ 2), (1 - v) ^ (-2 : ℝ) ≤ δr ^ (-2 : ℝ) := by
      have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (1 - δr ^ 2),
          HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-1 : ℝ)) ((1 - v) ^ (-2 : ℝ)) v := by
        intro v hv
        rw [Set.uIcc_of_le hsplit_pt.1.le] at hv
        have h1v : 0 < 1 - v := by linarith [hv.2, sq_pos_of_pos hδr_pos]
        have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) v :=
          ((hasDerivAt_id v).const_sub 1).congr_deriv (by ring)
        refine (hd1.rpow_const (Or.inl h1v.ne')).congr_deriv ?_
        rw [show (-1 : ℝ) - 1 = -2 by ring]; ring
      have hi : IntervalIntegrable (fun v : ℝ ↦ (1 - v) ^ (-2 : ℝ))
          volume 0 (1 - δr ^ 2) :=
        (ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
          fun v hv ↦ Or.inl (by
            rw [Set.uIcc_of_le hsplit_pt.1.le] at hv
            simp only [Pi.sub_apply, id_eq]
            linarith [hv.2, sq_pos_of_pos hδr_pos])).intervalIntegrable
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
      rw [intervalIntegral.integral_of_le hsplit_pt.1.le, integral_Ioc_eq_integral_Ioo] at hres
      rw [hres, show 1 - (1 - δr ^ 2) = δr ^ 2 by ring,
        ← Real.rpow_natCast δr 2, ← Real.rpow_mul hδr_pos.le,
        show ((2 : ℕ) : ℝ) * (-1 : ℝ) = -2 by push_cast; ring]
      have hnn : 0 ≤ (1 - (0 : ℝ)) ^ (-1 : ℝ) := Real.rpow_nonneg (by norm_num) _
      linarith
    have hleft_int : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (-2 : ℝ))
        (Ioo (0 : ℝ) (1 - δr ^ 2)) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hsplit_pt.1.le]
      exact (ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
        fun v hv ↦ Or.inl (by
          rw [Set.uIcc_of_le hsplit_pt.1.le] at hv
          simp only [Pi.sub_apply, id_eq]
          linarith [hv.2, sq_pos_of_pos hδr_pos])).intervalIntegrable
    have hmono := setIntegral_mono_on (hGv_int.mono_set (Set.Ioo_subset_Ioo_right hsplit_pt.2.le))
      (hleft_int.const_mul (c₂ ^ (-(ν + 1)))) measurableSet_Ioo (fun v hv ↦ by
        have h1v : 0 < 1 - v := by linarith [hv.2, sq_pos_of_pos hδr_pos]
        have hpow : (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) ≤
            c₂ ^ (-(ν + 1)) * (1 - v) ^ (-(ν + 1)) := by
          rw [← Real.mul_rpow hc₂_pos.le h1v.le]
          exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₂_pos h1v)
            (by linarith [sq_nonneg δr]) (by linarith)
        have h1v_comb : (1 - v) ^ (ν - 1) * (1 - v) ^ (-(ν + 1)) = (1 - v) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add h1v]; congr 1; ring
        calc (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1))
            ≤ (1 - v) ^ (ν - 1) * (c₂ ^ (-(ν + 1)) * (1 - v) ^ (-(ν + 1))) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg h1v.le _)
          _ = c₂ ^ (-(ν + 1)) * ((1 - v) ^ (ν - 1) * (1 - v) ^ (-(ν + 1))) := by ring
          _ = c₂ ^ (-(ν + 1)) * (1 - v) ^ (-2 : ℝ) := by rw [h1v_comb])
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hftc (by positivity))
  have hright_le : ∫ v in (1 - δr ^ 2)..1,
        (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) ≤
      (1 / ν) * δr ^ (-2 : ℝ) := by
    rw [intervalIntegral.integral_of_le hsplit_pt.2.le, integral_Ioc_eq_integral_Ioo]
    have hftc : ∫ v in Ioo (1 - δr ^ 2) 1, (1 - v) ^ (ν - 1) = (1 / ν) * δr ^ (2 * ν) := by
      have himg : (fun w : ℝ ↦ 1 - δr ^ 2 * w) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (1 - δr ^ 2) 1 := by
        ext v; simp only [Set.mem_image, Set.mem_Ioo]
        refine ⟨fun ⟨w, hw, hwv⟩ ↦ ⟨by nlinarith [sq_pos_of_pos hδr_pos],
          by nlinarith [sq_pos_of_pos hδr_pos]⟩, fun hv ↦ ?_⟩
        refine ⟨(1 - v) / δr ^ 2, ⟨div_pos (by linarith [hv.2]) (sq_pos_of_pos hδr_pos),
          (div_lt_one (sq_pos_of_pos hδr_pos)).mpr (by linarith [hv.1])⟩, ?_⟩
        have hd2 : δr ^ 2 ≠ 0 := (sq_pos_of_pos hδr_pos).ne'
        field_simp [hd2]; ring
      have hinj : InjOn (fun w : ℝ ↦ 1 - δr ^ 2 * w) (Ioo (0 : ℝ) 1) :=
        fun w₁ _ w₂ _ hw ↦ by
          have hd2 : δr ^ 2 ≠ 0 := (sq_pos_of_pos hδr_pos).ne'
          have : δr ^ 2 * w₁ = δr ^ 2 * w₂ := by linarith
          exact mul_left_cancel₀ hd2 this
      have hd_lin : ∀ w : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - δr ^ 2 * t) (-δr ^ 2) w := fun w ↦
        (((hasDerivAt_id w).const_mul (δr ^ 2)).const_sub 1).congr_deriv (by ring)
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun w _ ↦ (hd_lin w).hasDerivWithinAt) hinj
        (fun v : ℝ ↦ (1 - v) ^ (ν - 1))
      rw [himg] at h
      have hcongr : ∫ w in Ioo (0 : ℝ) 1,
            |-δr ^ 2| • ((1 - (1 - δr ^ 2 * w)) ^ (ν - 1)) =
          δr ^ (2 * ν) * ∫ w in Ioo (0 : ℝ) 1, w ^ (ν - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
        rw [abs_neg, abs_of_pos (sq_pos_of_pos hδr_pos), smul_eq_mul,
          show 1 - (1 - δr ^ 2 * w) = δr ^ 2 * w by ring,
          Real.mul_rpow (sq_nonneg δr) hw.1.le,
          ← Real.rpow_natCast δr 2, ← Real.rpow_mul hδr_pos.le]
        have hd_exp : δr ^ ((2 : ℕ) : ℝ) * δr ^ (((2 : ℕ) : ℝ) * (ν - 1)) =
            δr ^ (2 * ν) := by
          rw [← Real.rpow_add hδr_pos]; congr 1; push_cast; ring
        calc δr ^ ((2 : ℕ) : ℝ) * (δr ^ (((2 : ℕ) : ℝ) * (ν - 1)) * w ^ (ν - 1))
            = (δr ^ ((2 : ℕ) : ℝ) * δr ^ (((2 : ℕ) : ℝ) * (ν - 1))) *
                w ^ (ν - 1) := by ring
          _ = δr ^ (2 * ν) * w ^ (ν - 1) := by rw [hd_exp]
      rw [hcongr] at h
      have hbeta : ∫ w in Ioo (0 : ℝ) 1, w ^ (ν - 1) = 1 / ν := by
        have hb := TauCeti.integral_rpow_mul_one_sub_rpow hν zero_lt_one
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          ProbabilityTheory.beta, Real.Gamma_one, mul_one,
          Real.Gamma_add_one hν.ne'] at hb
        have hcongr_w : ∫ w in Ioo (0 : ℝ) 1, w ^ (ν - 1) * (1 - w) ^ ((1 : ℝ) - 1) =
            ∫ w in Ioo (0 : ℝ) 1, w ^ (ν - 1) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by simp
        rw [hcongr_w] at hb
        have hGv : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
        rw [hb]; field_simp [hGv, hν.ne']
      rw [h, hbeta]; ring
    have hright_int : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (ν - 1))
        (Ioo (1 - δr ^ 2) 1) volume := by
      have h0 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨zero_lt_one, hν⟩
      have h1s : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (ν - 1)) (Ioo (0 : ℝ) 1) volume :=
        IntegrableOn.congr_fun h0 (fun v _ ↦ by simp) measurableSet_Ioo
      exact h1s.mono_set (Set.Ioo_subset_Ioo_left hsplit_pt.1.le)
    have hmono := setIntegral_mono_on (hGv_int.mono_set (Set.Ioo_subset_Ioo_left hsplit_pt.1.le))
      (hright_int.const_mul ((δr ^ 2) ^ (-(ν + 1)))) measurableSet_Ioo (fun v hv ↦ by
        have h1v : 0 < 1 - v := sub_pos.mpr hv.2
        have hpow : (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) ≤ (δr ^ 2) ^ (-(ν + 1)) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδr_pos)
            (by linarith [mul_pos hc₂_pos h1v]) (by linarith)
        calc (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1))
            ≤ (1 - v) ^ (ν - 1) * (δr ^ 2) ^ (-(ν + 1)) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg h1v.le _)
          _ = (δr ^ 2) ^ (-(ν + 1)) * (1 - v) ^ (ν - 1) := by ring)
    rw [integral_const_mul, hftc] at hmono
    have hpow_comb : (δr ^ 2) ^ (-(ν + 1)) * ((1 / ν) * δr ^ (2 * ν)) =
        (1 / ν) * δr ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast δr 2, ← Real.rpow_mul hδr_pos.le, mul_left_comm,
        ← Real.rpow_add hδr_pos]
      congr 2; push_cast; ring
    rw [hpow_comb] at hmono
    exact hmono
  linarith [show (1 / ν + c₂ ^ (-(ν + 1))) * δr ^ (-2 : ℝ) =
    c₂ ^ (-(ν + 1)) * δr ^ (-2 : ℝ) + (1 / ν) * δr ^ (-2 : ℝ) by ring]

private lemma integral_binintIntegrand_v_le_inv_delta {ν x y r u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu_gt : 1 / 2 < u) :
    ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2) ≤
      2 * (2 * (Real.Gamma (ν - 1 / 2 + 1) /
        (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))) *
        max 1 ((2 : ℝ) ^ (ν - 1)) *
        (1 / ν + (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) +
        (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) *
        (1 - r * Real.sqrt (feldheimQuad x u))⁻¹ := by
  have hμv : -1 / 2 < ν - 1 / 2 := by linarith
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμv
  have hb_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  obtain ⟨c₂, hc₂_def⟩ : ∃ c₂, c₂ = Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2 := ⟨_, rfl⟩
  have hc₂_pos : 0 < c₂ := by rw [hc₂_def]; positivity
  obtain ⟨K, hK_def⟩ : ∃ K, K =
      2 * (Real.Gamma (ν - 1 / 2 + 1) /
        (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))) *
      max 1 ((2 : ℝ) ^ (ν - 1)) := ⟨_, rfl⟩
  have hK_pos : 0 < K := by
    rw [hK_def]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ν - 1 / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ν - 1 / 2 + 1 / 2)
    have := Real.sqrt_pos.mpr Real.pi_pos
    have hmax_pos : 0 < max 1 ((2 : ℝ) ^ (ν - 1)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  obtain ⟨C_v, hCv_def⟩ : ∃ C_v, C_v =
      K * (1 / ν + c₂ ^ (-(ν + 1))) + c₂ ^ (-(ν + 1)) := ⟨_, rfl⟩
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := by rw [hS_def]; exact Real.sq_sqrt hq.1.le
  obtain ⟨δr, hδr_def⟩ : ∃ δr, δr = 1 - r * S := ⟨_, rfl⟩
  obtain ⟨hδr_pos0, hδr_lt1_0, hnum_nn, _⟩ := binint_num_bounds hx hr hu
  have hδr_pos : 0 < δr := by rw [hδr_def, hS_def]; exact hδr_pos0
  have hδr_lt1 : δr < 1 := by rw [hδr_def, hS_def]; exact hδr_lt1_0
  rw [← hc₂_def, ← hK_def, ← hCv_def, ← hS_def, ← hδr_def]
  rw [integral_ultrasphericalMeasure_eq_setIntegral hμv]
  have hint_full : IntegrableOn
      (fun v ↦ ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v)
      (Ioo (-1 : ℝ) 1) volume := by
    have hdens_int := integrableOn_ultrasphericalDensity_half hν
    have hmeas_dens : Measurable (fun v : ℝ ↦ ultrasphericalDensity (ν - 1 / 2) v) := by
      simp_rw [ultrasphericalDensity_def]
      exact measurable_const.mul ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _)
    refine (hdens_int.const_mul (2 / (δr ^ 2) ^ (ν + 1))).mono' ?_ ?_
    · exact (hmeas_dens.mul ((measurable_binintIntegrand ν r x).comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hden_lb : δr ^ 2 ≤ binintDenom r x y u w := by
        obtain ⟨z, hz_def⟩ : ∃ z, z =
            (x * y + u * w * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S := ⟨_, rfl⟩
        have hz := binint_w_mem_Icc_loc (Set.Ioo_subset_Icc_self hx)
          (Set.Ioo_subset_Icc_self hy) hu (Set.Ioo_subset_Icc_self hw)
        rw [← hS_def, ← hz_def] at hz
        have hden_eq := binintDenom_eq_quadratic r x y u w S z hS.1.ne' hS2 hz_def
        rw [hden_eq, ← hδr_def]
        have h2z : 0 ≤ 2 * r * S * (1 - z) :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith [hr.1])) hS.1.le)
            (sub_nonneg.mpr hz.2)
        linarith
      have hden_pos_w : 0 < binintDenom r x y u w :=
        lt_of_lt_of_le (sq_pos_of_pos hδr_pos) hden_lb
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ultrasphericalDensity_nonneg hμv hw), binintIntegrand_def,
        abs_of_nonneg (div_nonneg hnum_nn (Real.rpow_nonneg hden_pos_w.le _))]
      have hker_le : (1 - r ^ 2 * feldheimQuad x u) / (binintDenom r x y u w) ^ (ν + 1) ≤
          2 / (δr ^ 2) ^ (ν + 1) :=
        div_le_div₀ (by positivity)
          (by rw [← hS2, show r ^ 2 * S ^ 2 = (r * S) ^ 2 by ring]
              nlinarith [hδr_pos, hδr_lt1, hδr_def])
          (Real.rpow_pos_of_pos (sq_pos_of_pos hδr_pos) _)
          (Real.rpow_le_rpow (sq_nonneg _) hden_lb (by linarith))
      calc ultrasphericalDensity (ν - 1 / 2) w *
            ((1 - r ^ 2 * feldheimQuad x u) / (binintDenom r x y u w) ^ (ν + 1))
          ≤ ultrasphericalDensity (ν - 1 / 2) w * (2 / (δr ^ 2) ^ (ν + 1)) :=
            mul_le_mul_of_nonneg_left hker_le (ultrasphericalDensity_nonneg hμv hw)
        _ = 2 / (δr ^ 2) ^ (ν + 1) * ultrasphericalDensity (ν - 1 / 2) w := by ring
  have hint_iv : IntervalIntegrable
      (fun v ↦ ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr hint_full
  have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
    (hint_iv.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc_right zero_le_one))
    (hint_iv.mono_set (by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc_left (by norm_num)))
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hsplit0
  have hneg_part : ∫ v in Ioo (-1 : ℝ) 0,
        ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v ≤
      2 * δr * c₂ ^ (-(ν + 1)) := by
    have h0 := binintIntegrand_v_le_neg hν hx hy hr hu hu_gt
    rw [← hS_def, ← hδr_def, ← hc₂_def] at h0
    exact h0
  have hGv_int : IntegrableOn
      (fun v ↦ (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)))
      (Ioo (0 : ℝ) 1) volume := by
    have h0 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨zero_lt_one, hν⟩
    have h1s : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (ν - 1)) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.congr_fun h0 (fun v _ ↦ by simp) measurableSet_Ioo
    refine (h1s.const_mul ((δr ^ 2) ^ (-(ν + 1)))).mono' ?_ ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).mul
        ((measurable_const.add (measurable_const.mul
          (measurable_const.sub measurable_id))).pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have h1v : 0 < 1 - v := sub_pos.mpr hv.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpow : (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) ≤ (δr ^ 2) ^ (-(ν + 1)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδr_pos)
          (by linarith [mul_pos hc₂_pos h1v]) (by linarith)
      calc (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1))
          ≤ (1 - v) ^ (ν - 1) * (δr ^ 2) ^ (-(ν + 1)) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg h1v.le _)
        _ = (δr ^ 2) ^ (-(ν + 1)) * (1 - v) ^ (ν - 1) := by ring
  have hpt_v : ∀ v ∈ Ioo (0 : ℝ) 1,
      ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v ≤
        (δr * K) * ((1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1))) := by
    intro v hv
    have hpt := binintIntegrand_v_le_pointwise_pos hν hx hy hr hu hu_gt hv
    rw [← hS_def, ← hδr_def, ← hc₂_def] at hpt
    refine hpt.trans_eq ?_
    rw [hK_def]; ring
  have hpos_part : ∫ v in Ioo (0 : ℝ) 1,
        ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v ≤
      (K * (1 / ν + c₂ ^ (-(ν + 1)))) * δr⁻¹ := by
    have hstep1 : ∫ v in Ioo (0 : ℝ) 1,
          ultrasphericalDensity (ν - 1 / 2) v * binintIntegrand ν r x y u v ≤
        (δr * K) * ∫ v in Ioo (0 : ℝ) 1,
          (1 - v) ^ (ν - 1) * (δr ^ 2 + c₂ * (1 - v)) ^ (-(ν + 1)) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_full.mono_set (Set.Ioo_subset_Ioo_left (by norm_num)))
        (hGv_int.const_mul (δr * K)) measurableSet_Ioo hpt_v
    have h_int_v := integral_rpow_one_sub_mul_add_rpow_Ioo_zero_one_le hν hδr_pos hδr_lt1 hc₂_pos
    have hδr_inv : δr ^ (-2 : ℝ) * δr = δr⁻¹ := by
      nth_rw 2 [← Real.rpow_one δr]
      rw [← Real.rpow_add hδr_pos, show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]
    refine (hstep1.trans (mul_le_mul_of_nonneg_left h_int_v (by positivity))).trans_eq ?_
    calc (δr * K) * ((1 / ν + c₂ ^ (-(ν + 1))) * δr ^ (-2 : ℝ))
        = (K * (1 / ν + c₂ ^ (-(ν + 1)))) * (δr ^ (-2 : ℝ) * δr) := by ring
      _ = (K * (1 / ν + c₂ ^ (-(ν + 1)))) * δr⁻¹ := by rw [hδr_inv]
  have hδr_le_inv : δr ≤ δr⁻¹ :=
    hδr_lt1.le.trans ((one_le_inv₀ hδr_pos).mpr hδr_lt1.le)
  rw [← hsplit0, hCv_def]
  have hneg_bound : 2 * δr * c₂ ^ (-(ν + 1)) ≤ 2 * c₂ ^ (-(ν + 1)) * δr⁻¹ := by
    calc 2 * δr * c₂ ^ (-(ν + 1))
        = (2 * c₂ ^ (-(ν + 1))) * δr := by ring
      _ ≤ (2 * c₂ ^ (-(ν + 1))) * δr⁻¹ :=
          mul_le_mul_of_nonneg_left hδr_le_inv (by positivity)
  have hK_nn : 0 ≤ K := hK_pos.le
  have hc₂_nn : 0 ≤ c₂ := hc₂_pos.le
  have hδr_nn : 0 ≤ δr := hδr_pos.le
  have hpos_bound : K * (1 / ν + c₂ ^ (-(ν + 1))) * δr⁻¹ ≤
      2 * (K * (1 / ν + c₂ ^ (-(ν + 1)))) * δr⁻¹ := by
    have : 0 ≤ K * (1 / ν + c₂ ^ (-(ν + 1))) * δr⁻¹ := by positivity
    linarith
  linarith [show 2 * (K * (1 / ν + c₂ ^ (-(ν + 1))) + c₂ ^ (-(ν + 1))) * δr⁻¹ =
    2 * (K * (1 / ν + c₂ ^ (-(ν + 1)))) * δr⁻¹ + 2 * c₂ ^ (-(ν + 1)) * δr⁻¹ by ring]

private lemma integral_binintIntegrand_v_le_large {ν x y r u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu_gt : 1 / 2 < u) :
    ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2) ≤
      (4 * (2 * (Real.Gamma (ν - 1 / 2 + 1) /
        (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))) *
        max 1 ((2 : ℝ) ^ (ν - 1)) *
        (1 / ν + (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) +
        (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) /
        (1 - x ^ 2)) * (1 - u ^ 2)⁻¹ := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = 1 - x ^ 2 := ⟨_, rfl⟩
  have ha_pos : 0 < a := by rw [ha_def]; nlinarith [hx.1, hx.2]
  have hb_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  obtain ⟨c₂, hc₂_def⟩ : ∃ c₂, c₂ = Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2 := ⟨_, rfl⟩
  have hc₂_pos : 0 < c₂ := by rw [hc₂_def]; positivity
  obtain ⟨K, hK_def⟩ : ∃ K, K =
      2 * (Real.Gamma (ν - 1 / 2 + 1) /
        (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))) *
      max 1 ((2 : ℝ) ^ (ν - 1)) := ⟨_, rfl⟩
  have hK_pos : 0 < K := by
    rw [hK_def]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ν - 1 / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ν - 1 / 2 + 1 / 2)
    have := Real.sqrt_pos.mpr Real.pi_pos
    have hmax_pos : 0 < max 1 ((2 : ℝ) ^ (ν - 1)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  obtain ⟨C_v, hCv_def⟩ : ∃ C_v, C_v =
      K * (1 / ν + c₂ ^ (-(ν + 1))) + c₂ ^ (-(ν + 1)) := ⟨_, rfl⟩
  have hCv_pos : 0 < C_v := by rw [hCv_def]; positivity
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := by rw [hS_def]; exact Real.sq_sqrt hq.1.le
  obtain ⟨δr, hδr_def⟩ : ∃ δr, δr = 1 - r * S := ⟨_, rfl⟩
  have hsum_both : ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2) ≤
      2 * C_v * δr⁻¹ := by
    have h0 := integral_binintIntegrand_v_le_inv_delta hν hx hy hr hu hu_gt
    rw [← hc₂_def, ← hK_def, ← hCv_def, ← hS_def, ← hδr_def] at h0
    exact h0
  rw [← hc₂_def, ← ha_def, ← hK_def, ← hCv_def]
  have h1S2 : 1 - S ^ 2 = a * (1 - u ^ 2) := by
    rw [hS2, feldheimQuad_eq, ha_def]; ring
  have hδ_lb : (a / 2) * (1 - u ^ 2) ≤ δr := by
    have h1S : (1 - S) * (1 + S) = a * (1 - u ^ 2) := by
      linarith [show (1 - S) * (1 + S) = 1 - S ^ 2 by ring, h1S2]
    have h1pS : 1 + S ≤ 2 := by linarith [hS.2]
    have hδ_le : 1 - S ≤ δr := by rw [hδr_def]; nlinarith [hr.2, hS.1]
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    nlinarith [sub_pos.mpr hS.2]
  have hu_sq : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  have hδ_pos : 0 < (a / 2) * (1 - u ^ 2) := mul_pos (half_pos ha_pos) (sub_pos.mpr hu_sq)
  calc ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2)
      ≤ 2 * C_v * δr⁻¹ := hsum_both
    _ ≤ 2 * C_v * ((a / 2) * (1 - u ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hδ_pos hδ_lb) (by positivity)
    _ = (4 * C_v / a) * (1 - u ^ 2)⁻¹ := by
        rw [mul_inv, inv_div]
        ring

private lemma integral_binintIntegrand_v_le_dom {ν x y r u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2)‖ ≤
      (max (2 / (1 - Real.sqrt (1 - (3 / 4) * (1 - x ^ 2))) ^ (2 * (ν + 1)))
        (4 * (2 * (Real.Gamma (ν - 1 / 2 + 1) /
          (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))) *
          max 1 ((2 : ℝ) ^ (ν - 1)) *
          (1 / ν + (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) +
          (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) /
          (1 - x ^ 2))) * (1 - u ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_binintIntegrand_v_nonneg hx hy hr hu)]
  obtain ⟨C_half, hCh_def⟩ : ∃ C_half, C_half =
      2 / (1 - Real.sqrt (1 - (3 / 4) * (1 - x ^ 2))) ^ (2 * (ν + 1)) := ⟨_, rfl⟩
  obtain ⟨C_v, hCv_def⟩ : ∃ C_v, C_v =
      2 * (Real.Gamma (ν - 1 / 2 + 1) /
        (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))) *
        max 1 ((2 : ℝ) ^ (ν - 1)) *
        (1 / ν + (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) +
        (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1)) := ⟨_, rfl⟩
  rw [← hCh_def, ← hCv_def]
  have hCh_nn : 0 ≤ C_half := by
    rw [hCh_def]
    refine div_nonneg zero_le_two (Real.rpow_nonneg (sub_nonneg.mpr ?_) _)
    calc Real.sqrt (1 - (3 / 4) * (1 - x ^ 2)) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      _ = 1 := Real.sqrt_one
  have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  by_cases hu_half : u ≤ 1 / 2
  · have h1 : ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2) ≤ C_half := by
      rw [hCh_def]; exact integral_binintIntegrand_v_le_half hν hx hy hr hu hu_half
    have h1u_inv : 1 ≤ (1 - u ^ 2)⁻¹ :=
      (one_le_inv₀ h1u_pos).mpr (by nlinarith [sq_nonneg u])
    calc ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2)
        ≤ C_half := h1
      _ ≤ max C_half (4 * C_v / (1 - x ^ 2)) := le_max_left _ _
      _ ≤ max C_half (4 * C_v / (1 - x ^ 2)) * (1 - u ^ 2)⁻¹ :=
          le_mul_of_one_le_right (hCh_nn.trans (le_max_left _ _)) h1u_inv
  · push Not at hu_half
    have h2 : ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2) ≤
        (4 * C_v / (1 - x ^ 2)) * (1 - u ^ 2)⁻¹ := by
      rw [hCv_def]; exact integral_binintIntegrand_v_le_large hν hx hy hr hu hu_half
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr h1u_pos.le))

private lemma tendsto_integral_binintIntegrand_v_nhdsLT {ν x y u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun r : ℝ ↦ ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))) := by
  have hμv : -1 / 2 < ν - 1 / 2 := by linarith
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμv
  have hae_v := ae_mem_Icc_ultrasphericalMeasure_half ν
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  obtain ⟨S, hS_def⟩ : ∃ S, S = Real.sqrt (feldheimQuad x u) := ⟨_, rfl⟩
  have hS : S ∈ Ioo (0 : ℝ) 1 := hS_def ▸ sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := by rw [hS_def]; exact Real.sq_sqrt hq.1.le
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = 1 - S := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact sub_pos.mpr hS.2
  have hmeas_v : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (fun v ↦ binintIntegrand ν r x y u v)
      (ultrasphericalMeasure (ν - 1 / 2)) :=
    Eventually.of_forall fun r ↦
      ((measurable_binintIntegrand ν r x).comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_id)).aestronglyMeasurable
  have hbd_v : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2),
      ‖binintIntegrand ν r x y u v‖ ≤ 2 / (δ ^ 2) ^ (ν + 1) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    filter_upwards [hae_v] with v hv
    have hrs_lt1 : r * S < 1 := by nlinarith [hr.1, hr.2, hS.1, hS.2]
    have hrs_nn : 0 ≤ r * S := mul_nonneg (by linarith [hr.1]) hS.1.le
    have hden_lb : δ ^ 2 ≤ binintDenom r x y u v := by
      have h1rS : δ ≤ 1 - r * S := by rw [hδ_def]; nlinarith [hr.2, hS.1]
      have hsq : δ ^ 2 ≤ (1 - r * S) ^ 2 := by nlinarith
      rw [hS_def] at hsq
      exact hsq.trans (binintDenom_ge_one_sub_mul_sq hx hy hr hu hv)
    have hnum_nn : 0 ≤ 1 - r ^ 2 * feldheimQuad x u := by
      rw [← hS2, show r ^ 2 * S ^ 2 = (r * S) ^ 2 by ring]
      nlinarith [hrs_lt1, hrs_nn]
    rw [Real.norm_eq_abs, binintIntegrand_def,
      abs_of_nonneg (div_nonneg hnum_nn
        (Real.rpow_nonneg (lt_of_lt_of_le (sq_pos_of_pos hδ_pos) hden_lb).le _))]
    refine div_le_div₀ (by positivity) (by nlinarith [hr.1, hq.1])
      (Real.rpow_pos_of_pos (sq_pos_of_pos hδ_pos) _)
      (Real.rpow_le_rpow (sq_nonneg _) hden_lb (by linarith))
  have hlim_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2),
      Tendsto (fun r : ℝ ↦ binintIntegrand ν r x y u v)
        (𝓝[<] (1 : ℝ)) (𝓝 (binintIntegrand ν 1 x y u v)) := by
    filter_upwards [hae_v] with v hv
    obtain ⟨w, hw_def⟩ : ∃ w, w =
        (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S := ⟨_, rfl⟩
    have hw := binint_w_mem_Icc_loc (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hu hv
    rw [← hS_def, ← hw_def] at hw
    have hden1_eq := binintDenom_eq_quadratic 1 x y u v S w hS.1.ne' hS2 hw_def
    have hden1 : 0 < binintDenom 1 x y u v := by
      rw [hden1_eq, one_mul, ← hδ_def]
      linarith [sq_pos_of_pos hδ_pos, mul_nonneg (mul_nonneg zero_le_two hS.1.le)
        (sub_nonneg.mpr hw.2)]
    have hcont : ContinuousAt (fun r : ℝ ↦ binintIntegrand ν r x y u v) 1 := by
      simp_rw [binintIntegrand_def, binintDenom_def]
      refine ContinuousAt.div (by fun_prop) ?_ (Real.rpow_pos_of_pos hden1 _).ne'
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl hden1.ne')
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 / (δ ^ 2) ^ (ν + 1))
    hmeas_v hbd_v (integrable_const _) hlim_v

private lemma tendsto_integral_binintIntegrand_nhdsLT {ν lam x y : ℝ} (hν : 0 < ν)
    (hlam : ν + 1 < lam) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun r : ℝ ↦ ∫ u, ∫ v, binintIntegrand ν r x y u v
        ∂ultrasphericalMeasure (ν - 1 / 2) ∂sonineMeasure ν lam)
      (𝓝[<] (1 : ℝ)) (𝓝 (binghamDensity ν lam x y)) := by
  have : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hprob_s : IsProbabilityMeasure (sonineMeasure ν lam) :=
    isProbabilityMeasure_sonineMeasure (by linarith) (by linarith)
  have hae_u : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
  obtain ⟨C_dom, hCd_def⟩ : ∃ C_dom, C_dom =
      max (2 / (1 - Real.sqrt (1 - (3 / 4) * (1 - x ^ 2))) ^ (2 * (ν + 1)))
        (4 * (2 * (Real.Gamma (ν - 1 / 2 + 1) /
          (Real.sqrt Real.pi * Real.Gamma (ν - 1 / 2 + 1 / 2))) *
          max 1 ((2 : ℝ) ^ (ν - 1)) *
          (1 / ν + (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) +
          (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2) ^ (-(ν + 1))) /
          (1 - x ^ 2)) := ⟨_, rfl⟩
  have hdom_int : Integrable (fun u : ℝ ↦ C_dom * (1 - u ^ 2)⁻¹) (sonineMeasure ν lam) := by
    rw [sonineMeasure_def]
    have hsd : sonineDensity ν lam = fun u ↦
        (2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))) *
          u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1) :=
      funext fun u ↦ sonineDensity_def ν lam u
    have hmeas_sd : Measurable (sonineDensity ν lam) := by
      rw [hsd]
      exact (measurable_const.mul (measurable_id.pow_const _)).mul
        ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _)
    rw [integrable_withDensity_iff hmeas_sd.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h0 := integrableOn_rpow_mul_one_sub_sq_rpow_loc (q := 2 * ν) (b := lam - 1 - ν)
      (by linarith) (by linarith)
    obtain ⟨cs, hcs_def⟩ : ∃ cs, cs = C_dom * (2 * Real.Gamma (lam + 1 / 2) /
      (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))) := ⟨_, rfl⟩
    refine IntegrableOn.congr_fun (h0.const_mul cs) (fun u hu ↦ ?_) measurableSet_Ioo
    rw [ENNReal.toReal_ofReal (sonineDensity_nonneg (by linarith) (by linarith) hu),
      sonineDensity_def, hcs_def]
    have hpow : (1 - u ^ 2) ^ (lam - 1 - ν - 1) = (1 - u ^ 2) ^ (lam - ν - 1) * (1 - u ^ 2)⁻¹ := by
      rw [show lam - 1 - ν - 1 = (lam - ν - 1) + (-1 : ℝ) by ring,
        Real.rpow_add (by nlinarith [hu.1, hu.2]), Real.rpow_neg_one]
    rw [hpow]; ring
  have hmeas_r : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEStronglyMeasurable
      (fun u ↦ ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
      (sonineMeasure ν lam) :=
    Eventually.of_forall fun r ↦ by
      have hm : StronglyMeasurable
          (Function.uncurry fun (q : ℝ × ℝ) (v : ℝ) ↦ binintIntegrand ν r x q.2 q.1 v) :=
        (measurable_binintIntegrand ν r x).stronglyMeasurable
      exact (hm.integral_prod_right.measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hbd_r : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ u ∂sonineMeasure ν lam,
      ‖∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2)‖ ≤
        C_dom * (1 - u ^ 2)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    filter_upwards [hae_u] with u hu
    rw [hCd_def]
    exact integral_binintIntegrand_v_le_dom hν hx hy hr hu
  have hlim_u : ∀ᵐ u ∂sonineMeasure ν lam,
      Tendsto (fun r : ℝ ↦ ∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
        (𝓝[<] (1 : ℝ))
        (𝓝 (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))) := by
    filter_upwards [hae_u] with u hu
    exact tendsto_integral_binintIntegrand_v_nhdsLT hν hx hy hu
  rw [binghamDensity_def]
  exact tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ ↦ C_dom * (1 - u ^ 2)⁻¹) hmeas_r hbd_r hdom_int hlim_u

/-- **Boundary $r = 1$ Askey–Fitch series identity (`HasSum` form)** (Theorem 3.1,
Eq. (2.4)): for $0 < \nu$, $\nu + 1 < \lambda$, and $x, y \in (-1, 1)$,
$$\sum_{n=0}^\infty \omega_n^\nu W_n^\lambda(x) W_n^\nu(y) = m_\nu^\lambda(x; y).$$ -/
theorem hasSum_askeyFitch_series_r_one {ν lam x y : ℝ} (hν : 0 < ν) (hlam : ν + 1 < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ultrasphericalWeight ν n * (1 : ℝ) ^ n *
        (ultrasphericalW lam n).eval x * (ultrasphericalW ν n).eval y)
      (binghamDensity ν lam x y) := by
  have hsum1 := summable_askeyFitch_series_r_one hν hlam hx hy
  have haskey_def : ∀ r : ℝ, askeyFitchKernel ν lam r x y =
      ∑' n : ℕ, ultrasphericalWeight ν n * r ^ n *
        (ultrasphericalW lam n).eval x * (ultrasphericalW ν n).eval y := fun _ ↦ rfl
  have htsum_eq : askeyFitchKernel ν lam 1 x y = binghamDensity ν lam x y := by
    have ht_lhs : Tendsto (fun r : ℝ ↦ askeyFitchKernel ν lam r x y)
        (𝓝[<] (1 : ℝ)) (𝓝 (askeyFitchKernel ν lam 1 x y)) := by
      simp_rw [haskey_def]
      refine tendsto_tsum_of_dominated_convergence hsum1.abs (fun n ↦ ?_) ?_
      · have hcont : Continuous fun r : ℝ ↦ ultrasphericalWeight ν n * r ^ n *
            (ultrasphericalW lam n).eval x * (ultrasphericalW ν n).eval y :=
          (((continuous_const.mul (continuous_pow n)).mul continuous_const).mul continuous_const)
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr n
        rw [Real.norm_eq_abs, one_pow, mul_one, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_pow, abs_of_pos hr.1]
        have hrn : r ^ n ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
        have hnn : 0 ≤ |ultrasphericalWeight ν n| * |(ultrasphericalW lam n).eval x| *
            |(ultrasphericalW ν n).eval y| := by positivity
        calc |ultrasphericalWeight ν n| * r ^ n * |(ultrasphericalW lam n).eval x| *
              |(ultrasphericalW ν n).eval y|
            = (|ultrasphericalWeight ν n| * |(ultrasphericalW lam n).eval x| *
                |(ultrasphericalW ν n).eval y|) * r ^ n := by ring
          _ ≤ (|ultrasphericalWeight ν n| * |(ultrasphericalW lam n).eval x| *
                |(ultrasphericalW ν n).eval y|) * 1 :=
              mul_le_mul_of_nonneg_left hrn hnn
          _ = |ultrasphericalWeight ν n| * |(ultrasphericalW lam n).eval x| *
                |(ultrasphericalW ν n).eval y| := by ring
    have ht_rhs := tendsto_integral_binintIntegrand_nhdsLT hν hlam hx hy
    have hev_eq : (fun r : ℝ ↦ askeyFitchKernel ν lam r x y) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r : ℝ ↦ ∫ u, ∫ v, binintIntegrand ν r x y u v
          ∂ultrasphericalMeasure (ν - 1 / 2) ∂sonineMeasure ν lam := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r hr
      exact askeyFitch_series_eq_double_integral hν (by linarith) hr
        (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
    exact tendsto_nhds_unique (ht_lhs.congr' hev_eq) ht_rhs
  rw [← htsum_eq, haskey_def]
  exact hsum1.hasSum

/-- **Boundary $r = 1$ double-integral identity** (Theorem 3.1): for $0 < \nu$,
$\nu + 1 < \lambda$, and $x, y \in (-1, 1)$, `askeyFitchKernel ν lam 1 x y` equals the
$r = 1$ double integral `binghamDensity ν lam x y`. -/
theorem askeyFitch_series_eq_double_integral_r_one {ν lam x y : ℝ} (hν : 0 < ν)
    (hlam : ν + 1 < lam) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    askeyFitchKernel ν lam 1 x y =
      ∫ u, ∫ v, binintIntegrand ν 1 x y u v
        ∂ultrasphericalMeasure (ν - 1 / 2) ∂sonineMeasure ν lam :=
  (hasSum_askeyFitch_series_r_one hν hlam hx hy).tsum_eq

/-- Counterexample witness for the boundary $r = 1$ remark in Theorem 3.1: at the
boundary $x = y = 1$, even when $\nu + 1 < \lambda$ (here $\nu = 1, \lambda = 3$), the $n$-th
term of the $r = 1$ Askey–Fitch series is $\omega_n^1 = (n + 1)^2 \ge 1$, so the series is not
summable. -/
theorem askeyFitch_r_one_endpoint_not_summable_counterexample :
    ∃ (ν lam : ℝ), 0 < ν ∧ ν + 1 < lam ∧
      ¬ Summable (fun n : ℕ ↦ ultrasphericalWeight ν n * (1 : ℝ) ^ n *
        (ultrasphericalW lam n).eval 1 * (ultrasphericalW ν n).eval 1) := by
  refine ⟨1, 3, by norm_num, by norm_num, ?_⟩
  intro hsum
  have ht := hsum.tendsto_atTop_zero
  have hge : ∀ n : ℕ, 1 ≤ ultrasphericalWeight 1 n * (1 : ℝ) ^ n *
      (ultrasphericalW 3 n).eval 1 * (ultrasphericalW 1 n).eval 1 := fun n ↦ by
    rw [one_pow, mul_one, eval_one_ultrasphericalW (by norm_num : (-1 / 2 : ℝ) < 3),
      eval_one_ultrasphericalW (by norm_num : (-1 / 2 : ℝ) < 1), mul_one, mul_one,
      ultrasphericalWeight_def]
    have hG2 : Real.Gamma (2 * (1 : ℝ)) = 1 := by
      rw [show 2 * (1 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hGn2 : Real.Gamma ((n : ℝ) + 2 * 1) = (((n + 1).factorial : ℕ) : ℝ) := by
      rw [show (n : ℝ) + 2 * 1 = (((n + 1 : ℕ) : ℝ) + 1) by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    rw [hG2, hGn2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hw_eq : ((n : ℝ) + 1) / 1 * (((n : ℝ) + 1) * (n.factorial : ℝ) /
        ((n.factorial : ℝ) * 1)) = ((n : ℝ) + 1) ^ 2 := by
      field_simp [hnf]
    rw [hw_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hge)
  norm_num at hlim

end Papers.arxiv_2101_11809
