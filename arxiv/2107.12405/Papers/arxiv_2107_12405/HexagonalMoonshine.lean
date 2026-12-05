module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Caldararu, Yunfan He, Shengyuan Huang, "Moonshine at Landau-Ginzburg points",
arXiv:2107.12405v1, https://arxiv.org/abs/2107.12405 (DOI: https://doi.org/10.1090/proc/16667).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2107_12405.Foundations
public import Papers.arxiv_2107_12405.HypergeometricTransform
public import Papers.arxiv_2107_12405.ModularRays
public import Papers.arxiv_2107_12405.SquareMoonshine

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hexagonal-Point Moonshine Identity (`j = 0`) and Mirror-Symmetry Derivation

Unconditional Lean proof (under standard Lean axioms) of Conjecture 1(a) of
Caldararu–He–Huang (`arXiv:2107.12405v1`) around the hexagonal Landau–Ginzburg point
`τ_hex = e^{π i / 3}` (`j = 0`) and its `SL₂(ℤ)`-equivalent point `τ_hex^alt = 1/2 + i √3 / 6`,
together with Taylor-coefficient integrality and the Section 2 mirror-symmetry flat-coordinate
derivation:

1. **Real rational parameterization and ray inversion**: `jHexParam`, `jHexRay_hexY_ratio`,
   `hexagonal_moonshine_real`.
2. **Analytic continuation, complex-disc identities, and Hesse bridge**:
   `j_rescaledInvHex_neg_hHex_div_gHex_of_preconnected`, `hexagonal_moonshine_ball`,
   `hexagonal_moonshine_ball_alt`, `hexagonal_moonshine_hesseCurve`.
3. **Formal Taylor identity and integrality**: `hexagonal_moonshine_iteratedDeriv`,
   `hexagonal_moonshine_iteratedDeriv_int`.
4. **Section 2 mirror-symmetry flat-coordinate derivation**:
   `mirror_symmetry_hexagonal_derivation`, `mirror_symmetry_hexagonal_derivation_alt`.

## Main declarations

- `Papers.arxiv_2107_12405.jHexParam`,
  `Papers.arxiv_2107_12405.jHexRay_hexY_ratio`,
  `Papers.arxiv_2107_12405.hexagonal_moonshine_real`,
  `Papers.arxiv_2107_12405.j_rescaledInvHex_neg_hHex_div_gHex_of_preconnected`,
  `Papers.arxiv_2107_12405.hexagonal_moonshine_ball`,
  `Papers.arxiv_2107_12405.hexagonal_moonshine_ball_alt`,
  `Papers.arxiv_2107_12405.hexagonal_moonshine_hesseCurve`,
  `Papers.arxiv_2107_12405.hexagonal_moonshine_iteratedDeriv`,
  `Papers.arxiv_2107_12405.hexagonal_moonshine_iteratedDeriv_int`
- `Papers.arxiv_2107_12405.mirror_symmetry_hexagonal_derivation`,
  `Papers.arxiv_2107_12405.mirror_symmetry_hexagonal_derivation_alt`

## Source correspondence

- `main.tex` (`arXiv:2107.12405v1`):
  - Conjecture 1(a): `hexagonal_moonshine_ball`,
    `hexagonal_moonshine_ball_alt`, `hexagonal_moonshine_hesseCurve`,
    `hexagonal_moonshine_iteratedDeriv`.
  - Notes on integrality of Taylor coefficients (Section 1):
    `hexagonal_moonshine_iteratedDeriv_int`.
  - Section 2 mirror-symmetry derivation:
    `mirror_symmetry_hexagonal_derivation`, `mirror_symmetry_hexagonal_derivation_alt`.

## Formalization Notes

- At `tauHex = e^{π i / 3}`, the Taylor series of `j ∘ s⁻¹` matches `hesseJ t` with argument
  `-hHex t / gHex t`, while at the `SL₂(ℤ)`-equivalent point `tauHexAlt = 1/2 + (√3 / 6) i` it
  matches directly with `+hHex t / gHex t`.
-/

public noncomputable section

namespace Papers.arxiv_2107_12405

open Complex Filter Topology UpperHalfPlane
open scoped MatrixGroups

/-! ### 3. Hexagonal-Point Moonshine Identity (Conjecture 1(a)) -/

section HexagonalPoint

private lemma analyticAt_rpow_const_of_pos' {f : ℝ → ℝ} {x p : ℝ} (hf : AnalyticAt ℝ f x)
    (hfx : 0 < f x) : AnalyticAt ℝ (fun t ↦ (f t) ^ p) x := by
  have hexp : AnalyticAt ℝ (fun t ↦ Real.exp (Real.log (f t) * p)) x :=
    ((hf.log hfx).mul analyticAt_const).rexp'
  refine hexp.congr ?_
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hfx)] with t ht
  exact (Real.rpow_def_of_pos ht p).symm

private lemma ofReal_ordinaryHypergeometric' (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hp (r : ℝ) : Complex.ofReal ((_root_.ascPochhammer ℝ n).eval r) =
      (_root_.ascPochhammer ℂ n).eval (r : ℂ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [_root_.ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, ih]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, hp]

/-- Real rational parameterization `jHexParam u = -27 * u * ((8 + u) / (1 - u))^3` for the
hexagonal boundary ray on `u ∈ (0, 1)`. -/
def jHexParam (u : ℝ) : ℝ := -27 * u * ((8 + u) / (1 - u)) ^ 3

/-- Definitional unfolding of `jHexParam`. -/
theorem jHexParam_def (u : ℝ) : jHexParam u = -27 * u * ((8 + u) / (1 - u)) ^ 3 := by rfl

/-- Derivative formula for `jHexParam` on `(0, 1)`. -/
theorem hasDerivAt_jHexParam {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt jHexParam (-27 * (8 + u) ^ 2 * (8 + 20 * u - u ^ 2) / (1 - u) ^ 4) u := by
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have h8 : HasDerivAt (fun t : ℝ ↦ 8 + t) 1 u := by
    simpa using (hasDerivAt_id u).const_add (8 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have ht : HasDerivAt (fun t : ℝ ↦ -27 * t) (-27) u := by
    simpa using (hasDerivAt_id u).const_mul (-27 : ℝ)
  have hnum : HasDerivAt (fun t : ℝ ↦ -27 * t * (8 + t) ^ 3)
      (-27 * (8 + u) ^ 2 * (8 + 4 * u)) u := by
    have h83 : HasDerivAt (fun t : ℝ ↦ (8 + t) ^ 3) (3 * (8 + u) ^ 2) u :=
      (h8.pow 3).congr_deriv (by ring)
    exact (ht.mul h83).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 3) (-3 * (1 - u) ^ 2) u :=
    (h1.pow 3).congr_deriv (by ring)
  rw [show jHexParam = fun t : ℝ ↦ (-27 * t * (8 + t) ^ 3) / (1 - t) ^ 3 from
    funext fun t ↦ by rw [jHexParam_def, div_pow, ← mul_div_assoc]]
  refine (hnum.div hden (pow_ne_zero 3 h1u)).congr_deriv ?_; field_simp [h1u]; ring

/-- The derivative of `jHexParam` is strictly negative on `(0, 1)`. -/
theorem deriv_jHexParam_neg {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : deriv jHexParam u < 0 := by
  rw [(hasDerivAt_jHexParam hu).deriv]
  have h8u : 0 < 8 + u := by linarith [hu.1]
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hpoly : 0 < 8 + 20 * u - u ^ 2 := by nlinarith [hu.1, hu.2]
  exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos h1u 4)

/-- `jHexParam` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_jHexParam : StrictAntiOn jHexParam (Set.Ioo 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun _ hu ↦ (hasDerivAt_jHexParam hu).continuousAt.continuousWithinAt)
    (fun _ hu ↦ deriv_jHexParam_neg (by rwa [interior_Ioo] at hu))

/-- `jHexParam` is real-analytic on `(0, 1)`. -/
theorem analyticOnNhd_jHexParam : AnalyticOnNhd ℝ jHexParam (Set.Ioo 0 1) := fun u hu ↦ by
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  rw [show jHexParam = fun t : ℝ ↦ -27 * t * ((8 + t) / (1 - t)) ^ 3 from funext jHexParam_def]
  fun_prop (disch := exact h1u)

/-- Right-hand boundary limit `jHexParam u → 0` as `u → 0⁺`. -/
theorem tendsto_jHexParam_zero_right :
    Tendsto jHexParam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt jHexParam 0 := by
    rw [show jHexParam = fun t : ℝ ↦ -27 * t * ((8 + t) / (1 - t)) ^ 3 from funext jHexParam_def]
    fun_prop (disch := norm_num)
  have h0 : jHexParam 0 = 0 := by rw [jHexParam_def]; norm_num
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [h0] at ht

/-- Left-hand boundary limit `jHexParam u → -∞` as `u → 1⁻`. -/
theorem tendsto_jHexParam_one_left :
    Tendsto jHexParam (nhdsWithin 1 (Set.Iio 1)) atBot := by
  have hnum : Tendsto (fun u : ℝ ↦ 27 * u * (8 + u) ^ 3)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 19683) := by
    have hc : ContinuousAt (fun u : ℝ ↦ 27 * u * (8 + u) ^ 3) 1 := by fun_prop
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    rwa [show (27 : ℝ) * 1 * (8 + 1) ^ 3 = 19683 by norm_num] at ht
  have hden0 : Tendsto (fun u : ℝ ↦ (1 - u) ^ 3) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
      exact pow_pos (sub_pos.mpr hu) 3⟩
    have hc : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ 3) 1 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  have hpos : Tendsto (fun u : ℝ ↦ -jHexParam u) (nhdsWithin 1 (Set.Iio 1)) atTop := by
    refine (hnum.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hden0)).congr fun u ↦ ?_
    change 27 * u * (8 + u) ^ 3 * ((1 - u) ^ 3)⁻¹ = -jHexParam u
    rw [jHexParam_def, div_pow, div_eq_mul_inv]; ring
  exact Filter.tendsto_neg_atTop_iff.mp hpos

/-- Image identity `jHexParam '' (0, 1) = (-∞, 0)`. -/
theorem image_jHexParam_Ioo : jHexParam '' Set.Ioo 0 1 = Set.Iio 0 := by
  ext v; constructor
  · rintro ⟨u, hu, rfl⟩
    change jHexParam u < 0; rw [jHexParam_def]
    have hpos : 0 < ((8 + u) / (1 - u)) ^ 3 :=
      pow_pos (div_pos (by linarith [hu.1]) (sub_pos.mpr hu.2)) 3
    nlinarith [hu.1]
  · intro hv
    obtain ⟨a, ha_gt, ha_mem⟩ :=
      ((tendsto_jHexParam_zero_right.eventually (Ioi_mem_nhds hv)).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    obtain ⟨b, hb_lt, hb_mem⟩ :=
      ((tendsto_jHexParam_one_left.eventually (eventually_lt_atBot v)).and
        (Ioo_mem_nhdsLT (a := a) ha_mem.2)).exists
    have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun _ hx ↦
      ⟨lt_of_lt_of_le ha_mem.1 hx.1, lt_of_le_of_lt hx.2 hb_mem.2⟩
    obtain ⟨u, hu_mem, huv⟩ := intermediate_value_Icc' hb_mem.1.le
      (fun _ hx ↦ (hasDerivAt_jHexParam (hsub hx)).continuousAt.continuousWithinAt)
      ⟨hb_lt.le, ha_gt.le⟩
    exact ⟨u, hsub hu_mem, huv⟩

private def uHexOfY (y : ℝ) : ℝ :=
  if hy : Real.sqrt 3 / 2 < y then
    Classical.choose ((image_jHexParam_Ioo.symm ▸ (jHexRay_neg hy : jHexRay y ∈ Set.Iio 0)
      : jHexRay y ∈ jHexParam '' Set.Ioo 0 1))
  else 0

private lemma uHexOfY_spec {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    uHexOfY y ∈ Set.Ioo (0 : ℝ) 1 ∧ jHexParam (uHexOfY y) = jHexRay y := by
  have h := Classical.choose_spec
    (image_jHexParam_Ioo.symm ▸ (jHexRay_neg hy : jHexRay y ∈ Set.Iio 0)
      : jHexRay y ∈ jHexParam '' Set.Ioo 0 1)
  simpa [uHexOfY, hy] using h

private lemma analyticAt_uHexOfY {y : ℝ} (hy : Real.sqrt 3 / 2 < y) : AnalyticAt ℝ uHexOfY y :=
  inv_of_injOn_analytic isOpen_Ioi isOpen_Ioo hy
    (fun _ ht ↦ (uHexOfY_spec ht).1) (fun _ ht ↦ (uHexOfY_spec ht).2)
    strictAntiOn_jHexParam.injOn (analyticOnNhd_jHexParam _ (uHexOfY_spec hy).1)
    (deriv_jHexParam_neg (uHexOfY_spec hy).1).ne (analyticOnNhd_jHexRay y hy)

private lemma tendsto_uHexOfY_right :
    Tendsto uHexOfY (nhdsWithin (Real.sqrt 3 / 2) (Set.Ioi (Real.sqrt 3 / 2)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    eventually_nhdsWithin_of_forall fun _ hy_hex ↦ (uHexOfY_spec hy_hex).1.1⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hδ_lt : jHexParam δ < 0 := by
    have : jHexParam δ ∈ Set.Iio 0 := image_jHexParam_Ioo ▸ ⟨δ, hδ_mem, rfl⟩; exact this
  filter_upwards [tendsto_jHexRay_sqrt_three_div_two.eventually (Ioi_mem_nhds hδ_lt),
    self_mem_nhdsWithin] with y hy_gt (hy_hex : Real.sqrt 3 / 2 < y)
  obtain ⟨hu_mem, hu_eq⟩ := uHexOfY_spec hy_hex
  have hu_lt : uHexOfY y < δ := by
    by_contra! hle
    have := strictAntiOn_jHexParam.antitoneOn hδ_mem hu_mem hle; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hu_mem.1]
  exact lt_of_lt_of_le hu_lt (le_trans (min_le_left _ _) (by linarith))

private lemma eventually_uHexOfY_gt_half : ∀ᶠ y in atTop, (1 / 2 : ℝ) < uHexOfY y := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  filter_upwards [tendsto_jHexRay_atTop.eventually (eventually_lt_atBot (jHexParam (1 / 2))),
    eventually_gt_atTop (Real.sqrt 3 / 2)] with y hy_lt hy_hex
  obtain ⟨hu_mem, hu_eq⟩ := uHexOfY_spec hy_hex
  by_contra! hle; have := strictAntiOn_jHexParam.antitoneOn hu_mem h12 hle; linarith

private lemma E₄HexRay_eq_hexYPlus_all {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    E₄HexRay y = ((8 + uHexOfY y) / 9) * (uHexOfY y) ^ ((1 : ℝ) / 3) *
      hexYPlus (uHexOfY y) ^ 4 := by
  obtain ⟨Y₀, _, hY₀⟩ := exists_gt_E₄HexRay_eq_ordinaryHypergeometric
  let RHS : ℝ → ℝ := fun t ↦
    ((8 + uHexOfY t) / 9) * (uHexOfY t) ^ ((1 : ℝ) / 3) * hexYPlus (uHexOfY t) ^ 4
  have hRHS_an : AnalyticOnNhd ℝ RHS (Set.Ioi (Real.sqrt 3 / 2)) := fun t ht ↦ by
    have hu := (uHexOfY_spec ht).1; have hu_an := analyticAt_uHexOfY ht
    have h1 : AnalyticAt ℝ (fun s ↦ (8 + uHexOfY s) / 9) t :=
      (analyticAt_const.add hu_an).div analyticAt_const (by norm_num)
    have h2 : AnalyticAt ℝ (fun s ↦ (uHexOfY s) ^ ((1 : ℝ) / 3)) t :=
      analyticAt_rpow_const_of_pos' hu_an hu.1
    have h3 : AnalyticAt ℝ (fun s ↦ hexYPlus (uHexOfY s)) t := by
      have harg : |1 - uHexOfY t| < 1 := by rw [abs_of_pos (sub_pos.mpr hu.2)]; linarith [hu.1]
      rw [show (fun s ↦ hexYPlus (uHexOfY s)) =
          fun s ↦ ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) 1 (1 - uHexOfY s) from
        funext fun s ↦ hexYPlus_def _]
      exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 3 : ℝ) (1 / 3) 1 _
        (by simpa [Metric.mem_ball, Real.dist_eq] using harg)).comp
        (f := fun s ↦ 1 - uHexOfY s) (analyticAt_const.sub hu_an)
    exact (h1.mul h2).mul (h3.pow 4)
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp
    (eventually_uHexOfY_gt_half.and (eventually_gt_atTop (max Y₀ (Real.sqrt 3 / 2))))
  have hY₁_mem : Y₁ + 1 ∈ Set.Ioi (Real.sqrt 3 / 2) :=
    lt_of_le_of_lt (le_max_right _ _) (hY₁ (Y₁ + 1) (by linarith)).2
  have hev : E₄HexRay =ᶠ[𝓝 (Y₁ + 1)] RHS := by
    filter_upwards [isOpen_Ioi.mem_nhds (show Y₁ < Y₁ + 1 by linarith)] with t ht
    obtain ⟨hu_half, ht_gt⟩ := hY₁ t ht.le
    have ht_hex : Real.sqrt 3 / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht_gt
    have ht_Y0 : Y₀ < t := lt_of_le_of_lt (le_max_left _ _) ht_gt
    obtain ⟨hu_mem, hjeq⟩ := uHexOfY_spec ht_hex
    have harg : 1728 / jHexRay t =
        -64 * (1 - uHexOfY t) ^ 3 / (uHexOfY t * (8 + uHexOfY t) ^ 3) := by
      rw [← hjeq, jHexParam_def]
      field_simp [hu_mem.1.ne', (by linarith [hu_mem.1] : 8 + uHexOfY t ≠ 0),
        (sub_pos.mpr hu_mem.2).ne']; ring
    rw [(hY₀ t ht_Y0).2, harg, ordinaryHypergeometric_fricke_hex hu_half hu_mem.2, mul_pow, mul_pow,
      ← hexYPlus_def]
    have hp1 : (((8 + uHexOfY t) / 9) ^ ((1 : ℝ) / 4)) ^ 4 = (8 + uHexOfY t) / 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hu_mem.1])]; norm_num
    have hp2 : ((uHexOfY t) ^ ((1 : ℝ) / 12)) ^ 4 = (uHexOfY t) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_mem.1.le]; norm_num
    rw [hp1, hp2]
  exact analyticOnNhd_E₄HexRay.eqOn_of_preconnected_of_eventuallyEq hRHS_an
    (convex_Ioi (Real.sqrt 3 / 2)).isPreconnected hY₁_mem hev hy

private lemma hasDerivAt_uHexOfY {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    HasDerivAt uHexOfY
      ((2 * Real.pi / 3) * (uHexOfY y) ^ ((2 : ℝ) / 3) * (1 - uHexOfY y) *
        hexYPlus (uHexOfY y) ^ 2) y := by
  obtain ⟨hu, hjeq⟩ := uHexOfY_spec hy; set u : ℝ := uHexOfY y
  have hy0 : 0 < y := by linarith [Real.sqrt_nonneg 3]
  have hu0 : 0 < u := hu.1; have h8u : 0 < 8 + u := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hpoly : 0 < 8 + 20 * u - u ^ 2 := by nlinarith [hu.2]
  have hYp : 0 < hexYPlus u := hexYPlus_pos hu
  have hur1 : 0 < u ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hu0 _
  have hE4_pos : 0 < E₄HexRay y := by simpa [E₄HexRay_of_pos hy0] using E₄_hexRay_re_pos hy
  have hE6_pos : 0 < E₆HexRay y := by simpa [E₆HexRay_of_pos hy0] using E₆_hexRay_re_pos hy
  have harg : 1728 / jHexRay y = hexFrickeArg u := by
    rw [← hjeq, jHexParam_def, hexFrickeArg_def]; field_simp [hu0.ne', h8u.ne', h1u.ne']; ring
  have hE4_eq : E₄HexRay y = ((8 + u) / 9) * u ^ ((1 : ℝ) / 3) * hexYPlus u ^ 4 :=
    E₄HexRay_eq_hexYPlus_all hy
  have hpow3 : (u ^ ((1 : ℝ) / 3)) ^ 3 = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have hpow12 : u ^ ((1 : ℝ) / 3) * u ^ ((2 : ℝ) / 3) = u := by
    rw [← Real.rpow_add hu0]; norm_num
  have hratio_sq : (E₆HexRay y / E₄HexRay y) ^ 2 =
      ((8 + 20 * u - u ^ 2) / (3 * (8 + u) * u ^ ((1 : ℝ) / 3)) * hexYPlus u ^ 2) ^ 2 := by
    have hrel := E₆HexRay_sq_div_E₄HexRay_cube hy
    rw [harg, one_sub_hexFrickeArg hu0.ne' h8u.ne'] at hrel
    have h64 :
        E₆HexRay y ^ 2 / E₄HexRay y ^ 2 = E₄HexRay y * (E₆HexRay y ^ 2 / E₄HexRay y ^ 3) := by
      field_simp [hE4_pos.ne']
    rw [div_pow, h64, hrel, hE4_eq]
    have h_lhs : ((8 + u) / 9 * u ^ ((1 : ℝ) / 3) * hexYPlus u ^ 4) *
        ((8 + 20 * u - u ^ 2) ^ 2 / (u * (8 + u) ^ 3)) =
        (u ^ ((1 : ℝ) / 3)) * ((8 + 20 * u - u ^ 2) ^ 2 * hexYPlus u ^ 4 /
          (9 * u * (8 + u) ^ 2)) := by field_simp [hu0.ne', h8u.ne']
    have h_rhs : ((8 + 20 * u - u ^ 2) / (3 * (8 + u) * u ^ ((1 : ℝ) / 3)) * hexYPlus u ^ 2) ^ 2 =
        (u ^ ((1 : ℝ) / 3)) * ((8 + 20 * u - u ^ 2) ^ 2 * hexYPlus u ^ 4 /
          (9 * (u ^ ((1 : ℝ) / 3)) ^ 3 * (8 + u) ^ 2)) := by
      field_simp [hur1.ne', h8u.ne']; ring
    rw [h_lhs, h_rhs, hpow3]
  have hratio : E₆HexRay y / E₄HexRay y =
      (8 + 20 * u - u ^ 2) / (3 * (8 + u) * u ^ ((1 : ℝ) / 3)) * hexYPlus u ^ 2 :=
    (sq_eq_sq₀ (div_pos hE6_pos hE4_pos).le (by positivity)).mp hratio_sq
  have hcomp_ev : (fun t ↦ jHexParam (uHexOfY t)) =ᶠ[𝓝 y] jHexRay := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht using (uHexOfY_spec ht).2
  refine (hasDerivAt_of_comp_eq hcomp_ev (analyticAt_uHexOfY hy) (hasDerivAt_jHexParam hu)
    (by have := deriv_jHexParam_neg hu; rw [(hasDerivAt_jHexParam hu).deriv] at this; exact this.ne)
    (hasDerivAt_jHexRay hy)).congr_deriv ?_
  rw [hratio, ← hjeq, jHexParam_def]
  have hsub : 2 * Real.pi * ((8 + 20 * u - u ^ 2) / (3 * (8 + u) * u ^ ((1 : ℝ) / 3)) *
      hexYPlus u ^ 2) * (-27 * u * ((8 + u) / (1 - u)) ^ 3) /
      (-27 * (8 + u) ^ 2 * (8 + 20 * u - u ^ 2) / (1 - u) ^ 4) =
      (2 * Real.pi / 3) * (u / u ^ ((1 : ℝ) / 3)) * (1 - u) * hexYPlus u ^ 2 := by
    field_simp [h8u.ne', hpoly.ne', h1u.ne', hur1.ne']
  have hdiv_u : u / u ^ ((1 : ℝ) / 3) = u ^ ((2 : ℝ) / 3) := by
    rw [div_eq_iff hur1.ne', mul_comm, hpow12]
  rw [hsub, hdiv_u]

private lemma hexY_ratio_uHexOfY {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    (Real.sqrt 3 / 2) * (hexYMinus (uHexOfY y) / hexYPlus (uHexOfY y)) = y := by
  let F : ℝ → ℝ := fun t ↦ (Real.sqrt 3 / 2) * (hexYMinus (uHexOfY t) / hexYPlus (uHexOfY t)) - t
  have hF_deriv : ∀ t ∈ Set.Ioi (Real.sqrt 3 / 2), HasDerivAt F 0 t := fun t ht ↦ by
    have hu := (uHexOfY_spec ht).1
    refine ((hasDerivAt_hexY_ratio hu).comp t (hasDerivAt_uHexOfY ht)
      |>.sub (hasDerivAt_id t)).congr_deriv ?_
    field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos hu.1 ((2 : ℝ) / 3)).ne',
      (sub_pos.mpr hu.2).ne', (hexYPlus_pos hu).ne']; ring
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (Real.sqrt 3 / 2)).isPreconnected
    (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hF_deriv t ht).deriv)
  have hlim : Tendsto F (nhdsWithin (Real.sqrt 3 / 2) (Set.Ioi (Real.sqrt 3 / 2))) (nhds 0) := by
    have h1 := tendsto_hexY_ratio_zero.comp tendsto_uHexOfY_right
    have h2 : Tendsto (fun t : ℝ ↦ t)
        (nhdsWithin (Real.sqrt 3 / 2) (Set.Ioi (Real.sqrt 3 / 2))) (nhds (Real.sqrt 3 / 2)) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using h1.sub h2
  have hC0 : C = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (hC t ht).symm)) hlim
  have hFy := hC y hy; rw [hC0] at hFy; exact sub_eq_zero.mp hFy

/-- **Hexagonal-ray inversion identity**: for every `u ∈ (0, 1)`,
`jHexRay ((√3 / 2) * (hexYMinus u / hexYPlus u)) = jHexParam u`. -/
theorem jHexRay_hexY_ratio {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    jHexRay ((Real.sqrt 3 / 2) * (hexYMinus u / hexYPlus u)) = jHexParam u := by
  have hv : jHexParam u < 0 := by
    have : jHexParam u ∈ Set.Iio 0 := image_jHexParam_Ioo ▸ ⟨u, hu, rfl⟩; exact this
  obtain ⟨a, ha_gt, ha_hex⟩ :=
    ((tendsto_jHexRay_sqrt_three_div_two.eventually (Ioi_mem_nhds hv)).and
      self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hba⟩ :=
    ((tendsto_jHexRay_atTop.eventually (eventually_lt_atBot (jHexParam u))).and
      (eventually_gt_atTop a)).exists
  have hsub : Set.Icc a b ⊆ Set.Ioi (Real.sqrt 3 / 2) := fun _ ht ↦ lt_of_lt_of_le ha_hex ht.1
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hba.le
    (fun _ ht ↦ (hasDerivAt_jHexRay (hsub ht)).continuousAt.continuousWithinAt)
    ⟨hb_lt.le, ha_gt.le⟩
  have hy_hex : Real.sqrt 3 / 2 < y := hsub hy_mem
  have hu_eq : uHexOfY y = u :=
    strictAntiOn_jHexParam.injOn (uHexOfY_spec hy_hex).1 hu ((uHexOfY_spec hy_hex).2.trans hy_eq)
  rw [← hu_eq, hexY_ratio_uHexOfY hy_hex, hu_eq, hy_eq]

/-- **Conjecture 1(a) on the real interval `(-1, 0)`**: for every `t ∈ (-1, 0)`,
`gHex t ≠ 0`, `‖hHex t / gHex t‖ < scaleHex`, and
`j(s_hex⁻¹(-(hHex t / gHex t))) = hesseJ t`. -/
theorem hexagonal_moonshine_real {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    gHex (t : ℂ) ≠ 0 ∧ ‖hHex (t : ℂ) / gHex (t : ℂ)‖ < scaleHex ∧
      ∀ hw : ‖-(hHex (t : ℂ) / gHex (t : ℂ))‖ < scaleHex,
        TauCeti.ModularForm.j (rescaledInvHex (-(hHex (t : ℂ) / gHex (t : ℂ))) hw) =
          hesseJ (t : ℂ) := by
  set u : ℝ := -t ^ 3
  have hnt_pos : 0 < -t := neg_pos.mpr ht.2
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [show u = (-t) ^ 3 by dsimp only [u]; ring]
    exact ⟨pow_pos hnt_pos 3, by nlinarith [ht.1, sq_nonneg (-t)]⟩
  have htn : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonpos ht.2.le]; linarith [ht.1]
  have hg_c : gHex (t : ℂ) = ((hexF1 u : ℝ) : ℂ) := by
    rw [gHex_eq_ordinaryHypergeometric htn, hexF1_def, ofReal_ordinaryHypergeometric']
    push_cast [u]; rfl
  have hu_rpow : u ^ ((1 : ℝ) / 3) = -t := by
    rw [show u = (-t) ^ (3 : ℕ) by dsimp only [u]; ring, ← Real.rpow_natCast,
      ← Real.rpow_mul hnt_pos.le]; norm_num
  have hh_c : hHex (t : ℂ) = ((-hexF2 u : ℝ) : ℂ) := by
    rw [hHex_eq_ordinaryHypergeometric htn, hexF2_def, hu_rpow, Complex.ofReal_neg,
      Complex.ofReal_mul, ofReal_ordinaryHypergeometric']
    push_cast [u]; ring
  have hF1 : 0 < hexF1 u := hexF1_pos hu; have hF2 : 0 < hexF2 u := hexF2_pos hu
  have hg_ne : gHex (t : ℂ) ≠ 0 := by rw [hg_c]; exact Complex.ofReal_ne_zero.mpr hF1.ne'
  set v : ℝ := hexF2 u / (hexF1 u * scaleHex)
  have hratio_c : (-(hHex (t : ℂ) / gHex (t : ℂ))) / (scaleHex : ℂ) = (v : ℂ) := by
    rw [hh_c, hg_c, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_div]
    congr 1; dsimp only [v]; ring
  have hconn_coeff : hexC2 / hexC1 = -(1 / scaleHex) := by
    rw [hexC2_div_hexC1, scaleHex_eq]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne',
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne']
  have hC2 : hexC2 = -(1 / scaleHex) * hexC1 := by
    rw [← hconn_coeff, div_mul_cancel₀ _ hexC1_pos.ne']
  have hYp_v : hexYPlus u = hexC1 * hexF1 u * (1 - v) := by
    rw [hexYPlus_eq_connection hu, hC2]; dsimp only [v]
    field_simp [hF1.ne', scaleHex_pos.ne']; ring
  have hYm_v : hexYMinus u = hexC1 * hexF1 u * (1 + v) := by
    rw [hexYMinus_def, hC2]; dsimp only [v]; field_simp [hF1.ne', scaleHex_pos.ne']; ring
  have hv_pos : 0 < v := div_pos hF2 (mul_pos hF1 scaleHex_pos)
  have h1v_pos : 0 < 1 - v := by
    have hYp_pos := hexYPlus_pos hu; rw [hYp_v] at hYp_pos
    exact (mul_pos_iff_of_pos_left (mul_pos hexC1_pos hF1)).mp hYp_pos
  have hv_abs : |v| < 1 := by rw [abs_of_pos hv_pos]; linarith
  have hnorm_lt : ‖hHex (t : ℂ) / gHex (t : ℂ)‖ < scaleHex := by
    have h1 : ‖(-(hHex (t : ℂ) / gHex (t : ℂ))) / (scaleHex : ℂ)‖ < 1 := by
      rw [hratio_c, Complex.norm_real, Real.norm_eq_abs]; exact hv_abs
    rwa [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le,
      div_lt_one scaleHex_pos] at h1
  refine ⟨hg_ne, hnorm_lt, fun hw ↦ ?_⟩
  have hquot : hexYMinus u / hexYPlus u = (1 + v) / (1 - v) := by
    rw [hYm_v, hYp_v]; field_simp [hexC1_pos.ne', hF1.ne', h1v_pos.ne']
  have hy_gt : Real.sqrt 3 / 2 < (Real.sqrt 3 / 2) * (hexYMinus u / hexYPlus u) := by
    have h1 : 1 < hexYMinus u / hexYPlus u :=
      (one_lt_div (hexYPlus_pos hu)).mpr (hexYMinus_gt_hexYPlus hu)
    have hsqrt : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    nlinarith
  have hy_pos : 0 < (Real.sqrt 3 / 2) * (hexYMinus u / hexYPlus u) := by
    linarith [Real.sqrt_nonneg 3]
  have hpt : rescaledInvHex (-(hHex (t : ℂ) / gHex (t : ℂ))) hw =
      hexRay ((Real.sqrt 3 / 2) * (hexYMinus u / hexYPlus u)) hy_pos := by
    apply UpperHalfPlane.ext; rw [coe_rescaledInvHex, hratio_c, coe_hexRay, hquot]
    simpa [coe_cayleyInv] using cayleyInv_tauHex_ofReal hv_abs
  have hj_eq : TauCeti.ModularForm.j
      (hexRay ((Real.sqrt 3 / 2) * (hexYMinus u / hexYPlus u)) hy_pos) =
      ((jHexParam u : ℝ) : ℂ) := by
    rw [← jHexRay_hexY_ratio hu, jHexRay_of_pos hy_pos]
    exact Complex.ext rfl (j_hexRay_im hy_gt)
  rw [hpt, hj_eq, jHexParam_def, hesseJ_def]; push_cast [u]; ring_nf

/-- **Analytic continuation of the hexagonal-point moonshine identity** on any open preconnected
subset `U ⊆ Metric.ball 0 1` containing `0` on which `gHex` does not vanish and
`‖hHex / gHex‖ < scaleHex`. -/
theorem j_rescaledInvHex_neg_hHex_div_gHex_of_preconnected {U : Set ℂ}
    (hU_open : IsOpen U) (hU_pre : IsPreconnected U) (hU_sub : U ⊆ Metric.ball (0 : ℂ) 1)
    (h0 : (0 : ℂ) ∈ U) (hg : ∀ t ∈ U, gHex t ≠ 0)
    (hnorm : ∀ t ∈ U, ‖hHex t / gHex t‖ < scaleHex) :
    ∀ t (ht : t ∈ U),
      TauCeti.ModularForm.j
        (rescaledInvHex (-(hHex t / gHex t)) (by simpa using hnorm t ht)) = hesseJ t := by
  let LHS : ℂ → ℂ := fun t ↦
    TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (cayleyInvComplex tauHex
      ((-(hHex t / gHex t)) / (scaleHex : ℂ))))
  have hLHS_an : AnalyticOnNhd ℂ LHS U := fun t ht ↦ by
    have htb := hU_sub ht
    have hq_an : AnalyticAt ℂ (fun u ↦ (-(hHex u / gHex u)) / (scaleHex : ℂ)) t :=
      ((analyticOnNhd_hHex t htb).div (analyticOnNhd_gHex t htb) (hg t ht)).neg.div
        analyticAt_const (Complex.ofReal_ne_zero.mpr scaleHex_pos.ne')
    have hlt1 : ‖(-(hHex t / gHex t)) / (scaleHex : ℂ)‖ < 1 := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le,
        div_lt_one scaleHex_pos]
      exact hnorm t ht
    have hne1 : (-(hHex t / gHex t)) / (scaleHex : ℂ) ≠ 1 := fun h ↦ by
      rw [h, norm_one] at hlt1; exact lt_irrefl 1 hlt1
    have hc_an : AnalyticAt ℂ
        (fun u ↦ cayleyInvComplex tauHex ((-(hHex u / gHex u)) / (scaleHex : ℂ))) t :=
      (analyticAt_cayleyInvComplex tauHex hne1).comp
        (f := fun u ↦ (-(hHex u / gHex u)) / (scaleHex : ℂ)) hq_an
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex TauCeti.ModularForm.j_mdifferentiable
      (im_cayleyInvComplex_pos tauHex hlt1)).comp
      (f := fun u ↦ cayleyInvComplex tauHex ((-(hHex u / gHex u)) / (scaleHex : ℂ))) hc_an
  have hRHS_an : AnalyticOnNhd ℂ hesseJ U := fun t ht ↦ by
    have htn : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hU_sub ht
    have ht3 : ‖t ^ 3‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg t, sq_nonneg ‖t‖]
    have hden : 1 + t ^ 3 ≠ 0 := fun h ↦ by
      have h1 : t ^ 3 = -1 := by linear_combination h
      rw [h1, norm_neg, norm_one] at ht3; exact lt_irrefl 1 ht3
    rw [show hesseJ = fun u : ℂ ↦ 27 * u ^ 3 * ((8 - u ^ 3) / (1 + u ^ 3)) ^ 3 from
      funext hesseJ_def]
    fun_prop (disch := exact hden)
  obtain ⟨r, hr_pos, _⟩ := Metric.isOpen_iff.mp hU_open 0 h0
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), LHS z = hesseJ z := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨V, hV_open, h0V, hVs⟩ := mem_nhdsWithin.mp hs
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    set t : ℝ := -(min (min (r / 2) (δ / 2)) (1 / 2))
    have ht_neg : t < 0 := by
      dsimp only [t]; linarith [show 0 < min (min (r / 2) (δ / 2)) (1 / 2) by positivity]
    have ht_gt : -1 < t := by
      dsimp only [t]; linarith [min_le_right (min (r / 2) (δ / 2)) (1 / 2)]
    have ht_δ : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonpos ht_neg.le]
      dsimp only [t]; rw [neg_neg]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
    refine ⟨(t : ℂ), hVs ⟨hδ_sub ht_δ, Complex.ofReal_ne_zero.mpr ht_neg.ne⟩, ?_⟩
    obtain ⟨_, hnt, hjt⟩ := hexagonal_moonshine_real ⟨ht_gt, ht_neg⟩
    have hnt' : ‖-(hHex (t : ℂ) / gHex (t : ℂ))‖ < scaleHex := by simpa using hnt
    have hlt1 : ‖(-(hHex (t : ℂ) / gHex (t : ℂ))) / (scaleHex : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le, div_lt_one scaleHex_pos]
      exact hnt'
    have hLHS_eq : LHS (t : ℂ) =
        TauCeti.ModularForm.j (rescaledInvHex (-(hHex (t : ℂ) / gHex (t : ℂ))) hnt') := by
      dsimp only [LHS]
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_cayleyInvComplex_pos tauHex hlt1)]
      congr 1; apply UpperHalfPlane.ext; simp [coe_rescaledInvHex]
    rw [hLHS_eq, hjt hnt']
  have heq : Set.EqOn LHS hesseJ U :=
    hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hU_pre h0 hfreq
  intro t ht
  have hlt1 : ‖(-(hHex t / gHex t)) / (scaleHex : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le,
      div_lt_one scaleHex_pos]
    exact hnorm t ht
  have hLHS_eq : LHS t =
      TauCeti.ModularForm.j
        (rescaledInvHex (-(hHex t / gHex t)) (by simpa using hnorm t ht)) := by
    dsimp only [LHS]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_cayleyInvComplex_pos tauHex hlt1)]
    congr 1; apply UpperHalfPlane.ext; simp [coe_rescaledInvHex]
  rw [← hLHS_eq, heq ht]

/-- On `Metric.ball 0 (1 / 2)`, `gHex t ≠ 0` and `‖hHex t / gHex t‖ < scaleHex`. -/
theorem gHex_ne_zero_and_norm_lt_scaleHex_of_norm_lt_half {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    gHex t ≠ 0 ∧ ‖hHex t / gHex t‖ < scaleHex := by
  have ht1 : ‖t‖ < 1 := lt_trans ht (by norm_num)
  have ht3 : ‖-t ^ 3‖ < 1 / 8 := by
    rw [norm_neg, norm_pow]; nlinarith [norm_nonneg t, sq_nonneg ‖t‖]
  have ht3_1 : ‖-t ^ 3‖ < 1 := lt_trans ht3 (by norm_num)
  have hg_sub : ‖gHex t - 1‖ ≤ 1 / 7 := by
    rw [gHex_eq_ordinaryHypergeometric ht1]
    have h1 := norm_ordinaryHypergeometric_sub_one_le (a := 1 / 3) (c := 2 / 3)
      (by norm_num) (by norm_num) (x := -t ^ 3) ht3_1
    have h2 : ‖-t ^ 3‖ / (1 - ‖-t ^ 3‖) ≤ 1 / 7 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    simpa using h1.trans h2
  have hg_ge : 6 / 7 ≤ ‖gHex t‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (gHex t); rw [norm_one, norm_sub_rev] at htri; linarith
  have hh_le : ‖hHex t‖ ≤ 4 / 7 := by
    rw [hHex_eq_ordinaryHypergeometric ht1, norm_mul]
    have h1 := norm_ordinaryHypergeometric_le (a := 2 / 3) (c := 4 / 3)
      (by norm_num) (by norm_num) (x := -t ^ 3) ht3_1
    have h2 : 1 / (1 - ‖-t ^ 3‖) ≤ 8 / 7 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : ‖ordinaryHypergeometric (2 / 3 : ℂ) (2 / 3) (4 / 3) (-t ^ 3)‖ ≤ 8 / 7 := by
      simpa using h1.trans h2
    nlinarith [norm_nonneg t]
  have hquot : ‖hHex t / gHex t‖ ≤ 2 / 3 := by rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  exact ⟨fun h ↦ by rw [h, norm_zero] at hg_ge; linarith,
    lt_of_le_of_lt hquot (by linarith [one_lt_scaleHex])⟩

/-- **Conjecture 1(a) on `Metric.ball 0 (1 / 2)` at `tauHex`**: for every `t : ℂ` with
`‖t‖ < 1 / 2`, `j(s_hex⁻¹(-(hHex t / gHex t))) = 27 t³ ((8 - t³) / (1 + t³))³`. -/
theorem hexagonal_moonshine_ball {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    TauCeti.ModularForm.j
      (rescaledInvHex (-(hHex t / gHex t))
        (by simpa using (gHex_ne_zero_and_norm_lt_scaleHex_of_norm_lt_half ht).2)) =
      27 * t ^ 3 * ((8 - t ^ 3) / (1 + t ^ 3)) ^ 3 := by
  have hpre := j_rescaledInvHex_neg_hHex_div_gHex_of_preconnected
    (U := Metric.ball (0 : ℂ) (1 / 2)) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (Metric.ball_subset_ball (by norm_num)) (Metric.mem_ball_self (by norm_num))
    (fun _ hu ↦ (gHex_ne_zero_and_norm_lt_scaleHex_of_norm_lt_half
      (by simpa [Metric.mem_ball, dist_zero_right] using hu)).1)
    (fun _ hu ↦ (gHex_ne_zero_and_norm_lt_scaleHex_of_norm_lt_half
      (by simpa [Metric.mem_ball, dist_zero_right] using hu)).2)
  have hres := hpre t (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  rw [hesseJ_def] at hres; exact hres

/-- **Conjecture 1(a) on `Metric.ball 0 (1 / 2)` at the `SL₂(ℤ)`-equivalent basepoint `tauHexAlt`**:
for every `t : ℂ` with `‖t‖ < 1 / 2`,
`j((s_hex^alt)⁻¹(hHex t / gHex t)) = 27 t³ ((8 - t³) / (1 + t³))³`. -/
theorem hexagonal_moonshine_ball_alt {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    TauCeti.ModularForm.j
      (rescaledInvHexAlt (hHex t / gHex t)
        (gHex_ne_zero_and_norm_lt_scaleHex_of_norm_lt_half ht).2) =
      27 * t ^ 3 * ((8 - t ^ 3) / (1 + t ^ 3)) ^ 3 := by
  rw [j_rescaledInvHexAlt_eq_j_rescaledInvHex_neg]; exact hexagonal_moonshine_ball ht

/-- Direct bridge to `HesseCurve.jInvariant (-t)` for all `t : ℂ` with `‖t‖ < 1 / 2`. -/
theorem hexagonal_moonshine_hesseCurve {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    TauCeti.ModularForm.j
      (rescaledInvHexAlt (hHex t / gHex t)
        (gHex_ne_zero_and_norm_lt_scaleHex_of_norm_lt_half ht).2) =
      HesseCurve.jInvariant (-t) := by
  have ht3 : ‖t ^ 3‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg t, sq_nonneg ‖t‖]
  have hden : 1 + t ^ 3 ≠ 0 := fun h ↦ by
    have h1 : t ^ 3 = -1 := by linear_combination h
    rw [h1, norm_neg, norm_one] at ht3; exact lt_irrefl 1 ht3
  rw [hesseCurve_jInvariant_neg hden, hesseJ_def]; exact hexagonal_moonshine_ball_alt ht

/-- **Formal Taylor-coefficient identity for Conjecture 1(a)**: for every `n : ℕ`, the `n`-th
derivative at `0` of `t ↦ j((s_hex^alt)⁻¹(hHex t / gHex t))` equals `iteratedDeriv n hesseJ 0`. -/
theorem hexagonal_moonshine_iteratedDeriv (n : ℕ) :
    iteratedDeriv n (fun t : ℂ ↦
      TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (cayleyInvComplex tauHexAlt
        ((hHex t / gHex t) / (scaleHex : ℂ))))) 0 =
      iteratedDeriv n hesseJ 0 := by
  have hev : (fun t : ℂ ↦
      TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (cayleyInvComplex tauHexAlt
        ((hHex t / gHex t) / (scaleHex : ℂ))))) =ᶠ[𝓝 (0 : ℂ)] hesseJ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have htn : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hn := (gHex_ne_zero_and_norm_lt_scaleHex_of_norm_lt_half htn).2
    have hlt1 : ‖(hHex t / gHex t) / (scaleHex : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le, div_lt_one scaleHex_pos]
      exact hn
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_cayleyInvComplex_pos tauHexAlt hlt1)]
    have hpt : (⟨cayleyInvComplex tauHexAlt ((hHex t / gHex t) / (scaleHex : ℂ)),
        im_cayleyInvComplex_pos tauHexAlt hlt1⟩ : ℍ) = rescaledInvHexAlt (hHex t / gHex t) hn := by
      apply UpperHalfPlane.ext; simp [coe_rescaledInvHexAlt]
    rw [hpt, hexagonal_moonshine_ball_alt htn, hesseJ_def]
  exact hev.iteratedDeriv_eq n

/-- **Integrality of the hexagonal-point moonshine Taylor coefficients**: for every `n : ℕ`,
`iteratedDeriv n hesseJ 0 / n!` is an integer. -/
theorem hexagonal_moonshine_iteratedDeriv_int (n : ℕ) :
    ∃ m : ℤ, iteratedDeriv n hesseJ 0 / (n.factorial : ℂ) = (m : ℂ) := by
  have hr : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), ‖((-1 : ℤ) : ℂ) * z ^ 3‖ < 1 := fun z hz ↦ by
    have hzn : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [norm_mul, norm_pow]; norm_num; nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  obtain ⟨c8, hc8, hc8a⟩ := int_series_pow_monomial 0 8 (1 / 2)
  obtain ⟨cm1, hcm1, hcm1a⟩ := int_series_pow_monomial 3 (-1) (1 / 2)
  obtain ⟨cp1, hcp1, hcp1a⟩ := int_series_add hc8 hcm1 hc8a hcm1a
  obtain ⟨cp2, hcp2, hcp2a⟩ := int_series_mul hcp1 hcp1 hcp1a hcp1a
  obtain ⟨cp3, hcp3, hcp3a⟩ := int_series_mul hcp2 hcp1 hcp2a hcp1a
  obtain ⟨c27, hc27, hc27a⟩ := int_series_pow_monomial 3 27 (1 / 2)
  obtain ⟨cnum, hcnum, hcnuma⟩ := int_series_mul hc27 hcp3 hc27a hcp3a
  obtain ⟨cg1, hcg1, hcg1a⟩ := int_series_geom_pow 3 (by omega) (-1) hr
  obtain ⟨cg2, hcg2, hcg2a⟩ := int_series_mul hcg1 hcg1 hcg1a hcg1a
  obtain ⟨cg3, hcg3, hcg3a⟩ := int_series_mul hcg2 hcg1 hcg2a hcg1a
  obtain ⟨c, hc, _⟩ := int_series_mul hcnum hcg3 hcnuma hcg3a
  refine ⟨c n, iteratedDeriv_div_factorial_int_of_hasSum (by norm_num : (0 : ℝ) < 1 / 2) ?_ n⟩
  intro z hz
  have hval : ((27 : ℤ) : ℂ) * z ^ 3 *
      ((((8 : ℤ) : ℂ) * z ^ 0 + ((-1 : ℤ) : ℂ) * z ^ 3) *
        (((8 : ℤ) : ℂ) * z ^ 0 + ((-1 : ℤ) : ℂ) * z ^ 3) *
        (((8 : ℤ) : ℂ) * z ^ 0 + ((-1 : ℤ) : ℂ) * z ^ 3)) *
      ((1 - ((-1 : ℤ) : ℂ) * z ^ 3)⁻¹ * (1 - ((-1 : ℤ) : ℂ) * z ^ 3)⁻¹ *
        (1 - ((-1 : ℤ) : ℂ) * z ^ 3)⁻¹) = hesseJ z := by
    rw [hesseJ_def, div_pow, div_eq_mul_inv, ← inv_pow]
    have h1 : (1 - ((-1 : ℤ) : ℂ) * z ^ 3) = 1 + z ^ 3 := by push_cast; ring
    rw [h1]; push_cast; ring
  have hcz := hc z hz; rwa [hval] at hcz

end HexagonalPoint

/-! ### 4. Section 2 Mirror-Symmetry Flat-Coordinate Derivation -/

section MirrorSymmetry

private lemma hexStabMat_pow_smul_of_cube_eq {w : ℂ} (hw : ‖w‖ < scaleHex) (ρ : ℍ)
    (hcube : w ^ 3 = (rescaledMapHex ρ) ^ 3) :
    ∃ k : Fin 3, rescaledInvHex w hw = (hexStabMat ^ k.val) • ρ := by
  set u : ℂ := rescaledMapHex ρ; set μ : ℂ := (UpperHalfPlane.ρ : ℂ) ^ 2
  have hrho3 : (UpperHalfPlane.ρ : ℂ) ^ 3 = 1 := by
    linear_combination ((UpperHalfPlane.ρ : ℂ) - 1) * UpperHalfPlane.ρ_sq
  have hμ3 : μ ^ 3 = 1 := by
    dsimp only [μ]; rw [← pow_mul, mul_comm 2 3, pow_mul, hrho3, one_pow]
  have hμ1 : 1 + μ + μ ^ 2 = 0 := by
    dsimp only [μ]
    have h4 : (UpperHalfPlane.ρ : ℂ) ^ 4 = (UpperHalfPlane.ρ : ℂ) := by
      linear_combination (UpperHalfPlane.ρ : ℂ) * hrho3
    linear_combination h4 + UpperHalfPlane.ρ_sq
  have hfac : (w - u) * (w - μ * u) * (w - μ ^ 2 * u) = 0 := by
    linear_combination hcube - (w ^ 2 * u - w * u ^ 2) * hμ1 + (w * u ^ 2 - u ^ 3) * hμ3
  have hsmul_map (τ : ℍ) : rescaledMapHex (hexStabMat • τ) = μ * rescaledMapHex τ := by
    have hden : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    have h1 : cayleyMap tauHex (hexStabMat • τ) = μ * cayleyMap tauHex τ := by
      have hsub1 := UpperHalfPlane.coe_sub_conj_ne_zero tauHex τ
      have hsub2 := UpperHalfPlane.coe_sub_conj_ne_zero tauHex (hexStabMat • τ)
      rw [cayleyMap_def, cayleyMap_def, hexStabMat_smul_coe]
      have htau : (tauHex : ℂ) = (UpperHalfPlane.ρ : ℂ) + 1 := by
        rw [tauHex_def, UpperHalfPlane.coe_vadd_one_ρ]
      have hconj : starRingEnd ℂ (tauHex : ℂ) = -(UpperHalfPlane.ρ : ℂ) := by
        rw [htau, map_add, map_one]; apply Complex.ext
        · simp [UpperHalfPlane.re_ρ]; norm_num
        · simp [UpperHalfPlane.ρ]
      have h1' : (τ : ℂ) - starRingEnd ℂ (tauHex : ℂ) = (τ : ℂ) + (UpperHalfPlane.ρ : ℂ) := by
        rw [hconj]; ring
      have h2' : ((τ : ℂ) - 1) / (τ : ℂ) - starRingEnd ℂ (tauHex : ℂ) =
          ((τ : ℂ) - 1) / (τ : ℂ) + (UpperHalfPlane.ρ : ℂ) := by
        rw [hconj]; ring
      have hsub1c : (τ : ℂ) + (UpperHalfPlane.ρ : ℂ) ≠ 0 := by rwa [← h1']
      have hsub2c : ((τ : ℂ) - 1) / (τ : ℂ) + (UpperHalfPlane.ρ : ℂ) ≠ 0 := by
        rwa [← h2', ← hexStabMat_smul_coe]
      rw [h1', h2', htau, mul_div_assoc', div_eq_div_iff hsub2c hsub1c]
      field_simp [hden]; dsimp only [μ]
      have hzero : (UpperHalfPlane.ρ : ℂ) ^ 2 + (UpperHalfPlane.ρ : ℂ) + 1 = 0 := by
        linear_combination UpperHalfPlane.ρ_sq
      linear_combination ((τ : ℂ) * (UpperHalfPlane.ρ : ℂ) ^ 2 +
        (-(τ : ℂ) ^ 2 + (τ : ℂ) - 1) * (UpperHalfPlane.ρ : ℂ) - (τ : ℂ)) * hzero
    rw [rescaledMapHex_def, rescaledMapHex_def, h1]; ring
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · refine ⟨⟨0, by omega⟩, ?_⟩
      change rescaledInvHex w hw = (hexStabMat ^ 0) • ρ
      rw [pow_zero, one_smul, ← rescaledInvHex_rescaledMapHex ρ]; congr 1; exact sub_eq_zero.mp h1
    · refine ⟨⟨1, by omega⟩, ?_⟩
      change rescaledInvHex w hw = (hexStabMat ^ 1) • ρ
      rw [pow_one, ← rescaledInvHex_rescaledMapHex (hexStabMat • ρ)]
      congr 1; rw [hsmul_map ρ, sub_eq_zero.mp h2]
  · refine ⟨⟨2, by omega⟩, ?_⟩
    change rescaledInvHex w hw = (hexStabMat ^ 2) • ρ
    rw [pow_two, mul_smul, ← rescaledInvHex_rescaledMapHex (hexStabMat • (hexStabMat • ρ))]
    congr 1; rw [hsmul_map (hexStabMat • ρ), hsmul_map ρ, sub_eq_zero.mp h3, pow_two, mul_assoc]

/-- **Section 2 mirror-symmetry flat-coordinate derivation (at `tauHex`)**: if `E_t` has modular
parameter `ρ ∈ ℍ` (meaning `j ρ = HesseCurve.jInvariant (-t)`), `1 + t³ ≠ 0`,
`‖-(hHex t / gHex t)‖ < scaleHex`, and `(-(hHex t / gHex t))³ = (rescaledMapHex ρ)³`, then
`s_hex⁻¹(-(hHex t / gHex t))` lies in the order-3 `hexStabMat`-orbit of `ρ`, and
`j(s_hex⁻¹(-(hHex t / gHex t))) = 27 t³ ((8 - t³) / (1 + t³))³`. -/
theorem mirror_symmetry_hexagonal_derivation {t : ℂ} (ht : 1 + t ^ 3 ≠ 0) (ρ : ℍ)
    (hρ : TauCeti.ModularForm.j ρ = HesseCurve.jInvariant (-t))
    (hw : ‖-(hHex t / gHex t)‖ < scaleHex)
    (hflat : (-(hHex t / gHex t)) ^ 3 = (rescaledMapHex ρ) ^ 3) :
    (∃ k : Fin 3, rescaledInvHex (-(hHex t / gHex t)) hw = (hexStabMat ^ k.val) • ρ) ∧
      TauCeti.ModularForm.j (rescaledInvHex (-(hHex t / gHex t)) hw) =
        27 * t ^ 3 * ((8 - t ^ 3) / (1 + t ^ 3)) ^ 3 := by
  obtain ⟨k, hk⟩ := hexStabMat_pow_smul_of_cube_eq hw ρ hflat
  exact ⟨⟨k, hk⟩, by
    rw [hk, TauCeti.ModularForm.j_smul_SL2Z, hρ, hesseCurve_jInvariant_neg ht, hesseJ_def]⟩

/-- **Section 2 mirror-symmetry flat-coordinate derivation (at `tauHexAlt`)**: if `E_t` has modular
parameter `ρ ∈ ℍ` (`j ρ = HesseCurve.jInvariant (-t)`), `1 + t³ ≠ 0`,
`‖hHex t / gHex t‖ < scaleHex`, and `(hHex t / gHex t)³ = (rescaledMapHexAlt ρ)³`, then
`j((s_hex^alt)⁻¹(hHex t / gHex t)) = 27 t³ ((8 - t³) / (1 + t³))³`. -/
theorem mirror_symmetry_hexagonal_derivation_alt {t : ℂ} (ht : 1 + t ^ 3 ≠ 0) (ρ : ℍ)
    (hρ : TauCeti.ModularForm.j ρ = HesseCurve.jInvariant (-t))
    (hw : ‖hHex t / gHex t‖ < scaleHex)
    (hflat : (hHex t / gHex t) ^ 3 = (rescaledMapHexAlt ρ) ^ 3) :
    TauCeti.ModularForm.j (rescaledInvHexAlt (hHex t / gHex t) hw) =
      27 * t ^ 3 * ((8 - t ^ 3) / (1 + t ^ 3)) ^ 3 := by
  set w : ℂ := hHex t / gHex t; set u : ℂ := rescaledMapHexAlt ρ
  have hu_lt : ‖u‖ < scaleHex := rescaledMapHexAlt_norm_lt ρ
  have h1 : ‖w / (scaleHex : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le, div_lt_one scaleHex_pos]
    exact hw
  have h2 : ‖u / (scaleHex : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleHex_pos.le, div_lt_one scaleHex_pos]
    exact hu_lt
  by_cases hu0 : u = 0
  · have hw0 : w = 0 := (pow_eq_zero_iff (by omega : 3 ≠ 0)).mp (by rw [hflat, hu0]; norm_num)
    have hpt1 : rescaledInvHexAlt w hw = tauHexAlt := by
      apply UpperHalfPlane.ext; simp [coe_rescaledInvHexAlt, hw0, cayleyInvComplex_def]
    have hpt2 : ρ = tauHexAlt := by
      rw [← rescaledInvHexAlt_rescaledMapHexAlt ρ]
      apply UpperHalfPlane.ext; simp [coe_rescaledInvHexAlt, u, hu0, cayleyInvComplex_def]
    rw [hpt1, ← hpt2, hρ, hesseCurve_jInvariant_neg ht, hesseJ_def]
  · set ζ : ℂ := w / u
    have hζ3 : ζ ^ 3 = 1 := by
      dsimp only [ζ]; rw [div_pow, hflat, div_self (pow_ne_zero 3 hu0)]
    have hζw : ζ * (-u / (scaleHex : ℂ)) = -w / (scaleHex : ℂ) := by
      dsimp only [ζ]; field_simp [hu0]
    have hlt_neg_u : ‖-u / (scaleHex : ℂ)‖ < 1 := by simpa [neg_div] using h2
    have hlt_rot : ‖ζ * (-u / (scaleHex : ℂ))‖ < 1 := by rw [hζw]; simpa [neg_div] using h1
    calc
      TauCeti.ModularForm.j (rescaledInvHexAlt w hw)
          = TauCeti.ModularForm.j (rescaledInvHex (-w) (by simpa using hw)) :=
            j_rescaledInvHexAlt_eq_j_rescaledInvHex_neg hw
      _ = TauCeti.ModularForm.j (cayleyInv tauHex (ζ * (-u / (scaleHex : ℂ))) hlt_rot) := by
            congr 1; apply UpperHalfPlane.ext; rw [coe_rescaledInvHex, coe_cayleyInv, hζw]
      _ = TauCeti.ModularForm.j (cayleyInv tauHex (-u / (scaleHex : ℂ)) hlt_neg_u) :=
            j_cayleyInv_tauHex_mul_cubeRoot hlt_neg_u hζ3 hlt_rot
      _ = TauCeti.ModularForm.j (rescaledInvHex (-u) (by simpa using hu_lt)) := by
            congr 1; apply UpperHalfPlane.ext; simp [coe_rescaledInvHex]
      _ = TauCeti.ModularForm.j (rescaledInvHexAlt u hu_lt) :=
            (j_rescaledInvHexAlt_eq_j_rescaledInvHex_neg hu_lt).symm
      _ = TauCeti.ModularForm.j ρ := by rw [rescaledInvHexAlt_rescaledMapHexAlt ρ]
      _ = 27 * t ^ 3 * ((8 - t ^ 3) / (1 + t ^ 3)) ^ 3 := by
            rw [hρ, hesseCurve_jInvariant_neg ht, hesseJ_def]

end MirrorSymmetry

end Papers.arxiv_2107_12405

end
