module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadong Zheng, "Liouville theorems to system
   of elliptic differential inequalities on the Heisenberg group", arXiv:2106.01724,
   https://arxiv.org/abs/2106.01724. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01724.SubLaplacianCalculus

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Admissibility of Half-Space Weighted Cutoff Test Functions

This module establishes that multiplying an affine half-space power weight $w_+^\alpha$
($\alpha > 1$, $(a, b, c) \neq (0, 0, 0)$) by a nonnegative compactly supported $C^2$ cutoff
$\varphi^b$ ($b \ge 3$) yields an admissible test function (`IsAdmissibleTest`) on the
corresponding half-space $\{w > 0\}$.

## Main declarations

- `isAdmissibleTest_affinePowerWeight_mul_rpow`: admissibility of
  `affinePowerWeight α a b c d * φ ^ b_exp` on `affineHalfSpace a b c d`.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 1, Remark 1.4 & Section 2, Lemma 2.2:
    `isAdmissibleTest_affinePowerWeight_mul_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section HalfSpaceAdmissibility

variable {N : ℕ}

private abbrev ProdSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

private theorem contDiff_affineWeight (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    ContDiff ℝ 2 (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) := by
  have ha : ContDiff ℝ 2 (fun p : ProdSpace N ↦ inner ℝ a p.1) :=
    (innerSL ℝ a).contDiff.comp contDiff_fst
  have hb : ContDiff ℝ 2 (fun p : ProdSpace N ↦ inner ℝ b p.2.1) :=
    (innerSL ℝ b).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hc : ContDiff ℝ 2 (fun p : ProdSpace N ↦ c * p.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  exact ((ha.add hb).add hc).add contDiff_const

private noncomputable def curveX (η : HeisenbergGroupN N) (j : Fin N) (s : ℝ) :
    HeisenbergGroupN N :=
  η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩

private noncomputable def curveY (η : HeisenbergGroupN N) (j : Fin N) (s : ℝ) :
    HeisenbergGroupN N :=
  η * ⟨0, s • EuclideanSpace.single j 1, 0⟩

private theorem curveX_zero (η : HeisenbergGroupN N) (j : Fin N) : curveX η j 0 = η := by
  dsimp [curveX]; ext <;> simp

private theorem curveY_zero (η : HeisenbergGroupN N) (j : Fin N) : curveY η j 0 = η := by
  dsimp [curveY]; ext <;> simp

private theorem curveX_eq_prod (η : HeisenbergGroupN N) (j : Fin N) :
    (fun s : ℝ ↦ HeisenbergGroupN.equivProd (curveX η j s)) =
      fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y, η.τ - 2 * (s * η.y j)) := by
  ext s
  · simp [curveX]
  · simp [curveX]
  · have hin : inner ℝ (s • EuclideanSpace.single j (1 : ℝ)) η.y = s * η.y j := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
    simp only [curveX, HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
      inner_zero_right, zero_sub, hin]; ring

private theorem curveY_eq_prod (η : HeisenbergGroupN N) (j : Fin N) :
    (fun s : ℝ ↦ HeisenbergGroupN.equivProd (curveY η j s)) =
      fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1, η.τ + 2 * (s * η.x j)) := by
  ext s
  · simp [curveY]
  · simp [curveY]
  · have hin : inner ℝ η.x (s • EuclideanSpace.single j (1 : ℝ)) = s * η.x j := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
    simp only [curveY, HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
      inner_zero_left, sub_zero, hin]; ring

private theorem continuous_curveX (η : HeisenbergGroupN N) (j : Fin N) :
    Continuous (curveX η j) := by
  rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
  change Continuous (fun s : ℝ ↦ HeisenbergGroupN.equivProd (curveX η j s))
  rw [curveX_eq_prod]; fun_prop

private theorem continuous_curveY (η : HeisenbergGroupN N) (j : Fin N) :
    Continuous (curveY η j) := by
  rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
  change Continuous (fun s : ℝ ↦ HeisenbergGroupN.equivProd (curveY η j s))
  rw [curveY_eq_prod]; fun_prop

private theorem continuous_uncurry_curveX (j : Fin N) :
    Continuous (Function.uncurry fun (η : HeisenbergGroupN N) (s : ℝ) ↦ curveX η j s) := by
  rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
  have heq : (HeisenbergGroupN.homeomorphProd ∘
      Function.uncurry fun (η : HeisenbergGroupN N) (s : ℝ) ↦ curveX η j s) =
      fun p : HeisenbergGroupN N × ℝ ↦
        (p.1.x + p.2 • EuclideanSpace.single j 1, p.1.y, p.1.τ - 2 * (p.2 * p.1.y j)) := by
    ext ⟨η, s⟩
    · simp [curveX]
    · simp [curveX]
    · have hin : inner ℝ (s • EuclideanSpace.single j (1 : ℝ)) η.y = s * η.y j := by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
      simp only [Function.comp_apply, Function.uncurry_apply_pair, curveX,
        HeisenbergGroupN.homeomorphProd_apply,
        HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub, hin]; ring
  rw [heq]
  have hx : Continuous (fun p : HeisenbergGroupN N × ℝ ↦ p.1.x) :=
    continuous_fst.comp (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_fst)
  have hy : Continuous (fun p : HeisenbergGroupN N × ℝ ↦ p.1.y) :=
    continuous_fst.comp (continuous_snd.comp
      (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_fst))
  have hτ : Continuous (fun p : HeisenbergGroupN N × ℝ ↦ p.1.τ) :=
    continuous_snd.comp (continuous_snd.comp
      (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_fst))
  have hyj : Continuous (fun p : HeisenbergGroupN N × ℝ ↦ p.1.y j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
  fun_prop

private theorem continuous_uncurry_curveY (j : Fin N) :
    Continuous (Function.uncurry fun (η : HeisenbergGroupN N) (s : ℝ) ↦ curveY η j s) := by
  rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
  have heq : (HeisenbergGroupN.homeomorphProd ∘
      Function.uncurry fun (η : HeisenbergGroupN N) (s : ℝ) ↦ curveY η j s) =
      fun p : HeisenbergGroupN N × ℝ ↦
        (p.1.x, p.1.y + p.2 • EuclideanSpace.single j 1, p.1.τ + 2 * (p.2 * p.1.x j)) := by
    ext ⟨η, s⟩
    · simp [curveY]
    · simp [curveY]
    · have hin : inner ℝ η.x (s • EuclideanSpace.single j (1 : ℝ)) = s * η.x j := by
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
      simp only [Function.comp_apply, Function.uncurry_apply_pair, curveY,
        HeisenbergGroupN.homeomorphProd_apply,
        HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero, hin]; ring
  rw [heq]
  have hx : Continuous (fun p : HeisenbergGroupN N × ℝ ↦ p.1.x) :=
    continuous_fst.comp (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_fst)
  have hy : Continuous (fun p : HeisenbergGroupN N × ℝ ↦ p.1.y) :=
    continuous_fst.comp (continuous_snd.comp
      (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_fst))
  have hτ : Continuous (fun p : HeisenbergGroupN N × ℝ ↦ p.1.τ) :=
    continuous_snd.comp (continuous_snd.comp
      (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_fst))
  have hxj : Continuous (fun p : HeisenbergGroupN N × ℝ ↦ p.1.x j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
  fun_prop

private theorem measurable_leftFieldX {g : HeisenbergGroupN N → ℝ} (hg : Continuous g) (j : Fin N) :
    Measurable (HeisenbergGroupN.leftFieldX j g) := by
  rw [show HeisenbergGroupN.leftFieldX j g =
      fun η ↦ deriv (fun s : ℝ ↦ g (curveX η j s)) 0 from
    funext fun η ↦ HeisenbergGroupN.leftFieldX_def j g η]
  exact (measurable_deriv_with_param (f := fun η s ↦ g (curveX η j s))
    (hg.comp (continuous_uncurry_curveX j))).comp measurable_prodMk_right

private theorem measurable_leftFieldY {g : HeisenbergGroupN N → ℝ} (hg : Continuous g) (j : Fin N) :
    Measurable (HeisenbergGroupN.leftFieldY j g) := by
  rw [show HeisenbergGroupN.leftFieldY j g =
      fun η ↦ deriv (fun s : ℝ ↦ g (curveY η j s)) 0 from
    funext fun η ↦ HeisenbergGroupN.leftFieldY_def j g η]
  exact (measurable_deriv_with_param (f := fun η s ↦ g (curveY η j s))
    (hg.comp (continuous_uncurry_curveY j))).comp measurable_prodMk_right

private theorem hasDerivAt_posPart_rpow {b : ℝ} (hb : 1 < b) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ b) (b * (max t 0) ^ (b - 1)) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hev : (fun s : ℝ ↦ (max s 0) ^ b) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      simp [max_eq_right (mem_Iio.mp hs).le, Real.zero_rpow (by linarith : b ≠ 0)]
    have hval : b * (max t 0) ^ (b - 1) = 0 := by
      simp [max_eq_right hneg.le, Real.zero_rpow (by linarith : b - 1 ≠ 0)]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : (max (0 : ℝ) 0) ^ b = 0 := by
      simp [Real.zero_rpow (by linarith : b ≠ 0)]
    have hval : b * (max (0 : ℝ) 0) ^ (b - 1) = 0 := by
      simp [Real.zero_rpow (by linarith : b - 1 ≠ 0)]
    rw [h0, hval]
    have hb1 : 0 < b - 1 := by linarith
    have htend1 : Tendsto (fun s : ℝ ↦ (max s 0) ^ (b - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ ↦ (max s 0) ^ (b - 1)) :=
        (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
      have hc := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      simp only [max_self, Real.zero_rpow hb1.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine htend1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsne : s ≠ 0 := mem_compl_singleton_iff.mp hs
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · simp [smul_eq_mul, max_eq_right hlt.le, Real.zero_rpow (by linarith : b ≠ 0),
        Real.zero_rpow hb1.ne']
    · rw [smul_eq_mul, sub_zero, zero_add, max_eq_left hgt.le,
        show s ^ b = s * s ^ (b - 1) by
          conv_lhs => rw [show b = 1 + (b - 1) by ring, Real.rpow_add hgt, Real.rpow_one],
        inv_mul_cancel_left₀ hgt.ne']
  · have hev : (fun s : ℝ ↦ (max s 0) ^ b) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ b := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      rw [max_eq_left (mem_Ioi.mp hs).le]
    rw [max_eq_left hpos.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).congr_of_eventuallyEq hev

private theorem lintegral_affine_rpow_Icc_le {α : ℝ}
    {κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) {R B : ℝ} (hR : 0 ≤ R) (hβ : |β| ≤ B) :
    ∫⁻ t in Metric.closedBall (0 : ℝ) R,
      ENNReal.ofReal (if 0 < κ * t + β then (κ * t + β) ^ (α - 2) else 0) ≤
      ENNReal.ofReal |κ|⁻¹ *
        ∫⁻ s in Set.Ioc (0 : ℝ) (|κ| * R + B + 1), ENNReal.ofReal (s ^ (α - 2)) := by
  let M : ℝ := |κ| * R + B + 1
  have hB : 0 ≤ B := (abs_nonneg β).trans hβ
  have hM : 0 < M := by positivity
  let T : ℝ → ℝ := fun t ↦ κ * t + β
  have hT_meas : Measurable T := by fun_prop
  have hmap : Measure.map T volume = ENNReal.ofReal |κ|⁻¹ • volume := by
    have hcomp : T = (fun s ↦ s + β) ∘ (fun t ↦ κ * t) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hκ,
      abs_inv, Measure.map_smul, (measurePreserving_add_right volume β).map_eq]
    fun_prop
  have hsub : Metric.closedBall (0 : ℝ) R ⊆ T ⁻¹' Set.Icc (-M) M := by
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    rw [Set.mem_preimage, Set.mem_Icc]
    have habs : |κ * t + β| ≤ M := by
      calc |κ * t + β| ≤ |κ * t| + |β| := abs_add_le _ _
        _ = |κ| * |t| + |β| := by rw [abs_mul]
        _ ≤ |κ| * R + B := by gcongr
        _ ≤ M := by dsimp [M]; linarith
    exact abs_le.mp habs
  let g : ℝ → ℝ≥0∞ := fun s ↦ if 0 < s then ENNReal.ofReal (s ^ (α - 2)) else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi ((measurable_id.pow_const _).ennreal_ofReal) measurable_const
  have hrew : ∀ t : ℝ,
      ENNReal.ofReal (if 0 < κ * t + β then (κ * t + β) ^ (α - 2) else 0) = g (T t) := fun t ↦ by
    dsimp only [g, T]; split_ifs <;> simp
  simp_rw [hrew]
  calc ∫⁻ t in Metric.closedBall (0 : ℝ) R, g (T t)
      ≤ ∫⁻ t in T ⁻¹' Set.Icc (-M) M, g (T t) := lintegral_mono_set hsub
    _ = ∫⁻ s in Set.Icc (-M) M, g s ∂(Measure.map T volume) :=
        (setLIntegral_map measurableSet_Icc hg_meas hT_meas).symm
    _ = ENNReal.ofReal |κ|⁻¹ * ∫⁻ s in Set.Icc (-M) M, g s := by
        rw [hmap, setLIntegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal |κ|⁻¹ * ∫⁻ s in Set.Ioc (0 : ℝ) M, ENNReal.ofReal (s ^ (α - 2)) := by
        congr 1
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs0 : 0 < s
        · by_cases hsM : s ≤ M
          · have h1 : s ∈ Set.Icc (-M) M := ⟨by linarith, hsM⟩
            have h2 : s ∈ Set.Ioc 0 M := ⟨hs0, hsM⟩
            simp [g, h1, h2, hs0]
          · have h1 : s ∉ Set.Icc (-M) M := fun h ↦ hsM h.2
            have h2 : s ∉ Set.Ioc 0 M := fun h ↦ hsM h.2
            simp [h1, h2]
        · have h2 : s ∉ Set.Ioc 0 M := fun h ↦ hs0 h.1
          simp [g, hs0, h2]

private theorem lintegral_Ioc_rpow_lt_top {α M : ℝ} (hα : 1 < α) :
    ∫⁻ s in Set.Ioc (0 : ℝ) M, ENNReal.ofReal (s ^ (α - 2)) < ⊤ := by
  have hint : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ ((α - 2 : ℝ) : ℂ)) (Set.Ioc 0 M) volume :=
    (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := M)
      (r := ((α - 2 : ℝ) : ℂ)) (by simp; linarith)).1
  refine lt_of_le_of_lt ?_ hint.2
  refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
  dsimp only
  rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos hs.1]
  simp

private theorem lintegral_affineWeight_rpow_sub_two_lt_top {α : ℝ} (hα : 1 < α)
    {a b : EuclideanSpace ℝ (Fin N)} {c d : ℝ} (habc : (a, b, c) ≠ (0, 0, 0))
    {K : Set (HeisenbergGroupN N)} (hK : IsCompact K) :
    ∫⁻ η in affineHalfSpace a b c d ∩ K,
      ENNReal.ofReal (affineWeight a b c d η ^ (α - 2)) < ⊤ := by
  have hK_img : IsCompact (HeisenbergGroupN.homeomorphProd '' K) :=
    hK.image HeisenbergGroupN.homeomorphProd.continuous
  obtain ⟨R₀, hR₀⟩ := hK_img.isBounded.subset_closedBall (0 : ProdSpace N)
  let R : ℝ := max R₀ 1
  have hR : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := by linarith
  let BoxE : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 R
  let BoxR : Set ℝ := Metric.closedBall 0 R
  let Box : Set (ProdSpace N) := BoxE ×ˢ BoxE ×ˢ BoxR
  have hBox_sub : HeisenbergGroupN.homeomorphProd '' K ⊆ Box := by
    rintro p ⟨η, hη, rfl⟩
    have hp := hR₀ ⟨η, hη, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hp
    have hp' : max ‖η.x‖ (max ‖η.y‖ ‖η.τ‖) ≤ R := hp.trans (le_max_left _ _)
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_left _ _).trans hp'
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans hp'
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans hp'
  let G : ProdSpace N → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (if 0 < affineWeight a b c d (HeisenbergGroupN.equivProd.symm p) then
      affineWeight a b c d (HeisenbergGroupN.equivProd.symm p) ^ (α - 2) else 0)
  have hG_meas : Measurable G := by
    have hG_eq : G = fun p ↦
        if 0 < affineWeight a b c d (HeisenbergGroupN.equivProd.symm p) then
          ENNReal.ofReal (affineWeight a b c d (HeisenbergGroupN.equivProd.symm p) ^ (α - 2))
        else 0 := funext fun p ↦ by
      dsimp [G]; split_ifs with h <;> simp [h]
    rw [hG_eq]
    have hw : Measurable (fun p : ProdSpace N ↦
        affineWeight a b c d (HeisenbergGroupN.equivProd.symm p)) :=
      (contDiff_affineWeight a b c d).continuous.measurable
    have hpos_meas : Measurable (fun p : ProdSpace N ↦
        ENNReal.ofReal (affineWeight a b c d (HeisenbergGroupN.equivProd.symm p) ^ (α - 2))) :=
      (hw.pow_const (α - 2)).ennreal_ofReal
    exact Measurable.ite ((measurableSet_Ioi (a := (0 : ℝ))).preimage hw)
      hpos_meas measurable_const
  have hstep1 : ∫⁻ η in affineHalfSpace a b c d ∩ K,
      ENNReal.ofReal (affineWeight a b c d η ^ (α - 2)) ≤ ∫⁻ p in Box, G p := by
    have h1 : ∫⁻ η in affineHalfSpace a b c d ∩ K,
        ENNReal.ofReal (affineWeight a b c d η ^ (α - 2)) ≤
        ∫⁻ η in K, ENNReal.ofReal (if 0 < affineWeight a b c d η then
          affineWeight a b c d η ^ (α - 2) else 0) := by
      rw [← lintegral_indicator (isOpen_affineHalfSpace a b c d |>.measurableSet.inter
        hK.measurableSet), ← lintegral_indicator hK.measurableSet]
      refine lintegral_mono fun η ↦ ?_
      by_cases hηK : η ∈ K
      · by_cases hηΩ : η ∈ affineHalfSpace a b c d
        · have hw : 0 < affineWeight a b c d η := hηΩ
          simp [hηK, hηΩ, hw]
        · have hw : ¬ 0 < affineWeight a b c d η := hηΩ
          simp [hηK, hηΩ, hw]
      · simp [hηK]
    refine h1.trans ?_
    have hmap_vol : Measure.map HeisenbergGroupN.homeomorphProd
        (volume : Measure (HeisenbergGroupN N)) = volume := by
      rw [HeisenbergGroupN.volume_def,
        Measure.map_map HeisenbergGroupN.homeomorphProd.measurable
          HeisenbergGroupN.measurableEquivProd.symm.measurable]
      have hid : (HeisenbergGroupN.homeomorphProd ∘
          HeisenbergGroupN.measurableEquivProd.symm : ProdSpace N → ProdSpace N) = id := by
        ext p <;> simp
      rw [hid, Measure.map_id]
    have hBox_meas : MeasurableSet Box :=
      measurableSet_closedBall.prod (measurableSet_closedBall.prod measurableSet_closedBall)
    calc ∫⁻ η in K, ENNReal.ofReal (if 0 < affineWeight a b c d η then
          affineWeight a b c d η ^ (α - 2) else 0)
        ≤ ∫⁻ η in HeisenbergGroupN.homeomorphProd ⁻¹' Box,
            G (HeisenbergGroupN.homeomorphProd η) := by
          rw [← lintegral_indicator hK.measurableSet,
            ← lintegral_indicator (hBox_meas.preimage HeisenbergGroupN.homeomorphProd.measurable)]
          refine lintegral_mono fun η ↦ ?_
          by_cases hηK : η ∈ K
          · have hηB : η ∈ HeisenbergGroupN.homeomorphProd ⁻¹' Box := hBox_sub ⟨η, hηK, rfl⟩
            rw [Set.indicator_of_mem hηK, Set.indicator_of_mem hηB]
            cases η
            exact le_rfl
          · simp [hηK]
      _ = ∫⁻ p in Box, G p ∂(Measure.map HeisenbergGroupN.homeomorphProd volume) :=
          (setLIntegral_map hBox_meas hG_meas
            HeisenbergGroupN.homeomorphProd.measurable).symm
      _ = ∫⁻ p in Box, G p := by rw [hmap_vol]
  refine lt_of_le_of_lt hstep1 ?_
  have hBox_meas : MeasurableSet Box :=
    measurableSet_closedBall.prod (measurableSet_closedBall.prod measurableSet_closedBall)
  by_cases hc : c ≠ 0
  · let B : ℝ := (‖a‖ + ‖b‖) * R + |d|
    let C1 : ENNReal := ENNReal.ofReal |c|⁻¹ *
      ∫⁻ s in Set.Ioc (0 : ℝ) (|c| * R + B + 1), ENNReal.ofReal (s ^ (α - 2))
    have hC1 : C1 < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_rpow_lt_top hα)
    have hpair_meas : MeasurableSet (BoxE ×ˢ BoxE) :=
      measurableSet_closedBall.prod measurableSet_closedBall
    have hpair_fin : (volume : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
        (BoxE ×ˢ BoxE) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
    have hfub : ∫⁻ p in Box, G p =
        ∫⁻ q in BoxE ×ˢ BoxE, ∫⁻ t in BoxR, G (q.1, q.2, t) := by
      rw [← lintegral_indicator hBox_meas]
      have hassoc : (volume : Measure (ProdSpace N)) =
          Measure.map MeasurableEquiv.prodAssoc volume :=
        volume_preserving_prodAssoc.map_eq.symm
      rw [hassoc, lintegral_map (hG_meas.indicator hBox_meas)
        MeasurableEquiv.prodAssoc.measurable, Measure.volume_eq_prod,
        lintegral_prod (fun a ↦ Box.indicator G (MeasurableEquiv.prodAssoc a))
          ((hG_meas.indicator hBox_meas).comp MeasurableEquiv.prodAssoc.measurable).aemeasurable]
      rw [← lintegral_indicator hpair_meas]
      refine lintegral_congr fun q ↦ ?_
      by_cases hq : q ∈ BoxE ×ˢ BoxE
      · rw [Set.indicator_of_mem hq, ← lintegral_indicator measurableSet_closedBall]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ BoxR
        · have hp : (q.1, q.2, t) ∈ Box := ⟨hq.1, hq.2, ht⟩
          rw [Set.indicator_of_mem ht]
          exact Set.indicator_of_mem hp G
        · have hp : (q.1, q.2, t) ∉ Box := fun h ↦ ht h.2.2
          rw [Set.indicator_of_notMem ht]
          exact Set.indicator_of_notMem hp G
      · rw [Set.indicator_of_notMem hq]
        have hzero : ∀ t : ℝ, Box.indicator G (MeasurableEquiv.prodAssoc (q, t)) = 0 := fun t ↦ by
          have hp : (q.1, q.2, t) ∉ Box := fun h ↦ hq ⟨h.1, h.2.1⟩
          exact Set.indicator_of_notMem hp G
        simp_rw [hzero]
        simp
    rw [hfub]
    refine (setLIntegral_mono' (g := fun _ ↦ C1) hpair_meas fun q hq ↦ ?_).trans_lt ?_
    · have hβ : |inner ℝ a q.1 + inner ℝ b q.2 + d| ≤ B := by
        have hqx : ‖q.1‖ ≤ R := by simpa [BoxE, Metric.mem_closedBall] using hq.1
        have hqy : ‖q.2‖ ≤ R := by simpa [BoxE, Metric.mem_closedBall] using hq.2
        calc |inner ℝ a q.1 + inner ℝ b q.2 + d|
            ≤ |inner ℝ a q.1| + |inner ℝ b q.2| + |d| := by
              linarith [abs_add_le (inner ℝ a q.1 + inner ℝ b q.2) d,
                abs_add_le (inner ℝ a q.1) (inner ℝ b q.2)]
          _ ≤ ‖a‖ * ‖q.1‖ + ‖b‖ * ‖q.2‖ + |d| := by
              gcongr <;> exact abs_real_inner_le_norm _ _
          _ ≤ ‖a‖ * R + ‖b‖ * R + |d| := by gcongr
          _ = B := by dsimp [B]; ring
      have hrew_t : ∀ t : ℝ, G (q.1, q.2, t) =
          ENNReal.ofReal (if 0 < c * t + (inner ℝ a q.1 + inner ℝ b q.2 + d) then
            (c * t + (inner ℝ a q.1 + inner ℝ b q.2 + d)) ^ (α - 2) else 0) := fun t ↦ by
        dsimp only [G]; rw [affineWeight_def]
        congr 1
        have heq : inner ℝ a q.1 + inner ℝ b q.2 + c * t + d =
            c * t + (inner ℝ a q.1 + inner ℝ b q.2 + d) := by ring
        simp [heq]
      simp_rw [hrew_t]
      exact lintegral_affine_rpow_Icc_le hc _ hR_pos.le hβ
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top hC1 hpair_fin
  · push Not at hc
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      exact habc (Prod.ext h.1 (Prod.ext h.2 hc))
    rcases hab with ha | hb
    · obtain ⟨j, hj⟩ : ∃ j : Fin N, a j ≠ 0 := by
        by_contra h; push Not at h; exact ha (PiLp.ext h)
      have hN_pos : 0 < N := Fin.pos j
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      let B : ℝ := (‖a‖ * (m + 1 : ℝ) + ‖b‖) * R + |d|
      let C1 : ENNReal := ENNReal.ofReal |a j|⁻¹ *
        ∫⁻ s in Set.Ioc (0 : ℝ) (|a j| * R + B + 1), ENNReal.ofReal (s ^ (α - 2))
      have hC1 : C1 < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_rpow_lt_top hα)
      let CubeM : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ BoxR
      have hCubeM_meas : MeasurableSet CubeM :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
      have hCubeM_fin : (volume : Measure (Fin m → ℝ)) CubeM < ⊤ := by
        rw [volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ measure_closedBall_lt_top
      let Rest := (Fin m → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) × ℝ
      let RestBox : Set Rest := CubeM ×ˢ BoxE ×ˢ BoxR
      have hRest_meas : MeasurableSet RestBox :=
        hCubeM_meas.prod (measurableSet_closedBall.prod measurableSet_closedBall)
      have hRest_fin : (volume : Measure Rest) RestBox < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top hCubeM_fin
          (ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top)
      let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
      have heSplit_mp : MeasurePreserving eSplit volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
      let eToLp := MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
      have heToLp_mp : MeasurePreserving eToLp volume volume :=
        PiLp.volume_preserving_toLp (Fin (m + 1))
      let e1 : (ℝ × (Fin m → ℝ)) × (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) ≃ᵐ
          ProdSpace (m + 1) :=
        (eSplit.symm.trans eToLp).prodCongr (MeasurableEquiv.refl _)
      let eΦ : ℝ × Rest ≃ᵐ ProdSpace (m + 1) :=
        MeasurableEquiv.prodAssoc.symm.trans e1
      let Φ : ℝ × Rest → ProdSpace (m + 1) := eΦ
      have hΦ_mp : MeasurePreserving Φ volume volume := by
        have he1 : MeasurePreserving e1 volume volume :=
          (heToLp_mp.comp heSplit_mp.symm).prod (MeasurePreserving.id volume)
        exact volume_preserving_prodAssoc.symm.trans he1
      have hsub_Φ : Box ⊆ Φ '' (BoxR ×ˢ RestBox) := by
        rintro ⟨x, y, τ⟩ ⟨hx, hy, hτ⟩
        let u := eSplit (eToLp.symm x)
        refine ⟨(u.1, u.2, y, τ), ⟨?_, ?_, hy, hτ⟩, ?_⟩
        · have hx_coord : |x j| ≤ R := by
            calc |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
              _ ≤ R := by simpa [BoxE, Metric.mem_closedBall] using hx
          simpa [u, eSplit, eToLp, BoxR, Metric.mem_closedBall, Fin.removeNth_apply] using hx_coord
        · intro i _
          have hx_coord : |x (j.succAbove i)| ≤ R := by
            calc |x (j.succAbove i)| ≤ ‖x‖ := PiLp.norm_apply_le x (j.succAbove i)
              _ ≤ R := by simpa [BoxE, Metric.mem_closedBall] using hx
          simpa [u, eSplit, eToLp, BoxR, Metric.mem_closedBall, Fin.removeNth_apply] using hx_coord
        · have hu : eToLp (eSplit.symm u) = x := by dsimp [u]; simp
          exact Prod.ext hu rfl
      have hbox_le : ∫⁻ p in Box, G p ≤ ∫⁻ q in BoxR ×ˢ RestBox, G (Φ q) := by
        calc ∫⁻ p in Box, G p
            ≤ ∫⁻ p in Φ '' (BoxR ×ˢ RestBox), G p := lintegral_mono_set hsub_Φ
          _ ≤ ∫⁻ q in BoxR ×ˢ RestBox, G (Φ q) := by
              have himg_meas : MeasurableSet (Φ '' (BoxR ×ˢ RestBox)) :=
                eΦ.measurableEmbedding.measurableSet_image.mpr
                  (measurableSet_closedBall.prod hRest_meas)
              rw [← lintegral_indicator himg_meas,
                ← lintegral_indicator (measurableSet_closedBall.prod hRest_meas),
                ← hΦ_mp.map_eq, lintegral_map (hG_meas.indicator himg_meas) eΦ.measurable]
              refine lintegral_mono fun q ↦ ?_
              by_cases hq : q ∈ BoxR ×ˢ RestBox
              · have hΦq : Φ q ∈ Φ '' (BoxR ×ˢ RestBox) := ⟨q, hq, rfl⟩
                rw [Set.indicator_of_mem hΦq, Set.indicator_of_mem hq]
              · have hΦq : Φ q ∉ Φ '' (BoxR ×ˢ RestBox) := by
                  rintro ⟨q', hq', hqq'⟩; exact hq (eΦ.injective hqq' ▸ hq')
                rw [Set.indicator_of_notMem hΦq, Set.indicator_of_notMem hq]
      refine lt_of_le_of_lt hbox_le ?_
      have hF_meas : Measurable (fun q : ℝ × Rest ↦
          (BoxR ×ˢ RestBox).indicator (fun q ↦ G (Φ q)) q) :=
        (hG_meas.comp eΦ.measurable).indicator (measurableSet_closedBall.prod hRest_meas)
      rw [← lintegral_indicator (measurableSet_closedBall.prod hRest_meas),
        Measure.volume_eq_prod,
        lintegral_prod _ hF_meas.aemeasurable,
        (lintegral_prod_symm (fun p : Rest × ℝ ↦
          (BoxR ×ˢ RestBox).indicator (fun q ↦ G (Φ q)) (p.2, p.1))
          (hF_meas.comp measurable_swap).aemeasurable).symm,
        lintegral_prod (fun z : Rest × ℝ ↦
          (BoxR ×ˢ RestBox).indicator (fun q ↦ G (Φ q)) (z.2, z.1))
          (hF_meas.comp measurable_swap).aemeasurable]
      have hrew_rest : ∀ r : Rest,
          ∫⁻ t : ℝ, (BoxR ×ˢ RestBox).indicator (fun q ↦ G (Φ q)) (t, r) =
            RestBox.indicator (fun r ↦ ∫⁻ t in BoxR, G (Φ (t, r))) r := fun r ↦ by
        by_cases hr : r ∈ RestBox
        · rw [Set.indicator_of_mem hr, ← lintegral_indicator measurableSet_closedBall]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ BoxR
          · have hmem : (t, r) ∈ BoxR ×ˢ RestBox := ⟨ht, hr⟩
            rw [Set.indicator_of_mem hmem]
            exact (Set.indicator_of_mem ht (fun t ↦ G (Φ (t, r)))).symm
          · have hnot : (t, r) ∉ BoxR ×ˢ RestBox := fun h ↦ ht h.1
            rw [Set.indicator_of_notMem hnot]
            exact (Set.indicator_of_notMem ht (fun t ↦ G (Φ (t, r)))).symm
        · rw [Set.indicator_of_notMem hr]
          refine lintegral_eq_zero_iff
            (((hG_meas.comp eΦ.measurable).indicator
              (measurableSet_closedBall.prod hRest_meas)).comp measurable_prodMk_right) |>.mpr
            (Eventually.of_forall fun t ↦ ?_)
          have hnot : (t, r) ∉ BoxR ×ˢ RestBox := fun h ↦ hr h.2
          exact Set.indicator_of_notMem hnot _
      simp_rw [hrew_rest]
      rw [lintegral_indicator hRest_meas]
      refine (setLIntegral_mono' (g := fun _ ↦ C1) hRest_meas fun r hr ↦ ?_).trans_lt ?_
      · let x₀ : EuclideanSpace ℝ (Fin (m + 1)) := eToLp (eSplit.symm (0, r.1))
        have hdecomp : ∀ t : ℝ,
            eToLp (eSplit.symm (t, r.1)) = x₀ + t • EuclideanSpace.single j 1 := fun t ↦ by
          ext k
          by_cases hk : k = j
          · subst k; simp [x₀, eToLp, eSplit]
          · obtain ⟨i, hi_eq⟩ := k.exists_succAbove_eq hk
            rw [← hi_eq]
            simp [x₀, eToLp, eSplit, Fin.succAbove_ne j i]
        let β : ℝ := inner ℝ a x₀ + inner ℝ b r.2.1 + d
        have hβ : |β| ≤ (‖a‖ * (m + 1 : ℝ) + ‖b‖) * R + |d| := by
          have hx₀_bound : ‖x₀‖ ≤ (m + 1 : ℝ) * R := by
            calc ‖x₀‖ ≤ ∑ k : Fin (m + 1), |x₀ k| := by
                  rw [EuclideanSpace.norm_eq]
                  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
                  have hsq : ∑ k : Fin (m + 1), ‖x₀ k‖ ^ 2 ≤
                      (∑ k : Fin (m + 1), |x₀ k|) ^ 2 := by
                    simp_rw [Real.norm_eq_abs]
                    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
                  exact hsq
              _ ≤ ∑ _ : Fin (m + 1), R := Finset.sum_le_sum fun k _ ↦ by
                  by_cases hk : k = j
                  · subst k; simp [x₀, eToLp, eSplit, hR_pos.le]
                  · obtain ⟨i, hi_eq⟩ := k.exists_succAbove_eq hk
                    rw [← hi_eq]
                    have hi := hr.1 i (Set.mem_univ i)
                    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hi
                    simpa [x₀, eToLp, eSplit] using hi
              _ = (m + 1 : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
          have hry : ‖r.2.1‖ ≤ R := by simpa [BoxE, Metric.mem_closedBall] using hr.2.1
          calc |β| ≤ |inner ℝ a x₀| + |inner ℝ b r.2.1| + |d| := by
                dsimp only [β]
                linarith [abs_add_le (inner ℝ a x₀ + inner ℝ b r.2.1) d,
                  abs_add_le (inner ℝ a x₀) (inner ℝ b r.2.1)]
            _ ≤ ‖a‖ * ‖x₀‖ + ‖b‖ * ‖r.2.1‖ + |d| := by
                gcongr <;> exact abs_real_inner_le_norm _ _
            _ ≤ ‖a‖ * ((m + 1 : ℝ) * R) + ‖b‖ * R + |d| := by gcongr
            _ = (‖a‖ * (m + 1 : ℝ) + ‖b‖) * R + |d| := by ring
        have hrew_t : ∀ t : ℝ, G (Φ (t, r)) =
            ENNReal.ofReal (if 0 < a j * t + β then (a j * t + β) ^ (α - 2) else 0) := fun t ↦ by
          have hΦ_eq : Φ (t, r) = (eToLp (eSplit.symm (t, r.1)), r.2.1, r.2.2) := rfl
          rw [hΦ_eq]
          dsimp only [G]; rw [affineWeight_def]
          have hax : inner ℝ a (eToLp (eSplit.symm (t, r.1))) = inner ℝ a x₀ + a j * t := by
            rw [hdecomp t, inner_add_right, real_inner_smul_right,
              EuclideanSpace.inner_single_right]; simp [mul_comm]
          have hw_eq : inner ℝ a (eToLp (eSplit.symm (t, r.1))) + inner ℝ b r.2.1 +
              c * r.2.2 + d = a j * t + β := by
            rw [hax, hc, zero_mul, add_zero]; dsimp only [β]; ring
          simp [hw_eq]
        simp_rw [hrew_t]
        exact lintegral_affine_rpow_Icc_le hj β hR_pos.le hβ
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top hC1 hRest_fin
    · obtain ⟨j, hj⟩ : ∃ j : Fin N, b j ≠ 0 := by
        by_contra h; push Not at h; exact hb (PiLp.ext h)
      have hN_pos : 0 < N := Fin.pos j
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      let B : ℝ := (‖a‖ + ‖b‖ * (m + 1 : ℝ)) * R + |d|
      let C1 : ENNReal := ENNReal.ofReal |b j|⁻¹ *
        ∫⁻ s in Set.Ioc (0 : ℝ) (|b j| * R + B + 1), ENNReal.ofReal (s ^ (α - 2))
      have hC1 : C1 < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_rpow_lt_top hα)
      let CubeM : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ BoxR
      have hCubeM_meas : MeasurableSet CubeM :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
      have hCubeM_fin : (volume : Measure (Fin m → ℝ)) CubeM < ⊤ := by
        rw [volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ measure_closedBall_lt_top
      let Rest := EuclideanSpace ℝ (Fin (m + 1)) × (Fin m → ℝ) × ℝ
      let RestBox : Set Rest := BoxE ×ˢ CubeM ×ˢ BoxR
      have hRest_meas : MeasurableSet RestBox :=
        measurableSet_closedBall.prod (hCubeM_meas.prod measurableSet_closedBall)
      have hRest_fin : (volume : Measure Rest) RestBox < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_closedBall_lt_top
          (ENNReal.mul_lt_top hCubeM_fin measure_closedBall_lt_top)
      let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
      have heSplit_mp : MeasurePreserving eSplit volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
      let eToLp := MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
      have heToLp_mp : MeasurePreserving eToLp volume volume :=
        PiLp.volume_preserving_toLp (Fin (m + 1))
      let swap12 : ℝ × Rest ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) × (ℝ × (Fin m → ℝ) × ℝ) :=
        MeasurableEquiv.prodAssoc.symm.trans <|
          ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
            MeasurableEquiv.prodAssoc
      let e2 : EuclideanSpace ℝ (Fin (m + 1)) × (ℝ × (Fin m → ℝ) × ℝ) ≃ᵐ
          ProdSpace (m + 1) :=
        (MeasurableEquiv.refl _).prodCongr <| MeasurableEquiv.prodAssoc.symm.trans <|
          (eSplit.symm.trans eToLp).prodCongr (MeasurableEquiv.refl _)
      let eΦ : ℝ × Rest ≃ᵐ ProdSpace (m + 1) := swap12.trans e2
      let Φ : ℝ × Rest → ProdSpace (m + 1) := eΦ
      have hΦ_mp : MeasurePreserving Φ volume volume := by
        have hswap12 : MeasurePreserving swap12 volume volume :=
          volume_preserving_prodAssoc.symm.trans <|
            ((Measure.measurePreserving_swap).prod (MeasurePreserving.id volume)).trans
              volume_preserving_prodAssoc
        have he2 : MeasurePreserving e2 volume volume :=
          (MeasurePreserving.id volume).prod <| volume_preserving_prodAssoc.symm.trans <|
            (heToLp_mp.comp heSplit_mp.symm).prod (MeasurePreserving.id volume)
        exact hswap12.trans he2
      have hsub_Φ : Box ⊆ Φ '' (BoxR ×ˢ RestBox) := by
        rintro ⟨x, y, τ⟩ ⟨hx, hy, hτ⟩
        let u := eSplit (eToLp.symm y)
        refine ⟨(u.1, x, u.2, τ), ⟨?_, hx, ?_, hτ⟩, ?_⟩
        · have hy_coord : |y j| ≤ R := by
            calc |y j| ≤ ‖y‖ := PiLp.norm_apply_le y j
              _ ≤ R := by simpa [BoxE, Metric.mem_closedBall] using hy
          simpa [u, eSplit, eToLp, BoxR, Metric.mem_closedBall, Fin.removeNth_apply] using hy_coord
        · intro i _
          have hy_coord : |y (j.succAbove i)| ≤ R := by
            calc |y (j.succAbove i)| ≤ ‖y‖ := PiLp.norm_apply_le y (j.succAbove i)
              _ ≤ R := by simpa [BoxE, Metric.mem_closedBall] using hy
          simpa [u, eSplit, eToLp, BoxR, Metric.mem_closedBall, Fin.removeNth_apply] using hy_coord
        · have hu : eToLp (eSplit.symm u) = y := by dsimp [u]; simp
          exact Prod.ext rfl (Prod.ext hu rfl)
      have hbox_le : ∫⁻ p in Box, G p ≤ ∫⁻ q in BoxR ×ˢ RestBox, G (Φ q) := by
        calc ∫⁻ p in Box, G p
            ≤ ∫⁻ p in Φ '' (BoxR ×ˢ RestBox), G p := lintegral_mono_set hsub_Φ
          _ ≤ ∫⁻ q in BoxR ×ˢ RestBox, G (Φ q) := by
              have himg_meas : MeasurableSet (Φ '' (BoxR ×ˢ RestBox)) :=
                eΦ.measurableEmbedding.measurableSet_image.mpr
                  (measurableSet_closedBall.prod hRest_meas)
              rw [← lintegral_indicator himg_meas,
                ← lintegral_indicator (measurableSet_closedBall.prod hRest_meas),
                ← hΦ_mp.map_eq, lintegral_map (hG_meas.indicator himg_meas) eΦ.measurable]
              refine lintegral_mono fun q ↦ ?_
              by_cases hq : q ∈ BoxR ×ˢ RestBox
              · have hΦq : Φ q ∈ Φ '' (BoxR ×ˢ RestBox) := ⟨q, hq, rfl⟩
                rw [Set.indicator_of_mem hΦq, Set.indicator_of_mem hq]
              · have hΦq : Φ q ∉ Φ '' (BoxR ×ˢ RestBox) := by
                  rintro ⟨q', hq', hqq'⟩; exact hq (eΦ.injective hqq' ▸ hq')
                rw [Set.indicator_of_notMem hΦq, Set.indicator_of_notMem hq]
      refine lt_of_le_of_lt hbox_le ?_
      have hF_meas : Measurable (fun q : ℝ × Rest ↦
          (BoxR ×ˢ RestBox).indicator (fun q ↦ G (Φ q)) q) :=
        (hG_meas.comp eΦ.measurable).indicator (measurableSet_closedBall.prod hRest_meas)
      rw [← lintegral_indicator (measurableSet_closedBall.prod hRest_meas),
        Measure.volume_eq_prod,
        lintegral_prod _ hF_meas.aemeasurable,
        (lintegral_prod_symm (fun p : Rest × ℝ ↦
          (BoxR ×ˢ RestBox).indicator (fun q ↦ G (Φ q)) (p.2, p.1))
          (hF_meas.comp measurable_swap).aemeasurable).symm,
        lintegral_prod (fun z : Rest × ℝ ↦
          (BoxR ×ˢ RestBox).indicator (fun q ↦ G (Φ q)) (z.2, z.1))
          (hF_meas.comp measurable_swap).aemeasurable]
      have hrew_rest : ∀ r : Rest,
          ∫⁻ t : ℝ, (BoxR ×ˢ RestBox).indicator (fun q ↦ G (Φ q)) (t, r) =
            RestBox.indicator (fun r ↦ ∫⁻ t in BoxR, G (Φ (t, r))) r := fun r ↦ by
        by_cases hr : r ∈ RestBox
        · rw [Set.indicator_of_mem hr, ← lintegral_indicator measurableSet_closedBall]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ BoxR
          · have hmem : (t, r) ∈ BoxR ×ˢ RestBox := ⟨ht, hr⟩
            rw [Set.indicator_of_mem hmem]
            exact (Set.indicator_of_mem ht (fun t ↦ G (Φ (t, r)))).symm
          · have hnot : (t, r) ∉ BoxR ×ˢ RestBox := fun h ↦ ht h.1
            rw [Set.indicator_of_notMem hnot]
            exact (Set.indicator_of_notMem ht (fun t ↦ G (Φ (t, r)))).symm
        · rw [Set.indicator_of_notMem hr]
          refine lintegral_eq_zero_iff
            (((hG_meas.comp eΦ.measurable).indicator
              (measurableSet_closedBall.prod hRest_meas)).comp measurable_prodMk_right) |>.mpr
            (Eventually.of_forall fun t ↦ ?_)
          have hnot : (t, r) ∉ BoxR ×ˢ RestBox := fun h ↦ hr h.2
          exact Set.indicator_of_notMem hnot _
      simp_rw [hrew_rest]
      rw [lintegral_indicator hRest_meas]
      refine (setLIntegral_mono' (g := fun _ ↦ C1) hRest_meas fun r hr ↦ ?_).trans_lt ?_
      · let y₀ : EuclideanSpace ℝ (Fin (m + 1)) := eToLp (eSplit.symm (0, r.2.1))
        have hdecomp : ∀ t : ℝ,
            eToLp (eSplit.symm (t, r.2.1)) = y₀ + t • EuclideanSpace.single j 1 := fun t ↦ by
          ext k
          by_cases hk : k = j
          · subst k; simp [y₀, eToLp, eSplit]
          · obtain ⟨i, hi_eq⟩ := k.exists_succAbove_eq hk
            rw [← hi_eq]
            simp [y₀, eToLp, eSplit, Fin.succAbove_ne j i]
        have hβ : |inner ℝ a r.1 + inner ℝ b y₀ + d| ≤ B := by
          have hy₀_bound : ‖y₀‖ ≤ (m + 1 : ℝ) * R := by
            calc ‖y₀‖ ≤ ∑ k : Fin (m + 1), |y₀ k| := by
                  rw [EuclideanSpace.norm_eq]
                  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
                  simp_rw [Real.norm_eq_abs]
                  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
              _ ≤ ∑ _ : Fin (m + 1), R := Finset.sum_le_sum fun k _ ↦ by
                  by_cases hk : k = j
                  · subst k; simp [y₀, eToLp, eSplit, hR_pos.le]
                  · obtain ⟨i, hi_eq⟩ := k.exists_succAbove_eq hk
                    rw [← hi_eq]
                    have hi := hr.2.1 i (Set.mem_univ i)
                    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hi
                    simpa [y₀, eToLp, eSplit] using hi
              _ = (m + 1 : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
          have hrx : ‖r.1‖ ≤ R := by simpa [BoxE, Metric.mem_closedBall] using hr.1
          calc |inner ℝ a r.1 + inner ℝ b y₀ + d|
              ≤ |inner ℝ a r.1| + |inner ℝ b y₀| + |d| := by
                linarith [abs_add_le (inner ℝ a r.1 + inner ℝ b y₀) d,
                  abs_add_le (inner ℝ a r.1) (inner ℝ b y₀)]
            _ ≤ ‖a‖ * ‖r.1‖ + ‖b‖ * ‖y₀‖ + |d| := by
                gcongr <;> exact abs_real_inner_le_norm _ _
            _ ≤ ‖a‖ * R + ‖b‖ * ((m + 1 : ℝ) * R) + |d| := by gcongr
            _ = B := by dsimp [B]; ring
        have hrew_t : ∀ t : ℝ, G (Φ (t, r)) =
            ENNReal.ofReal (if 0 < b j * t + (inner ℝ a r.1 + inner ℝ b y₀ + d) then
              (b j * t + (inner ℝ a r.1 + inner ℝ b y₀ + d)) ^ (α - 2) else 0) := fun t ↦ by
          have hΦ_eq : Φ (t, r) = (r.1, eToLp (eSplit.symm (t, r.2.1)), r.2.2) := rfl
          rw [hΦ_eq]
          dsimp only [G]; rw [affineWeight_def]
          have hby : inner ℝ b (eToLp (eSplit.symm (t, r.2.1))) = inner ℝ b y₀ + b j * t := by
            rw [hdecomp t, inner_add_right, real_inner_smul_right,
              EuclideanSpace.inner_single_right]; simp [mul_comm]
          have hw_eq : inner ℝ a r.1 + inner ℝ b (eToLp (eSplit.symm (t, r.2.1))) +
              c * r.2.2 + d = b j * t + (inner ℝ a r.1 + inner ℝ b y₀ + d) := by
            rw [hby, hc, zero_mul, add_zero]; ring
          simp [hw_eq]
        simp_rw [hrew_t]
        exact lintegral_affine_rpow_Icc_le hj _ hR_pos.le hβ
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top hC1 hRest_fin

/-- Multiplying the affine half-space weight $w_+^\alpha$ ($\alpha > 1$) by $\varphi^b$ ($b \ge 3$)
for a nonnegative compactly supported $C^2$ cutoff $\varphi$ yields an admissible test function
(`IsAdmissibleTest`) on the half-space $\{w > 0\}$. -/
theorem isAdmissibleTest_affinePowerWeight_mul_rpow {α : ℝ} (hα : 1 < α)
    {a b : EuclideanSpace ℝ (Fin N)} {c d : ℝ} (habc : (a, b, c) ≠ (0, 0, 0))
    {φ : HeisenbergGroupN N → ℝ} (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_supp : HasCompactSupport φ) {b_exp : ℝ} (hb : 3 ≤ b_exp) :
    IsAdmissibleTest (affineHalfSpace a b c d)
      (fun η ↦ affinePowerWeight α a b c d η * φ η ^ b_exp) := by
  let Ω := affineHalfSpace a b c d
  let f := affinePowerWeight α a b c d
  let Φ : HeisenbergGroupN N → ℝ := fun η ↦ φ η ^ b_exp
  let ψ : HeisenbergGroupN N → ℝ := fun η ↦ f η * Φ η
  have hΩ_open : IsOpen Ω := isOpen_affineHalfSpace a b c d
  have hw_contDiff : ContDiff ℝ 2 (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) :=
    contDiff_affineWeight a b c d
  have hw_cont : Continuous (affineWeight a b c d) :=
    hw_contDiff.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hf_cont : Continuous f :=
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)).comp hw_cont
  have hΦ_contDiff : ContDiff ℝ 2 (Φ ∘ HeisenbergGroupN.equivProd.symm) := by
    have hcomp : (Φ ∘ HeisenbergGroupN.equivProd.symm) =
        (fun t : ℝ ↦ (max t 0) ^ b_exp) ∘ (φ ∘ HeisenbergGroupN.equivProd.symm) := by
      ext p
      exact congrArg (fun x ↦ x ^ b_exp)
        (max_eq_left (hφ_nonneg (HeisenbergGroupN.equivProd.symm p))).symm
    rw [hcomp]; exact (contDiff_posPart_rpow hb).comp hφ
  have hΦ_cont : Continuous Φ :=
    hΦ_contDiff.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hf_contDiff1 : ContDiff ℝ 1 (f ∘ HeisenbergGroupN.equivProd.symm) := by
    have hcomp : (f ∘ HeisenbergGroupN.equivProd.symm) =
        (fun t : ℝ ↦ (max t 0) ^ α) ∘ (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) :=
      rfl
    rw [hcomp]
    exact (contDiff_one_posPart_rpow hα).comp (hw_contDiff.of_le (by norm_num))
  have hψ_contDiff1 : ContDiff ℝ 1 (ψ ∘ HeisenbergGroupN.equivProd.symm) :=
    hf_contDiff1.mul (hΦ_contDiff.of_le (by norm_num))
  have htsupp_sub : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal (fun η hη ↦ subset_tsupport φ fun h0 ↦ hη ?_) (isClosed_tsupport φ)
    simp [ψ, Φ, h0, Real.zero_rpow (by linarith : b_exp ≠ 0)]
  have hψ_supp : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset hφ_supp (isClosed_tsupport ψ) htsupp_sub
  have hψ_nonneg : ∀ η, 0 ≤ ψ η := fun η ↦
    mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (hφ_nonneg η) _)
  have hψ_out : ∀ η ∉ Ω, ψ η = 0 := fun η hη ↦ by
    have hw_le : affineWeight a b c d η ≤ 0 := not_lt.mp hη
    dsimp only [ψ, f]
    rw [affinePowerWeight_def, max_eq_right hw_le, Real.zero_rpow (by linarith : α ≠ 0), zero_mul]
  have hψ_contDiffOn : ContDiffOn ℝ 2 (ψ ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd '' Ω) := by
    rintro p ⟨η, hη, rfl⟩
    have hw_pos : 0 < (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) := hη
    have hf_at : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) := by
      have hev : (f ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[𝓝 (HeisenbergGroupN.equivProd η)]
          fun q ↦ ((affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) q) ^ α := by
        filter_upwards [(hw_contDiff.continuous.continuousAt.tendsto).eventually
          (Ioi_mem_nhds hw_pos)] with q hq
        have hq' : 0 < affineWeight a b c d (HeisenbergGroupN.equivProd.symm q) := hq
        change (max (affineWeight a b c d (HeisenbergGroupN.equivProd.symm q)) 0) ^ α =
          (affineWeight a b c d (HeisenbergGroupN.equivProd.symm q)) ^ α
        rw [max_eq_left hq'.le]
      exact ((Real.contDiffAt_rpow_const (Or.inl hw_pos.ne')).comp _
        hw_contDiff.contDiffAt).congr_of_eventuallyEq hev
    exact (hf_at.mul hΦ_contDiff.contDiffAt).contDiffWithinAt
  have hψ_frontier : ∀ η ∈ frontier Ω,
      fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η) = 0 := by
    intro η hη
    rw [hΩ_open.frontier_eq] at hη
    have hw_le : affineWeight a b c d η ≤ 0 := not_lt.mp hη.2
    have hw_ge : 0 ≤ affineWeight a b c d η := by
      have hsub_ici : Ω ⊆ affineWeight a b c d ⁻¹' Set.Ici 0 := fun ξ hξ ↦ le_of_lt hξ
      have hmem : η ∈ affineWeight a b c d ⁻¹' Set.Ici 0 :=
        (isClosed_Ici.preimage hw_cont).closure_subset_iff.mpr hsub_ici hη.1
      exact hmem
    have hw_eq : affineWeight a b c d η = 0 := le_antisymm hw_le hw_ge
    have hf_der : HasFDerivAt (f ∘ HeisenbergGroupN.equivProd.symm)
        (0 : ProdSpace N →L[ℝ] ℝ) (HeisenbergGroupN.equivProd η) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (max t 0) ^ α) 0
          ((affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm)
            (HeisenbergGroupN.equivProd η)) := by
        have h0 := hasDerivAt_posPart_rpow hα 0
        simpa [hw_eq, Real.zero_rpow (by linarith : α - 1 ≠ 0)] using h0
      have hcomp := h1.comp_hasFDerivAt (HeisenbergGroupN.equivProd η)
        ((hw_contDiff.differentiable two_ne_zero).differentiableAt.hasFDerivAt)
      rw [zero_smul] at hcomp
      exact hcomp
    have hΦ_der : HasFDerivAt (Φ ∘ HeisenbergGroupN.equivProd.symm)
        (fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
        (HeisenbergGroupN.equivProd η) :=
      ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt).hasFDerivAt
    have hf0 : (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η) = 0 := by
      dsimp only [f, Function.comp_apply]
      rw [HeisenbergGroupN.equivProd.symm_apply_apply, affinePowerWeight_def, hw_eq,
        max_self, Real.zero_rpow (by linarith : α ≠ 0)]
    have hprod := hf_der.mul hΦ_der
    have hzero_lin : ((f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η) •
        fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η) +
      (Φ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η) •
        (0 : ProdSpace N →L[ℝ] ℝ)) = 0 :=
      ContinuousLinearMap.ext fun v ↦ by
        have hf0' : f { x := η.x, y := η.y, τ := η.τ } = 0 := hf0
        simp [hf0']
    rw [hzero_lin] at hprod
    exact hprod.fderiv
  have hψ_int : IntegrableOn (HeisenbergGroupN.subLaplacian ψ) Ω volume := by
    let K := tsupport φ
    have hK_comp : IsCompact K := hφ_supp
    have hsupp_zero : ∀ η ∉ K, HeisenbergGroupN.subLaplacian ψ η = 0 := by
      intro η hη
      have hnot_tsupp : η ∉ tsupport ψ := fun h ↦ hη (htsupp_sub h)
      have hopen_compl : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
      have hzero_on : ∀ ζ ∈ (tsupport ψ)ᶜ, ψ ζ = 0 := fun ζ hζ ↦ by
        by_contra hne; exact hζ (subset_tsupport ψ hne)
      have hX_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j ψ =ᶠ[𝓝 η] 0 := fun j ↦ by
        filter_upwards [hopen_compl.mem_nhds hnot_tsupp] with ζ hζ
        have ht := ((continuous_curveX ζ j).continuousAt (x := (0 : ℝ))).tendsto
        rw [curveX_zero] at ht
        have hev : (fun s : ℝ ↦ ψ (curveX ζ j s)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
          filter_upwards [ht.eventually (hopen_compl.mem_nhds hζ)] with s hs
          exact hzero_on _ hs
        rw [HeisenbergGroupN.leftFieldX_def]
        change deriv (fun s : ℝ ↦ ψ (curveX ζ j s)) 0 = 0
        rw [hev.deriv_eq]; simp
      have hY_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldY j ψ =ᶠ[𝓝 η] 0 := fun j ↦ by
        filter_upwards [hopen_compl.mem_nhds hnot_tsupp] with ζ hζ
        have ht := ((continuous_curveY ζ j).continuousAt (x := (0 : ℝ))).tendsto
        rw [curveY_zero] at ht
        have hev : (fun s : ℝ ↦ ψ (curveY ζ j s)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
          filter_upwards [ht.eventually (hopen_compl.mem_nhds hζ)] with s hs
          exact hzero_on _ hs
        rw [HeisenbergGroupN.leftFieldY_def]
        change deriv (fun s : ℝ ↦ ψ (curveY ζ j s)) 0 = 0
        rw [hev.deriv_eq]; simp
      rw [HeisenbergGroupN.subLaplacian_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hXX : HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j ψ) η = 0 := by
        have ht := ((continuous_curveX η j).continuousAt (x := (0 : ℝ))).tendsto
        rw [curveX_zero] at ht
        have hev : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j ψ (curveX η j s)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
          ht.eventually (hX_ev j)
        rw [HeisenbergGroupN.leftFieldX_def]
        change deriv (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j ψ (curveX η j s)) 0 = 0
        rw [hev.deriv_eq]; simp
      have hYY : HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j ψ) η = 0 := by
        have ht := ((continuous_curveY η j).continuousAt (x := (0 : ℝ))).tendsto
        rw [curveY_zero] at ht
        have hev : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j ψ (curveY η j s)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
          ht.eventually (hY_ev j)
        rw [HeisenbergGroupN.leftFieldY_def]
        change deriv (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j ψ (curveY η j s)) 0 = 0
        rw [hev.deriv_eq]; simp
      rw [hXX, hYY, add_zero]
    -- Bound `|Δ_H ψ|` on `Ω ∩ K` by `C_bound * (1 + w^(α - 2))`
    let gBound : HeisenbergGroupN N → ℝ := fun η ↦
      Φ η * horizGradNormSq (affineWeight a b c d) η
    have hgBound_cont : Continuous gBound := by
      have hw_grad_cont : Continuous (horizGradNormSq (affineWeight a b c d)) := by
        rw [show horizGradNormSq (affineWeight a b c d) = fun η ↦ ∑ j : Fin N,
            (HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η ^ 2 +
              HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η ^ 2) from
          funext (horizGradNormSq_def _)]
        have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
          continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
        have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
          continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
        have hterm : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
            HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η ^ 2 +
              HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η ^ 2) := fun j ↦ by
          simp_rw [leftFieldX_affineWeight, leftFieldY_affineWeight]
          have hxj : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
            (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
          have hyj : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
            (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
          fun_prop
        fun_prop
      exact hΦ_cont.mul hw_grad_cont
    obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ η ∈ K, gBound η ≤ M₀ := by
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · exact ⟨0, le_rfl, fun η hη ↦ by simp [hKe] at hη⟩
      · obtain ⟨η₀, _, hmax⟩ := hK_comp.exists_isMaxOn hKne hgBound_cont.continuousOn
        refine ⟨max (gBound η₀) 0, le_max_right _ _, fun η hη ↦ (hmax hη).trans (le_max_left _ _)⟩
    -- Continuous part of `Δ_H ψ`: `f * Δ_H Φ + 2 * α * (max w 0)^(α - 1) * |∇_H w| * |∇_H Φ|`
    have hcont_part : Continuous (fun η : HeisenbergGroupN N ↦
        |f η * HeisenbergGroupN.subLaplacian Φ η| +
          2 * α * (max (affineWeight a b c d η) 0) ^ (α - 1) *
            horizGradNorm (affineWeight a b c d) η * horizGradNorm Φ η) := by
      have hsubΦ_cont : Continuous (HeisenbergGroupN.subLaplacian Φ) := by
        let F := Φ ∘ HeisenbergGroupN.equivProd.symm
        have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hΦ_contDiff.fderiv_right (m := 1) (by norm_num)
        have hH_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
          (hF1.fderiv_right (m := 0) (by norm_num)).continuous
        have heq : HeisenbergGroupN.subLaplacian Φ = fun η : HeisenbergGroupN N ↦
            (∑ j : Fin N,
              (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                  (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
                fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                  (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) +
            4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) *
              fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) (0, 0, 1) (0, 0, 1) +
            4 * ∑ j : Fin N,
              (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                  (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
                η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                  (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) :=
          funext fun η ↦ HeisenbergGroupN.subLaplacian_eq_fderiv hΦ_contDiff.contDiffAt
        rw [heq]
        have hev : Continuous (fun η : HeisenbergGroupN N ↦
            fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)) :=
          hH_cont.comp HeisenbergGroupN.homeomorphProd.continuous
        have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
          continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
        have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
          continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
        have happly : ∀ u v, Continuous (fun η : HeisenbergGroupN N ↦
            fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) u v) := fun u v ↦
          ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
            (((ContinuousLinearMap.apply ℝ _ u).continuous).comp hev)
        have h1 : Continuous (fun η : HeisenbergGroupN N ↦ ∑ j : Fin N,
            (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
              fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) := by
          have : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
              fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                  (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
                fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                  (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0)) :=
            fun j ↦ (happly _ _).add (happly _ _)
          fun_prop
        have h2 : Continuous (fun η : HeisenbergGroupN N ↦
            4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) *
              fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) (0, 0, 1) (0, 0, 1)) :=
          (continuous_const.mul ((hx.norm.pow 2).add (hy.norm.pow 2))).mul (happly _ _)
        have h3 : Continuous (fun η : HeisenbergGroupN N ↦ 4 * ∑ j : Fin N,
            (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
              η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                (EuclideanSpace.single j 1, 0, 0) (0, 0, 1))) := by
          have : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
              η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                  (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
                η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
                  (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) := fun j ↦ by
            have hxj : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
              (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
            have hyj : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
              (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
            exact (hxj.mul (happly _ _)).sub (hyj.mul (happly _ _))
          fun_prop
        exact (h1.add h2).add h3
      have hgradΦ_cont : Continuous (horizGradNorm Φ) := by
        rw [show horizGradNorm Φ = fun η ↦ Real.sqrt (∑ j : Fin N,
            (HeisenbergGroupN.leftFieldX j Φ η ^ 2 + HeisenbergGroupN.leftFieldY j Φ η ^ 2)) from
          funext fun η ↦ by rw [horizGradNorm_def, horizGradNormSq_def]]
        refine Continuous.sqrt ?_
        have hF' : Continuous (fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)) :=
          (hΦ_contDiff.fderiv_right (m := 0) (by norm_num)).continuous
        have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
          continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
        have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
          continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
        have hterm : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
            HeisenbergGroupN.leftFieldX j Φ η ^ 2 + HeisenbergGroupN.leftFieldY j Φ η ^ 2) :=
          fun j ↦ by
            have hXeq : (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldX j Φ η) =
                fun η ↦ fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                    (HeisenbergGroupN.equivProd η) (EuclideanSpace.single j 1, 0, 0) -
                  2 * η.y j * fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                    (HeisenbergGroupN.equivProd η) (0, 0, 1) := funext fun η ↦ by
              rw [HeisenbergGroupN.leftFieldX_eq_fderiv (j := j)
                ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt),
                HeisenbergGroupN.centralDeriv_eq_fderiv
                  ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt)]
            have hYeq : (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldY j Φ η) =
                fun η ↦ fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                    (HeisenbergGroupN.equivProd η) (0, EuclideanSpace.single j 1, 0) +
                  2 * η.x j * fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                    (HeisenbergGroupN.equivProd η) (0, 0, 1) := funext fun η ↦ by
              rw [HeisenbergGroupN.leftFieldY_eq_fderiv (j := j)
                ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt),
                HeisenbergGroupN.centralDeriv_eq_fderiv
                  ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt)]
            simp_rw [congrFun hXeq, congrFun hYeq]
            have hev := hF'.comp HeisenbergGroupN.homeomorphProd.continuous
            have happ : ∀ v, Continuous (fun η : HeisenbergGroupN N ↦
                fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                  (HeisenbergGroupN.equivProd η) v) := fun v ↦
              ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp hev
            have hxj : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
              (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
            have hyj : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
              (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
            fun_prop
        fun_prop
      have hgradw_cont : Continuous (horizGradNorm (affineWeight a b c d)) := by
        rw [show horizGradNorm (affineWeight a b c d) = fun η ↦ Real.sqrt (∑ j : Fin N,
            (HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η ^ 2 +
              HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η ^ 2)) from
          funext fun η ↦ by rw [horizGradNorm_def, horizGradNormSq_def]]
        refine Continuous.sqrt ?_
        have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
          continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
        have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
          continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
        have hterm : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
            HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η ^ 2 +
              HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η ^ 2) := fun j ↦ by
          simp_rw [leftFieldX_affineWeight, leftFieldY_affineWeight]
          have hxj : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
            (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
          have hyj : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
            (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
          fun_prop
        fun_prop
      exact (hf_cont.mul hsubΦ_cont).abs.add
        ((((continuous_const.mul (((continuous_id.max continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith)).comp hw_cont)).mul hgradw_cont).mul hgradΦ_cont))
    obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ η ∈ K,
        |f η * HeisenbergGroupN.subLaplacian Φ η| +
          2 * α * (max (affineWeight a b c d η) 0) ^ (α - 1) *
            horizGradNorm (affineWeight a b c d) η * horizGradNorm Φ η ≤ M₁ := by
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · exact ⟨0, le_rfl, fun η hη ↦ by simp [hKe] at hη⟩
      · obtain ⟨η₀, _, hmax⟩ := hK_comp.exists_isMaxOn hKne hcont_part.continuousOn
        refine ⟨max _ 0, le_max_right _ _, fun η hη ↦ (hmax hη).trans (le_max_left _ _)⟩
    -- Measurability of `subLaplacian ψ` on `Ω`
    have haesm : AEStronglyMeasurable (HeisenbergGroupN.subLaplacian ψ) (volume.restrict Ω) := by
      have hagree : Set.EqOn (HeisenbergGroupN.subLaplacian ψ)
          (fun η ↦ f η * HeisenbergGroupN.subLaplacian Φ η +
            2 * horizGradInner f Φ η +
            Φ η * (α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
              horizGradNormSq (affineWeight a b c d) η)) Ω := fun η hη ↦ by
        have hw_pos : 0 < (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm)
            (HeisenbergGroupN.equivProd η) := hη
        have hf_at : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)
            (HeisenbergGroupN.equivProd η) := by
          have hev : (f ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[𝓝 (HeisenbergGroupN.equivProd η)]
              fun q ↦ ((affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) q) ^ α := by
            filter_upwards [(hw_contDiff.continuous.continuousAt.tendsto).eventually
              (Ioi_mem_nhds hw_pos)] with q hq
            have hq' : 0 < affineWeight a b c d (HeisenbergGroupN.equivProd.symm q) := hq
            change (max (affineWeight a b c d (HeisenbergGroupN.equivProd.symm q)) 0) ^ α =
              (affineWeight a b c d (HeisenbergGroupN.equivProd.symm q)) ^ α
            rw [max_eq_left hq'.le]
          exact ((Real.contDiffAt_rpow_const (Or.inl hw_pos.ne')).comp _
            hw_contDiff.contDiffAt).congr_of_eventuallyEq hev
        rw [subLaplacian_mul hf_at hΦ_contDiff.contDiffAt,
          subLaplacian_affinePowerWeight_eq a b c d hη]
      refine AEStronglyMeasurable.congr ?_ (ae_restrict_of_forall_mem hΩ_open.measurableSet
        fun η hη ↦ (hagree hη).symm)
      -- Every term on the RHS is measurable on `HeisenbergGroupN N`
      have hmeas_w : Measurable (affineWeight a b c d) := hw_cont.measurable
      have hmeas_f : Measurable f := hf_cont.measurable
      have hmeas_Φ : Measurable Φ := hΦ_cont.measurable
      have hmeas_subΦ : Measurable (HeisenbergGroupN.subLaplacian Φ) := by
        rw [show HeisenbergGroupN.subLaplacian Φ = fun η ↦ ∑ j : Fin N,
            (HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j Φ) η +
              HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j Φ) η) from
          funext (HeisenbergGroupN.subLaplacian_def _)]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        have hF' : Continuous (fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)) :=
          (hΦ_contDiff.fderiv_right (m := 0) (by norm_num)).continuous
        have hev := hF'.comp HeisenbergGroupN.homeomorphProd.continuous
        have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
          continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
        have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
          continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
        have hX_cont : Continuous (HeisenbergGroupN.leftFieldX j Φ) := by
          have hXeq : (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldX j Φ η) =
              fun η ↦ fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                  (HeisenbergGroupN.equivProd η) (EuclideanSpace.single j 1, 0, 0) -
                2 * η.y j * fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                  (HeisenbergGroupN.equivProd η) (0, 0, 1) := funext fun η ↦ by
            rw [HeisenbergGroupN.leftFieldX_eq_fderiv (j := j)
              ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt),
              HeisenbergGroupN.centralDeriv_eq_fderiv
                ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt)]
          change Continuous (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldX j Φ η)
          rw [hXeq]
          have happ : ∀ v, Continuous (fun η : HeisenbergGroupN N ↦
              fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                (HeisenbergGroupN.equivProd η) v) := fun v ↦
            ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp hev
          have hyj : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
            (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
          fun_prop
        have hY_cont : Continuous (HeisenbergGroupN.leftFieldY j Φ) := by
          have hYeq : (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldY j Φ η) =
              fun η ↦ fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                  (HeisenbergGroupN.equivProd η) (0, EuclideanSpace.single j 1, 0) +
                2 * η.x j * fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                  (HeisenbergGroupN.equivProd η) (0, 0, 1) := funext fun η ↦ by
            rw [HeisenbergGroupN.leftFieldY_eq_fderiv (j := j)
              ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt),
              HeisenbergGroupN.centralDeriv_eq_fderiv
                ((hΦ_contDiff.differentiable two_ne_zero).differentiableAt)]
          change Continuous (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldY j Φ η)
          rw [hYeq]
          have happ : ∀ v, Continuous (fun η : HeisenbergGroupN N ↦
              fderiv ℝ (Φ ∘ HeisenbergGroupN.equivProd.symm)
                (HeisenbergGroupN.equivProd η) v) := fun v ↦
            ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp hev
          have hxj : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
            (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
          fun_prop
        exact (measurable_leftFieldX hX_cont j).add (measurable_leftFieldY hY_cont j)
      have hmeas_grad_inner : Measurable (horizGradInner f Φ) := by
        rw [show horizGradInner f Φ = fun η ↦ ∑ j : Fin N,
            (HeisenbergGroupN.leftFieldX j f η * HeisenbergGroupN.leftFieldX j Φ η +
              HeisenbergGroupN.leftFieldY j f η * HeisenbergGroupN.leftFieldY j Φ η) from
          funext (horizGradInner_def _ _)]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact ((measurable_leftFieldX hf_cont j).mul (measurable_leftFieldX hΦ_cont j)).add
          ((measurable_leftFieldY hf_cont j).mul (measurable_leftFieldY hΦ_cont j))
      have hmeas_gradw : Measurable (horizGradNormSq (affineWeight a b c d)) := by
        rw [show horizGradNormSq (affineWeight a b c d) = fun η ↦ ∑ j : Fin N,
            (HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η ^ 2 +
              HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η ^ 2) from
          funext (horizGradNormSq_def _)]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact ((measurable_leftFieldX hw_cont j).pow_const 2).add
          ((measurable_leftFieldY hw_cont j).pow_const 2)
      exact (((hmeas_f.mul hmeas_subΦ).add (measurable_const.mul hmeas_grad_inner)).add
        (hmeas_Φ.mul ((measurable_const.mul (hmeas_w.pow_const _)).mul
          hmeas_gradw))).aestronglyMeasurable
    refine ⟨haesm, ?_⟩
    have hK_fin : volume (Ω ∩ K) < ⊤ := by
      have hfin_comp : MeasureTheory.IsFiniteMeasureOnCompacts
          (volume : Measure (HeisenbergGroupN N)) :=
        ⟨fun L hL ↦ by
          rcases hL.isBounded.subset_closedBall (1 : HeisenbergGroupN N) with ⟨r, hr⟩
          have hr0 : 0 ≤ max r 0 := le_max_right r 0
          refine (measure_mono (hr.trans (Metric.closedBall_subset_closedBall
            (le_max_left r 0)))).trans_lt ?_
          rw [HeisenbergGroupN.volume_closedBall_eq 1 hr0]
          exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top N)
            ENNReal.ofReal_lt_top⟩
      exact (measure_mono Set.inter_subset_right).trans_lt hK_comp.measure_lt_top
    have hw_lt := lintegral_affineWeight_rpow_sub_two_lt_top (d := d) hα habc hK_comp
    have hbound_pt : ∀ η ∈ Ω,
        ‖HeisenbergGroupN.subLaplacian ψ η‖ₑ ≤
          (Ω ∩ K).indicator (fun ξ ↦
            ENNReal.ofReal M₁ + ENNReal.ofReal (α * (α - 1) * M₀) *
              ENNReal.ofReal (affineWeight a b c d ξ ^ (α - 2))) η := by
      intro η hηΩ
      by_cases hηK : η ∈ K
      · have hηΩK : η ∈ Ω ∩ K := ⟨hηΩ, hηK⟩
        rw [Set.indicator_of_mem hηΩK]
        have hw_pos : 0 < (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm)
            (HeisenbergGroupN.equivProd η) := hηΩ
        have hf_at : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)
            (HeisenbergGroupN.equivProd η) := by
          have hev : (f ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[𝓝 (HeisenbergGroupN.equivProd η)]
              fun q ↦ ((affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) q) ^ α := by
            filter_upwards [(hw_contDiff.continuous.continuousAt.tendsto).eventually
              (Ioi_mem_nhds hw_pos)] with q hq
            have hq' : 0 < affineWeight a b c d (HeisenbergGroupN.equivProd.symm q) := hq
            change (max (affineWeight a b c d (HeisenbergGroupN.equivProd.symm q)) 0) ^ α =
              (affineWeight a b c d (HeisenbergGroupN.equivProd.symm q)) ^ α
            rw [max_eq_left hq'.le]
          exact ((Real.contDiffAt_rpow_const (Or.inl hw_pos.ne')).comp _
            hw_contDiff.contDiffAt).congr_of_eventuallyEq hev
        have hsub_eq := subLaplacian_mul hf_at hΦ_contDiff.contDiffAt
        rw [subLaplacian_affinePowerWeight_eq a b c d hηΩ] at hsub_eq
        have hcs : |2 * horizGradInner f Φ η| ≤
            2 * α * (max (affineWeight a b c d η) 0) ^ (α - 1) *
              horizGradNorm (affineWeight a b c d) η * horizGradNorm Φ η := by
          rw [abs_mul, abs_of_pos zero_lt_two]
          calc 2 * |horizGradInner f Φ η|
              ≤ 2 * (horizGradNorm f η * horizGradNorm Φ η) :=
                mul_le_mul_of_nonneg_left (abs_horizGradInner_le f Φ η) zero_le_two
            _ = 2 * α * (max (affineWeight a b c d η) 0) ^ (α - 1) *
                  horizGradNorm (affineWeight a b c d) η * horizGradNorm Φ η := by
                rw [horizGradNorm_affinePowerWeight (by linarith) a b c d hηΩ,
                  max_eq_left (le_of_lt hηΩ)]
                ring
        have habs_le : |HeisenbergGroupN.subLaplacian ψ η| ≤
            M₁ + (α * (α - 1) * M₀) * affineWeight a b c d η ^ (α - 2) := by
          rw [hsub_eq]
          have htri1 := abs_add_le
            (f η * HeisenbergGroupN.subLaplacian Φ η + 2 * horizGradInner f Φ η)
            (Φ η * (α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
              horizGradNormSq (affineWeight a b c d) η))
          have htri2 := abs_add_le (f η * HeisenbergGroupN.subLaplacian Φ η)
            (2 * horizGradInner f Φ η)
          have hterm3_nn : 0 ≤ Φ η * (α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
              horizGradNormSq (affineWeight a b c d) η) :=
            mul_nonneg (Real.rpow_nonneg (hφ_nonneg η) _)
              (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
                (Real.rpow_nonneg (le_of_lt hηΩ) _)) (horizGradNormSq_nonneg _ _))
          have hterm3_le : Φ η * (α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
              horizGradNormSq (affineWeight a b c d) η) ≤
              (α * (α - 1) * M₀) * affineWeight a b c d η ^ (α - 2) := by
            have hgb : gBound η ≤ M₀ := hM₀.2 η hηK
            have heq3 : Φ η * (α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
                horizGradNormSq (affineWeight a b c d) η) =
                α * (α - 1) * gBound η * affineWeight a b c d η ^ (α - 2) := by
              dsimp only [gBound]; ring
            rw [heq3]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgb (mul_nonneg (by linarith) (by linarith)))
              (Real.rpow_nonneg (le_of_lt hηΩ) _)
          rw [abs_of_nonneg hterm3_nn] at htri1
          have hM1_le := hM₁.2 η hηK
          linarith
        rw [Real.eNorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal habs_le).trans ?_
        rw [ENNReal.ofReal_add hM₁.1 (mul_nonneg
          (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM₀.1)
          (Real.rpow_nonneg (le_of_lt hηΩ) _)),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM₀.1)]
      · have hnot : η ∉ Ω ∩ K := fun h ↦ hηK h.2
        rw [Set.indicator_of_notMem hnot, hsupp_zero η hηK, eNorm_zero]
    calc ∫⁻ η in Ω, ‖HeisenbergGroupN.subLaplacian ψ η‖ₑ
        ≤ ∫⁻ η in Ω, (Ω ∩ K).indicator (fun ξ ↦
            ENNReal.ofReal M₁ + ENNReal.ofReal (α * (α - 1) * M₀) *
              ENNReal.ofReal (affineWeight a b c d ξ ^ (α - 2))) η :=
          setLIntegral_mono' hΩ_open.measurableSet hbound_pt
      _ ≤ ∫⁻ η, (Ω ∩ K).indicator (fun ξ ↦
            ENNReal.ofReal M₁ + ENNReal.ofReal (α * (α - 1) * M₀) *
              ENNReal.ofReal (affineWeight a b c d ξ ^ (α - 2))) η :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ η in Ω ∩ K, (ENNReal.ofReal M₁ + ENNReal.ofReal (α * (α - 1) * M₀) *
            ENNReal.ofReal (affineWeight a b c d η ^ (α - 2))) :=
          lintegral_indicator (hΩ_open.measurableSet.inter hK_comp.measurableSet) _
      _ = ENNReal.ofReal M₁ * volume (Ω ∩ K) +
            ENNReal.ofReal (α * (α - 1) * M₀) *
              ∫⁻ η in Ω ∩ K, ENNReal.ofReal (affineWeight a b c d η ^ (α - 2)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul _ ((hw_cont.measurable.pow_const _).ennreal_ofReal)]
      _ < ⊤ :=
          ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_lt⟩
  exact ⟨hψ_contDiff1, hψ_supp, hψ_nonneg, hψ_out, hψ_contDiffOn, hψ_frontier, hψ_int⟩

end HalfSpaceAdmissibility

end Papers.arxiv_2106_01724
