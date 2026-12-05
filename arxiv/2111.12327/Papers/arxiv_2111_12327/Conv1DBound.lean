module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12327.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Weighted `L²` 1D Convolution Bounds for Salem Decay

Analytic 1D convolution decay and weighted $L^2$ bounds for Section 3.2 of Guo-Dong Hong and
Chun-Yen Shen, *The Group Action Method and Radial Projection* (`arXiv:2111.12327`, lines 777–809):

1. **Pointwise 1D convolution decay (`norm_conv1d_le_of_decay`)**: for `1 < α < 2`, any continuous
   `f, g : ℝ → ℂ` satisfying `‖f t‖, ‖g t‖ ≤ C * (1 + |t|) ^ (-α / 2)` satisfy
   `‖∫ u, f u * g (t - u)‖ ≤ K(α, C) * (1 + |t|) ^ (1 - α)`.
2. **Weighted `L²` 1D convolution bound (`integral_conv1d_sq_mul_rpow_le`)**: when additionally
   `0 < s < 2` and `2 * α + s > 4`,
   `∫ t, ‖∫ u, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s) ≤ M(α, s, C)`.

## Main declarations

- `Papers.arxiv_2111_12327.norm_conv1d_le_of_decay`: pointwise decay `(1 + |t|) ^ (1 - α)` for
  1D convolutions of `(1 + |t|) ^ (-α / 2)`-decaying continuous functions (`1 < α < 2`).
- `Papers.arxiv_2111_12327.integral_conv1d_sq_mul_rpow_le`: uniform weighted $L^2$ bound for 1D
  convolutions when `1 < α < 2`, `0 < s < 2`, and `2 * α + s > 4`.

## Source correspondence

- `main.tex` (Section 3.2, lines 782–809):
  `norm_conv1d_le_of_decay`, `integral_conv1d_sq_mul_rpow_le`.

## Formalization Notes

None (the convolution estimate covers the full range `0 < s < 2` with `2 * α + s > 4`, avoiding
the Hölder/Young exponent gaps in `main.tex` lines 795–809; see `README.md#formalization-notes`).
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2111_12327

section Conv1DBound

private lemma integral_Ioc_one_add_rpow {a T : ℝ} (ha : -1 < a) (hT : 0 ≤ T) :
    ∫ u in Ioc (0 : ℝ) T, (1 + u) ^ a = ((1 + T) ^ (a + 1) - 1) / (a + 1) := by
  rw [← intervalIntegral.integral_of_le hT]
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun x : ℝ ↦ x ^ a) (1 : ℝ) (a := 0) (b := T)
  simp only [add_zero] at hcomp
  rw [hcomp, integral_rpow (Or.inl ha), Real.one_rpow]

private lemma integral_Ioi_one_add_rpow {a T : ℝ} (ha : a < -1) (hT : 0 ≤ T) :
    IntegrableOn (fun u : ℝ ↦ (1 + u) ^ a) (Ioi T) ∧
    ∫ u in Ioi T, (1 + u) ^ a = (1 + T) ^ (a + 1) / (-(a + 1)) := by
  have h1T : 0 < 1 + T := by linarith
  have himg : (fun u : ℝ ↦ 1 + u) '' Ioi T = Ioi (1 + T) := by
    ext v
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; linarith
    · intro hv; exact ⟨v - 1, by linarith, add_sub_cancel 1 v⟩
  have hderiv : ∀ u ∈ Ioi T,
      HasFDerivWithinAt (fun u : ℝ ↦ 1 + u)
        (ContinuousLinearMap.toSpanSingleton ℝ 1) (Ioi T) u :=
    fun u _ ↦ by simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ 1 + u) (Ioi T) := fun _ _ _ _ h ↦ add_left_cancel h
  have hint_shift : IntegrableOn (fun v : ℝ ↦ v ^ a) (Ioi (1 + T)) :=
    integrableOn_Ioi_rpow_of_lt ha h1T
  have hint : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ a) (Ioi T) := by
    have h := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume measurableSet_Ioi hderiv hinj (fun v : ℝ ↦ v ^ a)).mp (by rwa [himg])
    simpa using h
  have hval : ∫ u in Ioi T, (1 + u) ^ a = (1 + T) ^ (a + 1) / (-(a + 1)) := by
    have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      volume measurableSet_Ioi hderiv hinj (fun v : ℝ ↦ v ^ a)
    rw [himg, integral_Ioi_rpow_of_lt ha h1T] at h
    simp only [ContinuousLinearMap.det_toSpanSingleton, abs_one, one_smul] at h
    have h' : (1 + T) ^ (a + 1) / -(a + 1) = ∫ t in Ioi T, (1 + t) ^ a := by
      rw [← h, add_comm a 1, div_eq_mul_inv, inv_neg]
      ring
    exact h'.symm
  exact ⟨hint, hval⟩

private lemma integrable_of_integrableOn_Iio_Ioi {f : ℝ → ℝ}
    (hIio : IntegrableOn f (Iio 0)) (hIoi : IntegrableOn f (Ioi 0)) :
    Integrable f := by
  have hunion : IntegrableOn f (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) := hIio.union hIoi
  have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext u
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact lt_or_lt_iff_ne
  have hae : ({0} : Set ℝ)ᶜ =ᵐ[volume] (univ : Set ℝ) := by
    rw [ae_eq_univ]
    simp
  rw [hcompl] at hunion
  exact integrableOn_univ.mp (hunion.congr_set_ae hae.symm)

/-- **1D convolution pointwise decay**: if `1 < α < 2`, `C ≥ 0`, and continuous `f, g : ℝ → ℂ`
satisfy `‖f t‖, ‖g t‖ ≤ C * (1 + |t|) ^ (-α / 2)`, then
`‖∫ u, f u * g (t - u)‖ ≤ K(α, C) * (1 + |t|) ^ (1 - α)` for every `t : ℝ`. -/
theorem norm_conv1d_le_of_decay {α C : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f g : ℝ → ℂ), Continuous f → Continuous g →
      (∀ t : ℝ, ‖f t‖ ≤ C * (1 + |t|) ^ (-α / 2)) →
      (∀ t : ℝ, ‖g t‖ ≤ C * (1 + |t|) ^ (-α / 2)) →
      ∀ t : ℝ, ‖∫ u : ℝ, f u * g (t - u)‖ ≤ K * (1 + |t|) ^ (1 - α) := by
  let K₀ : ℝ := 4 * ((2 : ℝ) ^ (α / 2) / (1 - α / 2) + (2 : ℝ) ^ (α - 1) / (α - 1))
  have hK₀ : 0 ≤ K₀ := by
    have h1 : 0 < 1 - α / 2 := by linarith
    have h2 : 0 < α - 1 := by linarith
    positivity
  refine ⟨C ^ 2 * K₀, by positivity, fun f g hf hg hf_dec hg_dec t ↦ ?_⟩
  let T : ℝ := |t|
  have hT : 0 ≤ T := abs_nonneg t
  have h1T : 0 < 1 + T := by linarith
  let h₁ : ℝ → ℝ := fun u ↦
    if |u| ≤ T / 2 then (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) * (1 + |u|) ^ (-α / 2)
    else (1 + |u|) ^ (-α)
  have hh₁_nonneg : ∀ u : ℝ, 0 ≤ h₁ u := fun u ↦ by
    dsimp only [h₁]
    split_ifs
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg h1T.le _))
        (Real.rpow_nonneg (by linarith [abs_nonneg u]) _)
    · exact Real.rpow_nonneg (by linarith [abs_nonneg u]) _
  have hh₁_even : ∀ u : ℝ, h₁ (-u) = h₁ u := fun u ↦ by simp [h₁]
  have hh₁_Ioi_int : IntegrableOn h₁ (Ioi (0 : ℝ)) := by
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) (T / 2) ∪ Ioi (T / 2) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hsplit]
    have hlow : IntegrableOn h₁ (Ioc (0 : ℝ) (T / 2)) := by
      have hc : ContinuousOn (fun u : ℝ ↦
          (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) * (1 + u) ^ (-α / 2)) (Icc 0 (T / 2)) :=
        ContinuousOn.mul continuousOn_const
          ((continuousOn_const.add continuousOn_id).rpow_const fun u hu ↦
            Or.inl (by change 1 + u ≠ 0; linarith [hu.1]))
      refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun u hu ↦ ?_) measurableSet_Ioc
      simp only [h₁, abs_of_pos hu.1, hu.2, ↓reduceIte]
    have hhigh : IntegrableOn h₁ (Ioi (T / 2)) := by
      have hi := (integral_Ioi_one_add_rpow (a := -α) (T := T / 2) (by linarith) (by linarith)).1
      refine hi.congr_fun (fun u (hu : T / 2 < u) ↦ ?_) measurableSet_Ioi
      have hu0 : 0 < u := lt_of_le_of_lt (by linarith) hu
      simp only [h₁, abs_of_pos hu0, not_le.mpr hu, ↓reduceIte]
    exact hlow.union hhigh
  have hh₁_int : Integrable h₁ := by
    have hneg : IntegrableOn h₁ (Iio (0 : ℝ)) := by
      have himg : Neg.neg '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by rw [Set.image_neg_Ioi, neg_zero]
      have hderiv : ∀ u ∈ Ioi (0 : ℝ),
          HasFDerivWithinAt (Neg.neg : ℝ → ℝ)
            (ContinuousLinearMap.toSpanSingleton ℝ (-1)) (Ioi 0) u :=
        fun u _ ↦ ((by simpa using (hasDerivAt_neg u : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) u) :
          HasDerivAt (Neg.neg : ℝ → ℝ) (-1) u)).hasFDerivAt.hasFDerivWithinAt
      have hinj : InjOn (Neg.neg : ℝ → ℝ) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ neg_injective h
      rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        volume measurableSet_Ioi hderiv hinj h₁]
      simpa [hh₁_even] using hh₁_Ioi_int
    exact integrable_of_integrableOn_Iio_Ioi hneg hh₁_Ioi_int
  have hh₁_val : ∫ u : ℝ, h₁ u ≤ (K₀ / 2) * (1 + T) ^ (1 - α) := by
    have hsplit_all : (∫ u : ℝ, h₁ u) = 2 * ∫ u in Ioi (0 : ℝ), h₁ u := by
      have h1 : (∫ u : ℝ, h₁ u) = (∫ u in Iic (0 : ℝ), h₁ u) + (∫ u in Ioi (0 : ℝ), h₁ u) := by
        rw [← Set.compl_Iic]
        exact (integral_add_compl measurableSet_Iic hh₁_int).symm
      have h2 : (∫ u in Iic (0 : ℝ), h₁ u) = ∫ u in Ioi (0 : ℝ), h₁ u := by
        rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
        have himg : Neg.neg '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by rw [Set.image_neg_Ioi, neg_zero]
        have hderiv : ∀ u ∈ Ioi (0 : ℝ),
            HasFDerivWithinAt (Neg.neg : ℝ → ℝ)
              (ContinuousLinearMap.toSpanSingleton ℝ (-1)) (Ioi 0) u :=
          fun u _ ↦ ((by simpa using (hasDerivAt_neg u : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) u) :
            HasDerivAt (Neg.neg : ℝ → ℝ) (-1) u)).hasFDerivAt.hasFDerivWithinAt
        have hinj : InjOn (Neg.neg : ℝ → ℝ) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ neg_injective h
        rw [← himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
          volume measurableSet_Ioi hderiv hinj h₁]
        simp [hh₁_even]
      linarith
    have hsplit_pos : (∫ u in Ioi (0 : ℝ), h₁ u) =
        (∫ u in Ioc (0 : ℝ) (T / 2), h₁ u) + (∫ u in Ioi (T / 2), h₁ u) := by
      have hU : Ioi (0 : ℝ) = Ioc (0 : ℝ) (T / 2) ∪ Ioi (T / 2) :=
        (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
      rw [hU, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hh₁_Ioi_int.mono_set (hU ▸ subset_union_left))
        (hh₁_Ioi_int.mono_set (hU ▸ subset_union_right))]
    have hlow_le : (∫ u in Ioc (0 : ℝ) (T / 2), h₁ u) ≤
        ((2 : ℝ) ^ (α / 2) / (1 - α / 2)) * (1 + T) ^ (1 - α) := by
      have heq : (∫ u in Ioc (0 : ℝ) (T / 2), h₁ u) =
          (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) *
            ∫ u in Ioc (0 : ℝ) (T / 2), (1 + u) ^ (-α / 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        simp only [h₁, abs_of_pos hu.1, hu.2, ↓reduceIte]
      rw [heq, integral_Ioc_one_add_rpow (by linarith) (by linarith)]
      have h1a : 0 < -α / 2 + 1 := by linarith
      have hsub : ((1 + T / 2) ^ (-α / 2 + 1) - 1) / (-α / 2 + 1) ≤
          (1 + T) ^ (1 - α / 2) / (1 - α / 2) := by
        rw [show -α / 2 + 1 = 1 - α / 2 by ring]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        calc
          (1 + T / 2) ^ (1 - α / 2) - 1 ≤ (1 + T / 2) ^ (1 - α / 2) := by linarith
          _ ≤ (1 + T) ^ (1 - α / 2) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      calc
        (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) *
            (((1 + T / 2) ^ (-α / 2 + 1) - 1) / (-α / 2 + 1))
            ≤ (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) *
                ((1 + T) ^ (1 - α / 2) / (1 - α / 2)) :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = ((2 : ℝ) ^ (α / 2) / (1 - α / 2)) *
              ((1 + T) ^ (-α / 2) * (1 + T) ^ (1 - α / 2)) := by ring
        _ = ((2 : ℝ) ^ (α / 2) / (1 - α / 2)) * (1 + T) ^ (1 - α) := by
              rw [← Real.rpow_add h1T]
              congr 2
              ring
    have hhigh_le : (∫ u in Ioi (T / 2), h₁ u) ≤
        ((2 : ℝ) ^ (α - 1) / (α - 1)) * (1 + T) ^ (1 - α) := by
      have heq : (∫ u in Ioi (T / 2), h₁ u) = ∫ u in Ioi (T / 2), (1 + u) ^ (-α) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : T / 2 < u) ↦ ?_
        have hu0 : 0 < u := lt_of_le_of_lt (by linarith) hu
        simp only [h₁, abs_of_pos hu0, not_le.mpr hu, ↓reduceIte]
      rw [heq, (integral_Ioi_one_add_rpow (a := -α) (T := T / 2) (by linarith) (by linarith)).2,
        show -(-α + 1) = α - 1 by ring, show -α + 1 = 1 - α by ring]
      have hge : (1 + T) / 2 ≤ 1 + T / 2 := by linarith
      have hrp : (1 + T / 2) ^ (1 - α) ≤ ((1 + T) / 2) ^ (1 - α) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hge (by linarith)
      have hdiv : ((1 + T) / 2) ^ (1 - α) = (2 : ℝ) ^ (α - 1) * (1 + T) ^ (1 - α) := by
        rw [Real.div_rpow h1T.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          show -(1 - α) = α - 1 by ring, mul_comm]
      rw [hdiv] at hrp
      calc
        (1 + T / 2) ^ (1 - α) / (α - 1)
            ≤ ((2 : ℝ) ^ (α - 1) * (1 + T) ^ (1 - α)) / (α - 1) :=
              div_le_div_of_nonneg_right hrp (by linarith)
        _ = ((2 : ℝ) ^ (α - 1) / (α - 1)) * (1 + T) ^ (1 - α) := by ring
    rw [hsplit_all, hsplit_pos]
    calc
      2 * ((∫ u in Ioc (0 : ℝ) (T / 2), h₁ u) + (∫ u in Ioi (T / 2), h₁ u))
          ≤ 2 * (((2 : ℝ) ^ (α / 2) / (1 - α / 2)) * (1 + T) ^ (1 - α) +
              ((2 : ℝ) ^ (α - 1) / (α - 1)) * (1 + T) ^ (1 - α)) := by linarith
      _ = (K₀ / 2) * (1 + T) ^ (1 - α) := by simp only [K₀]; ring
  have hdom_pt : ∀ u : ℝ, ‖f u * g (t - u)‖ ≤ C ^ 2 * (h₁ u + h₁ (t - u)) := by
    intro u
    have hfg : ‖f u * g (t - u)‖ ≤
        C ^ 2 * ((1 + |u|) ^ (-α / 2) * (1 + |t - u|) ^ (-α / 2)) := by
      rw [norm_mul]
      calc
        ‖f u‖ * ‖g (t - u)‖
            ≤ (C * (1 + |u|) ^ (-α / 2)) * (C * (1 + |t - u|) ^ (-α / 2)) :=
              mul_le_mul (hf_dec u) (hg_dec (t - u)) (norm_nonneg _) (by positivity)
        _ = C ^ 2 * ((1 + |u|) ^ (-α / 2) * (1 + |t - u|) ^ (-α / 2)) := by ring
    refine hfg.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
    rcases le_total |u| |t - u| with hle | hle
    · refine le_add_of_le_of_nonneg ?_ (hh₁_nonneg (t - u))
      dsimp only [h₁]
      split_ifs with hu
      · have htu : T / 2 ≤ |t - u| := by
          have htri : |t| ≤ |u| + |t - u| := by simpa [add_sub_cancel] using abs_add_le u (t - u)
          linarith
        have h1tu : (1 + T) / 2 ≤ 1 + |t - u| := by linarith
        have hrp : (1 + |t - u|) ^ (-α / 2) ≤ (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) := by
          calc
            (1 + |t - u|) ^ (-α / 2)
                ≤ ((1 + T) / 2) ^ (-α / 2) :=
                  Real.rpow_le_rpow_of_nonpos (by linarith) h1tu (by linarith)
            _ = (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) := by
                  rw [Real.div_rpow h1T.le zero_le_two, div_eq_mul_inv,
                    ← Real.rpow_neg zero_le_two, show -(-α / 2) = α / 2 by ring, mul_comm]
        calc
          (1 + |u|) ^ (-α / 2) * (1 + |t - u|) ^ (-α / 2)
              ≤ (1 + |u|) ^ (-α / 2) * ((2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2)) :=
                mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (by linarith [abs_nonneg u]) _)
          _ = (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) * (1 + |u|) ^ (-α / 2) := by ring
      · have hrp : (1 + |t - u|) ^ (-α / 2) ≤ (1 + |u|) ^ (-α / 2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg u]) (by linarith) (by linarith)
        calc
          (1 + |u|) ^ (-α / 2) * (1 + |t - u|) ^ (-α / 2)
              ≤ (1 + |u|) ^ (-α / 2) * (1 + |u|) ^ (-α / 2) :=
                mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (by linarith [abs_nonneg u]) _)
          _ = (1 + |u|) ^ (-α) := by
                rw [← Real.rpow_add (by linarith [abs_nonneg u])]
                congr 1; ring
    · refine le_add_of_nonneg_of_le (hh₁_nonneg u) ?_
      dsimp only [h₁]
      split_ifs with htu
      · have hu : T / 2 ≤ |u| := by
          have htri : |t| ≤ |u| + |t - u| := by simpa [add_sub_cancel] using abs_add_le u (t - u)
          linarith
        have h1u : (1 + T) / 2 ≤ 1 + |u| := by linarith
        have hrp : (1 + |u|) ^ (-α / 2) ≤ (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) := by
          calc
            (1 + |u|) ^ (-α / 2)
                ≤ ((1 + T) / 2) ^ (-α / 2) :=
                  Real.rpow_le_rpow_of_nonpos (by linarith) h1u (by linarith)
            _ = (2 : ℝ) ^ (α / 2) * (1 + T) ^ (-α / 2) := by
                  rw [Real.div_rpow h1T.le zero_le_two, div_eq_mul_inv,
                    ← Real.rpow_neg zero_le_two, show -(-α / 2) = α / 2 by ring, mul_comm]
        exact mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg (by linarith [abs_nonneg (t - u)]) _)
      · have hrp : (1 + |u|) ^ (-α / 2) ≤ (1 + |t - u|) ^ (-α / 2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg (t - u)]) (by linarith) (by linarith)
        calc
          (1 + |u|) ^ (-α / 2) * (1 + |t - u|) ^ (-α / 2)
              ≤ (1 + |t - u|) ^ (-α / 2) * (1 + |t - u|) ^ (-α / 2) :=
                mul_le_mul_of_nonneg_right hrp
                  (Real.rpow_nonneg (by linarith [abs_nonneg (t - u)]) _)
          _ = (1 + |t - u|) ^ (-α) := by
                rw [← Real.rpow_add (by linarith [abs_nonneg (t - u)])]
                congr 1; ring
  have hh₁_shift_int : Integrable (fun u : ℝ ↦ h₁ (t - u)) := by
    simpa [hh₁_even] using (hh₁_int.comp_sub_left t)
  have hh₁_shift_eq : ∫ u : ℝ, h₁ (t - u) = ∫ u : ℝ, h₁ u := integral_sub_left_eq_self h₁ volume t
  calc
    ‖∫ u : ℝ, f u * g (t - u)‖
        ≤ ∫ u : ℝ, ‖f u * g (t - u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, C ^ 2 * (h₁ u + h₁ (t - u)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((hh₁_int.add hh₁_shift_int).const_mul _) (ae_of_all _ hdom_pt)
    _ = C ^ 2 * (2 * ∫ u : ℝ, h₁ u) := by
          rw [integral_const_mul, integral_add hh₁_int hh₁_shift_int, hh₁_shift_eq, two_mul]
    _ ≤ C ^ 2 * (2 * ((K₀ / 2) * (1 + T) ^ (1 - α))) := by gcongr
    _ = C ^ 2 * K₀ * (1 + |t|) ^ (1 - α) := by simp only [T]; ring

/-- **Weighted `L²` 1D convolution bound (`arXiv:2111.12327`, Section 3.2)**:
for `1 < α < 2`, `0 < s < 2`, `2 * α + s > 4`, and `C ≥ 0`, there is a constant `M ≥ 0` such that
for all continuous `f, g : ℝ → ℂ` satisfying `‖f t‖, ‖g t‖ ≤ C * (1 + |t|) ^ (-α / 2)`,
`∫ t : ℝ, ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s) ≤ M`. -/
theorem integral_conv1d_sq_mul_rpow_le {α s C : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (_hs0 : 0 < s) (hs2 : s < 2) (hαs : 4 < 2 * α + s) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f g : ℝ → ℂ), Continuous f → Continuous g →
      (∀ t : ℝ, ‖f t‖ ≤ C * (1 + |t|) ^ (-α / 2)) →
      (∀ t : ℝ, ‖g t‖ ≤ C * (1 + |t|) ^ (-α / 2)) →
      Integrable (fun t : ℝ ↦ ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s)) ∧
      ∫ t : ℝ, ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s) ≤ M := by
  obtain ⟨K, hK, hconv⟩ := norm_conv1d_le_of_decay hα1 hα2 hC
  let w : ℝ → ℝ := fun t ↦ if |t| ≤ 1 then |t| ^ (1 - s) else |t| ^ (3 - 2 * α - s)
  have hw_even : ∀ t : ℝ, w (-t) = w t := fun t ↦ by simp [w]
  have hw_Ioi : IntegrableOn w (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), w t = (2 - s)⁻¹ + (2 * α + s - 4)⁻¹ := by
    have hU : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hlow_int : IntegrableOn (fun t : ℝ ↦ t ^ (1 - s)) (Ioc (0 : ℝ) 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    have hhigh_int : IntegrableOn (fun t : ℝ ↦ t ^ (3 - 2 * α - s)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hlow_w : IntegrableOn w (Ioc (0 : ℝ) 1) :=
      hlow_int.congr_fun (fun t ht ↦ by simp [w, abs_of_pos ht.1, ht.2]) measurableSet_Ioc
    have hhigh_w : IntegrableOn w (Ioi (1 : ℝ)) :=
      hhigh_int.congr_fun (fun t ht ↦ by
        simp [w, abs_of_pos (lt_trans zero_lt_one ht), not_le.mpr ht]) measurableSet_Ioi
    have htot : IntegrableOn w (Ioi (0 : ℝ)) := hU ▸ hlow_w.union hhigh_w
    have hval : ∫ t in Ioi (0 : ℝ), w t = (2 - s)⁻¹ + (2 * α + s - 4)⁻¹ := by
      rw [hU, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlow_w hhigh_w]
      have h1 : (∫ t in Ioc (0 : ℝ) 1, w t) = (2 - s)⁻¹ := by
        have heq : (∫ t in Ioc (0 : ℝ) 1, w t) = ∫ t in Ioc (0 : ℝ) 1, t ^ (1 - s) :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
            simp [w, abs_of_pos ht.1, ht.2]
        rw [heq, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith)),
          show 1 - s + 1 = 2 - s by ring, Real.one_rpow,
          Real.zero_rpow (by linarith), sub_zero, one_div]
      have h2 : (∫ t in Ioi (1 : ℝ), w t) = (2 * α + s - 4)⁻¹ := by
        have heq : (∫ t in Ioi (1 : ℝ), w t) = ∫ t in Ioi (1 : ℝ), t ^ (3 - 2 * α - s) :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            simp [w, abs_of_pos (lt_trans zero_lt_one ht), not_le.mpr ht]
        rw [heq, integral_Ioi_rpow_of_lt (a := 3 - 2 * α - s) (by linarith) zero_lt_one,
          Real.one_rpow]
        have hexp : 3 - 2 * α - s + 1 = -(2 * α + s - 4) := by ring
        rw [hexp, neg_div_neg_eq, one_div]
      rw [h1, h2]
    exact ⟨htot, hval⟩
  have hw_int : Integrable w := by
    have hneg : IntegrableOn w (Iio (0 : ℝ)) := by
      have himg : Neg.neg '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by rw [Set.image_neg_Ioi, neg_zero]
      have hderiv : ∀ u ∈ Ioi (0 : ℝ),
          HasFDerivWithinAt (Neg.neg : ℝ → ℝ)
            (ContinuousLinearMap.toSpanSingleton ℝ (-1)) (Ioi 0) u :=
        fun u _ ↦ ((by simpa using (hasDerivAt_neg u : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) u) :
          HasDerivAt (Neg.neg : ℝ → ℝ) (-1) u)).hasFDerivAt.hasFDerivWithinAt
      have hinj : InjOn (Neg.neg : ℝ → ℝ) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ neg_injective h
      rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        volume measurableSet_Ioi hderiv hinj w]
      simpa [hw_even] using hw_Ioi.1
    exact integrable_of_integrableOn_Iio_Ioi hneg hw_Ioi.1
  have hw_val : ∫ t : ℝ, w t = 2 * ((2 - s)⁻¹ + (2 * α + s - 4)⁻¹) := by
    have h1 : (∫ t : ℝ, w t) = (∫ t in Iic (0 : ℝ), w t) + (∫ t in Ioi (0 : ℝ), w t) := by
      rw [← Set.compl_Iic]
      exact (integral_add_compl measurableSet_Iic hw_int).symm
    have h2 : (∫ t in Iic (0 : ℝ), w t) = ∫ t in Ioi (0 : ℝ), w t := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
      have himg : Neg.neg '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by rw [Set.image_neg_Ioi, neg_zero]
      have hderiv : ∀ u ∈ Ioi (0 : ℝ),
          HasFDerivWithinAt (Neg.neg : ℝ → ℝ)
            (ContinuousLinearMap.toSpanSingleton ℝ (-1)) (Ioi 0) u :=
        fun u _ ↦ ((by simpa using (hasDerivAt_neg u : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) u) :
          HasDerivAt (Neg.neg : ℝ → ℝ) (-1) u)).hasFDerivAt.hasFDerivWithinAt
      have hinj : InjOn (Neg.neg : ℝ → ℝ) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ neg_injective h
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
        volume measurableSet_Ioi hderiv hinj w]
      simp [hw_even]
    rw [h1, h2, hw_Ioi.2]
    ring
  let M : ℝ := K ^ 2 * (2 * ((2 - s)⁻¹ + (2 * α + s - 4)⁻¹))
  have hM : 0 ≤ M := by
    have h1 : 0 < 2 - s := by linarith
    have h2 : 0 < 2 * α + s - 4 := by linarith
    positivity
  refine ⟨M, hM, fun f g hf hg hf_dec hg_dec ↦ ?_⟩
  have hpt : ∀ t : ℝ, ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s) ≤ K ^ 2 * w t := by
    intro t
    have h1 : ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 ≤ K ^ 2 * (1 + |t|) ^ (2 - 2 * α) := by
      calc
        ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2
            ≤ (K * (1 + |t|) ^ (1 - α)) ^ 2 := by
              gcongr
              exact hconv f g hf hg hf_dec hg_dec t
        _ = K ^ 2 * ((1 + |t|) ^ (1 - α) * (1 + |t|) ^ (1 - α)) := by ring
        _ = K ^ 2 * (1 + |t|) ^ (2 - 2 * α) := by
              rw [← Real.rpow_add (by linarith [abs_nonneg t])]
              congr 2; ring
    have h2 : (1 + |t|) ^ (2 - 2 * α) * |t| ^ (1 - s) ≤ w t := by
      dsimp only [w]
      split_ifs with ht
      · have hle1 : (1 + |t|) ^ (2 - 2 * α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by linarith)
        exact (mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg (abs_nonneg t) _)).trans_eq
          (one_mul _)
      · push Not at ht
        have ht_pos : 0 < |t| := lt_trans zero_lt_one ht
        have hle : (1 + |t|) ^ (2 - 2 * α) ≤ |t| ^ (2 - 2 * α) :=
          Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by linarith)
        calc
          (1 + |t|) ^ (2 - 2 * α) * |t| ^ (1 - s)
              ≤ |t| ^ (2 - 2 * α) * |t| ^ (1 - s) :=
                mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg t) _)
          _ = |t| ^ (3 - 2 * α - s) := by
                rw [← Real.rpow_add ht_pos]
                congr 1; ring
    calc
      ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s)
          ≤ (K ^ 2 * (1 + |t|) ^ (2 - 2 * α)) * |t| ^ (1 - s) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg t) _)
      _ = K ^ 2 * ((1 + |t|) ^ (2 - 2 * α) * |t| ^ (1 - s)) := by ring
      _ ≤ K ^ 2 * w t := mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s)) volume := by
    have hconv_meas : StronglyMeasurable (fun t : ℝ ↦ ∫ u : ℝ, f u * g (t - u)) :=
      StronglyMeasurable.integral_prod_right
        ((hf.comp continuous_snd).mul
          (hg.comp (continuous_fst.sub continuous_snd))).stronglyMeasurable
    exact ((hconv_meas.norm.pow 2).measurable.mul
      (continuous_abs.measurable.pow_const (1 - s))).aestronglyMeasurable
  have hint : Integrable (fun t : ℝ ↦ ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s)) := by
    refine (hw_int.const_mul (K ^ 2)).mono' hmeas (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg t) _))]
    exact hpt t
  refine ⟨hint, ?_⟩
  calc
    ∫ t : ℝ, ‖∫ u : ℝ, f u * g (t - u)‖ ^ 2 * |t| ^ (1 - s)
        ≤ ∫ t : ℝ, K ^ 2 * w t := integral_mono hint (hw_int.const_mul _) hpt
    _ = M := by rw [integral_const_mul, hw_val]

end Conv1DBound

end Papers.arxiv_2111_12327
