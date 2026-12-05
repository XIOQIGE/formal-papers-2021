module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Index-Raising Triple-Integral Bound

This module establishes the parameter-general index-raising triple-integral estimate on
$(-1, 1)^3$ that underlies the $L^1$-boundedness of the intertwining operators in
Propositions 3.6 and 4.6 of Yuan Xu, *Fourier orthogonal series on a paraboloid*
(`arXiv:2108.00247v1`), proved under standard Lean axioms.

Given $\lambda \ge 0$ and $\sigma > 0$, we bound the weighted triple integral of
$H\!\left(\frac{1 - z_1}{2} u + \frac{1 + z_1}{2} z_2\right)$ against
$(1 - z_1)^\lambda (1 + z_1)^{\sigma - 1} (1 - z_2^2)^{\sigma - 1/2} (1 - u^2)^{\lambda - 1/2}$
on $(-1, 1)^3$ by an explicit Beta constant `tripleIntegralBoundConst lam σ` times the weighted
single integral of $H(y)$ against $(1 - y^2)^{\lambda + \sigma - 1/2}$ on $(-1, 1)$. Both the
unconditional `ℝ≥0∞` Lebesgue integral inequality (`lintegral_triple_convex_comb_le`) and the
Bochner integrability and interval-integral corollaries (`triple_integral_convex_comb_le`) are
provided across the full parameter range $\lambda \ge 0$ and $\sigma > 0$, including the boundary
dimension $\lambda = 0$ and small parameters $0 < \sigma < 1/2$.
-/

public section

namespace Papers.arxiv_2108_00247

open MeasureTheory
open scoped ENNReal

/-! ## Affine Change-of-Variables Helpers for `setLIntegral` -/

private lemma image_mul_add_Ioo {c : ℝ} (hc : 0 < c) (d a b : ℝ) :
    (fun t : ℝ ↦ c * t + d) '' Set.Ioo a b = Set.Ioo (c * a + d) (c * b + d) := by
  ext s; constructor
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hsa, hsb⟩
    refine ⟨(s - d) / c, ⟨(lt_div_iff₀ hc).mpr (by nlinarith),
      (div_lt_iff₀ hc).mpr (by nlinarith)⟩, ?_⟩
    dsimp only; rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel]

private lemma image_neg_Ioo (a b : ℝ) :
    (fun t : ℝ ↦ -t) '' Set.Ioo a b = Set.Ioo (-b) (-a) := by
  ext s; constructor
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hsa, hsb⟩; exact ⟨-s, ⟨by linarith, by linarith⟩, neg_neg s⟩

private lemma setLIntegral_map_homeomorph (φ : ℝ ≃ₜ ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in φ '' s, f y ∂(Measure.map φ (volume : Measure ℝ)) = ∫⁻ x in s, f (φ x) := by
  have himg : MeasurableSet (φ '' s) := φ.measurableEmbedding.measurableSet_image.mpr hs
  rw [← lintegral_indicator himg, φ.measurableEmbedding.lintegral_map]
  have hcomp : (fun x ↦ (φ '' s).indicator f (φ x)) = s.indicator (fun x ↦ f (φ x)) := by
    ext x; by_cases hx : x ∈ s <;> simp [Set.indicator, hx, φ.injective.eq_iff]
  rw [hcomp, lintegral_indicator hs]

private lemma setLIntegral_Ioo_mul_add {c : ℝ} (hc : 0 < c) (d a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioo a b, f (c * t + d) =
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioo (c * a + d) (c * b + d), f s := by
  let φ : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ c hc.ne').trans (Homeomorph.addRight d)
  have hmap : Measure.map φ (volume : Measure ℝ) = ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    have hcomp : (φ : ℝ → ℝ) = (fun x ↦ x + d) ∘ (fun x ↦ c * x) := rfl
    have hm1 : Measurable (fun x : ℝ ↦ x + d) := by fun_prop
    have hm2 : Measurable (fun x : ℝ ↦ c * x) := by fun_prop
    rw [hcomp, ← Measure.map_map hm1 hm2, Real.map_volume_mul_left hc.ne',
      Measure.map_smul, map_add_right_eq_self, abs_of_pos (inv_pos.mpr hc)]
    exact hm1.aemeasurable
  have hemb := setLIntegral_map_homeomorph φ (Set.Ioo a b) measurableSet_Ioo f
  have hφ_eq : (φ : ℝ → ℝ) = fun t ↦ c * t + d := rfl
  rw [hmap, setLIntegral_smul_measure, smul_eq_mul, hφ_eq, image_mul_add_Ioo hc] at hemb
  exact hemb.symm

private lemma setLIntegral_Ioo_neg (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioo a b, f (-t) = ∫⁻ s in Set.Ioo (-b) (-a), f s := by
  let φ : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
  have hemb := setLIntegral_map_homeomorph φ (Set.Ioo a b) measurableSet_Ioo f
  have hφ_eq : (φ : ℝ → ℝ) = fun t ↦ -t := rfl
  rw [hφ_eq, Measure.map_neg_eq_self (volume : Measure ℝ), image_neg_Ioo] at hemb
  exact hemb.symm

private lemma setLIntegral_Ioo_neg_symm (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Ioo a b, f s = ∫⁻ t in Set.Ioo (-b) (-a), f (-t) := by
  simpa using (setLIntegral_Ioo_neg (-b) (-a) f).symm

private lemma setLIntegral_Ioo_sub_mul {c : ℝ} (hc : 0 < c) (d a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioo a b, f (d - c * t) =
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioo (d - c * b) (d - c * a), f s := by
  have hcongr : (fun t : ℝ ↦ f (d - c * t)) = fun t ↦ f (-(c * t + -d)) := by ext t; ring_nf
  rw [hcongr, setLIntegral_Ioo_mul_add hc (-d) a b (fun w ↦ f (-w)), setLIntegral_Ioo_neg,
    show -(c * b + -d) = d - c * b by ring, show -(c * a + -d) = d - c * a by ring]

private lemma setLIntegral_Ioo_split {a b u : ℝ} (hau : a < u) (hub : u < b) (f : ℝ → ℝ≥0∞) :
    ∫⁻ z in Set.Ioo a b, f z = (∫⁻ z in Set.Ioo u b, f z) + ∫⁻ z in Set.Ioo a u, f z := by
  have hunion : Set.Ioo a b = Set.Ioo a u ∪ ({u} ∪ Set.Ioo u b) := by
    ext z; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]; constructor
    · intro ⟨hza, hzb⟩
      rcases lt_trichotomy z u with hlt | rfl | hgt
      · exact Or.inl ⟨hza, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, hzb⟩)
    · rintro (⟨hza, hzu⟩ | rfl | ⟨huz, hzb⟩)
      · exact ⟨hza, hzu.trans hub⟩
      · exact ⟨hau, hub⟩
      · exact ⟨hau.trans huz, hzb⟩
  have hdisj₁ : Disjoint (Set.Ioo a u) ({u} ∪ Set.Ioo u b) := by
    rw [Set.disjoint_left]; rintro z ⟨_, hzu⟩ (rfl | ⟨huz, _⟩) <;> linarith
  have hdisj₂ : Disjoint ({u} : Set ℝ) (Set.Ioo u b) := by
    rw [Set.disjoint_singleton_left]; exact fun ⟨h, _⟩ ↦ lt_irrefl u h
  have hsing : ∫⁻ z in ({u} : Set ℝ), f z = 0 := by
    rw [Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  rw [hunion, lintegral_union (measurableSet_singleton u |>.union measurableSet_Ioo) hdisj₁,
    lintegral_union measurableSet_Ioo hdisj₂, hsing, zero_add, add_comm]

private lemma setLIntegral_inter_eq_indicator {s : Set ℝ} (hs : MeasurableSet s) (I : Set ℝ)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in s ∩ I, f x = ∫⁻ x in I, s.indicator f x := by
  rw [← Measure.restrict_restrict hs, lintegral_indicator hs]

/-! ## Explicit Beta Constant and Pointwise Kernel Estimate -/

/-- Explicit positive constant bounding the index-raising triple integral on `(-1, 1)^3` for
`0 ≤ lam` and `0 < σ`. -/
noncomputable def tripleIntegralBoundConst (lam σ : ℝ) : ℝ :=
  (2 : ℝ) ^ (lam + σ + 1) * (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
    (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹

/-- Definitional unfolding of `tripleIntegralBoundConst`. -/
theorem tripleIntegralBoundConst_def (lam σ : ℝ) :
    tripleIntegralBoundConst lam σ =
      (2 : ℝ) ^ (lam + σ + 1) * (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
        (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹ :=
  (rfl)

/-- Strict positivity of `tripleIntegralBoundConst lam σ` for `0 ≤ lam` and `0 < σ`. -/
theorem tripleIntegralBoundConst_pos {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) :
    0 < tripleIntegralBoundConst lam σ := by
  rw [tripleIntegralBoundConst_def]
  have hb₁ := Polynomial.jacobiBetaConst_pos (α := -1 / 2) (β := σ - 1 / 2)
    (by norm_num) (by linarith)
  have hb₂ := Polynomial.jacobiBetaConst_pos (α := min (σ - 1) (-1 / 2)) (β := lam - 1 / 2)
    (lt_min (by linarith) (by norm_num)) (by linarith)
  positivity

/-- Nonnegativity of `tripleIntegralBoundConst lam σ` for `0 ≤ lam` and `0 < σ`. -/
theorem tripleIntegralBoundConst_nonneg {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) :
    0 ≤ tripleIntegralBoundConst lam σ :=
  (tripleIntegralBoundConst_pos hlam hσ).le

private lemma setLIntegral_Ioo_rpow_one_sub_rpow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ α * (1 - t) ^ β) =
      ENNReal.ofReal (Polynomial.jacobiBetaConst α β)⁻¹ := by
  have heq : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ α * (1 - t) ^ β =
      (Polynomial.jacobiBetaConst α β)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      Polynomial.intervalIntegral_rpow_one_sub_rpow hα hβ]
  have hint : IntegrableOn (fun t ↦ t ^ α * (1 - t) ^ β) (Set.Ioo (0 : ℝ) 1) volume := by
    by_contra hnot; rw [integral_undef hnot] at heq
    linarith [inv_pos.mpr (Polynomial.jacobiBetaConst_pos hα hβ)]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t ↦ t ^ α * (1 - t) ^ β := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (by linarith) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, heq]

private lemma bracket_lam_le {lam a b v₁ v₂ : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a) (hb : 0 < b)
    (hv₁ : 0 < v₁) (hv₁' : v₁ < 1) (hv₂ : 0 < v₂) :
    a * (a + b * v₂) ^ (lam - 1 / 2) * v₁ ^ lam / (a * v₁ + b * v₂) ^ (lam + 1 / 2) ≤
      v₁ ^ (-1 / 2 : ℝ) := by
  set D := a * v₁ + b * v₂
  have hD : 0 < D := by positivity
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hD _)]
  rcases le_or_gt (1 / 2 : ℝ) lam with hge | hlt
  · have hpow1 : v₁ ^ lam = v₁ ^ (-1 / 2 : ℝ) * (v₁ * v₁ ^ (lam - 1 / 2)) := by
      rw [← Real.rpow_one_add' hv₁.le (by linarith), ← Real.rpow_add hv₁]; congr 1; ring
    have hpowD : D ^ (lam + 1 / 2) = D * D ^ (lam - 1 / 2) := by
      rw [← Real.rpow_one_add' hD.le (by linarith)]; congr 1; ring
    have hprod_le : (a + b * v₂) ^ (lam - 1 / 2) * v₁ ^ (lam - 1 / 2) ≤ D ^ (lam - 1 / 2) := by
      rw [← Real.mul_rpow (by positivity) hv₁.le]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [mul_pos hb hv₂]) (by linarith)
    have hav₁_le : a * v₁ ≤ D := by linarith [mul_pos hb hv₂]
    calc a * (a + b * v₂) ^ (lam - 1 / 2) * v₁ ^ lam
        = v₁ ^ (-1 / 2 : ℝ) * ((a * v₁) * ((a + b * v₂) ^ (lam - 1 / 2) *
            v₁ ^ (lam - 1 / 2))) := by rw [hpow1]; ring
      _ ≤ v₁ ^ (-1 / 2 : ℝ) * (D * D ^ (lam - 1 / 2)) := by gcongr
      _ = v₁ ^ (-1 / 2 : ℝ) * D ^ (lam + 1 / 2) := by rw [hpowD]
  · have hab_le : (a + b * v₂) ^ (lam - 1 / 2) ≤ a ^ (lam - 1 / 2) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith [mul_pos hb hv₂]) (by linarith)
    have hD_ge : (a * v₁) ^ (lam + 1 / 2) ≤ D ^ (lam + 1 / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith [mul_pos hb hv₂]) (by linarith)
    have hid : a * a ^ (lam - 1 / 2) * v₁ ^ lam =
        v₁ ^ (-1 / 2 : ℝ) * (a * v₁) ^ (lam + 1 / 2) := by
      rw [Real.mul_rpow ha.le hv₁.le, ← Real.rpow_one_add' ha.le (by linarith)]
      have hv : v₁ ^ (-1 / 2 : ℝ) * v₁ ^ (lam + 1 / 2) = v₁ ^ lam := by
        rw [← Real.rpow_add hv₁]; congr 1; ring
      rw [show (1 : ℝ) + (lam - 1 / 2) = lam + 1 / 2 by ring,
        ← mul_assoc, mul_comm (v₁ ^ (-1 / 2 : ℝ)), mul_assoc, hv]
    calc a * (a + b * v₂) ^ (lam - 1 / 2) * v₁ ^ lam
        ≤ a * a ^ (lam - 1 / 2) * v₁ ^ lam := by gcongr
      _ = v₁ ^ (-1 / 2 : ℝ) * (a * v₁) ^ (lam + 1 / 2) := hid
      _ ≤ v₁ ^ (-1 / 2 : ℝ) * D ^ (lam + 1 / 2) := by gcongr

private lemma bracket_sigma_le {σ a b v₁ v₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₂' : v₂ < 1) :
    (b + a * v₁) ^ (σ - 1 / 2) * v₂ ^ (σ - 1) / (a * v₁ + b * v₂) ^ (σ - 1 / 2) ≤
      v₂ ^ min (σ - 1) (-1 / 2 : ℝ) := by
  set D := a * v₁ + b * v₂
  have hD : 0 < D := by positivity
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hD _)]
  rcases le_or_gt (1 / 2 : ℝ) σ with hge | hlt
  · rw [min_eq_right (by linarith)]
    have hv : v₂ ^ (σ - 1) = v₂ ^ (-1 / 2 : ℝ) * v₂ ^ (σ - 1 / 2) := by
      rw [← Real.rpow_add hv₂]; congr 1; ring
    have hprod_le : (b + a * v₁) ^ (σ - 1 / 2) * v₂ ^ (σ - 1 / 2) ≤ D ^ (σ - 1 / 2) := by
      rw [← Real.mul_rpow (by positivity) hv₂.le]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [mul_pos ha hv₁]) (by linarith)
    calc (b + a * v₁) ^ (σ - 1 / 2) * v₂ ^ (σ - 1)
        = v₂ ^ (-1 / 2 : ℝ) * ((b + a * v₁) ^ (σ - 1 / 2) * v₂ ^ (σ - 1 / 2)) := by
          rw [hv]; ring
      _ ≤ v₂ ^ (-1 / 2 : ℝ) * D ^ (σ - 1 / 2) := by gcongr
  · rw [min_eq_left (by linarith)]
    have hle : (b + a * v₁) ^ (σ - 1 / 2) ≤ D ^ (σ - 1 / 2) :=
      Real.rpow_le_rpow_of_nonpos hD (by nlinarith) (by linarith)
    calc (b + a * v₁) ^ (σ - 1 / 2) * v₂ ^ (σ - 1)
        ≤ D ^ (σ - 1 / 2) * v₂ ^ (σ - 1) := by gcongr
      _ = v₂ ^ (σ - 1) * D ^ (σ - 1 / 2) := mul_comm _ _

private lemma substituted_kernel_le {lam σ y v₁ v₂ : ℝ} (hlam : 0 ≤ lam) (hy : y ∈ Set.Ioo (-1) 1)
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1) :
    let z₂ := (1 - y) * v₁ + y
    let u := y - (1 + y) * v₂
    (1 - y) * (1 + y) *
        ((z₂ - y) ^ lam * (y - u) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) *
          (1 - u ^ 2) ^ (lam - 1 / 2) / (z₂ - u) ^ (lam + σ)) ≤
      (1 - y ^ 2) ^ (lam + σ - 1 / 2) *
        (v₁ ^ (-1 / 2 : ℝ) * (1 - v₁) ^ (σ - 1 / 2)) *
        (v₂ ^ min (σ - 1) (-1 / 2 : ℝ) * (1 - v₂) ^ (lam - 1 / 2)) := by
  intro z₂ u
  set a := 1 - y; set b := 1 + y
  have ha : 0 < a := by linarith [hy.2]
  have hb : 0 < b := by linarith [hy.1]
  have hv₁0 : 0 < v₁ := hv₁.1; have hv₁1 : v₁ < 1 := hv₁.2
  have hv₂0 : 0 < v₂ := hv₂.1; have hv₂1 : v₂ < 1 := hv₂.2
  have h1v₁ : 0 < 1 - v₁ := by linarith
  have h1v₂ : 0 < 1 - v₂ := by linarith
  set D := a * v₁ + b * v₂
  have hD : 0 < D := by positivity
  rw [show z₂ - y = a * v₁ by simp [z₂, a], show y - u = b * v₂ by simp [u, b],
    show z₂ - u = D by simp [z₂, u, a, b, D]; ring,
    show 1 - z₂ ^ 2 = (a * (1 - v₁)) * (b + a * v₁) by simp [z₂, a, b]; ring,
    show 1 - u ^ 2 = (b * (1 - v₂)) * (a + b * v₂) by simp [u, a, b]; ring,
    show 1 - y ^ 2 = a * b by simp [a, b]; ring,
    Real.mul_rpow ha.le hv₁0.le, Real.mul_rpow hb.le hv₂0.le,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ha.le h1v₁.le,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hb.le h1v₂.le,
    Real.mul_rpow ha.le hb.le]
  have hDsplit : D ^ (lam + σ) = D ^ (lam + 1 / 2) * D ^ (σ - 1 / 2) := by
    rw [← Real.rpow_add hD]; congr 1; ring
  have hasplit : a ^ (lam + σ - 1 / 2) = a ^ lam * a ^ (σ - 1 / 2) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have hbsplit : b ^ (lam + σ - 1 / 2) = b * b ^ (σ - 1) * b ^ (lam - 1 / 2) := by
    rw [show lam + σ - 1 / 2 = (1 : ℝ) + (σ - 1) + (lam - 1 / 2) by ring,
      Real.rpow_add hb, Real.rpow_add hb, Real.rpow_one]
  have hB₁ := bracket_lam_le hlam ha hb hv₁0 hv₁1 hv₂0
  have hB₂ := bracket_sigma_le (σ := σ) ha hb hv₁0 hv₂0 hv₂1
  have hB₁_nn : 0 ≤ a * (a + b * v₂) ^ (lam - 1 / 2) * v₁ ^ lam / D ^ (lam + 1 / 2) := by
    positivity
  calc a * b * ((a ^ lam * v₁ ^ lam * (b ^ (σ - 1) * v₂ ^ (σ - 1)) *
          (a ^ (σ - 1 / 2) * (1 - v₁) ^ (σ - 1 / 2) * (b + a * v₁) ^ (σ - 1 / 2)) *
          (b ^ (lam - 1 / 2) * (1 - v₂) ^ (lam - 1 / 2) * (a + b * v₂) ^ (lam - 1 / 2))) /
          D ^ (lam + σ))
      = (a ^ (lam + σ - 1 / 2) * b ^ (lam + σ - 1 / 2)) *
          ((1 - v₁) ^ (σ - 1 / 2) * (1 - v₂) ^ (lam - 1 / 2)) *
          ((a * (a + b * v₂) ^ (lam - 1 / 2) * v₁ ^ lam / D ^ (lam + 1 / 2)) *
            ((b + a * v₁) ^ (σ - 1 / 2) * v₂ ^ (σ - 1) / D ^ (σ - 1 / 2))) := by
        rw [hDsplit, hasplit, hbsplit]
        field_simp [(Real.rpow_pos_of_pos hD (lam + 1 / 2)).ne',
          (Real.rpow_pos_of_pos hD (σ - 1 / 2)).ne']
    _ ≤ (a ^ (lam + σ - 1 / 2) * b ^ (lam + σ - 1 / 2)) *
          ((1 - v₁) ^ (σ - 1 / 2) * (1 - v₂) ^ (lam - 1 / 2)) *
          (v₁ ^ (-1 / 2 : ℝ) * v₂ ^ min (σ - 1) (-1 / 2 : ℝ)) := by gcongr
    _ = (a ^ (lam + σ - 1 / 2) * b ^ (lam + σ - 1 / 2)) *
          (v₁ ^ (-1 / 2 : ℝ) * (1 - v₁) ^ (σ - 1 / 2)) *
          (v₂ ^ min (σ - 1) (-1 / 2 : ℝ) * (1 - v₂) ^ (lam - 1 / 2)) := by ring

/-! ## `ℝ≥0∞` Lebesgue Triple-Integral Estimate -/

private noncomputable def upperTriangleLIntegral (lam σ : ℝ) (H : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioo (-1 : ℝ) 1, ∫⁻ z₂ in Set.Ioo u 1,
    (∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1,
      H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
        ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1))) *
      ENNReal.ofReal ((1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))

private lemma lowerTriangleLIntegral_eq_upper_neg (lam σ : ℝ) (H : ℝ → ℝ≥0∞) :
    (∫⁻ u in Set.Ioo (-1 : ℝ) 1, ∫⁻ z₂ in Set.Ioo (-1 : ℝ) u,
      (∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1,
        H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
          ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1))) *
        ENNReal.ofReal ((1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))) =
      upperTriangleLIntegral lam σ (fun y ↦ H (-y)) := by
  rw [setLIntegral_Ioo_neg_symm (-1) 1]
  simp only [neg_neg]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [setLIntegral_Ioo_neg_symm (-1) (-u)]
  simp only [neg_neg]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z₂ _ ↦ ?_
  simp only [neg_sq]
  refine congrArg₂ (· * ·) (setLIntegral_congr_fun measurableSet_Ioo fun z₁ _ ↦ ?_) rfl
  congr 2; ring

private lemma inner_z₁_lintegral_eq {lam σ u z₂ : ℝ} (huz₂ : u < z₂) {H : ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1,
      H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
        ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1))) =
      ENNReal.ofReal ((2 : ℝ) ^ (lam + σ)) *
        ∫⁻ y in Set.Ioo u z₂,
          H y * ENNReal.ofReal (((z₂ - y) ^ lam * (y - u) ^ (σ - 1)) / (z₂ - u) ^ (lam + σ)) := by
  set d := z₂ - u
  have hd : 0 < d := sub_pos.mpr huz₂
  set c := d / 2
  have hc : 0 < c := by positivity
  set m := (u + z₂) / 2
  let g : ℝ → ℝ≥0∞ := fun y ↦
    H y * ENNReal.ofReal ((2 * (z₂ - y) / d) ^ lam * (2 * (y - u) / d) ^ (σ - 1))
  let r : ℝ → ℝ≥0∞ := fun y ↦
    H y * ENNReal.ofReal (((z₂ - y) ^ lam * (y - u) ^ (σ - 1)) / d ^ (lam + σ))
  have hg_meas : Measurable g :=
    hH.mul (ENNReal.measurable_ofReal.comp
      ((((measurable_const.mul (measurable_const.sub measurable_id)).div_const d).pow_const
        lam).mul
        (((measurable_const.mul (measurable_id.sub measurable_const)).div_const d).pow_const
          (σ - 1))))
  have hr_meas : Measurable r :=
    hH.mul (ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub measurable_id).pow_const lam).mul
        ((measurable_id.sub measurable_const).pow_const (σ - 1))).div_const (d ^ (lam + σ))))
  have h1 : (∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1,
      H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
        ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1))) =
      ∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1, g (c * z₁ + m) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun z₁ _ ↦ ?_
    dsimp only [g]
    rw [show (1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂ = c * z₁ + m by simp [c, d, m]; ring,
      show 1 - z₁ = 2 * (z₂ - (c * z₁ + m)) / d by simp [c, m]; field_simp [hd.ne']; ring,
      show 1 + z₁ = 2 * ((c * z₁ + m) - u) / d by simp [c, m]; field_simp [hd.ne']; ring]
  rw [h1, setLIntegral_Ioo_mul_add hc m (-1) 1 g]
  change ENNReal.ofReal c⁻¹ * ∫⁻ y in Set.Ioo (c * (-1) + m) (c * 1 + m), g y =
    ENNReal.ofReal ((2 : ℝ) ^ (lam + σ)) * ∫⁻ y in Set.Ioo u z₂, r y
  rw [show c * (-1) + m = u by simp [c, d, m]; ring,
    show c * 1 + m = z₂ by simp [c, d, m]; ring,
    ← lintegral_const_mul _ hg_meas, ← lintegral_const_mul _ hr_meas]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y ⟨hyu, hyz₂⟩ ↦ ?_
  dsimp only [g, r]
  rw [mul_left_comm (ENNReal.ofReal c⁻¹), mul_left_comm (ENNReal.ofReal ((2 : ℝ) ^ (lam + σ))),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hp : 0 < z₂ - y := sub_pos.mpr hyz₂
  have hq : 0 < y - u := sub_pos.mpr hyu
  rw [show c⁻¹ = 2 / d by simp [c, inv_div],
    Real.div_rpow (by positivity) hd.le, Real.mul_rpow two_pos.le hp.le,
    Real.div_rpow (by positivity) hd.le, Real.mul_rpow two_pos.le hq.le,
    show (2 : ℝ) ^ (lam + σ) = 2 * (2 : ℝ) ^ lam * (2 : ℝ) ^ (σ - 1) by
      rw [show lam + σ = (1 : ℝ) + lam + (σ - 1) by ring,
        Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one],
    show d ^ (lam + σ) = d * d ^ lam * d ^ (σ - 1) by
      rw [show lam + σ = (1 : ℝ) + lam + (σ - 1) by ring,
        Real.rpow_add hd, Real.rpow_add hd, Real.rpow_one]]
  field_simp [hd.ne', (Real.rpow_pos_of_pos hd lam).ne', (Real.rpow_pos_of_pos hd (σ - 1)).ne']

private lemma upperTriangle_inner_y_bound {lam σ y : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    (∫⁻ u in Set.Ioo (-1 : ℝ) y, ∫⁻ z₂ in Set.Ioo y 1,
      ENNReal.ofReal (((z₂ - y) ^ lam * (y - u) ^ (σ - 1) *
        (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) /
        (z₂ - u) ^ (lam + σ))) ≤
      ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2) *
        (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
        (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹) := by
  let ker (z₂ u : ℝ) : ℝ := ((z₂ - y) ^ lam * (y - u) ^ (σ - 1) *
    (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) / (z₂ - u) ^ (lam + σ)
  let B₁ : ℝ := (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹
  let B₂ : ℝ := (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹
  let wy : ℝ := (1 - y ^ 2) ^ (lam + σ - 1 / 2)
  let m₁ (v₁ : ℝ) : ℝ := v₁ ^ (-1 / 2 : ℝ) * (1 - v₁) ^ (σ - 1 / 2)
  let m₂ (v₂ : ℝ) : ℝ := v₂ ^ min (σ - 1) (-1 / 2 : ℝ) * (1 - v₂) ^ (lam - 1 / 2)
  have ha : 0 < 1 - y := by linarith [hy.2]
  have hb : 0 < 1 + y := by linarith [hy.1]
  have hwy_pos : 0 < wy := Real.rpow_pos_of_pos (by nlinarith [hy.1, hy.2]) _
  have hB₁_pos : 0 < B₁ :=
    inv_pos.mpr (Polynomial.jacobiBetaConst_pos (by norm_num) (by linarith))
  have hu_sub (f : ℝ → ℝ≥0∞) : ∫⁻ u in Set.Ioo (-1 : ℝ) y, f u =
      ENNReal.ofReal (1 + y) * ∫⁻ v₂ in Set.Ioo (0 : ℝ) 1, f (y - (1 + y) * v₂) := by
    have h := setLIntegral_Ioo_sub_mul hb y 0 1 f
    rw [show y - (1 + y) * 1 = -1 by ring, show y - (1 + y) * 0 = y by ring] at h
    calc ∫⁻ u in Set.Ioo (-1 : ℝ) y, f u
        = (ENNReal.ofReal (1 + y) * ENNReal.ofReal (1 + y)⁻¹) *
            ∫⁻ u in Set.Ioo (-1 : ℝ) y, f u := by
          rw [← ENNReal.ofReal_mul hb.le, mul_inv_cancel₀ hb.ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (1 + y) * ∫⁻ v₂ in Set.Ioo (0 : ℝ) 1, f (y - (1 + y) * v₂) := by
          rw [mul_assoc, ← h]
  have hz₂_sub (f : ℝ → ℝ≥0∞) : ∫⁻ z₂ in Set.Ioo y 1, f z₂ =
      ENNReal.ofReal (1 - y) * ∫⁻ v₁ in Set.Ioo (0 : ℝ) 1, f ((1 - y) * v₁ + y) := by
    have h := setLIntegral_Ioo_mul_add ha y 0 1 f
    rw [show (1 - y) * 0 + y = y by ring, show (1 - y) * 1 + y = 1 by ring] at h
    calc ∫⁻ z₂ in Set.Ioo y 1, f z₂
        = (ENNReal.ofReal (1 - y) * ENNReal.ofReal (1 - y)⁻¹) *
            ∫⁻ z₂ in Set.Ioo y 1, f z₂ := by
          rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (1 - y) * ∫⁻ v₁ in Set.Ioo (0 : ℝ) 1, f ((1 - y) * v₁ + y) := by
          rw [mul_assoc, ← h]
  have hcongr_v₂ : ∀ v₂ ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ z₂ in Set.Ioo y 1, ENNReal.ofReal (ker z₂ (y - (1 + y) * v₂))) ≤
        ENNReal.ofReal (1 + y)⁻¹ * ENNReal.ofReal (wy * B₁ * m₂ v₂) := by
    intro v₂ hv₂
    have hv₁_meas : Measurable fun v₁ : ℝ ↦ ENNReal.ofReal (m₁ v₁) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _))
    have hv₂_pos : 0 ≤ (1 - y)⁻¹ * (1 + y)⁻¹ * wy * m₂ v₂ := by
      have : 0 < m₂ v₂ := mul_pos (Real.rpow_pos_of_pos hv₂.1 _)
        (Real.rpow_pos_of_pos (by linarith [hv₂.2]) _)
      positivity
    rw [hz₂_sub]
    refine (mul_le_mul_of_nonneg_left (c := ∫⁻ v₁ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - y)⁻¹ * (1 + y)⁻¹ * wy * m₂ v₂) * ENNReal.ofReal (m₁ v₁))
      (lintegral_mono_ae ?_) zero_le).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v₁ hv₁
      rw [← ENNReal.ofReal_mul hv₂_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub := substituted_kernel_le (σ := σ) hlam hy hv₁ hv₂
      have hab_pos : 0 < (1 - y) * (1 + y) := mul_pos ha hb
      calc ker ((1 - y) * v₁ + y) (y - (1 + y) * v₂)
          = ((1 - y) * (1 + y))⁻¹ *
              ((1 - y) * (1 + y) * ker ((1 - y) * v₁ + y) (y - (1 + y) * v₂)) := by
            rw [inv_mul_cancel_left₀ hab_pos.ne']
        _ ≤ ((1 - y) * (1 + y))⁻¹ * (wy * m₁ v₁ * m₂ v₂) := by gcongr
        _ = ((1 - y)⁻¹ * (1 + y)⁻¹ * wy * m₂ v₂) * m₁ v₁ := by rw [mul_inv]; ring
    · rw [lintegral_const_mul _ hv₁_meas,
        setLIntegral_Ioo_rpow_one_sub_rpow (by norm_num) (by linarith),
        ← mul_assoc, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
      congr 1; dsimp only [B₁]; field_simp [ha.ne']
  have hv₂_meas : Measurable fun v₂ : ℝ ↦ ENNReal.ofReal (m₂ v₂) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
      ((measurable_const.sub measurable_id).pow_const _))
  have hC_nn : 0 ≤ wy * B₁ := by positivity
  rw [hu_sub]
  refine (mul_le_mul_of_nonneg_left (c := ∫⁻ v₂ in Set.Ioo (0 : ℝ) 1,
    (ENNReal.ofReal (1 + y)⁻¹ * ENNReal.ofReal (wy * B₁)) * ENNReal.ofReal (m₂ v₂))
    (lintegral_mono_ae ?_) zero_le).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v₂ hv₂
    rw [mul_assoc, ← ENNReal.ofReal_mul hC_nn]
    exact hcongr_v₂ v₂ hv₂
  · rw [lintegral_const_mul _ hv₂_meas,
      setLIntegral_Ioo_rpow_one_sub_rpow (lt_min (by linarith) (by norm_num)) (by linarith),
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hb.le,
      mul_inv_cancel₀ hb.ne', ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hC_nn]

private lemma upperTriangleLIntegral_le {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    upperTriangleLIntegral lam σ H ≤
      ENNReal.ofReal ((2 : ℝ) ^ (lam + σ) *
        (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
        (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹) *
        ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
          H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2)) := by
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let S₃ : Set (ℝ × ℝ × ℝ) := {q | q.1 < q.2.2 ∧ q.2.2 < q.2.1}
  have hS₃ : MeasurableSet S₃ :=
    (isOpen_lt continuous_fst (continuous_snd.comp continuous_snd)).measurableSet.inter
      (isOpen_lt (continuous_snd.comp continuous_snd)
        (continuous_fst.comp continuous_snd)).measurableSet
  let W : ℝ × ℝ × ℝ → ℝ := fun q ↦
    ((q.2.1 - q.2.2) ^ lam * (q.2.2 - q.1) ^ (σ - 1) *
      (1 - q.2.1 ^ 2) ^ (σ - 1 / 2) * (1 - q.1 ^ 2) ^ (lam - 1 / 2)) /
      (q.2.1 - q.1) ^ (lam + σ)
  have hW_meas : Measurable W := by
    refine (((((measurable_fst.comp measurable_snd |>.sub
      (measurable_snd.comp measurable_snd)).pow_const lam).mul
      (((measurable_snd.comp measurable_snd).sub measurable_fst).pow_const (σ - 1))).mul
      ((measurable_const.sub ((measurable_fst.comp measurable_snd).pow_const 2)).pow_const
        (σ - 1 / 2))).mul
      ((measurable_const.sub (measurable_fst.pow_const 2)).pow_const (lam - 1 / 2))).div ?_
    exact ((measurable_fst.comp measurable_snd).sub measurable_fst).pow_const (lam + σ)
  let K₃ : ℝ × ℝ × ℝ → ℝ≥0∞ := S₃.indicator fun q ↦ H q.2.2 * ENNReal.ofReal (W q)
  have hK₃_meas : Measurable K₃ :=
    ((hH.comp (measurable_snd.comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp hW_meas)).indicator hS₃
  have hstep1 : upperTriangleLIntegral lam σ H =
      ENNReal.ofReal ((2 : ℝ) ^ (lam + σ)) *
        ∫⁻ u in I, ∫⁻ z₂ in I, ∫⁻ y in I, K₃ (u, z₂, y) := by
    dsimp only [upperTriangleLIntegral]
    have hpull : ∀ u ∈ I,
        (∫⁻ z₂ in Set.Ioo u 1,
          (∫⁻ z₁ in I, H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
            ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1))) *
            ENNReal.ofReal ((1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))) =
        ENNReal.ofReal ((2 : ℝ) ^ (lam + σ)) *
          ∫⁻ z₂ in I, ∫⁻ y in I, K₃ (u, z₂, y) := by
      intro u hu
      have hz₂_ind : (∫⁻ z₂ in I, ∫⁻ y in I, K₃ (u, z₂, y)) =
          ∫⁻ z₂ in Set.Ioo u 1, ∫⁻ y in I, K₃ (u, z₂, y) := by
        have hsub : Set.Ioi u ∩ I = Set.Ioo u 1 := by
          ext z₂; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, I]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans h1, h2⟩⟩
        rw [← hsub, setLIntegral_inter_eq_indicator measurableSet_Ioi]
        refine setLIntegral_congr_fun measurableSet_Ioo fun z₂ _ ↦ ?_
        by_cases huz₂ : u < z₂
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr huz₂)]
        · rw [Set.indicator_of_notMem huz₂]
          have hzero : ∀ y, K₃ (u, z₂, y) = 0 := fun y ↦ by
            simp only [K₃]
            exact Set.indicator_of_notMem (fun h : (u, z₂, y) ∈ S₃ ↦ huz₂ (h.1.trans h.2)) _
          simp [hzero]
      have hfz₂_meas : Measurable fun z₂ : ℝ ↦ ∫⁻ y in I, K₃ (u, z₂, y) :=
        (hK₃_meas.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
      rw [hz₂_ind, ← lintegral_const_mul _ hfz₂_meas]
      refine setLIntegral_congr_fun measurableSet_Ioo fun z₂ ⟨huz₂, hz₂1⟩ ↦ ?_
      rw [inner_z₁_lintegral_eq huz₂ hH, mul_assoc]
      congr 1
      have hy_ind : (∫⁻ y in I, K₃ (u, z₂, y)) =
          ∫⁻ y in Set.Ioo u z₂, H y * ENNReal.ofReal (W (u, z₂, y)) := by
        have hsub : Set.Ioo u z₂ ∩ I = Set.Ioo u z₂ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, I]
          exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hu.1.trans h1, h2.trans hz₂1⟩⟩
        rw [← hsub, setLIntegral_inter_eq_indicator measurableSet_Ioo]
        refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
        by_cases hy : u < y ∧ y < z₂ <;> simp [K₃, S₃, Set.indicator, hy]
      have hw_meas : Measurable fun y : ℝ ↦
          H y * ENNReal.ofReal (((z₂ - y) ^ lam * (y - u) ^ (σ - 1)) / (z₂ - u) ^ (lam + σ)) :=
        hH.mul (ENNReal.measurable_ofReal.comp
          ((((measurable_const.sub measurable_id).pow_const lam).mul
            ((measurable_id.sub measurable_const).pow_const (σ - 1))).div_const _))
      rw [hy_ind, ← lintegral_mul_const _ hw_meas]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y ⟨hyu, hyz₂⟩ ↦ ?_
      dsimp only [W]
      rw [mul_assoc, ← ENNReal.ofReal_mul (by
        have : 0 < z₂ - y := sub_pos.mpr hyz₂
        have : 0 < y - u := sub_pos.mpr hyu
        have : 0 < z₂ - u := sub_pos.mpr huz₂
        positivity)]
      congr 2; ring
    have hu_meas : Measurable fun u : ℝ ↦ ∫⁻ z₂ in I, ∫⁻ y in I, K₃ (u, z₂, y) :=
      ((hK₃_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
        ).lintegral_prod_right'
    rw [setLIntegral_congr_fun measurableSet_Ioo hpull, lintegral_const_mul _ hu_meas]
  have hswap : (∫⁻ u in I, ∫⁻ z₂ in I, ∫⁻ y in I, K₃ (u, z₂, y)) =
      ∫⁻ y in I, ∫⁻ u in I, ∫⁻ z₂ in I, K₃ (u, z₂, y) := by
    simp_rw [show ∀ u, (∫⁻ z₂ in I, ∫⁻ y in I, K₃ (u, z₂, y)) =
        ∫⁻ y in I, ∫⁻ z₂ in I, K₃ (u, z₂, y) from fun u ↦
      lintegral_lintegral_swap
        (hK₃_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    exact lintegral_lintegral_swap
      ((hK₃_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
        ).aemeasurable
  rw [hstep1, hswap]
  have hy_slice : ∀ y ∈ I,
      (∫⁻ u in I, ∫⁻ z₂ in I, K₃ (u, z₂, y)) ≤
        H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2) *
          (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
          (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹) := by
    intro y hy
    have hu_ind : (∫⁻ u in I, ∫⁻ z₂ in I, K₃ (u, z₂, y)) =
        ∫⁻ u in Set.Ioo (-1 : ℝ) y, ∫⁻ z₂ in Set.Ioo y 1,
          H y * ENNReal.ofReal (W (u, z₂, y)) := by
      have hsub_u : Set.Iio y ∩ I = Set.Ioo (-1 : ℝ) y := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, I]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hy.2⟩⟩
      rw [← hsub_u, setLIntegral_inter_eq_indicator measurableSet_Iio]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      by_cases huy : u < y
      · rw [Set.indicator_of_mem huy]
        have hsub_z : Set.Ioi y ∩ I = Set.Ioo y 1 := by
          ext z₂; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, I]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy.1.trans h1, h2⟩⟩
        rw [← hsub_z, setLIntegral_inter_eq_indicator measurableSet_Ioi]
        refine setLIntegral_congr_fun measurableSet_Ioo fun z₂ _ ↦ ?_
        by_cases hyz₂ : y < z₂ <;> simp [K₃, S₃, Set.indicator, huy, hyz₂]
      · rw [Set.indicator_of_notMem huy]
        have hzero : ∀ z₂, K₃ (u, z₂, y) = 0 := fun z₂ ↦ by
          simp only [K₃]
          exact Set.indicator_of_notMem (fun h : (u, z₂, y) ∈ S₃ ↦ huy h.1) _
        simp [hzero]
    have hm_z : ∀ u, Measurable fun z₂ : ℝ ↦ ENNReal.ofReal (W (u, z₂, y)) := fun u ↦
      ENNReal.measurable_ofReal.comp
        (hW_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
    have hm_u : Measurable fun u : ℝ ↦
        ∫⁻ z₂ in Set.Ioo y 1, ENNReal.ofReal (W (u, z₂, y)) :=
      (ENNReal.measurable_ofReal.comp
        (hW_meas.comp (measurable_fst.prodMk
          (measurable_snd.prodMk measurable_const)))).lintegral_prod_right'
    rw [hu_ind]
    simp_rw [lintegral_const_mul _ (hm_z _)]
    rw [lintegral_const_mul _ hm_u]
    exact mul_le_mul_of_nonneg_left (upperTriangle_inner_y_bound hlam hσ hy) zero_le
  have hB_nn : 0 ≤ (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
      (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹ := by
    have := Polynomial.jacobiBetaConst_pos (α := -1 / 2) (β := σ - 1 / 2)
      (by norm_num) (by linarith)
    have := Polynomial.jacobiBetaConst_pos (α := min (σ - 1) (-1 / 2)) (β := lam - 1 / 2)
      (lt_min (by linarith) (by norm_num)) (by linarith)
    positivity
  have hy_rhs_meas : Measurable fun y : ℝ ↦
      H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2)) :=
    hH.mul (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (lam + σ - 1 / 2)))
  calc ENNReal.ofReal ((2 : ℝ) ^ (lam + σ)) *
          ∫⁻ y in I, ∫⁻ u in I, ∫⁻ z₂ in I, K₃ (u, z₂, y)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (lam + σ)) *
          ∫⁻ y in I,
            ENNReal.ofReal ((Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
              (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹) *
            (H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2))) := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        refine (hy_slice y hy).trans_eq ?_
        have h1y_nn : 0 ≤ (1 - y ^ 2) ^ (lam + σ - 1 / 2) :=
          Real.rpow_nonneg (by nlinarith [hy.1, hy.2]) _
        rw [mul_assoc ((1 - y ^ 2) ^ (lam + σ - 1 / 2)), ENNReal.ofReal_mul h1y_nn]; ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ (lam + σ) *
          (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
          (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹) *
          ∫⁻ y in I, H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2)) := by
        rw [lintegral_const_mul _ hy_rhs_meas, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_assoc ((2 : ℝ) ^ (lam + σ))]

/-- Unconditional `ℝ≥0∞` Lebesgue triple-integral bound on `(-1, 1)^3` for any measurable
`H : ℝ → ℝ≥0∞` and all parameters `0 ≤ lam` and `0 < σ`. -/
theorem lintegral_triple_convex_comb_le {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ u in Set.Ioo (-1 : ℝ) 1, ∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1, ∫⁻ z₂ in Set.Ioo (-1 : ℝ) 1,
      H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
        ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
          (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) ≤
      ENNReal.ofReal (tripleIntegralBoundConst lam σ) *
        ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
          H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2)) := by
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let G : ℝ → ℝ → ℝ≥0∞ := fun u z₂ ↦
    (∫⁻ z₁ in I, H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
      ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1))) *
      ENNReal.ofReal ((1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))
  have hG_meas : Measurable (Function.uncurry G) := by
    have hin : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        H ((1 - q.2) / 2 * q.1.1 + (1 + q.2) / 2 * q.1.2) *
          ENNReal.ofReal ((1 - q.2) ^ lam * (1 + q.2) ^ (σ - 1)) :=
      (hH.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp
        (((measurable_const.sub measurable_snd).pow_const lam).mul
          ((measurable_const.add measurable_snd).pow_const (σ - 1))))
    exact hin.lintegral_prod_right'.mul
      (ENNReal.measurable_ofReal.comp
        (((measurable_const.sub (measurable_snd.pow_const 2)).pow_const (σ - 1 / 2)).mul
          ((measurable_const.sub (measurable_fst.pow_const 2)).pow_const (lam - 1 / 2))))
  have hdecomp : (∫⁻ u in I, ∫⁻ z₁ in I, ∫⁻ z₂ in I,
      H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
        ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
          (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))) =
      upperTriangleLIntegral lam σ H + upperTriangleLIntegral lam σ (fun y ↦ H (-y)) := by
    have hswap_u : ∀ u ∈ I,
        (∫⁻ z₁ in I, ∫⁻ z₂ in I,
          H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
            ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
              (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))) =
        (∫⁻ z₂ in Set.Ioo u 1, G u z₂) + ∫⁻ z₂ in Set.Ioo (-1 : ℝ) u, G u z₂ := by
      intro u hu
      have hm2 : Measurable fun p : ℝ × ℝ ↦
          H ((1 - p.1) / 2 * u + (1 + p.1) / 2 * p.2) *
            ENNReal.ofReal ((1 - p.1) ^ lam * (1 + p.1) ^ (σ - 1) *
              (1 - p.2 ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) :=
        (hH.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp
          (((((measurable_const.sub measurable_fst).pow_const lam).mul
            ((measurable_const.add measurable_fst).pow_const (σ - 1))).mul
            ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const (σ - 1 / 2))).mul
            measurable_const))
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      have hpull : (∫⁻ z₂ in I, ∫⁻ z₁ in I,
          H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
            ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
              (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))) =
          ∫⁻ z₂ in I, G u z₂ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun z₂ _ ↦ ?_
        dsimp only [G]
        have hm1 : Measurable fun z₁ : ℝ ↦
            H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
              ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) :=
          (hH.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp
            (((measurable_const.sub measurable_id).pow_const lam).mul
              ((measurable_const.add measurable_id).pow_const (σ - 1))))
        rw [← lintegral_mul_const _ hm1]
        refine setLIntegral_congr_fun measurableSet_Ioo fun z₁ hz₁ ↦ ?_
        have hnn : 0 ≤ (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) := by
          have : 0 < 1 - z₁ := by linarith [hz₁.2]
          have : 0 < 1 + z₁ := by linarith [hz₁.1]
          positivity
        rw [show (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) *
              (1 - u ^ 2) ^ (lam - 1 / 2) =
            ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) *
              ((1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) by ring,
          ENNReal.ofReal_mul hnn, ← mul_assoc]
      rw [hpull, setLIntegral_Ioo_split hu.1 hu.2]
    rw [setLIntegral_congr_fun measurableSet_Ioo hswap_u]
    have hm_up : AEMeasurable (fun u ↦ ∫⁻ z₂ in Set.Ioo u 1, G u z₂) (volume.restrict I) := by
      have hm_lint : Measurable fun u : ℝ ↦
          ∫⁻ z₂ in I, ({p : ℝ × ℝ | p.1 < p.2}.indicator (Function.uncurry G)) (u, z₂) :=
        (hG_meas.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
          ).lintegral_prod_right'
      refine hm_lint.aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsub : Set.Ioi u ∩ I = Set.Ioo u 1 := by
        ext z₂; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, I]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans h1, h2⟩⟩
      rw [← hsub, setLIntegral_inter_eq_indicator measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioo fun z₂ _ ↦ ?_
      by_cases h : u < z₂
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h),
          Set.indicator_of_mem (s := {p : ℝ × ℝ | p.1 < p.2}) h]
        rfl
      · simp [Set.indicator, h]
    rw [lintegral_add_left' hm_up, lowerTriangleLIntegral_eq_upper_neg]; rfl
  have hneg_rhs : (∫⁻ y in I, H (-y) * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2))) =
      ∫⁻ y in I, H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2)) := by
    have h := setLIntegral_Ioo_neg (-1) 1
      (fun y ↦ H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2)))
    simpa only [neg_neg, neg_sq] using h
  set C₁ := (2 : ℝ) ^ (lam + σ) * (Polynomial.jacobiBetaConst (-1 / 2) (σ - 1 / 2))⁻¹ *
    (Polynomial.jacobiBetaConst (min (σ - 1) (-1 / 2)) (lam - 1 / 2))⁻¹
  have hC₁_nn : 0 ≤ C₁ := by
    have := Polynomial.jacobiBetaConst_pos (α := -1 / 2) (β := σ - 1 / 2)
      (by norm_num) (by linarith)
    have := Polynomial.jacobiBetaConst_pos (α := min (σ - 1) (-1 / 2)) (β := lam - 1 / 2)
      (lt_min (by linarith) (by norm_num)) (by linarith)
    positivity
  have hC₂ : tripleIntegralBoundConst lam σ = C₁ + C₁ := by
    rw [tripleIntegralBoundConst_def]; dsimp only [C₁]
    rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  rw [hdecomp]
  calc upperTriangleLIntegral lam σ H + upperTriangleLIntegral lam σ (fun y ↦ H (-y))
      ≤ ENNReal.ofReal C₁ *
          (∫⁻ y in I, H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2))) +
        ENNReal.ofReal C₁ *
          (∫⁻ y in I, H (-y) * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2))) :=
        add_le_add (upperTriangleLIntegral_le hlam hσ hH)
          (upperTriangleLIntegral_le hlam hσ (hH.comp measurable_neg))
    _ = ENNReal.ofReal (tripleIntegralBoundConst lam σ) *
          ∫⁻ y in I, H y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2)) := by
        rw [hneg_rhs, ← add_mul, ← ENNReal.ofReal_add hC₁_nn hC₁_nn, ← hC₂]

/-! ## Bochner Integrability and Interval-Integral Corollaries -/

private noncomputable def convCombMap (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 - p.2.1) / 2 * p.1 + (1 + p.2.1) / 2 * p.2.2

private noncomputable def tripleWeight (lam σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 - p.2.1) ^ lam * (1 + p.2.1) ^ (σ - 1) *
    (1 - p.2.2 ^ 2) ^ (σ - 1 / 2) * (1 - p.1 ^ 2) ^ (lam - 1 / 2)

private lemma measurable_convCombMap : Measurable convCombMap := by
  change Measurable fun p : ℝ × ℝ × ℝ ↦ (1 - p.2.1) / 2 * p.1 + (1 + p.2.1) / 2 * p.2.2
  fun_prop

private lemma convCombMap_mem_Ioo {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)) :
    convCombMap p ∈ Set.Ioo (-1 : ℝ) 1 := by
  rcases hp with ⟨⟨hu1, hu2⟩, ⟨hz11, hz12⟩, ⟨hz21, hz22⟩⟩
  change -1 < (1 - p.2.1) / 2 * p.1 + (1 + p.2.1) / 2 * p.2.2 ∧
    (1 - p.2.1) / 2 * p.1 + (1 + p.2.1) / 2 * p.2.2 < 1
  constructor <;> nlinarith

private lemma measurable_tripleWeight (lam σ : ℝ) : Measurable (tripleWeight lam σ) :=
  ((((measurable_const.sub (measurable_fst.comp measurable_snd)).pow_const lam).mul
    ((measurable_const.add (measurable_fst.comp measurable_snd)).pow_const (σ - 1))).mul
    ((measurable_const.sub ((measurable_snd.comp measurable_snd).pow_const 2)).pow_const
      (σ - 1 / 2))).mul
    ((measurable_const.sub (measurable_fst.pow_const 2)).pow_const (lam - 1 / 2))

private lemma tripleWeight_pos {lam σ : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)) :
    0 < tripleWeight lam σ p := by
  rcases hp with ⟨⟨hu1, hu2⟩, ⟨hz11, hz12⟩, ⟨hz21, hz22⟩⟩
  dsimp only [tripleWeight]
  have : 0 < 1 - p.2.1 := by linarith
  have : 0 < 1 + p.2.1 := by linarith
  have : 0 < 1 - p.2.2 ^ 2 := by nlinarith
  have : 0 < 1 - p.1 ^ 2 := by nlinarith
  positivity

private lemma restrict_sq_eq_prod (I : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) =
      (volume.restrict I).prod (volume.restrict I) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

private lemma restrict_cube_eq_prod (I : Set ℝ) :
    (volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ (I ×ˢ I)) =
      (volume.restrict I).prod ((volume.restrict I).prod (volume.restrict I)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_sq_eq_prod]

private lemma quasiMeasurePreserving_convCombMap :
    QuasiMeasurePreserving convCombMap
      ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod
        ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))))
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let μI : Measure ℝ := volume.restrict I
  let μ₃ : Measure (ℝ × ℝ × ℝ) := μI.prod (μI.prod μI)
  refine ⟨measurable_convCombMap.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply measurable_convCombMap hs]
  let Hs : ℝ → ℝ≥0∞ := (s ∩ I).indicator 1
  have hHs_meas : Measurable Hs := measurable_const.indicator (hs.inter measurableSet_Ioo)
  have hrhs_zero :
      ∫⁻ y in I, Hs y * ENNReal.ofReal ((1 - y ^ 2) ^ ((1 / 2 : ℝ) + 1 / 2 - 1 / 2)) = 0 := by
    have hnull : μI (s ∩ I) = 0 := by
      rw [Measure.restrict_apply (hs.inter measurableSet_Ioo), Set.inter_assoc, Set.inter_self]
      rwa [Measure.restrict_apply hs] at hμs
    have hae :
        (fun y ↦ Hs y * ENNReal.ofReal ((1 - y ^ 2) ^ ((1 / 2 : ℝ) + 1 / 2 - 1 / 2))) =ᵐ[μI]
          fun _ ↦ 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
      simp [Hs, Set.indicator_of_notMem hy]
    rw [lintegral_congr_ae hae, lintegral_zero]
  have hle := lintegral_triple_convex_comb_le (lam := 1 / 2) (σ := 1 / 2)
    (by norm_num) (by norm_num) hHs_meas
  rw [hrhs_zero, mul_zero, nonpos_iff_eq_zero] at hle
  let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    Hs (convCombMap p) * ENNReal.ofReal (tripleWeight (1 / 2) (1 / 2) p)
  have hF_meas : Measurable F :=
    (hHs_meas.comp measurable_convCombMap).mul
      (ENNReal.measurable_ofReal.comp (measurable_tripleWeight (1 / 2) (1 / 2)))
  have hprod_eq : (∫⁻ p, F p ∂μ₃) = 0 := by
    rw [lintegral_prod _ hF_meas.aemeasurable]
    simp_rw [show ∀ u, (∫⁻ q, F (u, q) ∂(μI.prod μI)) =
        ∫⁻ z₁ in I, ∫⁻ z₂ in I, F (u, z₁, z₂) from fun u ↦
      lintegral_prod _ (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    exact hle
  have hae_zero : F =ᵐ[μ₃] 0 := (lintegral_eq_zero_iff hF_meas).mp hprod_eq
  have hcube_ae : ∀ᵐ p ∂μ₃, p ∈ I ×ˢ (I ×ˢ I) := by
    dsimp only [μ₃, μI]; rw [← restrict_cube_eq_prod]
    exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hae_not : ∀ᵐ p ∂μ₃, p ∉ convCombMap ⁻¹' s := by
    filter_upwards [hae_zero, hcube_ae] with p hp0 hpcube hps
    have hHs1 : Hs (convCombMap p) = 1 :=
      Set.indicator_of_mem (s := s ∩ I) ⟨hps, convCombMap_mem_Ioo hpcube⟩ 1
    have hw_pos : 0 < ENNReal.ofReal (tripleWeight (1 / 2) (1 / 2) p) :=
      ENNReal.ofReal_pos.mpr (tripleWeight_pos hpcube)
    dsimp only [F, Pi.zero_apply] at hp0
    rw [hHs1, one_mul] at hp0
    exact hw_pos.ne' hp0
  change μ₃ (convCombMap ⁻¹' s) = 0
  simpa only [Classical.not_not, Set.ofPred_mem_eq] using ae_iff.mp hae_not

private lemma lintegral_ofReal_abs_triple_le {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    let I := Set.Ioo (-1 : ℝ) 1
    let μI := volume.restrict I
    let μ₃ := μI.prod (μI.prod μI)
    (∫⁻ p, ENNReal.ofReal (|H (convCombMap p)| * tripleWeight lam σ p) ∂μ₃) ≤
      ENNReal.ofReal (tripleIntegralBoundConst lam σ) *
        ∫⁻ y in I, ENNReal.ofReal (|H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2)) := by
  intro I μI μ₃
  let H₀ : ℝ → ℝ := hH_meas.mk H
  have hH₀_meas : Measurable H₀ := hH_meas.stronglyMeasurable_mk.measurable
  have hae_H₀ : H =ᵐ[μI] H₀ := hH_meas.ae_eq_mk
  have hae_comp : ∀ᵐ p ∂μ₃, H (convCombMap p) = H₀ (convCombMap p) :=
    QuasiMeasurePreserving.ae quasiMeasurePreserving_convCombMap hae_H₀
  let G₀ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |H₀ y|
  have hG₀_meas : Measurable G₀ :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH₀_meas)
  let F₀ : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    G₀ (convCombMap p) * ENNReal.ofReal (tripleWeight lam σ p)
  have hF₀_meas : Measurable F₀ :=
    (hG₀_meas.comp measurable_convCombMap).mul
      (ENNReal.measurable_ofReal.comp (measurable_tripleWeight lam σ))
  have hlhs_ae : (fun p ↦ ENNReal.ofReal (|H (convCombMap p)| * tripleWeight lam σ p)) =ᵐ[μ₃]
      F₀ := by
    filter_upwards [hae_comp] with p hp
    dsimp only [F₀, G₀]; rw [ENNReal.ofReal_mul (abs_nonneg _), hp]
  have hrhs_ae : (fun y ↦ ENNReal.ofReal (|H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))) =ᵐ[μI]
      fun y ↦ G₀ y * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2)) := by
    filter_upwards [hae_H₀] with y hy
    dsimp only [G₀]; rw [ENNReal.ofReal_mul (abs_nonneg _), hy]
  have hlhs_prod : (∫⁻ p, F₀ p ∂μ₃) =
      ∫⁻ u in I, ∫⁻ z₁ in I, ∫⁻ z₂ in I, F₀ (u, z₁, z₂) := by
    rw [lintegral_prod _ hF₀_meas.aemeasurable]
    exact lintegral_congr fun u ↦
      lintegral_prod _ (hF₀_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [lintegral_congr_ae hlhs_ae, lintegral_congr_ae hrhs_ae, hlhs_prod]
  exact lintegral_triple_convex_comb_le hlam hσ hG₀_meas

/-- Joint Bochner integrability on `(-1, 1)^3` of the weighted convex-combination integrand. -/
theorem integrableOn_triple_convex_comb {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hH_int : IntegrableOn (fun y ↦ |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ ↦
        H ((1 - p.2.1) / 2 * p.1 + (1 + p.2.1) / 2 * p.2.2) *
          (1 - p.2.1) ^ lam * (1 + p.2.1) ^ (σ - 1) *
          (1 - p.2.2 ^ 2) ^ (σ - 1 / 2) * (1 - p.1 ^ 2) ^ (lam - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)) volume := by
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let μI : Measure ℝ := volume.restrict I
  let μ₃ : Measure (ℝ × ℝ × ℝ) := μI.prod (μI.prod μI)
  rw [IntegrableOn, restrict_cube_eq_prod]
  have hasm : AEStronglyMeasurable
      (fun p : ℝ × ℝ × ℝ ↦ H (convCombMap p) * tripleWeight lam σ p) μ₃ :=
    (hH_meas.comp_quasiMeasurePreserving quasiMeasurePreserving_convCombMap).mul
      (measurable_tripleWeight lam σ).aestronglyMeasurable
  have hrhs_lt : (∫⁻ y in I, ENNReal.ofReal (|H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int]
    · exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      positivity
  have hcube_ae : ∀ᵐ p ∂μ₃, p ∈ I ×ˢ (I ×ˢ I) := by
    dsimp only [μ₃, μI]; rw [← restrict_cube_eq_prod]
    exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have henorm_eq : (fun p ↦ ‖H (convCombMap p) * tripleWeight lam σ p‖ₑ) =ᵐ[μ₃]
      fun p ↦ ENNReal.ofReal (|H (convCombMap p)| * tripleWeight lam σ p) := by
    filter_upwards [hcube_ae] with p hpcube
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (tripleWeight_pos hpcube).le]
  have hfin : ∫⁻ p, ‖H (convCombMap p) * tripleWeight lam σ p‖ₑ ∂μ₃ < ⊤ := by
    rw [lintegral_congr_ae henorm_eq]
    exact lt_of_le_of_lt (lintegral_ofReal_abs_triple_le hlam hσ hH_meas)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrhs_lt)
  exact Integrable.congr ⟨hasm, hfin⟩
    (Filter.Eventually.of_forall fun p ↦ by dsimp only [convCombMap, tripleWeight]; ring)

/-- Outer `u`-integrability on `(-1, 1)` of the absolute double integral in `(z₁, z₂)`. -/
theorem integrableOn_outer_triple_convex_comb {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hH_int : IntegrableOn (fun y ↦ |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn
      (fun u ↦ ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
          (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume := by
  have hint3 := integrableOn_triple_convex_comb hlam hσ hH_meas.norm
    (hH_int.congr_fun (fun y _ ↦ by simp [abs_abs]) measurableSet_Ioo)
  rw [IntegrableOn, restrict_cube_eq_prod] at hint3
  refine hint3.integral_prod_left.congr ?_
  filter_upwards [hint3.prod_right_ae] with u hu
  rw [integral_prod _ hu]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, Real.norm_eq_abs]

/-- Almost-everywhere joint `(z₁, z₂)`-integrability on `(-1, 1)^2` for `u ∈ (-1, 1)`. -/
theorem ae_integrableOn_inner_convex_comb {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hH_int : IntegrableOn (fun y ↦ |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume) :
    ∀ᵐ u ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      IntegrableOn
        (fun q : ℝ × ℝ ↦
          H ((1 - q.1) / 2 * u + (1 + q.1) / 2 * q.2) *
            (1 - q.1) ^ lam * (1 + q.1) ^ (σ - 1) * (1 - q.2 ^ 2) ^ (σ - 1 / 2))
        (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) volume := by
  have hint3 := integrableOn_triple_convex_comb hlam hσ hH_meas hH_int
  rw [IntegrableOn, restrict_cube_eq_prod] at hint3
  filter_upwards [hint3.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
  rw [IntegrableOn, restrict_sq_eq_prod]
  have hu_pos : (1 - u ^ 2) ^ (lam - 1 / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by nlinarith [hu_mem.1, hu_mem.2]) _).ne'
  exact (hu.mul_const ((1 - u ^ 2) ^ (lam - 1 / 2))⁻¹).congr
    (Filter.Eventually.of_forall fun q ↦ mul_inv_cancel_right₀ hu_pos _)

/-- Bochner interval-integral index-raising bound on `[-1, 1]^3` for all `0 ≤ lam` and `0 < σ`. -/
theorem triple_integral_convex_comb_le {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hH_int : IntegrableOn (fun y ↦ |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume) :
    ∫ u in (-1 : ℝ)..1, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
      |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
        (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
        (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2) ≤
      tripleIntegralBoundConst lam σ *
        ∫ y in (-1 : ℝ)..1, |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2) := by
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let μI : Measure ℝ := volume.restrict I
  let μ₃ : Measure (ℝ × ℝ × ℝ) := μI.prod (μI.prod μI)
  have hint3 := integrableOn_triple_convex_comb hlam hσ hH_meas.norm
    (hH_int.congr_fun (fun y _ ↦ by simp [abs_abs]) measurableSet_Ioo)
  rw [IntegrableOn, restrict_cube_eq_prod] at hint3
  have hint3' : Integrable (fun p : ℝ × ℝ × ℝ ↦ |H (convCombMap p)| * tripleWeight lam σ p) μ₃ :=
    hint3.congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [convCombMap, tripleWeight, Real.norm_eq_abs]; ring)
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  have hiter : (∫ u in I, ∫ z₁ in I, ∫ z₂ in I,
      |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
        (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
        (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) =
      ∫ p, |H (convCombMap p)| * tripleWeight lam σ p ∂μ₃ := by
    rw [integral_prod _ hint3']
    refine integral_congr_ae ?_
    filter_upwards [hint3'.prod_right_ae] with u hu
    rw [integral_prod _ hu]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z₁ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun z₂ ↦ ?_))
    dsimp only [convCombMap, tripleWeight]; ring
  rw [hiter]
  have hnn3 : 0 ≤ᵐ[μ₃] fun p : ℝ × ℝ × ℝ ↦ |H (convCombMap p)| * tripleWeight lam σ p := by
    have hcube_ae : ∀ᵐ p ∂μ₃, p ∈ I ×ˢ (I ×ˢ I) := by
      dsimp only [μ₃, μI]; rw [← restrict_cube_eq_prod]
      exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    filter_upwards [hcube_ae] with p hp
    exact mul_nonneg (abs_nonneg _) (tripleWeight_pos hp).le
  have hnn_rhs : 0 ≤ᵐ[μI] fun y ↦ |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    positivity
  have hrhs_val_nn : 0 ≤ tripleIntegralBoundConst lam σ *
      ∫ y in I, |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2) :=
    mul_nonneg (tripleIntegralBoundConst_nonneg hlam hσ) (integral_nonneg_of_ae hnn_rhs)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_val_nn,
    ofReal_integral_eq_lintegral_ofReal hint3' hnn3,
    ENNReal.ofReal_mul (tripleIntegralBoundConst_nonneg hlam hσ),
    ofReal_integral_eq_lintegral_ofReal hH_int hnn_rhs]
  exact lintegral_ofReal_abs_triple_le hlam hσ hH_meas

/-- Signed inner-integral corollary bounding the outer `u`-integral of the absolute `(z₁, z₂)`
double integral on `[-1, 1]`. -/
theorem abs_inner_triple_integral_convex_comb_le {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hH_int : IntegrableOn (fun y ↦ |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume) :
    ∫ u in (-1 : ℝ)..1,
      |∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)| *
        (1 - u ^ 2) ^ (lam - 1 / 2) ≤
      tripleIntegralBoundConst lam σ *
        ∫ y in (-1 : ℝ)..1, |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2) := by
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let μI : Measure ℝ := volume.restrict I
  have hint_signed := integrableOn_triple_convex_comb hlam hσ hH_meas hH_int
  rw [IntegrableOn, restrict_cube_eq_prod] at hint_signed
  have hint_outer_abs := integrableOn_outer_triple_convex_comb hlam hσ hH_meas hH_int
  have hint_lhs : IntegrableOn
      (fun u ↦ |∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)| *
        (1 - u ^ 2) ^ (lam - 1 / 2)) I volume := by
    refine hint_signed.integral_prod_left.norm.congr ?_
    filter_upwards [hint_signed.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
    have hu_nn : 0 ≤ (1 - u ^ 2) ^ (lam - 1 / 2) :=
      Real.rpow_nonneg (by nlinarith [hu_mem.1, hu_mem.2]) _
    rw [integral_prod _ hu]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, Real.norm_eq_abs, integral_mul_const]
    rw [abs_mul, abs_of_nonneg hu_nn]
  calc ∫ u in (-1 : ℝ)..1,
        |∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)| *
          (1 - u ^ 2) ^ (lam - 1 / 2)
      = ∫ u in I,
        |∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)| *
          (1 - u ^ 2) ^ (lam - 1 / 2) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ u in I, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
          (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2) := by
        refine integral_mono_ae hint_lhs hint_outer_abs ?_
        filter_upwards [ae_integrableOn_inner_convex_comb hlam hσ hH_meas hH_int,
          ae_restrict_mem measurableSet_Ioo] with u hu_in hu_mem
        rw [IntegrableOn, restrict_sq_eq_prod] at hu_in
        have hu_nn : 0 ≤ (1 - u ^ 2) ^ (lam - 1 / 2) :=
          Real.rpow_nonneg (by nlinarith [hu_mem.1, hu_mem.2]) _
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo, integral_mul_const]
        gcongr
        have hsq_ae : ∀ᵐ q ∂(μI.prod μI), q ∈ I ×ˢ I := by
          dsimp only [μI]; rw [← restrict_sq_eq_prod]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        have hnorm_eq : (fun q : ℝ × ℝ ↦
            ‖H ((1 - q.1) / 2 * u + (1 + q.1) / 2 * q.2) *
              (1 - q.1) ^ lam * (1 + q.1) ^ (σ - 1) * (1 - q.2 ^ 2) ^ (σ - 1 / 2)‖) =ᵐ[μI.prod μI]
            fun q : ℝ × ℝ ↦
              |H ((1 - q.1) / 2 * u + (1 + q.1) / 2 * q.2)| *
                (1 - q.1) ^ lam * (1 + q.1) ^ (σ - 1) * (1 - q.2 ^ 2) ^ (σ - 1 / 2) := by
          filter_upwards [hsq_ae] with q ⟨hz₁, hz₂⟩
          have hw_nn : 0 ≤ (1 - q.1) ^ lam * ((1 + q.1) ^ (σ - 1) *
              (1 - q.2 ^ 2) ^ (σ - 1 / 2)) := by
            have : 0 < 1 - q.1 := by linarith [hz₁.2]
            have : 0 < 1 + q.1 := by linarith [hz₁.1]
            have : 0 < 1 - q.2 ^ 2 := by nlinarith [hz₂.1, hz₂.2]
            positivity
          rw [Real.norm_eq_abs, mul_assoc, mul_assoc, abs_mul, abs_of_nonneg hw_nn]
          ring
        have hu_abs := hu_in.norm.congr hnorm_eq
        rw [← integral_prod _ hu_in, ← Real.norm_eq_abs, ← integral_prod _ hu_abs,
          ← integral_congr_ae hnorm_eq]
        exact norm_integral_le_integral_norm _
    _ = ∫ u in (-1 : ℝ)..1, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
          (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo]
    _ ≤ tripleIntegralBoundConst lam σ *
        ∫ y in (-1 : ℝ)..1, |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2) :=
      triple_integral_convex_comb_le hlam hσ hH_meas hH_int

/-- Interval integrability on `[-1, 1]` of the outer `u`-integrand. -/
theorem intervalIntegrable_outer_triple_convex_comb {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hH_int : IntegrableOn (fun y ↦ |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume) :
    IntervalIntegrable
      (fun u ↦ ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
          (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2))
      volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
    (integrableOn_outer_triple_convex_comb hlam hσ hH_meas hH_int)

/-- Bochner set-integral index-raising bound on `Set.Ioo (-1, 1)^3` for all `0 ≤ lam` and
`0 < σ`. -/
theorem setIntegral_triple_convex_comb_le {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hH_int : IntegrableOn (fun y ↦ |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2))
      (Set.Ioo (-1 : ℝ) 1) volume) :
    ∫ u in Set.Ioo (-1 : ℝ) 1, ∫ z₁ in Set.Ioo (-1 : ℝ) 1, ∫ z₂ in Set.Ioo (-1 : ℝ) 1,
      |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
        (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
        (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2) ≤
      tripleIntegralBoundConst lam σ *
        ∫ y in Set.Ioo (-1 : ℝ) 1, |H y| * (1 - y ^ 2) ^ (lam + σ - 1 / 2) := by
  simpa only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] using
    triple_integral_convex_comb_le hlam hσ hH_meas hH_int

end Papers.arxiv_2108_00247
