module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chnag-Jian Zhao (Chang-Jian Zhao),
   "Orlicz version of the mixed width integrals", arXiv:2103.09751 (v1),
   https://arxiv.org/abs/2103.09751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09751.WidthIntegrals

import Papers.arxiv_2103_09751.StrictJensen
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# $L_p$-Mixed Width Integrals and Harmonic Brunn–Minkowski Width Inequalities

This module formalizes Section 2.2 of *Orlicz version of the mixed width integrals*
(`arXiv:2103.09751v1`) under standard Lean axioms:

- **$L_p$-mixed width integrals**: `lpMixedWidthIntegral`, diagonal recovery, positivity, the
  reverse Minkowski inequality (`lpMixedWidthIntegral_rpow_ge`, `lpMixedWidthIntegral_pow_ge`),
  and sharp equality characterization (`lpMixedWidthIntegral_rpow_eq_iff`,
  `lpMixedWidthIntegral_pow_eq_iff`).
- **Harmonic $L_p$-width profile and Brunn–Minkowski inequalities**: `lpWidthProfile`, profile-level
  (`profileWidthIntegral_lpWidthProfile_rpow_ge`) and realizing-body
  (`widthIntegral_rpow_ge_of_halfWidth_rpow_neg_eq`) Brunn–Minkowski width inequalities with sharp
  equality characterizations.
- **Explicit counterexamples and variational formula**: non-realizability of eq. (2.6) in
  $\mathbb{R}^2$ (`not_exists_isOriginConvexBody_lpWidth_finTwo`), non-dilation equality in
  Proposition 2.3 on $\mathbb{R}^1$ and $\mathbb{R}^2$
  (`exists_counterexample_prop_2_3_not_dilates`,
  `exists_counterexample_prop_2_3_not_dilates_finTwo`), the right-hand variational derivative
  formula (`tendsto_lpWidthPerturb_profileWidthIntegral`), and planar counterexamples refuting
  the literal line 233 variational formula (`exists_counterexample_lpWidth_variational_finTwo`,
  `exists_counterexample_lpWidth_variational_baseline_finTwo`).

## Main declarations

- `lpMixedWidthIntegral`, `lpMixedWidthIntegral_self`, `lpMixedWidthIntegral_pos`,
  `lpMixedWidthIntegral_rpow_ge`, `lpMixedWidthIntegral_pow_ge`,
  `lpMixedWidthIntegral_rpow_eq_iff`, `lpMixedWidthIntegral_pow_eq_iff`.
- `lpWidthProfile`, `profileWidthIntegral_lpWidthProfile_rpow_ge`,
  `profileWidthIntegral_lpWidthProfile_rpow_eq_iff`,
  `widthIntegral_rpow_ge_of_halfWidth_rpow_neg_eq`,
  `widthIntegral_rpow_eq_iff_of_halfWidth_rpow_neg_eq`.
- `not_exists_isOriginConvexBody_lpWidth_finTwo`, `exists_counterexample_prop_2_3_not_dilates`,
  `exists_counterexample_prop_2_3_not_dilates_finTwo`,
  `tendsto_lpWidthPerturb_profileWidthIntegral`,
  `exists_counterexample_lpWidth_variational_finTwo`,
  `exists_counterexample_lpWidth_variational_baseline_finTwo`.

## Source correspondence

- `main.tex`, Section 2.2, eqs. (2.6)–(2.9), Definition 2.1,
  Proposition 2.2, and Proposition 2.3 (lines 225–268): `lpWidthProfile`, `lpMixedWidthIntegral`,
  `lpMixedWidthIntegral_rpow_ge`, `lpMixedWidthIntegral_rpow_eq_iff`,
  `profileWidthIntegral_lpWidthProfile_rpow_ge`, `profileWidthIntegral_lpWidthProfile_rpow_eq_iff`,
  `tendsto_lpWidthPerturb_profileWidthIntegral`.

## Formalization Notes

- **Line 233 variational formula**: Differentiating $(b(K, u)^{-p} + \varepsilon b(L, u)^{-p})$ at
  $\varepsilon = 0^+$ yields $-\frac{p}{n - i} \lim_{\varepsilon \to 0^+}
  \frac{A_i(w_\varepsilon) - A_i(K)}{\varepsilon} = A_{-p, i}(K, L)$
  (`tendsto_lpWidthPerturb_profileWidthIntegral`), correcting $-\frac{np}{n - i}$ and $A_i(L)$.
  Even when a realizing family $Q(\varepsilon) \in \mathcal{K}^2$ exists, the literal factor $n$
  yields $2 A_{-1, 0}(B, B) \ne A_{-1, 0}(B, B)$
  (`exists_counterexample_lpWidth_variational_finTwo`) and the $A_i(L)$ baseline causes the
  difference quotient to diverge when $A_i(K) \ne A_i(L)$
  (`exists_counterexample_lpWidth_variational_baseline_finTwo`).
- **Eq. (2.6) & Proposition 2.3 (lines 227–267)**: $(b(K, u)^{-p} + b(L, u)^{-p})^{-1/p}$ need not
  be the half-width of any convex body (`not_exists_isOriginConvexBody_lpWidth_finTwo`), and when a
  realizing body $Q$ exists, equality in (2.9) holds iff `HaveSimilarWidth K L` rather than dilation
  (`exists_counterexample_prop_2_3_not_dilates`,
  `exists_counterexample_prop_2_3_not_dilates_finTwo`).
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2103_09751

/-- The $L_p$-mixed width integral
$A_{-p, i}(K, L) = \frac{1}{n} \int_{S^{n-1}} b(K, u)^{n - i + p} b(L, u)^{-p} \, dS(u)$ of two
subsets $K, L \subseteq \mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore]
def lpMixedWidthIntegral {n : ℕ} (p : ℝ) (i : ℕ)
    (K L : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    halfWidth K u.1 ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `lpMixedWidthIntegral`. -/
theorem lpMixedWidthIntegral_def {n : ℕ} (p : ℝ) (i : ℕ)
    (K L : Set (EuclideanSpace ℝ (Fin n))) :
    lpMixedWidthIntegral p i K L = (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth K u.1 ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

/-- Diagonal recovery $A_{-p, i}(K, K) = A_i(K)$ for any $p \in \mathbb{R}$ and origin convex body
$K$. -/
@[simp, grind =]
theorem lpMixedWidthIntegral_self {n : ℕ} (p : ℝ) (i : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K) :
    lpMixedWidthIntegral p i K K = widthIntegral i K := by
  rw [lpMixedWidthIntegral_def, widthIntegral_def]
  congr 2; ext u
  have hpos := halfWidth_pos_of_isOriginConvexBody hK u
  rw [← Real.rpow_add hpos, add_neg_cancel_right, Real.rpow_natCast]

/-- Strict positivity of `lpMixedWidthIntegral p i K L` for $i < n$ and origin convex bodies
$K, L$. -/
theorem lpMixedWidthIntegral_pos {n i : ℕ} (p : ℝ) (hi : i < n)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    0 < lpMixedWidthIntegral p i K L := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth K u.1 ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p)) :=
    ((continuous_halfWidth_sphere hK).rpow_const fun u ↦
      Or.inl (halfWidth_pos_of_isOriginConvexBody hK u).ne').mul
      ((continuous_halfWidth_sphere hL).rpow_const fun u ↦
        Or.inl (halfWidth_pos_of_isOriginConvexBody hL u).ne')
  rw [lpMixedWidthIntegral_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (sphere_integral_pos_of_continuous_pos hn hcont fun u ↦ mul_pos
      (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hK u) _)
      (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hL u) _))

private lemma strictConvexOn_rpow_neg_Ioi {q : ℝ} (hq : 0 < q) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (-q)) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)) fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  have hd1 : ∀ᶠ y in 𝓝 x, deriv (fun t : ℝ ↦ t ^ (-q)) y = (-q) * y ^ (-q - 1) := by
    filter_upwards [Ioi_mem_nhds hx_pos] with y hy
    exact (Real.hasDerivAt_rpow_const (p := -q) (Or.inl hy.out.ne')).deriv
  have hd2 : HasDerivAt (deriv (fun t : ℝ ↦ t ^ (-q)))
      ((-q) * ((-q - 1) * x ^ (-q - 1 - 1))) x :=
    ((Real.hasDerivAt_rpow_const (p := -q - 1) (Or.inl hx_pos.ne')).const_mul
      (-q)).congr_of_eventuallyEq hd1
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2.deriv, ← mul_assoc]
  exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hq) (by linarith))
    (Real.rpow_pos_of_pos hx_pos _)

private lemma jensen_rpow_neg_profile_sphere {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 0 < p)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsProbabilityMeasure μ]
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ u, 0 < g u) :
    let q : ℝ := p / ((n - i : ℕ) : ℝ)
    (∫ u, g u ∂μ) ^ (-q) ≤ ∫ u, g u ^ (-q) ∂μ ∧
      ((∫ u, g u ^ (-q) ∂μ = (∫ u, g u ∂μ) ^ (-q)) ↔
        ∃ c : ℝ, g =ᵐ[μ] Function.const _ c) := by
  have hni : 0 < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  let q : ℝ := p / ((n - i : ℕ) : ℝ)
  let ψ : ℝ → ℝ := fun t ↦ t ^ (-q)
  have hψ_strict : StrictConvexOn ℝ (Ioi 0) ψ := strictConvexOn_rpow_neg_Ioi (div_pos hp hni)
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψg_cont : Continuous (fun u ↦ ψ (g u)) :=
    hg_cont.rpow_const fun u ↦ Or.inl (hg_pos u).ne'
  have hψ_int : Integrable (fun u ↦ ψ (g u)) μ :=
    hψg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨jensen_inequality (convex_Ioi 0) hg_int (ae_of_all _ hg_pos) hψ_strict.convexOn hψ_int,
    jensen_eq_iff_ae_const (convex_Ioi 0) hg_int (ae_of_all _ hg_pos) hψ_strict hψ_int⟩

private lemma profile_lpMixed_rpow_ge {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 0 < p)
    {w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ u, 0 < w u)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : Convex.IsOriginConvexBody M) :
    profileWidthIntegral i w ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
      widthIntegral i M ^ (-p / ((n - i : ℕ) : ℝ)) ≤
        (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          w u ^ ((n - i : ℕ) + p) * halfWidth M u.1 ^ (-p)
            ∂(volume : Measure _).toSphere ∧
    (((n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          w u ^ ((n - i : ℕ) + p) * halfWidth M u.1 ^ (-p)
            ∂(volume : Measure _).toSphere =
        profileWidthIntegral i w ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
          widthIntegral i M ^ (-p / ((n - i : ℕ) : ℝ))) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ u, w u = c * halfWidth M u.1) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hni_nat : 0 < n - i := Nat.sub_pos_of_lt hi
  have hni : 0 < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr hni_nat
  have hAw : 0 < profileWidthIntegral i w :=
    mul_pos (inv_pos.mpr hn)
      (sphere_integral_pos_of_continuous_pos (Nat.zero_lt_of_lt hi) (hw_cont.pow _)
        fun u ↦ pow_pos (hw_pos u) _)
  have hAM : 0 < widthIntegral i M := widthIntegral_pos hi hM
  let d : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (w u ^ (n - i) / (n * profileWidthIntegral i w))
  have hd_meas : Measurable d := ((hw_cont.pow _).div_const _).measurable.ennreal_ofReal
  let ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity d
  have : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnn : ∀ u, 0 ≤ w u ^ (n - i) / (n * profileWidthIntegral i w) :=
      fun u ↦ div_nonneg (pow_nonneg (hw_pos u).le _) (by positivity)
    have hlint : ∫⁻ u, d u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        ENNReal.ofReal (∫ u, w u ^ (n - i) / (n * profileWidthIntegral i w)
          ∂(volume : Measure _).toSphere) :=
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_sphere_continuous ((hw_cont.pow _).div_const _)) (ae_of_all _ hnn)).symm
    have hev : ∫ u, w u ^ (n - i) / (n * profileWidthIntegral i w)
        ∂(volume : Measure _).toSphere = 1 := by
      simp only [div_eq_mul_inv]
      rw [integral_mul_const]
      have hdef : ∫ u, w u ^ (n - i) ∂(volume : Measure _).toSphere =
          n * profileWidthIntegral i w := by
        rw [profileWidthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      rw [hdef, mul_inv_cancel₀ (mul_pos hn hAw).ne']
    exact hlint.trans (by rw [hev, ENNReal.ofReal_one])
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun u ↦ (halfWidth M u.1 / w u) ^ (n - i)
  have hg_cont : Continuous g :=
    ((continuous_halfWidth_sphere hM).div hw_cont fun u ↦ (hw_pos u).ne').pow _
  have hg_pos : ∀ u, 0 < g u :=
    fun u ↦ pow_pos (div_pos (halfWidth_pos_of_isOriginConvexBody hM u) (hw_pos u)) _
  let q : ℝ := p / ((n - i : ℕ) : ℝ)
  obtain ⟨hjens, hjens_iff⟩ := jensen_rpow_neg_profile_sphere hi hp (μ := ν) hg_cont hg_pos
  have hint_ν : ∀ F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      ∫ u, F u ∂ν = (n * profileWidthIntegral i w)⁻¹ *
        ∫ u, F u * w u ^ (n - i) ∂(volume : Measure _).toSphere := fun F ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun u ↦ (d u).toReal • F u) =
        fun u ↦ (n * profileWidthIntegral i w)⁻¹ * (F u * w u ^ (n - i)) := by
      ext u
      have hnn : 0 ≤ w u ^ (n - i) / (n * profileWidthIntegral i w) :=
        div_nonneg (pow_nonneg (hw_pos u).le _) (by positivity)
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]; ring
    rw [heq, integral_const_mul]
  have hg_eval : ∫ u, g u ∂ν = widthIntegral i M / profileWidthIntegral i w := by
    rw [hint_ν g]
    have hfun : (fun u ↦ g u * w u ^ (n - i)) = fun u ↦ halfWidth M u.1 ^ (n - i) := by
      ext u; dsimp only [g]; rw [div_pow, div_mul_cancel₀ _ (pow_pos (hw_pos u) _).ne']
    rw [hfun]
    have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        halfWidth M u.1 ^ (n - i) ∂(volume : Measure _).toSphere = n * widthIntegral i M := by
      rw [widthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    rw [hdef]; field_simp [hn.ne', hAw.ne']
  set Imix : ℝ := (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    w u ^ ((n - i : ℕ) + p) * halfWidth M u.1 ^ (-p) ∂(volume : Measure _).toSphere
  have hψ_eval : ∫ u, g u ^ (-q) ∂ν = Imix / profileWidthIntegral i w := by
    rw [hint_ν (fun u ↦ g u ^ (-q))]
    have hfun : (fun u ↦ g u ^ (-q) * w u ^ (n - i)) =
        fun u ↦ w u ^ ((n - i : ℕ) + p) * halfWidth M u.1 ^ (-p) := by
      ext u
      have hMu := halfWidth_pos_of_isOriginConvexBody hM u
      dsimp only [g, q]
      rw [← Real.rpow_natCast (halfWidth M u.1 / w u) (n - i),
        ← Real.rpow_mul (div_pos hMu (hw_pos u)).le,
        show ((n - i : ℕ) : ℝ) * -(p / ((n - i : ℕ) : ℝ)) = -p by field_simp [hni.ne'],
        Real.div_rpow hMu.le (hw_pos u).le, div_eq_mul_inv, ← Real.rpow_neg (hw_pos u).le,
        neg_neg, ← Real.rpow_natCast (w u) (n - i), mul_assoc, ← Real.rpow_add (hw_pos u),
        add_comm p ((n - i : ℕ) : ℝ), mul_comm (halfWidth M u.1 ^ (-p))]
    rw [hfun]
    have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        w u ^ ((n - i : ℕ) + p) * halfWidth M u.1 ^ (-p) ∂(volume : Measure _).toSphere =
          n * Imix := by
      dsimp only [Imix]; rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    rw [hdef]; field_simp [hn.ne', hAw.ne']
  have halg : (widthIntegral i M / profileWidthIntegral i w) ^ (-q) * profileWidthIntegral i w =
      profileWidthIntegral i w ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
        widthIntegral i M ^ (-p / ((n - i : ℕ) : ℝ)) := by
    rw [show -q = -p / ((n - i : ℕ) : ℝ) by dsimp only [q]; ring,
      Real.div_rpow hAM.le hAw.le, div_eq_mul_inv, ← Real.rpow_neg hAw.le, neg_div, neg_neg,
      mul_assoc, ← Real.rpow_add_one hAw.ne',
      show p / ((n - i : ℕ) : ℝ) + 1 = ((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ) by
        field_simp [hni.ne']; ring, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hg_eval, hψ_eval] at hjens
    have hmul := mul_le_mul_of_nonneg_right hjens hAw.le
    rwa [div_mul_cancel₀ _ hAw.ne', halg] at hmul
  · refine ⟨fun heq ↦ ?_, fun ⟨c, hc, hsim⟩ ↦ ?_⟩
    · have hjens_eq : ∫ u, g u ^ (-q) ∂ν = (∫ u, g u ∂ν) ^ (-q) := by
        rw [hψ_eval, hg_eval, div_eq_iff hAw.ne', eq_comm, halg, heq]
      obtain ⟨c₀, hc_ae⟩ := hjens_iff.mp hjens_eq
      have hc_sph : g =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere]
          Function.const _ c₀ := by
        change ∀ᵐ u ∂ν, g u = Function.const _ c₀ u at hc_ae
        dsimp only [ν] at hc_ae
        rw [ae_withDensity_iff hd_meas] at hc_ae
        refine hc_ae.mono fun u hu ↦ hu ?_
        dsimp only [d]
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact div_pos (pow_pos (hw_pos u) _) (by positivity)
      have hall : ∀ u, g u = c₀ := eq_of_ae_toSphere_eq hg_cont continuous_const hc_sph
      obtain ⟨u₀⟩ := nonempty_sphere_of_pos (Nat.zero_lt_of_lt hi)
      have hc₀_pos : 0 < c₀ := hall u₀ ▸ hg_pos u₀
      let r : ℝ := c₀ ^ (((n - i : ℕ) : ℝ)⁻¹)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hc₀_pos _
      have hr_pow : r ^ (n - i) = c₀ := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc₀_pos.le, inv_mul_cancel₀ hni.ne', Real.rpow_one]
      refine ⟨r⁻¹, inv_pos.mpr hr_pos, fun u ↦ ?_⟩
      have hu : (halfWidth M u.1 / w u) ^ (n - i) = r ^ (n - i) := (hall u).trans hr_pow.symm
      have hdiv_eq : halfWidth M u.1 / w u = r :=
        (pow_left_inj₀
          (div_pos (halfWidth_pos_of_isOriginConvexBody hM u) (hw_pos u)).le hr_pos.le
          hni_nat.ne').mp hu
      have hMw : halfWidth M u.1 = r * w u := (div_eq_iff (hw_pos u).ne').mp hdiv_eq
      rw [hMw, inv_mul_cancel_left₀ hr_pos.ne']
    · have hAw_sim : profileWidthIntegral i w = c ^ (n - i) * widthIntegral i M := by
        rw [profileWidthIntegral_def, widthIntegral_def]
        have hfun : (fun u ↦ w u ^ (n - i)) = fun u ↦ c ^ (n - i) * halfWidth M u.1 ^ (n - i) := by
          ext u; rw [hsim u, mul_pow]
        rw [hfun, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
      have hImix_sim : Imix = c ^ ((n - i : ℕ) + p) * widthIntegral i M := by
        dsimp only [Imix]
        rw [widthIntegral_def]
        have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            w u ^ ((n - i : ℕ) + p) * halfWidth M u.1 ^ (-p)) =
            fun u ↦ c ^ ((n - i : ℕ) + p) * halfWidth M u.1 ^ (n - i) := by
          ext u
          have hMu := halfWidth_pos_of_isOriginConvexBody hM u
          rw [hsim u, Real.mul_rpow hc.le hMu.le, mul_assoc, ← Real.rpow_add hMu,
            add_neg_cancel_right, Real.rpow_natCast]
        rw [hfun, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
      rw [hImix_sim, hAw_sim, Real.mul_rpow (pow_pos hc _).le hAM.le,
        ← Real.rpow_natCast c (n - i), ← Real.rpow_mul hc.le,
        mul_div_cancel₀ _ hni.ne', mul_assoc, ← Real.rpow_add hAM,
        show ((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ) + -p / ((n - i : ℕ) : ℝ) = 1 by
          field_simp [hni.ne']; ring, Real.rpow_one]

/-- **Reverse Minkowski inequality for $L_p$-mixed width integrals**: for $i < n$, $p > 0$
(in particular $p \ge 1$), and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
$A_i(K)^{n - i + p} A_i(L)^{-p} \le A_{-p, i}(K, L)^{n - i}$. -/
theorem lpMixedWidthIntegral_rpow_ge {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral i K ^ ((n - i : ℕ) + p) * widthIntegral i L ^ (-p) ≤
      lpMixedWidthIntegral p i K L ^ ((n - i : ℕ) : ℝ) := by
  have hni : 0 < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hAL : 0 < widthIntegral i L := widthIntegral_pos hi hL
  have hprof := (profile_lpMixed_rpow_ge hi hp (continuous_halfWidth_sphere hK)
    (halfWidth_pos_of_isOriginConvexBody hK) hL).1
  rw [← widthIntegral_eq_profileWidthIntegral i K] at hprof
  change widthIntegral i K ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
      widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ)) ≤ lpMixedWidthIntegral p i K L at hprof
  have hpow := Real.rpow_le_rpow (mul_pos (Real.rpow_pos_of_pos hAK _)
    (Real.rpow_pos_of_pos hAL _)).le hprof hni.le
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hAK _).le (Real.rpow_pos_of_pos hAL _).le,
    ← Real.rpow_mul hAK.le, ← Real.rpow_mul hAL.le,
    div_mul_cancel₀ _ hni.ne', div_mul_cancel₀ _ hni.ne'] at hpow
  exact hpow

/-- Natural-exponent form of `lpMixedWidthIntegral_rpow_ge`. -/
theorem lpMixedWidthIntegral_pow_ge {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral i K ^ ((n - i : ℕ) + p) * widthIntegral i L ^ (-p) ≤
      lpMixedWidthIntegral p i K L ^ (n - i) := by
  rw [← Real.rpow_natCast]
  exact lpMixedWidthIntegral_rpow_ge hi hp hK hL

/-- **Equality characterization for $L_p$-mixed width integrals**: for $i < n$, $p > 0$
(in particular $p \ge 1$), and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
$A_{-p, i}(K, L)^{n - i} = A_i(K)^{n - i + p} A_i(L)^{-p}$ holds if and only if $K$ and $L$ have
similar width. -/
theorem lpMixedWidthIntegral_rpow_eq_iff {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    lpMixedWidthIntegral p i K L ^ ((n - i : ℕ) : ℝ) =
      widthIntegral i K ^ ((n - i : ℕ) + p) * widthIntegral i L ^ (-p) ↔
        HaveSimilarWidth K L := by
  have hni : 0 < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hAL : 0 < widthIntegral i L := widthIntegral_pos hi hL
  have hmix : 0 < lpMixedWidthIntegral p i K L := lpMixedWidthIntegral_pos p hi hK hL
  have hprof_iff := (profile_lpMixed_rpow_ge hi hp (continuous_halfWidth_sphere hK)
    (halfWidth_pos_of_isOriginConvexBody hK) hL).2
  rw [← widthIntegral_eq_profileWidthIntegral i K] at hprof_iff
  change (lpMixedWidthIntegral p i K L =
      widthIntegral i K ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
        widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ))) ↔ HaveSimilarWidth K L at hprof_iff
  rw [← hprof_iff]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h1 : lpMixedWidthIntegral p i K L ^ ((n - i : ℕ) : ℝ) =
        (widthIntegral i K ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
          widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ))) ^ ((n - i : ℕ) : ℝ) := by
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hAK _).le (Real.rpow_pos_of_pos hAL _).le,
        ← Real.rpow_mul hAK.le, ← Real.rpow_mul hAL.le,
        div_mul_cancel₀ _ hni.ne', div_mul_cancel₀ _ hni.ne']
      exact heq
    exact Real.rpow_left_injOn hni.ne' hmix.le
      (mul_pos (Real.rpow_pos_of_pos hAK _) (Real.rpow_pos_of_pos hAL _)).le h1
  · rw [heq, Real.mul_rpow (Real.rpow_pos_of_pos hAK _).le (Real.rpow_pos_of_pos hAL _).le,
      ← Real.rpow_mul hAK.le, ← Real.rpow_mul hAL.le,
      div_mul_cancel₀ _ hni.ne', div_mul_cancel₀ _ hni.ne']

/-- Natural-exponent form of `lpMixedWidthIntegral_rpow_eq_iff`. -/
theorem lpMixedWidthIntegral_pow_eq_iff {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    lpMixedWidthIntegral p i K L ^ (n - i) =
      widthIntegral i K ^ ((n - i : ℕ) + p) * widthIntegral i L ^ (-p) ↔
        HaveSimilarWidth K L := by
  rw [← Real.rpow_natCast]
  exact lpMixedWidthIntegral_rpow_eq_iff hi hp hK hL

/-- The spherical $L_p$-harmonic width profile
$w_p(K, L)(u) = \left(b(K, u)^{-p} + b(L, u)^{-p}\right)^{-1/p}$ on $S^{n-1}$. -/
@[expose, nolint defsWithUnderscore]
def lpWidthProfile {n : ℕ} (p : ℝ) (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p)) ^ (-1 / p)

/-- Definitional unfolding of `lpWidthProfile`. -/
theorem lpWidthProfile_def {n : ℕ} (p : ℝ) (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    lpWidthProfile p K L u = (halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p)) ^ (-1 / p) := rfl

private lemma continuous_lpWidthProfile {n : ℕ} {p : ℝ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    Continuous (lpWidthProfile p K L) := by
  have hsum : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p)) :=
    ((continuous_halfWidth_sphere hK).rpow_const fun u ↦
      Or.inl (halfWidth_pos_of_isOriginConvexBody hK u).ne').add
      ((continuous_halfWidth_sphere hL).rpow_const fun u ↦
        Or.inl (halfWidth_pos_of_isOriginConvexBody hL u).ne')
  exact hsum.rpow_const fun u ↦ Or.inl (add_pos
    (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hK u) _)
    (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hL u) _)).ne'

private lemma lpWidthProfile_pos {n : ℕ} {p : ℝ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < lpWidthProfile p K L u :=
  Real.rpow_pos_of_pos (add_pos
    (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hK u) _)
    (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hL u) _)) _

private lemma lpWidthProfile_rpow_neg {n : ℕ} {p : ℝ} (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    lpWidthProfile p K L u ^ (-p) = halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p) := by
  have hsum_pos : 0 < halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p) := add_pos
    (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hK u) _)
    (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hL u) _)
  rw [lpWidthProfile_def, ← Real.rpow_mul hsum_pos.le,
    show (-1 / p) * (-p) = 1 by field_simp [hp.ne'], Real.rpow_one]

private lemma profileWidthIntegral_lpWidthProfile_decomp {n i : ℕ} {p : ℝ} (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    profileWidthIntegral i (lpWidthProfile p K L) =
      (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        lpWidthProfile p K L u ^ ((n - i : ℕ) + p) * halfWidth K u.1 ^ (-p)
          ∂(volume : Measure _).toSphere +
      (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        lpWidthProfile p K L u ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p)
          ∂(volume : Measure _).toSphere := by
  have hcont_w := continuous_lpWidthProfile (p := p) hK hL
  have hintK : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      lpWidthProfile p K L u ^ ((n - i : ℕ) + p) * halfWidth K u.1 ^ (-p))
      (volume : Measure _).toSphere :=
    integrable_sphere_continuous <|
      (hcont_w.rpow_const fun u ↦ Or.inl (lpWidthProfile_pos hK hL u).ne').mul
        ((continuous_halfWidth_sphere hK).rpow_const fun u ↦
          Or.inl (halfWidth_pos_of_isOriginConvexBody hK u).ne')
  have hintL : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      lpWidthProfile p K L u ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p))
      (volume : Measure _).toSphere :=
    integrable_sphere_continuous <|
      (hcont_w.rpow_const fun u ↦ Or.inl (lpWidthProfile_pos hK hL u).ne').mul
        ((continuous_halfWidth_sphere hL).rpow_const fun u ↦
          Or.inl (halfWidth_pos_of_isOriginConvexBody hL u).ne')
  rw [profileWidthIntegral_def, ← mul_add, ← integral_add hintK hintL]
  congr 2; ext u
  have hw_pos := lpWidthProfile_pos (p := p) hK hL u
  rw [← mul_add, ← lpWidthProfile_rpow_neg hp hK hL u, ← Real.rpow_add hw_pos,
    add_neg_cancel_right, Real.rpow_natCast]

/-- **Profile-level $L_p$-harmonic Brunn–Minkowski width inequality**: for $i < n$, $p > 0$
(in particular $p \ge 1$), and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
$A_i(K)^{-p / (n - i)} + A_i(L)^{-p / (n - i)} \le A_i(w_p(K, L))^{-p / (n - i)}$. -/
theorem profileWidthIntegral_lpWidthProfile_rpow_ge {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral i K ^ (-p / ((n - i : ℕ) : ℝ)) +
      widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ)) ≤
      profileWidthIntegral i (lpWidthProfile p K L) ^ (-p / ((n - i : ℕ) : ℝ)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hni : 0 < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hw_cont := continuous_lpWidthProfile (p := p) hK hL
  have hw_pos := lpWidthProfile_pos (p := p) hK hL
  have hAw : 0 < profileWidthIntegral i (lpWidthProfile p K L) :=
    mul_pos (inv_pos.mpr hn)
      (sphere_integral_pos_of_continuous_pos (Nat.zero_lt_of_lt hi) (hw_cont.pow _)
        fun u ↦ pow_pos (hw_pos u) _)
  have hsum := add_le_add (profile_lpMixed_rpow_ge hi hp hw_cont hw_pos hK).1
    (profile_lpMixed_rpow_ge hi hp hw_cont hw_pos hL).1
  rw [← profileWidthIntegral_lpWidthProfile_decomp hp hK hL, ← mul_add] at hsum
  have hfac_pos : 0 < profileWidthIntegral i (lpWidthProfile p K L) ^
      (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) := Real.rpow_pos_of_pos hAw _
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hfac_pos).le
  rw [inv_mul_cancel_left₀ hfac_pos.ne', ← Real.rpow_neg hAw.le,
    ← Real.rpow_add_one hAw.ne',
    show -(((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) + 1 = -p / ((n - i : ℕ) : ℝ) by
      field_simp [hni.ne']; ring] at hmul
  exact hmul

/-- **Sharp equality characterization for `profileWidthIntegral_lpWidthProfile_rpow_ge`**: for
$i < n$, $p > 0$ (in particular $p \ge 1$), and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
equality holds if and only if $K$ and $L$ have similar width. -/
theorem profileWidthIntegral_lpWidthProfile_rpow_eq_iff {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    profileWidthIntegral i (lpWidthProfile p K L) ^ (-p / ((n - i : ℕ) : ℝ)) =
      widthIntegral i K ^ (-p / ((n - i : ℕ) : ℝ)) +
        widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ)) ↔
        HaveSimilarWidth K L := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hni : 0 < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hw_cont := continuous_lpWidthProfile (p := p) hK hL
  have hw_pos := lpWidthProfile_pos (p := p) hK hL
  have hAw : 0 < profileWidthIntegral i (lpWidthProfile p K L) :=
    mul_pos (inv_pos.mpr hn)
      (sphere_integral_pos_of_continuous_pos (Nat.zero_lt_of_lt hi) (hw_cont.pow _)
        fun u ↦ pow_pos (hw_pos u) _)
  have ⟨hK_ge, hK_eq⟩ := profile_lpMixed_rpow_ge hi hp hw_cont hw_pos hK
  have ⟨hL_ge, hL_eq⟩ := profile_lpMixed_rpow_ge hi hp hw_cont hw_pos hL
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc, hsim⟩ ↦ ?_⟩
  · have hdecomp := profileWidthIntegral_lpWidthProfile_decomp (i := i) hp hK hL
    have hsum_eq :
        profileWidthIntegral i (lpWidthProfile p K L) ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
          widthIntegral i K ^ (-p / ((n - i : ℕ) : ℝ)) +
        profileWidthIntegral i (lpWidthProfile p K L) ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
          widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ)) =
        (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          lpWidthProfile p K L u ^ ((n - i : ℕ) + p) * halfWidth K u.1 ^ (-p)
            ∂(volume : Measure _).toSphere +
        (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          lpWidthProfile p K L u ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p)
            ∂(volume : Measure _).toSphere := by
      rw [← mul_add, ← heq, ← Real.rpow_add hAw,
        show ((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ) + -p / ((n - i : ℕ) : ℝ) = 1 by
          field_simp [hni.ne']; ring, Real.rpow_one, hdecomp]
    have hK_tight : (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        lpWidthProfile p K L u ^ ((n - i : ℕ) + p) * halfWidth K u.1 ^ (-p)
          ∂(volume : Measure _).toSphere =
        profileWidthIntegral i (lpWidthProfile p K L) ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
          widthIntegral i K ^ (-p / ((n - i : ℕ) : ℝ)) := by linarith [hK_ge, hL_ge, hsum_eq]
    have hL_tight : (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        lpWidthProfile p K L u ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p)
          ∂(volume : Measure _).toSphere =
        profileWidthIntegral i (lpWidthProfile p K L) ^ (((n - i : ℕ) + p) / ((n - i : ℕ) : ℝ)) *
          widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ)) := by linarith [hK_ge, hL_ge, hsum_eq]
    obtain ⟨cK, hcK, hwK⟩ := hK_eq.mp hK_tight
    obtain ⟨cL, hcL, hwL⟩ := hL_eq.mp hL_tight
    refine ⟨cL / cK, div_pos hcL hcK, fun u ↦ ?_⟩
    have h1 : cK * halfWidth K u.1 = cL * halfWidth L u.1 := (hwK u).symm.trans (hwL u)
    calc halfWidth K u.1 = cK⁻¹ * (cK * halfWidth K u.1) :=
          (inv_mul_cancel_left₀ hcK.ne' _).symm
      _ = cK⁻¹ * (cL * halfWidth L u.1) := by rw [h1]
      _ = (cL / cK) * halfWidth L u.1 := by ring
  · let a : ℝ := (c ^ (-p) + 1) ^ (-1 / p)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hc _) zero_lt_one) _
    have hw_sim : ∀ u, lpWidthProfile p K L u = a * halfWidth L u.1 := fun u ↦ by
      have hLu := halfWidth_pos_of_isOriginConvexBody hL u
      rw [lpWidthProfile_def, hsim u, Real.mul_rpow hc.le hLu.le,
        show c ^ (-p) * halfWidth L u.1 ^ (-p) + halfWidth L u.1 ^ (-p) =
          (c ^ (-p) + 1) * halfWidth L u.1 ^ (-p) by ring,
        Real.mul_rpow (add_pos (Real.rpow_pos_of_pos hc _) zero_lt_one).le
          (Real.rpow_pos_of_pos hLu _).le,
        ← Real.rpow_mul hLu.le, show (-p) * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]
    have hAK_sim : widthIntegral i K = c ^ (n - i) * widthIntegral i L := by
      rw [widthIntegral_def, widthIntegral_def]
      have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth K u.1 ^ (n - i)) =
          fun u ↦ c ^ (n - i) * halfWidth L u.1 ^ (n - i) := by ext u; rw [hsim u, mul_pow]
      rw [hfun, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
    have hAw_sim : profileWidthIntegral i (lpWidthProfile p K L) =
        a ^ (n - i) * widthIntegral i L := by
      rw [profileWidthIntegral_def, widthIntegral_def]
      have hfun : (fun u ↦ lpWidthProfile p K L u ^ (n - i)) =
          fun u ↦ a ^ (n - i) * halfWidth L u.1 ^ (n - i) := by ext u; rw [hw_sim u, mul_pow]
      rw [hfun, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
    have hAL := widthIntegral_pos hi hL
    have ha_p : a ^ (-p) = c ^ (-p) + 1 := by
      dsimp only [a]
      rw [← Real.rpow_mul (add_pos (Real.rpow_pos_of_pos hc _) zero_lt_one).le,
        show (-1 / p) * (-p) = 1 by field_simp [hp.ne'], Real.rpow_one]
    rw [hAw_sim, hAK_sim, Real.mul_rpow (pow_pos ha_pos _).le hAL.le,
      Real.mul_rpow (pow_pos hc _).le hAL.le, ← Real.rpow_natCast a (n - i),
      ← Real.rpow_natCast c (n - i), ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hc.le,
      show ((n - i : ℕ) : ℝ) * (-p / ((n - i : ℕ) : ℝ)) = -p by field_simp [hni.ne'],
      ha_p, add_mul, one_mul]

/-- **Realizing-body $L_p$-harmonic Brunn–Minkowski width inequality**: whenever an origin convex
body $Q \subseteq \mathbb{R}^n$ satisfies $b(Q, u)^{-p} = b(K, u)^{-p} + b(L, u)^{-p}$ on
$S^{n-1}$ ($i < n$, $p > 0$),
$A_i(K)^{-p / (n - i)} + A_i(L)^{-p / (n - i)} \le A_i(Q)^{-p / (n - i)}$. -/
theorem widthIntegral_rpow_ge_of_halfWidth_rpow_neg_eq {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 0 < p)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQ_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 ^ (-p) = halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p)) :
    widthIntegral i K ^ (-p / ((n - i : ℕ) : ℝ)) +
      widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ)) ≤
      widthIntegral i Q ^ (-p / ((n - i : ℕ) : ℝ)) := by
  have hQ_prof : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth Q u.1) =
      lpWidthProfile p K L := by
    ext u
    have hQu := halfWidth_pos_of_isOriginConvexBody hQ u
    rw [lpWidthProfile_def, ← hQ_eq u, ← Real.rpow_mul hQu.le,
      show (-p) * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]
  rw [widthIntegral_eq_profileWidthIntegral i Q, hQ_prof]
  exact profileWidthIntegral_lpWidthProfile_rpow_ge hi hp hK hL

/-- **Realizing-body equality characterization**: under the hypotheses of
`widthIntegral_rpow_ge_of_halfWidth_rpow_neg_eq`, equality holds if and only if $K$ and $L$ have
similar width. -/
theorem widthIntegral_rpow_eq_iff_of_halfWidth_rpow_neg_eq {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 0 < p)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQ_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 ^ (-p) = halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p)) :
    widthIntegral i Q ^ (-p / ((n - i : ℕ) : ℝ)) =
      widthIntegral i K ^ (-p / ((n - i : ℕ) : ℝ)) +
        widthIntegral i L ^ (-p / ((n - i : ℕ) : ℝ)) ↔
        HaveSimilarWidth K L := by
  have hQ_prof : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth Q u.1) =
      lpWidthProfile p K L := by
    ext u
    have hQu := halfWidth_pos_of_isOriginConvexBody hQ u
    rw [lpWidthProfile_def, ← hQ_eq u, ← Real.rpow_mul hQu.le,
      show (-p) * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]
  rw [widthIntegral_eq_profileWidthIntegral i Q, hQ_prof]
  exact profileWidthIntegral_lpWidthProfile_rpow_eq_iff hi hp hK hL

/-- **Non-realizability of the $L_p$-harmonic width profile by convex bodies**: in $\mathbb{R}^2$
with $p = 1$, the origin convex bodies $K = [-1, 1] \times [-10, 10]$ and
$L = [-10, 10] \times [-1, 1]$ admit no origin convex body $Q \subseteq \mathbb{R}^2$ satisfying
$b(Q, u)^{-1} = b(K, u)^{-1} + b(L, u)^{-1}$ for all $u \in S^1$, because subadditivity
$b(Q, e_0 + e_1) \le b(Q, e_0) + b(Q, e_1)$ fails. -/
theorem not_exists_isOriginConvexBody_lpWidth_finTwo :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 10}
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 10 ∧ |x 1| ≤ 1}
    Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧
      ¬ ∃ Q : Set (EuclideanSpace ℝ (Fin 2)), Convex.IsOriginConvexBody Q ∧
        ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          halfWidth Q u.1 ^ (-1 : ℝ) =
            halfWidth K u.1 ^ (-1 : ℝ) + halfWidth L u.1 ^ (-1 : ℝ) := by
  dsimp only
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 10}
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 10 ∧ |x 1| ≤ 1}
  have h10 : (0 : ℝ) < 10 := by norm_num
  refine ⟨isOriginConvexBody_box_finTwo zero_lt_one h10,
    isOriginConvexBody_box_finTwo h10 zero_lt_one, ?_⟩
  rintro ⟨Q, hQ, hQ_eq⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₀, by simp [e₀]⟩
  let u₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₁, by simp [e₁]⟩
  have hsqrt2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  let ud : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨(√(2 : ℝ))⁻¹ • (e₀ + e₁), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hsqrt2_pos.le]
    have hnorm : ‖e₀ + e₁‖ = √2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₀, e₁]; norm_num
    rw [hnorm, inv_mul_cancel₀ hsqrt2_pos.ne']⟩
  have hbK0 : halfWidth K u₀.1 = 1 := by
    rw [halfWidth_box_finTwo zero_lt_one h10]; simp [u₀, e₀]
  have hbL0 : halfWidth L u₀.1 = 10 := by
    rw [halfWidth_box_finTwo h10 zero_lt_one]; simp [u₀, e₀]
  have hbK1 : halfWidth K u₁.1 = 10 := by
    rw [halfWidth_box_finTwo zero_lt_one h10]; simp [u₁, e₁]
  have hbL1 : halfWidth L u₁.1 = 1 := by
    rw [halfWidth_box_finTwo h10 zero_lt_one]; simp [u₁, e₁]
  have hbKd : halfWidth K ud.1 = 11 * (√(2 : ℝ))⁻¹ := by
    rw [halfWidth_box_finTwo zero_lt_one h10]
    have h0 : ud.1 0 = (√(2 : ℝ))⁻¹ := by simp [ud, e₀, e₁]
    have h1 : ud.1 1 = (√(2 : ℝ))⁻¹ := by simp [ud, e₀, e₁]
    rw [h0, h1, abs_of_pos (inv_pos.mpr hsqrt2_pos)]; ring
  have hbLd : halfWidth L ud.1 = 11 * (√(2 : ℝ))⁻¹ := by
    rw [halfWidth_box_finTwo h10 zero_lt_one]
    have h0 : ud.1 0 = (√(2 : ℝ))⁻¹ := by simp [ud, e₀, e₁]
    have h1 : ud.1 1 = (√(2 : ℝ))⁻¹ := by simp [ud, e₀, e₁]
    rw [h0, h1, abs_of_pos (inv_pos.mpr hsqrt2_pos)]; ring
  have hQ0 : halfWidth Q e₀ = 10 / 11 := by
    have h := hQ_eq u₀
    rw [hbK0, hbL0, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one] at h
    have hpos := halfWidth_pos_of_isOriginConvexBody hQ u₀
    change (halfWidth Q e₀)⁻¹ = 1⁻¹ + (10 : ℝ)⁻¹ at h
    have h1 : halfWidth Q e₀ * (halfWidth Q e₀)⁻¹ = halfWidth Q e₀ * (1⁻¹ + (10 : ℝ)⁻¹) :=
      congrArg (halfWidth Q e₀ * ·) h
    rw [mul_inv_cancel₀ hpos.ne'] at h1; linarith
  have hQ1 : halfWidth Q e₁ = 10 / 11 := by
    have h := hQ_eq u₁
    rw [hbK1, hbL1, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one] at h
    have hpos := halfWidth_pos_of_isOriginConvexBody hQ u₁
    change (halfWidth Q e₁)⁻¹ = (10 : ℝ)⁻¹ + 1⁻¹ at h
    have h1 : halfWidth Q e₁ * (halfWidth Q e₁)⁻¹ = halfWidth Q e₁ * ((10 : ℝ)⁻¹ + 1⁻¹) :=
      congrArg (halfWidth Q e₁ * ·) h
    rw [mul_inv_cancel₀ hpos.ne'] at h1; linarith
  have hQd : halfWidth Q ud.1 = (11 / 2 : ℝ) * (√(2 : ℝ))⁻¹ := by
    have h := hQ_eq ud
    rw [hbKd, hbLd] at h
    simp only [Real.rpow_neg_one] at h
    have h1 : (halfWidth Q ud.1)⁻¹ = (2 / 11 : ℝ) * √(2 : ℝ) := by
      calc (halfWidth Q ud.1)⁻¹ = (11 * (√(2 : ℝ))⁻¹)⁻¹ + (11 * (√(2 : ℝ))⁻¹)⁻¹ := h
        _ = (2 / 11 : ℝ) * √(2 : ℝ) := by field_simp [hsqrt2_pos.ne']; ring
    have h2 : halfWidth Q ud.1 = ((2 / 11 : ℝ) * √(2 : ℝ))⁻¹ := by rw [← h1, inv_inv]
    rw [h2]; field_simp [hsqrt2_pos.ne']
  have hsum_eq : e₀ + e₁ = √(2 : ℝ) • ud.1 := by
    dsimp only [ud]; rw [smul_smul, mul_inv_cancel₀ hsqrt2_pos.ne', one_smul]
  have hQsum : halfWidth Q (e₀ + e₁) = 11 / 2 := by
    rw [hsum_eq, halfWidth_smul_nonneg hQ.nonempty hQ.isBounded hsqrt2_pos.le, hQd]
    field_simp [hsqrt2_pos.ne']
  have hsub := halfWidth_add_le hQ.nonempty hQ.isBounded e₀ e₁
  linarith

/-- **Dilation vs. similar-width counterexample in $\mathbb{R}^1$**: in $\mathbb{R}^1$
($p = 1, i = 0$), the asymmetric interval $K = [-1, 3]$ and symmetric interval $L = [-2, 2]$ admit
the realizing origin convex body $Q = [-1, 1]$ with $b(Q, u)^{-1} = b(K, u)^{-1} + b(L, u)^{-1}$
and achieve equality $A_0(Q)^{-1} = A_0(K)^{-1} + A_0(L)^{-1}$, yet $K$ is not a scalar dilate of
$L$. -/
theorem exists_counterexample_prop_2_3_not_dilates :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 3}
    let L : Set (EuclideanSpace ℝ (Fin 1)) := {x | -2 ≤ x 0 ∧ x 0 ≤ 2}
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
    Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧ Convex.IsOriginConvexBody Q ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        halfWidth Q u.1 ^ (-1 : ℝ) =
          halfWidth K u.1 ^ (-1 : ℝ) + halfWidth L u.1 ^ (-1 : ℝ)) ∧
      widthIntegral 0 Q ^ (-1 / ((1 - 0 : ℕ) : ℝ)) =
        widthIntegral 0 K ^ (-1 / ((1 - 0 : ℕ) : ℝ)) +
          widthIntegral 0 L ^ (-1 / ((1 - 0 : ℕ) : ℝ)) ∧
      ¬ ∃ c : ℝ, K = c • L := by
  dsimp only
  have hIcc : ∀ {a b : ℝ}, a < 0 → 0 < b →
      Convex.IsOriginConvexBody {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
    intro a b ha hb
    have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} :=
      (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
        (isClosed_le (EuclideanSpace.proj 0).continuous continuous_const)
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} :=
      fun x hx y hy u v hu hv huv ↦
        ⟨by change a ≤ u * x 0 + v * y 0; nlinarith [hx.1, hy.1],
         by change u * x 0 + v * y 0 ≤ b; nlinarith [hx.2, hy.2]⟩
    refine Convex.isOriginConvexBody_of_closedBall_subset_of_subset_closedBall hcl hconv
      (r := min (-a) b) (R := max (-a) b) (lt_min (neg_pos.mpr ha) hb) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [mem_closedBall_zero_iff] at hx
      have h0 : |x 0| ≤ min (-a) b :=
        (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hx
      exact ⟨by linarith [(abs_le.mp h0).1, min_le_left (-a) b],
        by linarith [(abs_le.mp h0).2, min_le_right (-a) b]⟩
    · rw [mem_closedBall_zero_iff]
      have hnorm : ‖x‖ = |x 0| := by
        rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [hnorm]
      exact abs_le.mpr ⟨by linarith [hx.1, le_max_left (-a) b],
        by linarith [hx.2, le_max_right (-a) b]⟩
  have hsup : ∀ {a b : ℝ}, a < 0 → 0 < b → ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      halfWidth {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} u.1 = (b - a) / 2 := by
    intro a b ha hb u
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | a ≤ x 0 ∧ x 0 ≤ b}
    have hS := hIcc ha hb
    have hu_norm : |u.1 0| = 1 := by
      have h1 : ‖u.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
      exact (sq_eq_one_iff.mp h1).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    have hpos_eval : ∀ v : EuclideanSpace ℝ (Fin 1), v 0 = 1 →
        Convex.supportFun S v = b := fun v hv ↦ by
      refine le_antisymm ((Convex.supportFun_le_iff hS.nonempty hS.isBounded).mpr fun x hx ↦ ?_) ?_
      · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial, hv,
          one_mul]; exact hx.2
      · let x_b : EuclideanSpace ℝ (Fin 1) := b • EuclideanSpace.single 0 1
        have hxbS : x_b ∈ S := by simp [S, x_b]; linarith
        have hinner : ⟪x_b, v⟫ = b := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [x_b, hv]
        exact hinner ▸ Convex.inner_le_supportFun hS.isBounded hxbS v
    have hneg_eval : ∀ v : EuclideanSpace ℝ (Fin 1), v 0 = -1 →
        Convex.supportFun S v = -a := fun v hv ↦ by
      refine le_antisymm ((Convex.supportFun_le_iff hS.nonempty hS.isBounded).mpr fun x hx ↦ ?_) ?_
      · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial, hv]
        linarith [hx.1]
      · let x_a : EuclideanSpace ℝ (Fin 1) := a • EuclideanSpace.single 0 1
        have hxaS : x_a ∈ S := by simp [S, x_a]; linarith
        have hinner : ⟪x_a, v⟫ = -a := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [x_a, hv]
        exact hinner ▸ Convex.inner_le_supportFun hS.isBounded hxaS v
    rw [halfWidth_def]
    rcases abs_cases (u.1 0) with ⟨hu1, _⟩ | ⟨hu1, _⟩
    · have hu_eq : u.1 0 = 1 := hu1.symm.trans hu_norm
      have hnu_eq : (-u.1) 0 = -1 := by simp [hu_eq]
      rw [hpos_eval u.1 hu_eq, hneg_eval (-u.1) hnu_eq]; ring
    · have hu_eq : u.1 0 = -1 := by linarith
      have hnu_eq : (-u.1) 0 = 1 := by simp [hu_eq]
      rw [hneg_eval u.1 hu_eq, hpos_eval (-u.1) hnu_eq]; ring
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 3}
  let L : Set (EuclideanSpace ℝ (Fin 1)) := {x | -2 ≤ x 0 ∧ x 0 ≤ 2}
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
  have hK : Convex.IsOriginConvexBody K := hIcc (by norm_num) (by norm_num)
  have hL : Convex.IsOriginConvexBody L := hIcc (by norm_num) (by norm_num)
  have hQ : Convex.IsOriginConvexBody Q := hIcc (by norm_num) (by norm_num)
  have hQ_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      halfWidth Q u.1 ^ (-1 : ℝ) = halfWidth K u.1 ^ (-1 : ℝ) + halfWidth L u.1 ^ (-1 : ℝ) := by
    intro u
    rw [hsup (by norm_num) (by norm_num) u, hsup (by norm_num) (by norm_num) u,
      hsup (by norm_num) (by norm_num) u]
    norm_num
  have hsim : HaveSimilarWidth K L := ⟨1, zero_lt_one, fun u ↦ by
    rw [hsup (by norm_num) (by norm_num) u, hsup (by norm_num) (by norm_num) u]; norm_num⟩
  refine ⟨hK, hL, hQ, hQ_eq,
    (widthIntegral_rpow_eq_iff_of_halfWidth_rpow_neg_eq zero_lt_one zero_lt_one hK hL hQ hQ_eq).mpr
      hsim, ?_⟩
  rintro ⟨c, hc⟩
  let x₃ : EuclideanSpace ℝ (Fin 1) := (3 : ℝ) • EuclideanSpace.single 0 1
  let xm₃ : EuclideanSpace ℝ (Fin 1) := (-3 : ℝ) • EuclideanSpace.single 0 1
  have hx₃K : x₃ ∈ K := by
    change -1 ≤ x₃ 0 ∧ x₃ 0 ≤ 3
    simp [x₃]; norm_num
  have hx₃cL : x₃ ∈ c • L := hc ▸ hx₃K
  obtain ⟨y, hyL, hyx⟩ := hx₃cL
  have hneg_y : -y ∈ L := by
    change -2 ≤ (-y) 0 ∧ (-y) 0 ≤ 2
    simp only [PiLp.neg_apply]
    exact ⟨by linarith [hyL.2], by linarith [hyL.1]⟩
  have hxm₃_mem : xm₃ ∈ c • L := ⟨-y, hneg_y, by
    ext j; fin_cases j
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hyx
    simp [x₃, xm₃] at h0 ⊢; linarith⟩
  have hxm₃K : xm₃ ∈ K := by dsimp only [K]; rw [hc]; exact hxm₃_mem
  have hbad : (-1 : ℝ) ≤ xm₃ 0 := hxm₃K.1
  simp [xm₃] at hbad

/-- **Planar dilation vs. similar-width counterexample in $\mathbb{R}^2$**: in $\mathbb{R}^2$
($p = 1, i = 0$), the off-center disk $K = (1/2, 0) + \overline{B}(0, 2)$ and centered disk
$L = \overline{B}(0, 2)$ are origin convex bodies admitting the realizing origin convex body
$Q = \overline{B}(0, 1)$ with $b(Q, u)^{-1} = b(K, u)^{-1} + b(L, u)^{-1}$ and equality
$A_0(Q)^{-1/2} = A_0(K)^{-1/2} + A_0(L)^{-1/2}$, yet neither $K$ nor $L$ is a positive scalar
dilate of the other. -/
theorem exists_counterexample_prop_2_3_not_dilates_finTwo :
    let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 / 2 : ℝ), 0]
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      v +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    let L : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧ Convex.IsOriginConvexBody Q ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        halfWidth Q u.1 ^ (-(1 : ℝ)) =
          halfWidth K u.1 ^ (-(1 : ℝ)) + halfWidth L u.1 ^ (-(1 : ℝ))) ∧
      widthIntegral 0 Q ^ (-(1 : ℝ) / (2 - 0 : ℝ)) =
        widthIntegral 0 K ^ (-(1 : ℝ) / (2 - 0 : ℝ)) +
          widthIntegral 0 L ^ (-(1 : ℝ) / (2 - 0 : ℝ)) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ K = c • L) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ L = c • K) := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 / 2 : ℝ), 0]
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    v +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  let L : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hv_sq : ‖v‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hv_norm : ‖v‖ = 1 / 2 := by nlinarith [norm_nonneg v]
  have hK_eq : K = Metric.closedBall v 2 := by
    ext x
    simp only [K, Set.mem_vadd_set, vadd_eq_add, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, add_sub_cancel_left],
      fun hx ↦ ⟨x - v, hx, add_sub_cancel v x⟩⟩
  have hK : Convex.IsOriginConvexBody K := by
    have hK_inner : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ⊆ K := by
      intro x hx
      rw [hK_eq, Metric.mem_closedBall, dist_eq_norm]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      calc ‖x - v‖ ≤ ‖x‖ + ‖v‖ := norm_sub_le x v
        _ ≤ 3 / 2 + 1 / 2 := add_le_add hx hv_norm.le
        _ = 2 := by norm_num
    have hK_outer : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2) := by
      intro x hx
      rw [hK_eq, Metric.mem_closedBall, dist_eq_norm] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖x‖ = ‖(x - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - v‖ + ‖v‖ := norm_add_le (x - v) v
        _ ≤ 2 + 1 / 2 := add_le_add hx hv_norm.le
        _ = 5 / 2 := by norm_num
    rw [hK_eq] at hK_inner hK_outer ⊢
    exact Convex.isOriginConvexBody_of_closedBall_subset_of_subset_closedBall
      isClosed_closedBall (convex_closedBall v 2) (by norm_num) hK_inner hK_outer
  have hL : Convex.IsOriginConvexBody L := Convex.isOriginConvexBody_closedBall two_pos
  have hQ : Convex.IsOriginConvexBody Q := Convex.isOriginConvexBody_closedBall zero_lt_one
  have hK_half : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, halfWidth K u.1 = 2 := fun u ↦ by
    dsimp only [K]
    rw [halfWidth_vadd (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
        (nonempty_closedBall.mpr two_pos.le) isBounded_closedBall v u.1,
      halfWidth_closedBall two_pos.le, norm_eq_of_mem_sphere u, mul_one]
  have hL_half : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, halfWidth L u.1 = 2 := fun u ↦ by
    dsimp only [L]
    rw [halfWidth_closedBall two_pos.le, norm_eq_of_mem_sphere u, mul_one]
  have hQ_half : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, halfWidth Q u.1 = 1 :=
    halfWidth_unitClosedBall_sphere
  have hQ_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      halfWidth Q u.1 ^ (-(1 : ℝ)) =
        halfWidth K u.1 ^ (-(1 : ℝ)) + halfWidth L u.1 ^ (-(1 : ℝ)) := fun u ↦ by
    rw [hQ_half u, hK_half u, hL_half u]; norm_num
  have hsim : HaveSimilarWidth K L :=
    ⟨1, zero_lt_one, fun u ↦ by rw [hK_half u, hL_half u, one_mul]⟩
  have hwi : widthIntegral 0 Q ^ (-(1 : ℝ) / (2 - 0 : ℝ)) =
      widthIntegral 0 K ^ (-(1 : ℝ) / (2 - 0 : ℝ)) +
        widthIntegral 0 L ^ (-(1 : ℝ) / (2 - 0 : ℝ)) := by
    have h0 := (widthIntegral_rpow_eq_iff_of_halfWidth_rpow_neg_eq zero_lt_two zero_lt_one
      hK hL hQ hQ_eq).mpr hsim
    convert h0 using 2 <;> norm_num
  have hK_not_symm : -K ≠ K := by
    intro hsym
    let x₀ : EuclideanSpace ℝ (Fin 2) := (5 / 2 : ℝ) • EuclideanSpace.single 0 1
    have hx₀_sub : x₀ - v = (2 : ℝ) • EuclideanSpace.single 0 1 := by
      ext j; fin_cases j <;> simp [x₀, v]; norm_num
    have hx₀_norm : ‖x₀ - v‖ = 2 := by
      have hsq : ‖x₀ - v‖ ^ 2 = 2 ^ 2 := by
        rw [hx₀_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp
      nlinarith [norm_nonneg (x₀ - v)]
    have hx₀_K : x₀ ∈ K := by
      rw [hK_eq, Metric.mem_closedBall, dist_eq_norm, hx₀_norm]
    have hnx₀_K : -x₀ ∈ K := by
      have hx₀_neg : -x₀ ∈ -K := by simpa using hx₀_K
      rwa [hsym] at hx₀_neg
    rw [hK_eq, Metric.mem_closedBall, dist_eq_norm] at hnx₀_K
    have hcoord : |(-x₀ - v) 0| ≤ ‖-x₀ - v‖ :=
      Real.norm_eq_abs ((-x₀ - v) 0) ▸ PiLp.norm_apply_le (-x₀ - v) 0
    have hval : (-x₀ - v) 0 = -3 := by
      simp [x₀, v]
      norm_num
    rw [hval] at hcoord
    norm_num at hcoord
    linarith
  have hsym_smul : ∀ r : ℝ, -(r • L) = r • L := fun r ↦ by
    ext x; simp only [Set.mem_neg, Set.mem_smul_set]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨-y, ?_, by rw [smul_neg, hyx, neg_neg]⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨-y, ?_, by rw [smul_neg, hyx]⟩⟩ <;>
      simpa [L] using hy
  refine ⟨hK, hL, hQ, hQ_eq, hwi, ?_, ?_⟩
  · rintro ⟨c, _hc, hKL⟩
    change K = c • L at hKL
    exact hK_not_symm (by rw [hKL, hsym_smul c])
  · rintro ⟨c, hc, hLK⟩
    change L = c • K at hLK
    have hKL : K = c⁻¹ • L := by
      ext y; simp only [Set.mem_smul_set]
      refine ⟨fun hy ↦ ⟨c • y, hLK ▸ ⟨y, hy, rfl⟩, inv_smul_smul₀ hc.ne' y⟩,
        fun ⟨z, hz, hzy⟩ ↦ ?_⟩
      rw [hLK] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rwa [← hzy, inv_smul_smul₀ hc.ne']
    exact hK_not_symm (by rw [hKL, hsym_smul c⁻¹])

/-- **Variational derivative of the perturbed $L_p$-harmonic width integral**: for $i < n$, $p > 0$
(in particular $p \ge 1$), and origin convex bodies $K, L \subseteq \mathbb{R}^n$, with
$w_\varepsilon(u) = (b(K, u)^{-p} + \varepsilon \, b(L, u)^{-p})^{-1 / p}$,
$\lim_{\varepsilon \to 0^+} -\frac{p}{n - i} \frac{A_i(w_\varepsilon) - A_i(K)}{\varepsilon}
= A_{-p, i}(K, L)$. -/
theorem tendsto_lpWidthPerturb_profileWidthIntegral {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    Tendsto (fun ε : ℝ ↦ -(p / ((n - i : ℕ) : ℝ)) *
      ((profileWidthIntegral i (fun u ↦
          (halfWidth K u.1 ^ (-p) + ε * halfWidth L u.1 ^ (-p)) ^ (-1 / p)) -
            widthIntegral i K) / ε))
      (𝓝[>] 0) (𝓝 (lpMixedWidthIntegral p i K L)) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hi
  have hni : 0 < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  let q : ℝ := ((n - i : ℕ) : ℝ) / p
  have hq_pos : 0 < q := div_pos hni hp
  obtain ⟨rK, hrK, _, _, hrK_sub, _⟩ := hK.exists_closedBall_subset_and_subset_closedBall
  obtain ⟨rL, hrL, _, _, hrL_sub, _⟩ := hL.exists_closedBall_subset_and_subset_closedBall
  obtain ⟨rK', hrK', RK, hrK'_le, _, hKR_sub⟩ := hK.exists_closedBall_subset_and_subset_closedBall
  have hRK_nonneg : 0 ≤ RK := hrK'.le.trans hrK'_le
  have hbK_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 ≤ RK := fun u ↦ by
    have := halfWidth_mono hK.nonempty isBounded_closedBall hKR_sub u.1
    rwa [halfWidth_closedBall hRK_nonneg, norm_eq_of_mem_sphere u, mul_one] at this
  have hbL_ge : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, rL ≤ halfWidth L u.1 := fun u ↦ by
    have := halfWidth_mono (nonempty_closedBall.mpr hrL.le) hL.isBounded hrL_sub u.1
    rwa [halfWidth_closedBall hrL.le, norm_eq_of_mem_sphere u, mul_one] at this
  let a : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ halfWidth K u.1 ^ (-p)
  let b : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ halfWidth L u.1 ^ (-p)
  let F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun ε u ↦ ((a u + ε * b u) ^ (-q) - a u ^ (-q)) / ε
  let f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun u ↦ (-q) * (halfWidth K u.1 ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p))
  let M : ℝ := q * RK ^ ((n - i : ℕ) + p) * rL ^ (-p)
  have hp_lim : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Tendsto (fun ε ↦ F ε u) (𝓝[>] 0) (𝓝 (f u)) := fun u ↦ by
    have ha_pos : 0 < a u := Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hK u) _
    have hd : HasDerivAt (fun ε : ℝ ↦ (a u + ε * b u) ^ (-q))
        ((-q) * (a u + 0 * b u) ^ (-q - 1) * b u) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ ↦ a u + ε * b u) (b u) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (b u) |>.const_add (a u)
      exact (Real.hasDerivAt_rpow_const (p := -q) (by simp [ha_pos.ne'])).comp 0 hlin
    have hval : (-q) * (a u + 0 * b u) ^ (-q - 1) * b u = f u := by
      have hKu := halfWidth_pos_of_isOriginConvexBody hK u
      dsimp only [a, b, f, q]
      rw [zero_mul, add_zero, ← Real.rpow_mul hKu.le,
        show (-p) * (-(((n - i : ℕ) : ℝ) / p) - 1) = ((n - i : ℕ) : ℝ) + p by
          field_simp [hp.ne']; ring]; ring
    rw [← hval]
    have hslope := hd.tendsto_slope_zero_right
    refine hslope.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only [F]; simp [smul_eq_mul, div_eq_inv_mul]
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
    have hcont : Continuous (F ε) := by
      have ha_c : Continuous a := (continuous_halfWidth_sphere hK).rpow_const fun u ↦
        Or.inl (halfWidth_pos_of_isOriginConvexBody hK u).ne'
      have hb_c : Continuous b := (continuous_halfWidth_sphere hL).rpow_const fun u ↦
        Or.inl (halfWidth_pos_of_isOriginConvexBody hL u).ne'
      have hsum_c : Continuous (fun u ↦ a u + ε * b u) := ha_c.add (continuous_const.mul hb_c)
      exact ((hsum_c.rpow_const fun u ↦ Or.inl (add_pos
        (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hK u) _)
        (mul_pos hε (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hL u) _))).ne').sub
        (ha_c.rpow_const fun u ↦ Or.inl (Real.rpow_pos_of_pos
          (halfWidth_pos_of_isOriginConvexBody hK u) _).ne')).div_const ε
    exact hcont.aestronglyMeasurable
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere, ‖F ε u‖ ≤ M := by
    refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ae_of_all _ fun u ↦ ?_
    have hKu := halfWidth_pos_of_isOriginConvexBody hK u
    have ha_pos : 0 < a u := Real.rpow_pos_of_pos hKu _
    have hb_pos : 0 < b u := Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hL u) _
    have hmv := (convex_Icc (a u) (a u + ε * b u)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ t ^ (-q))
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := -q)
        (Or.inl (lt_of_lt_of_le ha_pos (mem_Icc.mp ht).1).ne')).hasDerivWithinAt)
      (C := q * a u ^ (-q - 1))
      (fun t ht ↦ by
        have ht_ge : a u ≤ t := (mem_Icc.mp ht).1
        have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht_ge
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hq_pos,
          abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha_pos ht_ge (by linarith)) hq_pos.le)
      (left_mem_Icc.mpr (by linarith [mul_pos hε hb_pos]))
      (right_mem_Icc.mpr (by linarith [mul_pos hε hb_pos]))
    have hsub_eq : ‖a u + ε * b u - a u‖ = ε * b u := by
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (mul_pos hε hb_pos)]
    rw [hsub_eq] at hmv
    have hdiv : ‖F ε u‖ ≤ q * a u ^ (-q - 1) * b u := by
      dsimp only [F]
      rw [norm_div, Real.norm_of_nonneg hε.le, div_le_iff₀ hε]
      linarith
    have ha_pow : a u ^ (-q - 1) = halfWidth K u.1 ^ ((n - i : ℕ) + p) := by
      dsimp only [a, q]
      rw [← Real.rpow_mul hKu.le,
        show (-p) * (-(((n - i : ℕ) : ℝ) / p) - 1) = ((n - i : ℕ) : ℝ) + p by
          field_simp [hp.ne']; ring]
    have hK_le : halfWidth K u.1 ^ ((n - i : ℕ) + p) ≤ RK ^ ((n - i : ℕ) + p) :=
      Real.rpow_le_rpow hKu.le (hbK_le u) (by positivity)
    have hL_le : b u ≤ rL ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hrL (hbL_ge u) (neg_nonpos.mpr hp.le)
    rw [ha_pow] at hdiv
    refine hdiv.trans ?_
    dsimp only [M]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hK_le hL_le hb_pos.le (by positivity)) hq_pos.le
  have hint_lim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    hF_meas hF_bound (integrable_const M) (ae_of_all _ hp_lim)
  have hscale := hint_lim.const_mul (-(p / ((n - i : ℕ) : ℝ)) * (n : ℝ)⁻¹)
  have hlim_eq : -(p / ((n - i : ℕ) : ℝ)) * (n : ℝ)⁻¹ *
      ∫ u, f u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      lpMixedWidthIntegral p i K L := by
    dsimp only [f]
    rw [integral_const_mul, lpMixedWidthIntegral_def]
    dsimp only [q]
    have hprod : -(p / ((n - i : ℕ) : ℝ)) * (n : ℝ)⁻¹ * -(((n - i : ℕ) : ℝ) / p) = (n : ℝ)⁻¹ := by
      field_simp [hp.ne', hni.ne']
    rw [← mul_assoc, hprod]
  rw [hlim_eq] at hscale
  refine hscale.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only
  have hprof_eq : (profileWidthIntegral i (fun u ↦
      (halfWidth K u.1 ^ (-p) + ε * halfWidth L u.1 ^ (-p)) ^ (-1 / p)) - widthIntegral i K) / ε =
      (n : ℝ)⁻¹ * ∫ u, F ε u ∂(volume : Measure _).toSphere := by
    have hint1 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((halfWidth K u.1 ^ (-p) + ε * halfWidth L u.1 ^ (-p)) ^ (-1 / p)) ^ (n - i))
        (volume : Measure _).toSphere := by
      have ha_c : Continuous a := (continuous_halfWidth_sphere hK).rpow_const fun u ↦
        Or.inl (halfWidth_pos_of_isOriginConvexBody hK u).ne'
      have hb_c : Continuous b := (continuous_halfWidth_sphere hL).rpow_const fun u ↦
        Or.inl (halfWidth_pos_of_isOriginConvexBody hL u).ne'
      exact integrable_sphere_continuous <| (((ha_c.add (continuous_const.mul hb_c)).rpow_const
        fun u ↦ Or.inl (add_pos (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hK u) _)
          (mul_pos hε (Real.rpow_pos_of_pos
            (halfWidth_pos_of_isOriginConvexBody hL u) _))).ne').pow _)
    have hint2 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        halfWidth K u.1 ^ (n - i)) (volume : Measure _).toSphere :=
      integrable_sphere_continuous ((continuous_halfWidth_sphere hK).pow _)
    rw [profileWidthIntegral_def, widthIntegral_def, ← mul_sub, mul_div_assoc,
      ← integral_sub hint1 hint2, ← integral_div]
    congr 2; ext u
    dsimp only [F, a, b, q]
    have hKu := halfWidth_pos_of_isOriginConvexBody hK u
    have hsum_pos : 0 < halfWidth K u.1 ^ (-p) + ε * halfWidth L u.1 ^ (-p) :=
      add_pos (Real.rpow_pos_of_pos hKu _)
        (mul_pos hε (Real.rpow_pos_of_pos (halfWidth_pos_of_isOriginConvexBody hL u) _))
    rw [← Real.rpow_natCast ((halfWidth K u.1 ^ (-p) + ε * halfWidth L u.1 ^ (-p)) ^ (-1 / p)),
      ← Real.rpow_mul hsum_pos.le,
      show (-1 / p) * ((n - i : ℕ) : ℝ) = -(((n - i : ℕ) : ℝ) / p) by ring,
      ← Real.rpow_mul hKu.le,
      show (-p) * -(((n - i : ℕ) : ℝ) / p) = ((n - i : ℕ) : ℝ) by field_simp [hp.ne'],
      Real.rpow_natCast]
  rw [hprof_eq, mul_assoc]

private lemma widthIntegral_zero_closedBall_finTwo {r : ℝ} (hr : 0 ≤ r) :
    widthIntegral 0 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
      r ^ 2 * widthIntegral 0 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [widthIntegral_def, widthIntegral_def]
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      halfWidth (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) u.1 ^ (2 - 0)) =
      fun u ↦ r ^ 2 *
        halfWidth (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) u.1 ^ (2 - 0) := by
    ext u
    rw [halfWidth_closedBall hr, norm_eq_of_mem_sphere u, mul_one,
      halfWidth_unitClosedBall_sphere u]
    norm_num
  rw [hfun, integral_const_mul]; ring

/-- **Planar counterexample to the spurious factor $n$ in the unrescaled variational formula**:
in $\mathbb{R}^2$ ($i = 0, p = 1$), the unit disk $B = \overline{B}(0, 1)$ and the family
$Q(\varepsilon) = \overline{B}(0, (1 + \varepsilon)^{-1})$ satisfy
$b(Q(\varepsilon), u)^{-1} = b(B, u)^{-1} + \varepsilon \, b(B, u)^{-1}$ on $S^1$, yet
$-\frac{2 \cdot 1}{2 - 0} \frac{A_0(Q(\varepsilon)) - A_0(B)}{\varepsilon}$ converges as
$\varepsilon \to 0^+$ to $2 A_{-1, 0}(B, B) \ne A_{-1, 0}(B, B)$. -/
theorem exists_counterexample_lpWidth_variational_finTwo :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Q : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun ε ↦ Metric.closedBall 0 ((1 + ε)⁻¹)
    Convex.IsOriginConvexBody B ∧
      (∀ ε : ℝ, 0 < ε → Convex.IsOriginConvexBody (Q ε)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        halfWidth (Q ε) u.1 ^ (-(1 : ℝ)) =
          halfWidth B u.1 ^ (-(1 : ℝ)) + ε * halfWidth B u.1 ^ (-(1 : ℝ))) ∧
      Filter.Tendsto (fun ε : ℝ ↦
        -((2 : ℝ) * 1 / (2 - 0 : ℝ)) * ((widthIntegral 0 (Q ε) - widthIntegral 0 B) / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * lpMixedWidthIntegral 1 0 B B)) ∧
      2 * lpMixedWidthIntegral 1 0 B B ≠ lpMixedWidthIntegral 1 0 B B ∧
      ¬ Filter.Tendsto (fun ε : ℝ ↦
        -((2 : ℝ) * 1 / (2 - 0 : ℝ)) * ((widthIntegral 0 (Q ε) - widthIntegral 0 B) / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lpMixedWidthIntegral 1 0 B B)) := by
  dsimp only
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Q : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun ε ↦ Metric.closedBall 0 ((1 + ε)⁻¹)
  have hB : Convex.IsOriginConvexBody B := Convex.isOriginConvexBody_closedBall zero_lt_one
  have hQ : ∀ ε : ℝ, 0 < ε → Convex.IsOriginConvexBody (Q ε) := fun ε hε ↦
    Convex.isOriginConvexBody_closedBall (inv_pos.mpr (by linarith))
  have hQ_eq : ∀ ε : ℝ, 0 < ε → ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      halfWidth (Q ε) u.1 ^ (-(1 : ℝ)) =
        halfWidth B u.1 ^ (-(1 : ℝ)) + ε * halfWidth B u.1 ^ (-(1 : ℝ)) := fun ε hε u ↦ by
    have hpos : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
    dsimp only [Q, B]
    rw [halfWidth_closedBall hpos.le, norm_eq_of_mem_sphere u, mul_one,
      halfWidth_unitClosedBall_sphere u, Real.rpow_neg_one, Real.rpow_neg_one, inv_inv, inv_one,
      mul_one]
  have htend_alg : Filter.Tendsto (fun ε : ℝ ↦ ((2 + ε) / (1 + ε) ^ 2) * widthIntegral 0 B)
      (nhds (0 : ℝ)) (nhds (2 * widthIntegral 0 B)) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ ((2 + ε) / (1 + ε) ^ 2) * widthIntegral 0 B) 0 := by
      refine ContinuousAt.mul ?_ continuousAt_const
      exact (continuousAt_const.add continuousAt_id).div
        ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)
    simpa using hcont.tendsto
  have htend : Filter.Tendsto (fun ε : ℝ ↦
      -((2 : ℝ) * 1 / (2 - 0 : ℝ)) * ((widthIntegral 0 (Q ε) - widthIntegral 0 B) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * lpMixedWidthIntegral 1 0 B B)) := by
    rw [lpMixedWidthIntegral_self 1 0 hB]
    refine (tendsto_nhdsWithin_of_tendsto_nhds htend_alg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpos : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
    dsimp only [Q, B]
    rw [widthIntegral_zero_closedBall_finTwo hpos.le]
    have hne1 : (1 + ε) ≠ 0 := by linarith
    field_simp [hε.ne', hne1]
    ring
  have hmix_pos : 0 < lpMixedWidthIntegral 1 0 B B :=
    lpMixedWidthIntegral_pos 1 zero_lt_two hB hB
  have hne : 2 * lpMixedWidthIntegral 1 0 B B ≠ lpMixedWidthIntegral 1 0 B B := by linarith
  have hnot : ¬ Filter.Tendsto (fun ε : ℝ ↦
      -((2 : ℝ) * 1 / (2 - 0 : ℝ)) * ((widthIntegral 0 (Q ε) - widthIntegral 0 B) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lpMixedWidthIntegral 1 0 B B)) := fun htend' ↦
    hne (tendsto_nhds_unique htend htend')
  exact ⟨hB, hQ, hQ_eq, htend, hne, hnot⟩

/-- **Planar divergence counterexample for the $A_i(L)$ baseline in the variational difference
quotient**: in $\mathbb{R}^2$ ($i = 0, p = 1$), $K = \overline{B}(0, 1)$,
$L = \overline{B}(0, 2)$, and $Q'(\varepsilon) = \overline{B}(0, (1 + \varepsilon / 2)^{-1})$
satisfy $b(Q'(\varepsilon), u)^{-1} = b(K, u)^{-1} + \varepsilon \, b(L, u)^{-1}$ on $S^1$, yet
$A_0(Q'(\varepsilon)) - A_0(L) \to -3 A_0(K) \ne 0$, so neither
$-\frac{2 \cdot 1}{2 - 0} \frac{A_0(Q'(\varepsilon)) - A_0(L)}{\varepsilon}$ nor
$-\frac{1}{2 - 0} \frac{A_0(Q'(\varepsilon)) - A_0(L)}{\varepsilon}$ has a finite limit as
$\varepsilon \to 0^+$. -/
theorem exists_counterexample_lpWidth_variational_baseline_finTwo :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let L : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let Q' : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun ε ↦ Metric.closedBall 0 ((1 + ε / 2)⁻¹)
    Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧
      (∀ ε : ℝ, 0 < ε → Convex.IsOriginConvexBody (Q' ε)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        halfWidth (Q' ε) u.1 ^ (-(1 : ℝ)) =
          halfWidth K u.1 ^ (-(1 : ℝ)) + ε * halfWidth L u.1 ^ (-(1 : ℝ))) ∧
      Filter.Tendsto (fun ε : ℝ ↦ widthIntegral 0 (Q' ε) - widthIntegral 0 L)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-3 * widthIntegral 0 K)) ∧
      -3 * widthIntegral 0 K ≠ 0 ∧
      (¬ ∃ c : ℝ, Filter.Tendsto (fun ε : ℝ ↦
        -((2 : ℝ) * 1 / (2 - 0 : ℝ)) * ((widthIntegral 0 (Q' ε) - widthIntegral 0 L) / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) ∧
      (¬ ∃ c : ℝ, Filter.Tendsto (fun ε : ℝ ↦
        -(1 / (2 - 0 : ℝ)) * ((widthIntegral 0 (Q' ε) - widthIntegral 0 L) / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) := by
  dsimp only
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let L : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let Q' : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun ε ↦ Metric.closedBall 0 ((1 + ε / 2)⁻¹)
  have hK : Convex.IsOriginConvexBody K := Convex.isOriginConvexBody_closedBall zero_lt_one
  have hL : Convex.IsOriginConvexBody L := Convex.isOriginConvexBody_closedBall two_pos
  have hQ' : ∀ ε : ℝ, 0 < ε → Convex.IsOriginConvexBody (Q' ε) := fun ε hε ↦
    Convex.isOriginConvexBody_closedBall (inv_pos.mpr (by linarith))
  have hQ'_eq : ∀ ε : ℝ, 0 < ε → ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      halfWidth (Q' ε) u.1 ^ (-(1 : ℝ)) =
        halfWidth K u.1 ^ (-(1 : ℝ)) + ε * halfWidth L u.1 ^ (-(1 : ℝ)) := fun ε hε u ↦ by
    have hpos : 0 < (1 + ε / 2)⁻¹ := inv_pos.mpr (by linarith)
    dsimp only [Q', K, L]
    rw [halfWidth_closedBall hpos.le, halfWidth_closedBall two_pos.le,
      norm_eq_of_mem_sphere u, mul_one, mul_one, halfWidth_unitClosedBall_sphere u,
      Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one, inv_inv, inv_one]
    ring
  have hL_wi : widthIntegral 0 L = 4 * widthIntegral 0 K := by
    dsimp only [L, K]
    rw [widthIntegral_zero_closedBall_finTwo two_pos.le]
    norm_num
  have htend_num : Filter.Tendsto (fun ε : ℝ ↦ widthIntegral 0 (Q' ε) - widthIntegral 0 L)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-3 * widthIntegral 0 K)) := by
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ (((1 + ε / 2)⁻¹) ^ 2 - 4) * widthIntegral 0 K) 0 := by
      refine ContinuousAt.mul ?_ continuousAt_const
      exact (((continuousAt_const.add (continuousAt_id.div_const 2)).inv₀
        (by norm_num)).pow 2).sub continuousAt_const
    have hlim : Filter.Tendsto
        (fun ε : ℝ ↦ (((1 + ε / 2)⁻¹) ^ 2 - 4) * widthIntegral 0 K)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-3 * widthIntegral 0 K)) := by
      have h := hcont.tendsto
      rw [show (((1 + (0 : ℝ) / 2)⁻¹) ^ 2 - 4) = (-3 : ℝ) by norm_num] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpos : 0 < (1 + ε / 2)⁻¹ := inv_pos.mpr (by linarith)
    dsimp only [Q']
    rw [widthIntegral_zero_closedBall_finTwo hpos.le, hL_wi]
    ring
  have hne : -3 * widthIntegral 0 K ≠ 0 := by
    have hpos := widthIntegral_pos zero_lt_two hK
    linarith
  have hno : ∀ a : ℝ, a ≠ 0 → ¬ ∃ c : ℝ, Filter.Tendsto (fun ε : ℝ ↦
      a * ((widthIntegral 0 (Q' ε) - widthIntegral 0 L) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    intro a ha ⟨c, hc⟩
    have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hmul0 : Filter.Tendsto (fun ε : ℝ ↦
        ε * (a * ((widthIntegral 0 (Q' ε) - widthIntegral 0 L) / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * c)) := hid.mul hc
    have hmul_eq : Filter.Tendsto (fun ε : ℝ ↦ a * (widthIntegral 0 (Q' ε) - widthIntegral 0 L))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [zero_mul] at hmul0
      refine hmul0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      field_simp [hε.ne']
    have hmul_nz : Filter.Tendsto (fun ε : ℝ ↦ a * (widthIntegral 0 (Q' ε) - widthIntegral 0 L))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * (-3 * widthIntegral 0 K))) :=
      htend_num.const_mul a
    exact mul_ne_zero ha hne (tendsto_nhds_unique hmul_eq hmul_nz).symm
  exact ⟨hK, hL, hQ', hQ'_eq, htend_num, hne,
    hno (-((2 : ℝ) * 1 / (2 - 0 : ℝ))) (by norm_num),
    hno (-(1 / (2 - 0 : ℝ))) (by norm_num)⟩

end Papers.arxiv_2103_09751
