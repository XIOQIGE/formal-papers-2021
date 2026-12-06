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

public import Papers.arxiv_2103_09751.OrliczAddition

import Papers.arxiv_2103_09751.StrictJensen
import Mathlib.Analysis.Convex.Continuous

/-!
# Orlicz Width Minkowski Inequality and Uniqueness Theorems

This module formalizes Section 5 (and eq. 1.9) of *Orlicz version of the mixed width integrals*
(`arXiv:2103.09751v1`) under standard Lean axioms:

- **Normalized width probability measure integration and spherical Orlicz inequality**:
  `integral_orlicz_widthProbMeasure`, `normalized_orliczMixedWidthIntegral_ge`, and
  `normalized_orliczMixedWidthIntegral_eq_iff`, building on `widthProbMeasure` (`WidthIntegrals`)
  and `jensen_inequality` / `jensen_eq_iff_ae_const` (`StrictJensen`).
- **Orlicz width Minkowski inequality and $L_p$ specializations**:
  `orliczMixedWidthIntegral_ge`, `orliczMixedWidthIntegral_eq_iff`,
  `lpMixedWidthIntegral_rpow_ge_of_orlicz`, `lpMixedWidthIntegral_rpow_eq_iff_of_orlicz`,
  `lpMixedWidthIntegral_zero_pow_ge`, and `lpMixedWidthIntegral_zero_pow_eq_iff`.
- **Uniqueness of central symmetrals and origin-symmetric bodies, plus sharp counterexamples**:
  uniqueness without strict convexity when $i + 1 < n$, uniqueness for all $i < n$ under strict
  convexity, $L_p$ uniqueness corollaries, and explicit counterexamples showing necessity of
  origin symmetry and (at $i = n - 1$) strict convexity.

## Main declarations

- `integral_orlicz_widthProbMeasure`, `normalized_orliczMixedWidthIntegral_ge`,
  `normalized_orliczMixedWidthIntegral_eq_iff`.
- `orliczMixedWidthIntegral_ge`, `orliczMixedWidthIntegral_eq_iff`,
  `lpMixedWidthIntegral_rpow_ge_of_orlicz`, `lpMixedWidthIntegral_rpow_eq_iff_of_orlicz`,
  `lpMixedWidthIntegral_zero_pow_ge`, `lpMixedWidthIntegral_zero_pow_eq_iff`.
- `centralSymmetral_eq_of_orliczMixedWidthIntegral_eq_right`,
  `centralSymmetral_eq_of_orliczMixedWidthIntegral_div_eq_left`,
  `centralSymmetral_eq_of_orliczMixedWidthIntegral_disj`,
  `eq_of_orliczMixedWidthIntegral_disj_of_symm`,
  `centralSymmetral_eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn`,
  `eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn_of_symm`,
  `exists_counterexample_cor_5_6_non_symmetric`,
  `exists_counterexample_cor_5_6_non_symmetric_finTwo`,
  `exists_counterexample_cor_5_6_non_strict_convex`.
- `centralSymmetral_eq_of_lpMixedWidthIntegral_eq_left`,
  `centralSymmetral_eq_of_lpMixedWidthIntegral_div_eq_left`,
  `centralSymmetral_eq_of_lpMixedWidthIntegral_eq_right`,
  `centralSymmetral_eq_of_lpMixedWidthIntegral_disj`, `eq_of_lpMixedWidthIntegral_disj_of_symm`,
  `eq_of_lpMixedWidthIntegral_eq_right_of_symm`, `exists_counterexample_cor_5_7_non_symmetric`,
  `exists_counterexample_cor_5_7_non_symmetric_finTwo`.

## Source correspondence

- `main.tex`, Section 5, Definition 5.1 & Lemma 5.2, eqs. (5.1)–(5.2)
  (lines 607–620): `widthProbDensity`, `widthProbMeasure`, `isProbabilityMeasure_widthProbMeasure`,
  `integral_widthProbMeasure`, `ae_widthProbMeasure_iff_ae_toSphere` (`WidthIntegrals.lean`),
  `jensen_inequality`, `jensen_eq_iff_ae_const` (`StrictJensen.lean`), and
  `integral_orlicz_widthProbMeasure`.
- `main.tex`, Section 5, Lemma 5.3, eq. (5.3) (lines 622–659):
  `normalized_orliczMixedWidthIntegral_ge`, `normalized_orliczMixedWidthIntegral_eq_iff`.
- `main.tex`, Section 1, eq. (1.9) (lines 154–160) and Section 5,
  Theorem 5.4 & Corollary 5.5, eqs. (5.4)–(5.5) (lines 661–683): `orliczMixedWidthIntegral_ge`,
  `orliczMixedWidthIntegral_eq_iff`, `lpMixedWidthIntegral_rpow_ge_of_orlicz`,
  `lpMixedWidthIntegral_rpow_eq_iff_of_orlicz`, `lpMixedWidthIntegral_zero_pow_ge`,
  `lpMixedWidthIntegral_zero_pow_eq_iff`.
- `main.tex`, Section 5, Corollaries 5.6–5.7, eqs. (5.6)–(5.7)
  (lines 685–731): `centralSymmetral_eq_of_orliczMixedWidthIntegral_eq_right`,
  `centralSymmetral_eq_of_orliczMixedWidthIntegral_div_eq_left`,
  `centralSymmetral_eq_of_orliczMixedWidthIntegral_disj`,
  `eq_of_orliczMixedWidthIntegral_disj_of_symm`,
  `centralSymmetral_eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn`,
  `eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn_of_symm`,
  `exists_counterexample_cor_5_6_non_symmetric`,
  `exists_counterexample_cor_5_6_non_symmetric_finTwo`,
  `exists_counterexample_cor_5_6_non_strict_convex`,
  `centralSymmetral_eq_of_lpMixedWidthIntegral_eq_left`,
  `centralSymmetral_eq_of_lpMixedWidthIntegral_div_eq_left`,
  `centralSymmetral_eq_of_lpMixedWidthIntegral_eq_right`,
  `centralSymmetral_eq_of_lpMixedWidthIntegral_disj`, `eq_of_lpMixedWidthIntegral_disj_of_symm`,
  `eq_of_lpMixedWidthIntegral_eq_right_of_symm`, `exists_counterexample_cor_5_7_non_symmetric`,
  `exists_counterexample_cor_5_7_non_symmetric_finTwo`.

## Formalization Notes

- **Section 5, Corollary 5.6 and Corollary 5.7 (lines 685–731)**: Directional half-widths
  determine an origin convex body only up to central symmetrization (`centralSymmetral`). In
  $\mathbb{R}^1$ ($n = 1, i = 0$), the non-origin-symmetric intervals $K = [-1, 3]$ and
  $L = [-3, 1]$ belong to $\mathcal{K}^1$, and in $\mathbb{R}^2$ ($n = 2, i = 0 < 2 - 1$), the
  non-origin-symmetric shifted disks $K = (1/2, 0) + \overline{B}(0, 2)$ and $L = -K$ belong to
  $\mathcal{K}^2$; both pairs satisfy (5.6) and (5.7) for $\varphi(t) = t^{-1}$ across all
  test bodies $Q$, yet $K \ne L$ (`exists_counterexample_cor_5_6_non_symmetric`,
  `exists_counterexample_cor_5_6_non_symmetric_finTwo`,
  `exists_counterexample_cor_5_7_non_symmetric`,
  `exists_counterexample_cor_5_7_non_symmetric_finTwo`). Moreover, at $i = n - 1$ without strict
  convexity of $\varphi \in \Phi$, even origin-symmetric bodies in $\mathbb{R}^2$ ($n = 2, i = 1$)
  can satisfy both (5.6) and (5.7) while failing `HaveSimilarWidth K L` and $K = L$
  (`exists_counterexample_cor_5_6_non_strict_convex`). For $i + 1 < n$, uniqueness of
  `centralSymmetral` (and $K = L$ under origin symmetry) holds for every $\varphi \in \Phi$ without
  strict convexity (`eq_of_orliczMixedWidthIntegral_disj_of_symm`), and for arbitrary $i < n$ it
  holds whenever $\varphi$ is strictly convex
  (`eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn_of_symm`).
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2103_09751

/-! ### Width Probability Measure Integrals and Similar-Width Helpers -/

/-- Integrating $\varphi(b(L, u) / b(K, u))$ against the normalized spherical width measure
`widthProbMeasure i K` yields $A_{\varphi, i}(K, L) / A_i(K)$ for $i < n$ and an origin convex body
$K$. -/
theorem integral_orlicz_widthProbMeasure {n i : ℕ} (hi : i < n) (φ : ℝ → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K)
    (L : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ u, φ (halfWidth L u.1 / halfWidth K u.1) ∂widthProbMeasure i K =
      orliczMixedWidthIntegral φ i K L / widthIntegral i K := by
  rw [integral_widthProbMeasure hi hK, orliczMixedWidthIntegral_def, mul_inv]
  ring

private lemma rpow_eq_of_rpow_eq {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : m ≠ 0)
    (heq : x ^ m = y ^ m) : x = y := by
  have h : (x ^ m) ^ m⁻¹ = (y ^ m) ^ m⁻¹ := congrArg (fun z : ℝ ↦ z ^ m⁻¹) heq
  rwa [← Real.rpow_mul hx, ← Real.rpow_mul hy, mul_inv_cancel₀ hm, Real.rpow_one,
    Real.rpow_one] at h

private lemma sub_real_pos_of_lt {n i : ℕ} (hi : i < n) : 0 < (n - i : ℝ) :=
  sub_pos.mpr (Nat.cast_lt.mpr hi)

private lemma integral_ratio_widthProbMeasure {n i : ℕ} (hi : i < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K)
    (L : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ u, (halfWidth L u.1 / halfWidth K u.1) ∂widthProbMeasure i K =
      ithMixedWidthIntegral i K L / widthIntegral i K := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  rw [integral_widthProbMeasure hi hK]
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)) =
      fun u ↦ halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1 := by
    ext u
    have hKu := (halfWidth_pos_of_isOriginConvexBody hK u).ne'
    rw [show halfWidth K u.1 ^ (n - i) = halfWidth K u.1 ^ (n - i - 1) * halfWidth K u.1 by
      rw [← pow_succ, show n - i - 1 + 1 = n - i by omega]]
    field_simp [hKu]
  have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth K u.1 ^ (n - i - 1) * halfWidth L u.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        n * ithMixedWidthIntegral i K L := by
    rw [ithMixedWidthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [hfun, hdef]; field_simp [hn.ne', hAK.ne']

private lemma halfWidthRatio_props {n i : ℕ} (hi : i < n)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        halfWidth L u.1 / halfWidth K u.1) ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 < halfWidth L u.1 / halfWidth K u.1) ∧
      Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        halfWidth L u.1 / halfWidth K u.1) (widthProbMeasure i K) := by
  have : IsProbabilityMeasure (widthProbMeasure i K) := isProbabilityMeasure_widthProbMeasure hi hK
  have hg_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth L u.1 / halfWidth K u.1) := (continuous_halfWidth_sphere hL).div
    (continuous_halfWidth_sphere hK) fun u ↦ (halfWidth_pos_of_isOriginConvexBody hK u).ne'
  exact ⟨hg_cont, fun u ↦ div_pos (halfWidth_pos_of_isOriginConvexBody hL u)
    (halfWidth_pos_of_isOriginConvexBody hK u),
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

private lemma ratio_ithMixedWidthIntegral_pos_and_le_rpow {n i : ℕ} (hi : i < n)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    0 < ithMixedWidthIntegral i K L / widthIntegral i K ∧
      ithMixedWidthIntegral i K L / widthIntegral i K ≤
        (widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ)) := by
  have : IsProbabilityMeasure (widthProbMeasure i K) := isProbabilityMeasure_widthProbMeasure hi hK
  obtain ⟨_, hg_pos, hg_int⟩ := halfWidthRatio_props hi hK hL
  have hpos : 0 < ithMixedWidthIntegral i K L / widthIntegral i K := by
    rw [← integral_ratio_widthProbMeasure hi hK L]
    exact integral_mem_of_convex (convex_Ioi 0) hg_int (ae_of_all _ hg_pos)
  refine ⟨hpos, ?_⟩
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hni_pos : 0 < (n - i : ℝ) := sub_real_pos_of_lt hi
  have hpow_le : (ithMixedWidthIntegral i K L / widthIntegral i K) ^ (n - i) ≤
      widthIntegral i L / widthIntegral i K := by
    rw [div_pow, div_le_iff₀ (pow_pos hAK (n - i)),
      show widthIntegral i L / widthIntegral i K * widthIntegral i K ^ (n - i) =
        widthIntegral i K ^ (n - i - 1) * widthIntegral i L by
        rw [show widthIntegral i K ^ (n - i) = widthIntegral i K ^ (n - i - 1) * widthIntegral i K
          by rw [← pow_succ, show n - i - 1 + 1 = n - i by omega]]; field_simp [hAK.ne']]
    exact ithMixedWidthIntegral_pow_le hi hK hL
  have hrpow := Real.rpow_le_rpow (pow_nonneg hpos.le (n - i)) hpow_le
    (one_div_nonneg.mpr hni_pos.le)
  rwa [← Real.rpow_natCast (ithMixedWidthIntegral i K L / widthIntegral i K) (n - i),
    Nat.cast_sub hi.le, ← Real.rpow_mul hpos.le, mul_one_div_cancel hni_pos.ne',
    Real.rpow_one] at hrpow

private lemma jensen_orlicz_widthProbMeasure {n i : ℕ} (hi : i < n)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    φ (ithMixedWidthIntegral i K L / widthIntegral i K) ≤
      (n * widthIntegral i K)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : IsProbabilityMeasure (widthProbMeasure i K) := isProbabilityMeasure_widthProbMeasure hi hK
  obtain ⟨hg_cont, hg_pos, hg_int⟩ := halfWidthRatio_props hi hK hL
  have hφ_int : Integrable (fun u ↦ φ (halfWidth L u.1 / halfWidth K u.1))
      (widthProbMeasure i K) :=
    ((hφ_conv.continuousOn isOpen_Ioi).comp_continuous
      hg_cont hg_pos).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjens := jensen_inequality (convex_Ioi 0) hg_int (ae_of_all _ hg_pos) hφ_conv hφ_int
  rwa [integral_ratio_widthProbMeasure hi hK L,
    integral_widthProbMeasure hi hK (fun u ↦ φ (halfWidth L u.1 / halfWidth K u.1))] at hjens

private lemma normalized_orliczMixedWidthIntegral_eq_of_haveSimilarWidth {n i : ℕ} (hi : i < n)
    (φ : ℝ → ℝ) {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hsim : HaveSimilarWidth K L) :
    (n * widthIntegral i K)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) := by
  obtain ⟨lam, hlam, hLK⟩ := haveSimilarWidth_iff.mp hsim.symm
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hni_pos : 0 < (n - i : ℝ) := sub_real_pos_of_lt hi
  have hAL_eq : widthIntegral i L = lam ^ (n - i) * widthIntegral i K := by
    rw [widthIntegral_def, widthIntegral_def,
      show (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth L u.1 ^ (n - i)) =
        fun u ↦ lam ^ (n - i) * halfWidth K u.1 ^ (n - i) by ext u; rw [hLK u, mul_pow],
      integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
  have hratio_A : (widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ)) = lam := by
    rw [hAL_eq, mul_div_cancel_right₀ _ hAK.ne', ← Real.rpow_natCast lam (n - i),
      Nat.cast_sub hi.le, ← Real.rpow_mul hlam.le, mul_one_div_cancel hni_pos.ne', Real.rpow_one]
  have hint_fun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)) =
      fun u ↦ φ lam * halfWidth K u.1 ^ (n - i) := by
    ext u; rw [hLK u, mul_div_cancel_right₀ _ (halfWidth_pos_of_isOriginConvexBody hK u).ne']
  have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth K u.1 ^ (n - i) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        n * widthIntegral i K := by
    rw [widthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [hratio_A, hint_fun, integral_const_mul, hdef]; field_simp [hn.ne', hAK.ne']

private lemma forall_sphere_halfWidth_eq_of_similarWidth_of_widthIntegral_eq {n i : ℕ}
    (hi : i < n) {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hL : Convex.IsOriginConvexBody L)
    (hsim : HaveSimilarWidth K L) (hA_eq : widthIntegral i K = widthIntegral i L) :
    ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 = halfWidth L u.1 := by
  obtain ⟨c, hc, hKL⟩ := haveSimilarWidth_iff.mp hsim
  have hAL : 0 < widthIntegral i L := widthIntegral_pos hi hL
  have hAK_sim : widthIntegral i K = c ^ (n - i) * widthIntegral i L := by
    rw [widthIntegral_def, widthIntegral_def,
      show (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth K u.1 ^ (n - i)) =
        fun u ↦ c ^ (n - i) * halfWidth L u.1 ^ (n - i) by ext u; rw [hKL u, mul_pow],
      integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
  have hc_eq_one : c = 1 :=
    (pow_left_inj₀ hc.le zero_le_one (Nat.sub_pos_of_lt hi).ne').mp <| by
      rw [one_pow]
      exact mul_right_cancel₀ hAL.ne' (hAK_sim.symm.trans (hA_eq.trans (one_mul _).symm))
  intro u; rw [hKL u, hc_eq_one, one_mul]

/-! ### Normalized Spherical Orlicz Inequality and Equality Characterization -/

/-- For $i < n$, any convex non-increasing function $\varphi$ on $(0, \infty)$, and origin convex
bodies $K, L \subseteq \mathbb{R}^n$,
$\varphi\left(\left(\frac{A_i(L)}{A_i(K)}\right)^{1 / (n - i)}\right) \le
\frac{1}{n A_i(K)} \int_{S^{n-1}} \varphi\left(\frac{b(L, u)}{b(K, u)}\right)
b(K, u)^{n - i} \, dS(u)$. -/
theorem normalized_orliczMixedWidthIntegral_ge {n i : ℕ} (hi : i < n)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ)
    (hφ_anti : AntitoneOn φ (Set.Ioi (0 : ℝ)))
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) ≤
      (n * widthIntegral i K)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  obtain ⟨hratio_pos, hratio_le⟩ := ratio_ithMixedWidthIntegral_pos_and_le_rpow hi hK hL
  exact (hφ_anti hratio_pos (hratio_pos.trans_le hratio_le) hratio_le).trans
    (jensen_orlicz_widthProbMeasure hi hφ_conv hK hL)

/-- **Equality characterization for normalized spherical Orlicz width integrals**: for $i < n$,
any strictly convex non-increasing function $\varphi$ on $(0, \infty)$, and origin convex bodies
$K, L \subseteq \mathbb{R}^n$, equality holds in `normalized_orliczMixedWidthIntegral_ge` if and
only if $K$ and $L$ have similar width. -/
theorem normalized_orliczMixedWidthIntegral_eq_iff {n i : ℕ} (hi : i < n)
    {φ : ℝ → ℝ} (hφ_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ)
    (hφ_anti : AntitoneOn φ (Set.Ioi (0 : ℝ)))
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    ((n * widthIntegral i K)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ)))) ↔
      HaveSimilarWidth K L := by
  refine ⟨fun heq ↦ ?_, normalized_orliczMixedWidthIntegral_eq_of_haveSimilarWidth hi φ hK⟩
  let μ := widthProbMeasure i K
  have : IsProbabilityMeasure μ := isProbabilityMeasure_widthProbMeasure hi hK
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun u ↦ halfWidth L u.1 / halfWidth K u.1
  obtain ⟨hg_cont, hg_pos, hg_int⟩ := halfWidthRatio_props hi hK hL
  have hφ_int : Integrable (fun u ↦ φ (g u)) μ :=
    ((hφ_strict.convexOn.continuousOn isOpen_Ioi).comp_continuous
      hg_cont hg_pos).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjens_le :=
    jensen_inequality (convex_Ioi 0) hg_int (ae_of_all _ hg_pos) hφ_strict.convexOn hφ_int
  obtain ⟨hratio_pos, hratio_le⟩ := ratio_ithMixedWidthIntegral_pos_and_le_rpow hi hK hL
  have hanti_le : φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) ≤
      φ (∫ u, g u ∂μ) := by
    rw [integral_ratio_widthProbMeasure hi hK L]
    exact hφ_anti hratio_pos (hratio_pos.trans_le hratio_le) hratio_le
  have hint_eq : ∫ u, φ (g u) ∂μ =
      φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) :=
    (integral_widthProbMeasure hi hK (fun u ↦ φ (g u))).trans heq
  have hjens_eq : ∫ u, φ (g u) ∂μ = φ (∫ u, g u ∂μ) :=
    le_antisymm (hint_eq.trans_le hanti_le) hjens_le
  obtain ⟨c, hc_ae⟩ :=
    (jensen_eq_iff_ae_const (convex_Ioi 0) hg_int (ae_of_all _ hg_pos) hφ_strict hφ_int).mp hjens_eq
  have hc_sph : g =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere] Function.const _ c :=
    (ae_widthProbMeasure_iff_ae_toSphere hi hK).mp hc_ae
  have hall : ∀ u, g u = c := eq_of_ae_toSphere_eq hg_cont continuous_const hc_sph
  obtain ⟨u₀⟩ := nonempty_sphere_of_pos (Nat.zero_lt_of_lt hi)
  exact (haveSimilarWidth_iff.mpr ⟨c, hall u₀ ▸ hg_pos u₀,
    fun u ↦ (div_eq_iff (halfWidth_pos_of_isOriginConvexBody hK u).ne').mp (hall u)⟩).symm

/-! ### Orlicz Width Minkowski Inequality and Power-Law Specializations -/

/-- **Orlicz width Minkowski inequality**: for $i < n$, $\varphi \in \Phi$, and origin convex
bodies $K, L \subseteq \mathbb{R}^n$,
$A_i(K) \, \varphi\left(\left(\frac{A_i(L)}{A_i(K)}\right)^{1 / (n - i)}\right) \le
A_{\varphi, i}(K, L)$. -/
theorem orliczMixedWidthIntegral_ge {n i : ℕ} (hi : i < n) {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral i K * φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) ≤
      orliczMixedWidthIntegral φ i K L := by
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hnorm := normalized_orliczMixedWidthIntegral_ge hi hφ.convexOn
    hφ.strictAntiOn.antitoneOn hK hL
  rwa [← integral_widthProbMeasure hi hK, integral_orlicz_widthProbMeasure hi φ hK L,
    le_div_iff₀ hAK, mul_comm] at hnorm

/-- **Equality characterization for the Orlicz width Minkowski inequality**: for $i < n$, strictly
convex $\varphi \in \Phi$, and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
$A_{\varphi, i}(K, L) = A_i(K) \, \varphi\left(\left(\frac{A_i(L)}{A_i(K)}\right)^{1 / (n - i)}
\right)$ holds if and only if $K$ and $L$ have similar width. -/
theorem orliczMixedWidthIntegral_eq_iff {n i : ℕ} (hi : i < n) {φ : ℝ → ℝ} (hφ : MemPhi φ)
    (hφ_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    (orliczMixedWidthIntegral φ i K L =
      widthIntegral i K * φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ)))) ↔
      HaveSimilarWidth K L := by
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  rw [← normalized_orliczMixedWidthIntegral_eq_iff hi hφ_strict hφ.strictAntiOn.antitoneOn hK hL,
    ← integral_widthProbMeasure hi hK, integral_orlicz_widthProbMeasure hi φ hK L,
    div_eq_iff hAK.ne', mul_comm]

private lemma rpow_neg_orlicz_rhs_eq {a b m p : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hp : 0 < p) :
    a * ((b / a) ^ (1 / m)) ^ (-p) = a ^ ((m + p) / m) * b ^ (-p / m) ∧
      (a ^ ((m + p) / m) * b ^ (-p / m)) ^ m = a ^ (m + p) * b ^ (-p) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_mul (div_pos hb ha).le,
      show (1 / m) * (-p) = -(p / m) by ring,
      Real.div_rpow hb.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le, neg_neg,
      mul_comm (b ^ (-(p / m))), ← mul_assoc, ← Real.rpow_one_add' ha.le (by positivity),
      show 1 + p / m = (m + p) / m by field_simp [hm.ne'],
      show -(p / m) = -p / m by ring]
  · rw [Real.mul_rpow (Real.rpow_pos_of_pos ha _).le (Real.rpow_pos_of_pos hb _).le,
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le,
      div_mul_cancel₀ _ hm.ne', div_mul_cancel₀ _ hm.ne']

/-- **$L_p$-mixed width Minkowski inequality derived from the Orlicz inequality**: for $i < n$,
$p \ge 1$, and origin convex bodies $K, L \subseteq \mathbb{R}^n$, specializing
`orliczMixedWidthIntegral_ge` to $\varphi(t) = t^{-p}$ yields
$A_i(K)^{n - i + p} A_i(L)^{-p} \le A_{-p, i}(K, L)^{n - i}$. -/
theorem lpMixedWidthIntegral_rpow_ge_of_orlicz {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral i K ^ ((n - i : ℝ) + p) * widthIntegral i L ^ (-p) ≤
      lpMixedWidthIntegral p i K L ^ (n - i : ℝ) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm : 0 < (n - i : ℝ) := sub_real_pos_of_lt hi
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hAL : 0 < widthIntegral i L := widthIntegral_pos hi hL
  obtain ⟨hrhs1, hrhs2⟩ := rpow_neg_orlicz_rhs_eq hAK hAL hm hp_pos
  have horl := orliczMixedWidthIntegral_ge hi (memPhi_rpow_neg hp_pos) hK hL
  rw [orliczMixedWidthIntegral_rpow_neg_eq_lpMixedWidthIntegral p i hK hL, hrhs1] at horl
  have hlhs_pos : 0 < widthIntegral i K ^ (((n - i : ℝ) + p) / (n - i : ℝ)) *
      widthIntegral i L ^ (-p / (n - i : ℝ)) :=
    mul_pos (Real.rpow_pos_of_pos hAK _) (Real.rpow_pos_of_pos hAL _)
  exact hrhs2 ▸ Real.rpow_le_rpow hlhs_pos.le horl hm.le

/-- **Equality characterization for `lpMixedWidthIntegral_rpow_ge_of_orlicz`**: for $i < n$,
$p \ge 1$, and origin convex bodies $K, L \subseteq \mathbb{R}^n$, specializing
`orliczMixedWidthIntegral_eq_iff` to $\varphi(t) = t^{-p}$ characterizes equality by
`HaveSimilarWidth K L`. -/
theorem lpMixedWidthIntegral_rpow_eq_iff_of_orlicz {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    (lpMixedWidthIntegral p i K L ^ (n - i : ℝ) =
      widthIntegral i K ^ ((n - i : ℝ) + p) * widthIntegral i L ^ (-p)) ↔
      HaveSimilarWidth K L := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm : 0 < (n - i : ℝ) := sub_real_pos_of_lt hi
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hAL : 0 < widthIntegral i L := widthIntegral_pos hi hL
  have hmix : 0 < lpMixedWidthIntegral p i K L := lpMixedWidthIntegral_pos p hi hK hL
  obtain ⟨hrhs1, hrhs2⟩ := rpow_neg_orlicz_rhs_eq hAK hAL hm hp_pos
  rw [← orliczMixedWidthIntegral_eq_iff hi (memPhi_rpow_neg hp_pos)
      (strictConvexOn_rpow_neg hp_pos) hK hL,
    orliczMixedWidthIntegral_rpow_neg_eq_lpMixedWidthIntegral p i hK hL, hrhs1, ← hrhs2]
  have hrhs_pos := mul_pos (Real.rpow_pos_of_pos hAK (((n - i : ℝ) + p) / (n - i : ℝ)))
    (Real.rpow_pos_of_pos hAL (-p / (n - i : ℝ)))
  exact ⟨rpow_eq_of_rpow_eq hmix.le hrhs_pos.le hm.ne', fun h ↦ by rw [h]⟩

/-- **$i = 0$ $L_p$-Minkowski width inequality**: for $n > 0$, $p \ge 1$, and origin convex bodies
$K, L \subseteq \mathbb{R}^n$, $A_0(K)^{n + p} A_0(L)^{-p} \le A_{-p, 0}(K, L)^n$. -/
theorem lpMixedWidthIntegral_zero_pow_ge {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral 0 K ^ ((n : ℝ) + p) * widthIntegral 0 L ^ (-p) ≤
      lpMixedWidthIntegral p 0 K L ^ n := by
  simpa [Nat.cast_zero, sub_zero, Real.rpow_natCast] using
    lpMixedWidthIntegral_rpow_ge_of_orlicz (i := 0) hn hp hK hL

/-- **Equality characterization for `lpMixedWidthIntegral_zero_pow_ge`**: for $n > 0$, $p \ge 1$,
and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
$A_{-p, 0}(K, L)^n = A_0(K)^{n + p} A_0(L)^{-p}$ holds if and only if $K$ and $L$ have similar
width. -/
theorem lpMixedWidthIntegral_zero_pow_eq_iff {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    (lpMixedWidthIntegral p 0 K L ^ n =
      widthIntegral 0 K ^ ((n : ℝ) + p) * widthIntegral 0 L ^ (-p)) ↔
      HaveSimilarWidth K L := by
  simpa [Nat.cast_zero, sub_zero, Real.rpow_natCast] using
    lpMixedWidthIntegral_rpow_eq_iff_of_orlicz (i := 0) hn hp hK hL

/-! ### Uniqueness from Orlicz Mixed Width Integrals -/

private lemma widthIntegral_eq_of_orlicz_diag {n i : ℕ} (hi : i < n) {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hKL : orliczMixedWidthIntegral φ i K L = widthIntegral i K)
    (hLK : orliczMixedWidthIntegral φ i L K = widthIntegral i L) :
    widthIntegral i K = widthIntegral i L := by
  have hni : 0 < (n - i : ℝ) := sub_real_pos_of_lt hi
  have hle : ∀ {A B : Set (EuclideanSpace ℝ (Fin n))},
      Convex.IsOriginConvexBody A → Convex.IsOriginConvexBody B →
      orliczMixedWidthIntegral φ i A B = widthIntegral i A →
      widthIntegral i A ≤ widthIntegral i B := by
    intro A B hA hB hAB
    have hAA : 0 < widthIntegral i A := widthIntegral_pos hi hA
    have hBB : 0 < widthIntegral i B := widthIntegral_pos hi hB
    have hge := orliczMixedWidthIntegral_ge hi hφ hA hB
    rw [hAB] at hge
    have hφ_le : φ ((widthIntegral i B / widthIntegral i A) ^ (1 / (n - i : ℝ))) ≤ 1 :=
      le_of_mul_le_mul_left (by simpa [mul_one] using hge) hAA
    have h1_le := (hφ.le_one_iff (Real.rpow_pos_of_pos (div_pos hBB hAA) _)).mp hφ_le
    have hpow := Real.rpow_le_rpow zero_le_one h1_le hni.le
    rwa [Real.one_rpow, ← Real.rpow_mul (div_pos hBB hAA).le,
      one_div_mul_cancel hni.ne', Real.rpow_one, le_div_iff₀ hAA, one_mul] at hpow
  exact le_antisymm (hle hK hL hKL) (hle hL hK hLK)

private lemma forall_sphere_halfWidth_eq_of_orlicz_diag {n i : ℕ} (hi : i + 1 < n)
    {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hKL : orliczMixedWidthIntegral φ i K L = widthIntegral i K)
    (hLK : orliczMixedWidthIntegral φ i L K = widthIntegral i L) :
    ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 = halfWidth L u.1 := by
  have hi_lt : i < n := Nat.lt_of_succ_lt hi
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi_lt hK
  have hA_eq : widthIntegral i K = widthIntegral i L :=
    widthIntegral_eq_of_orlicz_diag hi_lt hφ hK hL hKL hLK
  have hjens := jensen_orlicz_widthProbMeasure hi_lt hφ.convexOn hK hL
  have hrhs_one : (n * widthIntegral i K)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 1 := by
    rw [← integral_widthProbMeasure hi_lt hK, integral_orlicz_widthProbMeasure hi_lt φ hK L,
      hKL, div_self hAK.ne']
  rw [hrhs_one] at hjens
  obtain ⟨hratio_pos, hratio_le⟩ := ratio_ithMixedWidthIntegral_pos_and_le_rpow hi_lt hK hL
  rw [← hA_eq, div_self hAK.ne', Real.one_rpow] at hratio_le
  have hφ_ge : 1 ≤ φ (ithMixedWidthIntegral i K L / widthIntegral i K) := by
    rw [← hφ.map_one]
    exact hφ.strictAntiOn.antitoneOn hratio_pos zero_lt_one hratio_le
  have hmix_eq : ithMixedWidthIntegral i K L = widthIntegral i K :=
    (div_eq_one_iff_eq hAK.ne').mp ((hφ.eq_one_iff hratio_pos).mp (le_antisymm hjens hφ_ge))
  have hpow_eq : ithMixedWidthIntegral i K L ^ (n - i) =
      widthIntegral i K ^ (n - i - 1) * widthIntegral i L := by
    rw [hmix_eq, ← hA_eq, ← pow_succ, show n - i - 1 + 1 = n - i by omega]
  exact forall_sphere_halfWidth_eq_of_similarWidth_of_widthIntegral_eq hi_lt hL
    ((ithMixedWidthIntegral_pow_eq_iff hi hK hL).mp hpow_eq) hA_eq

private lemma forall_sphere_halfWidth_eq_of_orlicz_diag_strict {n i : ℕ} (hi : i < n)
    {φ : ℝ → ℝ} (hφ : MemPhi φ) (hφ_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hKL : orliczMixedWidthIntegral φ i K L = widthIntegral i K)
    (hLK : orliczMixedWidthIntegral φ i L K = widthIntegral i L) :
    ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 = halfWidth L u.1 := by
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hA_eq : widthIntegral i K = widthIntegral i L :=
    widthIntegral_eq_of_orlicz_diag hi hφ hK hL hKL hLK
  have heq_mink : orliczMixedWidthIntegral φ i K L =
      widthIntegral i K * φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) := by
    rw [hKL, ← hA_eq, div_self hAK.ne', Real.one_rpow, hφ.map_one, mul_one]
  have hsim : HaveSimilarWidth K L :=
    (orliczMixedWidthIntegral_eq_iff hi hφ hφ_strict hK hL).mp heq_mink
  exact forall_sphere_halfWidth_eq_of_similarWidth_of_widthIntegral_eq hi hL hsim hA_eq

private lemma orlicz_diag_of_disj {n i : ℕ} (hi : i < n) {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (hdisj : (∀ Q ∈ M, orliczMixedWidthIntegral φ i Q K = orliczMixedWidthIntegral φ i Q L) ∨
      (∀ Q ∈ M, orliczMixedWidthIntegral φ i K Q / widthIntegral i K =
        orliczMixedWidthIntegral φ i L Q / widthIntegral i L)) :
    orliczMixedWidthIntegral φ i K L = widthIntegral i K ∧
      orliczMixedWidthIntegral φ i L K = widthIntegral i L := by
  have hK := hM K hKM
  have hL := hM L hLM
  rcases hdisj with heq | heq
  · exact ⟨(heq K hKM).symm.trans (orliczMixedWidthIntegral_self hφ.map_one i hK),
      (heq L hLM).trans (orliczMixedWidthIntegral_self hφ.map_one i hL)⟩
  · have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
    have hAL : 0 < widthIntegral i L := widthIntegral_pos hi hL
    have hKL := heq L hLM
    rw [orliczMixedWidthIntegral_self hφ.map_one i hL, div_self hAL.ne',
      div_eq_one_iff_eq hAK.ne'] at hKL
    have hLK := (heq K hKM).symm
    rw [orliczMixedWidthIntegral_self hφ.map_one i hK, div_self hAK.ne',
      div_eq_one_iff_eq hAL.ne'] at hLK
    exact ⟨hKL, hLK⟩

/-- Disjunctive central-symmetral uniqueness theorem for $i + 1 < n$ and any $\varphi \in \Phi$
(without assuming strict convexity). -/
theorem centralSymmetral_eq_of_orliczMixedWidthIntegral_disj {n i : ℕ} (hi : i + 1 < n)
    {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (hdisj : (∀ Q ∈ M, orliczMixedWidthIntegral φ i Q K = orliczMixedWidthIntegral φ i Q L) ∨
      (∀ Q ∈ M, orliczMixedWidthIntegral φ i K Q / widthIntegral i K =
        orliczMixedWidthIntegral φ i L Q / widthIntegral i L)) :
    centralSymmetral K = centralSymmetral L := by
  obtain ⟨hKL, hLK⟩ := orlicz_diag_of_disj (Nat.lt_of_succ_lt hi) hφ hM hKM hLM hdisj
  exact (centralSymmetral_eq_iff_forall_sphere_halfWidth_eq (hM K hKM) (hM L hLM)).mpr
    (forall_sphere_halfWidth_eq_of_orlicz_diag hi hφ (hM K hKM) (hM L hLM) hKL hLK)

/-- For $i + 1 < n$, any $\varphi \in \Phi$ (without assuming strict convexity), and origin convex
bodies $K, L \in \mathcal{M}$, if $A_{\varphi, i}(Q, K) = A_{\varphi, i}(Q, L)$ for all
$Q \in \mathcal{M}$, then `centralSymmetral K = centralSymmetral L`. -/
theorem centralSymmetral_eq_of_orliczMixedWidthIntegral_eq_right {n i : ℕ} (hi : i + 1 < n)
    {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (heq : ∀ Q ∈ M, orliczMixedWidthIntegral φ i Q K = orliczMixedWidthIntegral φ i Q L) :
    centralSymmetral K = centralSymmetral L :=
  centralSymmetral_eq_of_orliczMixedWidthIntegral_disj hi hφ hM hKM hLM (Or.inl heq)

/-- For $i + 1 < n$, any $\varphi \in \Phi$ (without assuming strict convexity), and origin convex
bodies $K, L \in \mathcal{M}$, if
$A_{\varphi, i}(K, Q) / A_i(K) = A_{\varphi, i}(L, Q) / A_i(L)$ for all $Q \in \mathcal{M}$, then
`centralSymmetral K = centralSymmetral L`. -/
theorem centralSymmetral_eq_of_orliczMixedWidthIntegral_div_eq_left {n i : ℕ} (hi : i + 1 < n)
    {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (heq : ∀ Q ∈ M, orliczMixedWidthIntegral φ i K Q / widthIntegral i K =
      orliczMixedWidthIntegral φ i L Q / widthIntegral i L) :
    centralSymmetral K = centralSymmetral L :=
  centralSymmetral_eq_of_orliczMixedWidthIntegral_disj hi hφ hM hKM hLM (Or.inr heq)

/-- **Uniqueness of origin-symmetric convex bodies for $i + 1 < n$**: for any $\varphi \in \Phi$
(without assuming strict convexity) and origin-symmetric origin convex bodies $K, L \in
\mathcal{M}$, if either $A_{\varphi, i}(Q, K) = A_{\varphi, i}(Q, L)$ for all $Q \in \mathcal{M}$
or $A_{\varphi, i}(K, Q) / A_i(K) = A_{\varphi, i}(L, Q) / A_i(L)$ for all $Q \in \mathcal{M}$,
then $K = L$. -/
theorem eq_of_orliczMixedWidthIntegral_disj_of_symm {n i : ℕ} (hi : i + 1 < n)
    {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (hsymK : -K = K) (hsymL : -L = L)
    (hdisj : (∀ Q ∈ M, orliczMixedWidthIntegral φ i Q K = orliczMixedWidthIntegral φ i Q L) ∨
      (∀ Q ∈ M, orliczMixedWidthIntegral φ i K Q / widthIntegral i K =
        orliczMixedWidthIntegral φ i L Q / widthIntegral i L)) :
    K = L := by
  rw [← centralSymmetral_eq_self_of_neg_eq hsymK (hM K hKM).convex,
    ← centralSymmetral_eq_self_of_neg_eq hsymL (hM L hLM).convex]
  exact centralSymmetral_eq_of_orliczMixedWidthIntegral_disj hi hφ hM hKM hLM hdisj

/-- Disjunctive central-symmetral uniqueness theorem for arbitrary $i < n$ and strictly convex
$\varphi \in \Phi$. -/
theorem centralSymmetral_eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn {n i : ℕ}
    (hi : i < n) {φ : ℝ → ℝ} (hφ : MemPhi φ) (hφ_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (hdisj : (∀ Q ∈ M, orliczMixedWidthIntegral φ i Q K = orliczMixedWidthIntegral φ i Q L) ∨
      (∀ Q ∈ M, orliczMixedWidthIntegral φ i K Q / widthIntegral i K =
        orliczMixedWidthIntegral φ i L Q / widthIntegral i L)) :
    centralSymmetral K = centralSymmetral L := by
  obtain ⟨hKL, hLK⟩ := orlicz_diag_of_disj hi hφ hM hKM hLM hdisj
  exact (centralSymmetral_eq_iff_forall_sphere_halfWidth_eq (hM K hKM) (hM L hLM)).mpr
    (forall_sphere_halfWidth_eq_of_orlicz_diag_strict hi hφ hφ_strict (hM K hKM) (hM L hLM)
      hKL hLK)

/-- **Uniqueness of origin-symmetric convex bodies under strict convexity**: for arbitrary $i < n$,
strictly convex $\varphi \in \Phi$, and origin-symmetric origin convex bodies $K, L \in
\mathcal{M}$, if either $A_{\varphi, i}(Q, K) = A_{\varphi, i}(Q, L)$ for all $Q \in \mathcal{M}$
or $A_{\varphi, i}(K, Q) / A_i(K) = A_{\varphi, i}(L, Q) / A_i(L)$ for all $Q \in \mathcal{M}$,
then $K = L$. -/
theorem eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn_of_symm {n i : ℕ}
    (hi : i < n) {φ : ℝ → ℝ} (hφ : MemPhi φ) (hφ_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (hsymK : -K = K) (hsymL : -L = L)
    (hdisj : (∀ Q ∈ M, orliczMixedWidthIntegral φ i Q K = orliczMixedWidthIntegral φ i Q L) ∨
      (∀ Q ∈ M, orliczMixedWidthIntegral φ i K Q / widthIntegral i K =
        orliczMixedWidthIntegral φ i L Q / widthIntegral i L)) :
    K = L := by
  rw [← centralSymmetral_eq_self_of_neg_eq hsymK (hM K hKM).convex,
    ← centralSymmetral_eq_self_of_neg_eq hsymL (hM L hLM).convex]
  exact centralSymmetral_eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn
    hi hφ hφ_strict hM hKM hLM hdisj

/-! ### Sharpness Counterexamples for Uniqueness -/

private lemma isOriginConvexBody_interval_finOne {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Convex.IsOriginConvexBody {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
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

private lemma non_symmetric_intervals_finOne :
    Convex.IsOriginConvexBody {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 3} ∧
    Convex.IsOriginConvexBody {x : EuclideanSpace ℝ (Fin 1) | -3 ≤ x 0 ∧ x 0 ≤ 1} ∧
    ({x : EuclideanSpace ℝ (Fin 1) | -3 ≤ x 0 ∧ x 0 ≤ 1} =
      -{x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 3}) ∧
    ({x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 3} ≠
      {x : EuclideanSpace ℝ (Fin 1) | -3 ≤ x 0 ∧ x 0 ≤ 1}) := by
  refine ⟨isOriginConvexBody_interval_finOne (by norm_num) (by norm_num),
    isOriginConvexBody_interval_finOne (by norm_num) (by norm_num), ?_, ?_⟩
  · ext x; simp only [Set.mem_neg, Set.mem_ofPred_eq, PiLp.neg_apply]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · intro hKL
    let x₃ : EuclideanSpace ℝ (Fin 1) := (3 : ℝ) • EuclideanSpace.single 0 1
    have hxK : x₃ ∈ {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 3} := by
      change -1 ≤ x₃ 0 ∧ x₃ 0 ≤ 3; simp [x₃]; norm_num
    rw [hKL] at hxK
    have hle : x₃ 0 ≤ 1 := hxK.2
    simp [x₃] at hle

/-- **Non-origin-symmetric counterexample to body uniqueness from Orlicz mixed width integrals**:
on $\mathbb{R}^1$ ($n = 1, i = 0 < 1$), with $\mathcal{M} = \mathcal{K}^1$ and strictly convex
$\varphi(t) = t^{-1} \in \Phi$, the intervals $K = [-1, 3]$ and $L = [-3, 1]$ belong to
$\mathcal{M}$ and satisfy both $A_{\varphi, 0}(Q, K) = A_{\varphi, 0}(Q, L)$ and
$A_{\varphi, 0}(K, Q) / A_0(K) = A_{\varphi, 0}(L, Q) / A_0(L)$ for all $Q \in \mathcal{M}$, yet
$K \ne L$. -/
theorem exists_counterexample_cor_5_6_non_symmetric :
    let M : Set (Set (EuclideanSpace ℝ (Fin 1))) := {Q | Convex.IsOriginConvexBody Q}
    ∃ (φ : ℝ → ℝ) (K L : Set (EuclideanSpace ℝ (Fin 1))),
      MemPhi φ ∧ StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ ∧
      K ∈ M ∧ L ∈ M ∧
      (∀ Q ∈ M, orliczMixedWidthIntegral φ 0 Q K = orliczMixedWidthIntegral φ 0 Q L) ∧
      (∀ Q ∈ M, orliczMixedWidthIntegral φ 0 K Q / widthIntegral 0 K =
        orliczMixedWidthIntegral φ 0 L Q / widthIntegral 0 L) ∧
      K ≠ L := by
  dsimp only
  obtain ⟨hK, hL, hLK, hne⟩ := non_symmetric_intervals_finOne
  refine ⟨fun t ↦ t ^ (-1 : ℝ), _, _, memPhi_rpow_neg zero_lt_one,
    strictConvexOn_rpow_neg zero_lt_one, hK, hL, fun Q _ ↦ ?_, fun Q _ ↦ ?_, hne⟩
  · simp_rw [orliczMixedWidthIntegral_def, hLK, halfWidth_neg_set]
  · simp_rw [orliczMixedWidthIntegral_def, widthIntegral_def, hLK, halfWidth_neg_set]

private lemma non_symmetric_shifted_ball_finTwo :
    let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 / 2 : ℝ), 0]
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      v +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody (-K) ∧ K ≠ -K := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 / 2 : ℝ), 0]
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    v +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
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
  have hK : Convex.IsOriginConvexBody K := by
    rw [hK_eq] at hK_inner hK_outer ⊢
    exact Convex.isOriginConvexBody_of_closedBall_subset_of_subset_closedBall
      isClosed_closedBall (convex_closedBall v 2) (by norm_num) hK_inner hK_outer
  have hnegK : Convex.IsOriginConvexBody (-K) := by
    refine ⟨hK.isCompact.neg, hK.convex.neg, ?_⟩
    have hrL : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ⊆ -K := by
      intro x hx
      change -x ∈ K
      exact hK_inner (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    exact interior_mono hrL
      (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (by norm_num)))
  refine ⟨hK, hnegK, fun hKL ↦ ?_⟩
  change K = -K at hKL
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
    have hx₀_L : x₀ ∈ -K := hKL ▸ hx₀_K
    exact Set.mem_neg.mp hx₀_L
  rw [hK_eq, Metric.mem_closedBall, dist_eq_norm] at hnx₀_K
  have hcoord : |(-x₀ - v) 0| ≤ ‖-x₀ - v‖ :=
    Real.norm_eq_abs ((-x₀ - v) 0) ▸ PiLp.norm_apply_le (-x₀ - v) 0
  have hval : (-x₀ - v) 0 = -3 := by
    simp [x₀, v]
    norm_num
  rw [hval] at hcoord
  norm_num at hcoord
  linarith

/-- **Planar non-origin-symmetric counterexample to body uniqueness from Orlicz mixed width
integrals**: on $\mathbb{R}^2$ ($n = 2, i = 0$ with $i + 1 < n$), with strictly convex
$\varphi(t) = t^{-1} \in \Phi$, the off-center disk $K = (1/2, 0) + \overline{B}(0, 2)$ and its
reflection $L = -K$ are origin convex bodies satisfying
$A_{\varphi, 0}(Q, K) = A_{\varphi, 0}(Q, L)$ and
$A_{\varphi, 0}(K, Q) / A_0(K) = A_{\varphi, 0}(L, Q) / A_0(L)$ for every subset
$Q \subseteq \mathbb{R}^2$, yet $K \ne L$. -/
theorem exists_counterexample_cor_5_6_non_symmetric_finTwo :
    ∃ (φ : ℝ → ℝ) (K L : Set (EuclideanSpace ℝ (Fin 2))),
      MemPhi φ ∧ StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ ∧
      Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)),
        orliczMixedWidthIntegral φ 0 Q K = orliczMixedWidthIntegral φ 0 Q L) ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)),
        orliczMixedWidthIntegral φ 0 K Q / widthIntegral 0 K =
          orliczMixedWidthIntegral φ 0 L Q / widthIntegral 0 L) ∧
      K ≠ L := by
  obtain ⟨hK, hnegK, hne⟩ := non_symmetric_shifted_ball_finTwo
  refine ⟨fun t ↦ t ^ (-1 : ℝ), _, -_, memPhi_rpow_neg zero_lt_one,
    strictConvexOn_rpow_neg zero_lt_one, hK, hnegK, fun Q ↦ ?_, fun Q ↦ ?_, hne⟩
  · simp_rw [orliczMixedWidthIntegral_def, halfWidth_neg_set]
  · simp_rw [orliczMixedWidthIntegral_def, widthIntegral_def, halfWidth_neg_set]

/-- **Non-strict-convexity counterexample to uniqueness at $i = n - 1$**: on $\mathbb{R}^2$
($n = 2, i = 1 < 2$), there exist $\varphi \in \Phi$ (affine on $[1/3, 3]$) and two
origin-symmetric origin convex bodies $K, L \in \mathcal{M} = \{K, L\}$ such that both
$A_{\varphi, 1}(Q, K) = A_{\varphi, 1}(Q, L)$ and
$A_{\varphi, 1}(K, Q) / A_1(K) = A_{\varphi, 1}(L, Q) / A_1(L)$ hold for all $Q \in \mathcal{M}$,
yet $\neg \mathrm{HaveSimilarWidth}(K, L)$ and $K \ne L$. -/
theorem exists_counterexample_cor_5_6_non_strict_convex :
    ∃ (φ : ℝ → ℝ) (M : Set (Set (EuclideanSpace ℝ (Fin 2))))
      (K L : Set (EuclideanSpace ℝ (Fin 2))),
      MemPhi φ ∧
      (∀ Q ∈ M, Convex.IsOriginConvexBody Q) ∧
      -K = K ∧ -L = L ∧
      K ∈ M ∧ L ∈ M ∧
      (∀ Q ∈ M, orliczMixedWidthIntegral φ 1 Q K = orliczMixedWidthIntegral φ 1 Q L) ∧
      (∀ Q ∈ M, orliczMixedWidthIntegral φ 1 K Q / widthIntegral 1 K =
        orliczMixedWidthIntegral φ 1 L Q / widthIntegral 1 L) ∧
      ¬ HaveSimilarWidth K L ∧ K ≠ L := by
  obtain ⟨φ, hφ, hφ_aff⟩ := exists_memPhi_affineOn_Icc
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
  have hK : Convex.IsOriginConvexBody K := Convex.isOriginConvexBody_closedBall zero_lt_one
  have hS : Convex.IsOriginConvexBody S := isOriginConvexBody_box_finTwo zero_lt_one zero_lt_one
  have hsqrt2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt two_pos.le
  have hbS_bounds : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      1 ≤ halfWidth S u.1 ∧ halfWidth S u.1 ≤ √(2 : ℝ) := fun u ↦ by
    have hnorm1 : ‖u.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hnorm1
    rw [halfWidth_box_finTwo zero_lt_one zero_lt_one u.1, one_mul, one_mul]
    have hab : |u.1 0| ^ 2 + |u.1 1| ^ 2 = 1 := by simpa [sq_abs] using hnorm1
    have hsq_sum : (|u.1 0| + |u.1 1|) ^ 2 = 1 + 2 * (|u.1 0| * |u.1 1|) := by nlinarith
    have hsq_le : (|u.1 0| + |u.1 1|) ^ 2 ≤ (√(2 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt two_pos.le]; nlinarith [sq_nonneg (|u.1 0| - |u.1 1|)]
    exact ⟨by nlinarith [mul_nonneg (abs_nonneg (u.1 0)) (abs_nonneg (u.1 1)),
      abs_nonneg (u.1 0), abs_nonneg (u.1 1)], by nlinarith⟩
  have hAK : 0 < widthIntegral 1 K := widthIntegral_pos one_lt_two hK
  have hAS : 0 < widthIntegral 1 S := widthIntegral_pos one_lt_two hS
  have hintK_int := integrable_sphere_continuous ((continuous_halfWidth_sphere hK).pow (2 - 1))
  have hintS_int := integrable_sphere_continuous ((continuous_halfWidth_sphere hS).pow (2 - 1))
  have hAK_le_AS : widthIntegral 1 K ≤ widthIntegral 1 S := by
    rw [widthIntegral_def, widthIntegral_def]
    refine mul_le_mul_of_nonneg_left (integral_mono hintK_int hintS_int fun u ↦ ?_) (by positivity)
    simpa [K] using (hbS_bounds u).1
  have hAS_le_sqrt2 : widthIntegral 1 S ≤ √(2 : ℝ) * widthIntegral 1 K := by
    rw [widthIntegral_def, widthIntegral_def, mul_left_comm √(2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul]
    refine integral_mono hintS_int (hintK_int.const_mul _) fun u ↦ ?_
    simpa [K] using (hbS_bounds u).2
  let a : ℝ := widthIntegral 1 K / widthIntegral 1 S
  have ha_pos : 0 < a := div_pos hAK hAS
  have ha_le_one : a ≤ 1 := (div_le_one hAS).mpr hAK_le_AS
  have ha_ge_inv : (√(2 : ℝ))⁻¹ ≤ a := by
    rw [inv_le_iff_one_le_mul₀ hsqrt2_pos]
    dsimp only [a]
    rwa [div_mul_eq_mul_div, le_div_iff₀ hAS, one_mul, mul_comm]
  let L : Set (EuclideanSpace ℝ (Fin 2)) := a • S
  have hL_box : L = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ a} := by
    ext y; simp only [L, S, Set.mem_smul_set, Set.mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ⟨a⁻¹ • y, ?_, smul_inv_smul₀ ha_pos.ne' y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha_pos]
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ha_pos]
      exact ⟨(inv_mul_le_one₀ ha_pos).mpr hy.1, (inv_mul_le_one₀ ha_pos).mpr hy.2⟩
  have hL : Convex.IsOriginConvexBody L := hL_box ▸ isOriginConvexBody_box_finTwo ha_pos ha_pos
  have hsymK : -K = K := by ext x; simp [K]
  have hsymL : -L = L := by ext x; rw [hL_box]; simp
  have hAL_eq_AK : widthIntegral 1 L = widthIntegral 1 K := by
    dsimp only [L, a]
    rw [widthIntegral_smul hS.nonempty hS.isBounded, abs_of_pos ha_pos,
      show (2 - 1 : ℕ) = 1 by rfl, pow_one, div_mul_cancel₀ _ hAS.ne']
  let M : Set (Set (EuclideanSpace ℝ (Fin 2))) := {K, L}
  have hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q := by rintro Q (rfl | rfl) <;> assumption
  have hb_mem : ∀ Q ∈ M, ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (√(2 : ℝ))⁻¹ ≤ halfWidth Q u.1 ∧ halfWidth Q u.1 ≤ √(2 : ℝ) := by
    rintro Q (rfl | rfl) u
    · simp only [K, halfWidth_unitClosedBall_sphere]
      have hsq_gt1 : 1 ≤ √(2 : ℝ) := by nlinarith
      exact ⟨inv_le_one_of_one_le₀ hsq_gt1, hsq_gt1⟩
    · dsimp only [L]
      rw [halfWidth_smul_set hS.nonempty hS.isBounded, abs_of_pos ha_pos]
      obtain ⟨h1, h2⟩ := hbS_bounds u
      exact ⟨by nlinarith [inv_pos.mpr hsqrt2_pos], by nlinarith⟩
  have horl_eval : ∀ Q₁ ∈ M, ∀ Q₂ ∈ M,
      orliczMixedWidthIntegral φ 1 Q₁ Q₂ = widthIntegral 1 K := by
    intro Q₁ hQ₁M Q₂ hQ₂M
    have hQ₁ := hM Q₁ hQ₁M
    have hQ₂ := hM Q₂ hQ₂M
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        φ (halfWidth Q₂ u.1 / halfWidth Q₁ u.1) * halfWidth Q₁ u.1 ^ (2 - 1)) =
        fun u ↦ (5 / 4 : ℝ) * halfWidth Q₁ u.1 ^ (2 - 1) -
          (1 / 4 : ℝ) * halfWidth Q₂ u.1 ^ (2 - 1) := by
      ext u
      obtain ⟨hq1_lo, hq1_hi⟩ := hb_mem Q₁ hQ₁M u
      obtain ⟨hq2_lo, hq2_hi⟩ := hb_mem Q₂ hQ₂M u
      have hq1_pos := halfWidth_pos_of_isOriginConvexBody hQ₁ u
      have hid1 : (1 / 2 : ℝ) * √(2 : ℝ) = (√(2 : ℝ))⁻¹ := by
        field_simp [hsqrt2_pos.ne']; linarith [hsq2]
      have hid2 : 2 * (√(2 : ℝ))⁻¹ = √(2 : ℝ) := by
        field_simp [hsqrt2_pos.ne']; linarith [hsq2]
      have hrat_lo : (1 / 3 : ℝ) ≤ halfWidth Q₂ u.1 / halfWidth Q₁ u.1 :=
        (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2).trans ((le_div_iff₀ hq1_pos).mpr (by linarith))
      have hrat_hi : halfWidth Q₂ u.1 / halfWidth Q₁ u.1 ≤ 3 :=
        ((div_le_iff₀ hq1_pos).mpr (by linarith)).trans (by norm_num : (2 : ℝ) ≤ 3)
      rw [hφ_aff _ ⟨hrat_lo, hrat_hi⟩, show (2 - 1 : ℕ) = 1 by rfl, pow_one, pow_one]
      field_simp [hq1_pos.ne']
    have hint1 := integrable_sphere_continuous
      (f := fun u ↦ (5 / 4 : ℝ) * halfWidth Q₁ u.1 ^ (2 - 1))
      (continuous_const.mul ((continuous_halfWidth_sphere hQ₁).pow (2 - 1)))
    have hint2 := integrable_sphere_continuous
      (f := fun u ↦ (1 / 4 : ℝ) * halfWidth Q₂ u.1 ^ (2 - 1))
      (continuous_const.mul ((continuous_halfWidth_sphere hQ₂).pow (2 - 1)))
    have hAQ₁ : widthIntegral 1 Q₁ = widthIntegral 1 K := by
      rcases hQ₁M with rfl | rfl <;> [rfl; exact hAL_eq_AK]
    have hAQ₂ : widthIntegral 1 Q₂ = widthIntegral 1 K := by
      rcases hQ₂M with rfl | rfl <;> [rfl; exact hAL_eq_AK]
    rw [orliczMixedWidthIntegral_def, hfun, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul]
    have hlin : (2 : ℝ)⁻¹ * ((5 / 4 : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          halfWidth Q₁ u.1 ^ (2 - 1) ∂(volume : Measure _).toSphere -
        (1 / 4 : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          halfWidth Q₂ u.1 ^ (2 - 1) ∂(volume : Measure _).toSphere) =
        (5 / 4 : ℝ) * widthIntegral 1 Q₁ - (1 / 4 : ℝ) * widthIntegral 1 Q₂ := by
      rw [widthIntegral_def, widthIntegral_def]; ring
    rw [Nat.cast_ofNat, hlin, hAQ₁, hAQ₂]; ring
  have hnsim : ¬ HaveSimilarWidth K L := by
    rintro ⟨c, _, hsim⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₀, by simp [e₀]⟩
    let ud : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨(√(2 : ℝ))⁻¹ • (e₀ + e₁), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hsqrt2_pos.le]
      have hnorm : ‖e₀ + e₁‖ = √2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e₀, e₁]; norm_num
      rw [hnorm, inv_mul_cancel₀ hsqrt2_pos.ne']⟩
    have h0 := hsim u₀; have hd := hsim ud
    rw [show halfWidth K u₀.1 = 1 from halfWidth_unitClosedBall_sphere u₀, hL_box,
      halfWidth_box_finTwo ha_pos ha_pos, show |u₀.1 0| = 1 by simp [u₀, e₀],
      show |u₀.1 1| = 0 by simp [u₀, e₀]] at h0
    rw [show halfWidth K ud.1 = 1 from halfWidth_unitClosedBall_sphere ud, hL_box,
      halfWidth_box_finTwo ha_pos ha_pos,
      show |ud.1 0| = (√(2 : ℝ))⁻¹ by simp [ud, e₀, e₁, abs_of_pos (inv_pos.mpr hsqrt2_pos)],
      show |ud.1 1| = (√(2 : ℝ))⁻¹ by simp [ud, e₀, e₁, abs_of_pos (inv_pos.mpr hsqrt2_pos)]] at hd
    have hcad : (c * a) * (2 * (√(2 : ℝ))⁻¹) = 1 := by linarith
    rw [show c * a = 1 by linarith, one_mul] at hcad
    have hmul : 2 * (√(2 : ℝ))⁻¹ * √(2 : ℝ) = 1 * √(2 : ℝ) := congrArg (· * √(2 : ℝ)) hcad
    field_simp [hsqrt2_pos.ne'] at hmul
    nlinarith [hsq2]
  refine ⟨φ, M, K, L, hφ, hM, hsymK, hsymL, Or.inl rfl, Or.inr rfl,
    fun Q hQM ↦ ?_, fun Q hQM ↦ ?_, hnsim, fun hKL ↦ hnsim (hKL ▸ HaveSimilarWidth.refl K)⟩
  · rw [horl_eval Q hQM K (Or.inl rfl), horl_eval Q hQM L (Or.inr rfl)]
  · rw [horl_eval K (Or.inl rfl) Q hQM, horl_eval L (Or.inr rfl) Q hQM, hAL_eq_AK]

/-! ### Uniqueness from $L_p$-Mixed Width Integrals -/

/-- For $i < n$, $p \ge 1$, and origin convex bodies $K, L \in \mathcal{M}$, if
$A_{-p, i}(K, Q) / A_i(K) = A_{-p, i}(L, Q) / A_i(L)$ for all $Q \in \mathcal{M}$, then
`centralSymmetral K = centralSymmetral L`. -/
theorem centralSymmetral_eq_of_lpMixedWidthIntegral_div_eq_left {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 1 ≤ p)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (heq : ∀ Q ∈ M, lpMixedWidthIntegral p i K Q / widthIntegral i K =
      lpMixedWidthIntegral p i L Q / widthIntegral i L) :
    centralSymmetral K = centralSymmetral L := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine centralSymmetral_eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn
    hi (memPhi_rpow_neg hp_pos) (strictConvexOn_rpow_neg hp_pos) hM hKM hLM (Or.inr fun Q hQM ↦ ?_)
  rw [orliczMixedWidthIntegral_rpow_neg_eq_lpMixedWidthIntegral p i (hM K hKM) (hM Q hQM),
    orliczMixedWidthIntegral_rpow_neg_eq_lpMixedWidthIntegral p i (hM L hLM) (hM Q hQM)]
  exact heq Q hQM

/-- For $i < n$, $p \ge 1$, and origin convex bodies $K, L \in \mathcal{M}$, if
$A_{-p, i}(K, Q) = A_{-p, i}(L, Q)$ for all $Q \in \mathcal{M}$, then
`centralSymmetral K = centralSymmetral L`. -/
theorem centralSymmetral_eq_of_lpMixedWidthIntegral_eq_left {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 1 ≤ p)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (heq : ∀ Q ∈ M, lpMixedWidthIntegral p i K Q = lpMixedWidthIntegral p i L Q) :
    centralSymmetral K = centralSymmetral L := by
  have hK := hM K hKM
  have hL := hM L hLM
  have hm : 0 < (n - i : ℝ) := sub_real_pos_of_lt hi
  have hexp_pos : 0 < (n - i : ℝ) + p := by linarith
  have hle : ∀ {A B : Set (EuclideanSpace ℝ (Fin n))},
      Convex.IsOriginConvexBody A → Convex.IsOriginConvexBody B →
      lpMixedWidthIntegral p i A B = widthIntegral i B →
      widthIntegral i A ^ ((n - i : ℝ) + p) ≤ widthIntegral i B ^ ((n - i : ℝ) + p) := by
    intro A B hA hB hAB
    have hBB : 0 < widthIntegral i B := widthIntegral_pos hi hB
    have hge := lpMixedWidthIntegral_rpow_ge_of_orlicz hi hp hA hB
    rw [hAB] at hge
    have hmul := mul_le_mul_of_nonneg_right hge (Real.rpow_pos_of_pos hBB p).le
    rwa [mul_assoc, ← Real.rpow_add hBB, neg_add_cancel, Real.rpow_zero, mul_one,
      ← Real.rpow_add hBB] at hmul
  have hKL : lpMixedWidthIntegral p i K L = widthIntegral i L :=
    (heq L hLM).trans (lpMixedWidthIntegral_self p i hL)
  have hLK : lpMixedWidthIntegral p i L K = widthIntegral i K :=
    (heq K hKM).symm.trans (lpMixedWidthIntegral_self p i hK)
  have hA_eq : widthIntegral i K = widthIntegral i L :=
    rpow_eq_of_rpow_eq (widthIntegral_pos hi hK).le (widthIntegral_pos hi hL).le hexp_pos.ne'
      (le_antisymm (hle hK hL hKL) (hle hL hK hLK))
  exact centralSymmetral_eq_of_lpMixedWidthIntegral_div_eq_left hi hp hM hKM hLM fun Q hQM ↦ by
    rw [heq Q hQM, hA_eq]

/-- For $i < n$, $p \ge 1$, and origin convex bodies $K, L \in \mathcal{M}$, if
$A_{-p, i}(Q, K) = A_{-p, i}(Q, L)$ for all $Q \in \mathcal{M}$, then
`centralSymmetral K = centralSymmetral L`. -/
theorem centralSymmetral_eq_of_lpMixedWidthIntegral_eq_right {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 1 ≤ p)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (heq : ∀ Q ∈ M, lpMixedWidthIntegral p i Q K = lpMixedWidthIntegral p i Q L) :
    centralSymmetral K = centralSymmetral L := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine centralSymmetral_eq_of_orliczMixedWidthIntegral_disj_of_strictConvexOn
    hi (memPhi_rpow_neg hp_pos) (strictConvexOn_rpow_neg hp_pos) hM hKM hLM (Or.inl fun Q hQM ↦ ?_)
  rw [orliczMixedWidthIntegral_rpow_neg_eq_lpMixedWidthIntegral p i (hM Q hQM) (hM K hKM),
    orliczMixedWidthIntegral_rpow_neg_eq_lpMixedWidthIntegral p i (hM Q hQM) (hM L hLM)]
  exact heq Q hQM

/-- Disjunctive central-symmetral uniqueness theorem from $L_p$-mixed width integrals: for
$i < n$, $p \ge 1$, and origin convex bodies $K, L \in \mathcal{M}$, if either
$A_{-p, i}(K, Q) = A_{-p, i}(L, Q)$ for all $Q \in \mathcal{M}$ or
$A_{-p, i}(K, Q) / A_i(K) = A_{-p, i}(L, Q) / A_i(L)$ for all $Q \in \mathcal{M}$, then
`centralSymmetral K = centralSymmetral L`. -/
theorem centralSymmetral_eq_of_lpMixedWidthIntegral_disj {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 1 ≤ p)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (hdisj : (∀ Q ∈ M, lpMixedWidthIntegral p i K Q = lpMixedWidthIntegral p i L Q) ∨
      (∀ Q ∈ M, lpMixedWidthIntegral p i K Q / widthIntegral i K =
        lpMixedWidthIntegral p i L Q / widthIntegral i L)) :
    centralSymmetral K = centralSymmetral L :=
  hdisj.elim (centralSymmetral_eq_of_lpMixedWidthIntegral_eq_left hi hp hM hKM hLM)
    (centralSymmetral_eq_of_lpMixedWidthIntegral_div_eq_left hi hp hM hKM hLM)

/-- **Uniqueness of origin-symmetric convex bodies from $L_p$-mixed width integrals**: for $i < n$,
$p \ge 1$, and origin-symmetric origin convex bodies $K, L \in \mathcal{M}$, if either
$A_{-p, i}(K, Q) = A_{-p, i}(L, Q)$ for all $Q \in \mathcal{M}$ or
$A_{-p, i}(K, Q) / A_i(K) = A_{-p, i}(L, Q) / A_i(L)$ for all $Q \in \mathcal{M}$, then
$K = L$. -/
theorem eq_of_lpMixedWidthIntegral_disj_of_symm {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 1 ≤ p)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (hsymK : -K = K) (hsymL : -L = L)
    (hdisj : (∀ Q ∈ M, lpMixedWidthIntegral p i K Q = lpMixedWidthIntegral p i L Q) ∨
      (∀ Q ∈ M, lpMixedWidthIntegral p i K Q / widthIntegral i K =
        lpMixedWidthIntegral p i L Q / widthIntegral i L)) :
    K = L := by
  rw [← centralSymmetral_eq_self_of_neg_eq hsymK (hM K hKM).convex,
    ← centralSymmetral_eq_self_of_neg_eq hsymL (hM L hLM).convex]
  exact centralSymmetral_eq_of_lpMixedWidthIntegral_disj hi hp hM hKM hLM hdisj

/-- Origin-symmetric uniqueness under right-slot equality $A_{-p, i}(Q, K) = A_{-p, i}(Q, L)$ for
all $Q \in \mathcal{M}$. -/
theorem eq_of_lpMixedWidthIntegral_eq_right_of_symm {n i : ℕ} {p : ℝ}
    (hi : i < n) (hp : 1 ≤ p)
    {M : Set (Set (EuclideanSpace ℝ (Fin n)))} (hM : ∀ Q ∈ M, Convex.IsOriginConvexBody Q)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKM : K ∈ M) (hLM : L ∈ M)
    (hsymK : -K = K) (hsymL : -L = L)
    (heq : ∀ Q ∈ M, lpMixedWidthIntegral p i Q K = lpMixedWidthIntegral p i Q L) :
    K = L := by
  rw [← centralSymmetral_eq_self_of_neg_eq hsymK (hM K hKM).convex,
    ← centralSymmetral_eq_self_of_neg_eq hsymL (hM L hLM).convex]
  exact centralSymmetral_eq_of_lpMixedWidthIntegral_eq_right hi hp hM hKM hLM heq

/-- **Non-origin-symmetric counterexample to body uniqueness from $L_p$-mixed width integrals**:
on $\mathbb{R}^1$ ($n = 1, i = 0 < 1, p = 1 \ge 1$) with $\mathcal{M} = \mathcal{K}^1$, the
intervals $K = [-1, 3]$ and $L = [-3, 1]$ satisfy $A_{-1, 0}(K, Q) = A_{-1, 0}(L, Q)$,
$A_{-1, 0}(Q, K) = A_{-1, 0}(Q, L)$, and
$A_{-1, 0}(K, Q) / A_0(K) = A_{-1, 0}(L, Q) / A_0(L)$ for all $Q \in \mathcal{M}$, yet
$K \ne L$. -/
theorem exists_counterexample_cor_5_7_non_symmetric :
    let M : Set (Set (EuclideanSpace ℝ (Fin 1))) := {Q | Convex.IsOriginConvexBody Q}
    ∃ K L : Set (EuclideanSpace ℝ (Fin 1)),
      K ∈ M ∧ L ∈ M ∧
      (∀ Q ∈ M, lpMixedWidthIntegral 1 0 K Q = lpMixedWidthIntegral 1 0 L Q) ∧
      (∀ Q ∈ M, lpMixedWidthIntegral 1 0 Q K = lpMixedWidthIntegral 1 0 Q L) ∧
      (∀ Q ∈ M, lpMixedWidthIntegral 1 0 K Q / widthIntegral 0 K =
        lpMixedWidthIntegral 1 0 L Q / widthIntegral 0 L) ∧
      K ≠ L := by
  dsimp only
  obtain ⟨hK, hL, hLK, hne⟩ := non_symmetric_intervals_finOne
  refine ⟨_, _, hK, hL, fun Q _ ↦ ?_, fun Q _ ↦ ?_, fun Q _ ↦ ?_, hne⟩
  · simp_rw [lpMixedWidthIntegral_def, hLK, halfWidth_neg_set]
  · simp_rw [lpMixedWidthIntegral_def, hLK, halfWidth_neg_set]
  · simp_rw [lpMixedWidthIntegral_def, widthIntegral_def, hLK, halfWidth_neg_set]

/-- **Planar non-origin-symmetric counterexample to body uniqueness from $L_p$-mixed width
integrals**: on $\mathbb{R}^2$ ($n = 2, i = 0, p = 1$), the off-center disk
$K = (1/2, 0) + \overline{B}(0, 2)$ and its reflection $L = -K$ are origin convex bodies
satisfying $A_{-1, 0}(Q, K) = A_{-1, 0}(Q, L)$, $A_{-1, 0}(K, Q) = A_{-1, 0}(L, Q)$, and
$A_{-1, 0}(K, Q) / A_0(K) = A_{-1, 0}(L, Q) / A_0(L)$ for every subset
$Q \subseteq \mathbb{R}^2$, yet $K \ne L$. -/
theorem exists_counterexample_cor_5_7_non_symmetric_finTwo :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 2)),
      Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)),
        lpMixedWidthIntegral 1 0 Q K = lpMixedWidthIntegral 1 0 Q L) ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)),
        lpMixedWidthIntegral 1 0 K Q = lpMixedWidthIntegral 1 0 L Q) ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)),
        lpMixedWidthIntegral 1 0 K Q / widthIntegral 0 K =
          lpMixedWidthIntegral 1 0 L Q / widthIntegral 0 L) ∧
      K ≠ L := by
  obtain ⟨hK, hnegK, hne⟩ := non_symmetric_shifted_ball_finTwo
  refine ⟨_, -_, hK, hnegK, fun Q ↦ ?_, fun Q ↦ ?_, fun Q ↦ ?_, hne⟩
  · simp_rw [lpMixedWidthIntegral_def, halfWidth_neg_set]
  · simp_rw [lpMixedWidthIntegral_def, halfWidth_neg_set]
  · simp_rw [lpMixedWidthIntegral_def, widthIntegral_def, halfWidth_neg_set]

end Papers.arxiv_2103_09751
