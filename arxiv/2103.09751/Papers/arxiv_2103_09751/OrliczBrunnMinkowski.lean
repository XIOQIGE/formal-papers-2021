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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Orlicz Width Brunn–Minkowski Inequality and Variational Consequences

This module formalizes Section 6 and eq. (1.10) of *Orlicz version of the mixed width integrals*
(`arXiv:2103.09751v1`), together with planar non-vacuity and strict-inequality benchmarks, under
standard Lean axioms. It establishes the additive decomposition of binary Orlicz width integrals,
the general $\Phi_2$ Orlicz width Brunn–Minkowski inequality and its strict-convexity equality
characterization, the $L_p$-harmonic Brunn–Minkowski width corollaries (including $i = 0$), and the
first-order variational derivation of the Orlicz width Minkowski inequality.

## Main declarations

- `profileWidthIntegral_orliczWidthAddProfile_eq_add`,
  `widthIntegral_eq_add_orliczMixedWidthIntegral_of_realizes`.
- `orliczWidthBrunnMinkowski_le_one`, `orliczWidthBrunnMinkowski_eq_one_iff`,
  `orliczWidthBrunnMinkowski_realizes_le_one`, `orliczWidthBrunnMinkowski_realizes_eq_one_iff`.
- `orliczWidthProfile_rpow_neg_sum_eq_lpWidthProfile`,
  `orlicz_corollary_lpWidthBrunnMinkowski_ge`, `orlicz_corollary_lpWidthBrunnMinkowski_eq_iff`,
  `lpWidthBrunnMinkowski_zero_ge`, `lpWidthBrunnMinkowski_zero_eq_iff`,
  `widthIntegral_lpWidth_zero_ge_of_realizes`, `widthIntegral_lpWidth_zero_eq_iff_of_realizes`.
- `orliczMixedWidthIntegral_ge_via_brunnMinkowski`,
  `orliczMixedWidthIntegral_ge_of_brunnMinkowski`,
  `orliczMixedWidthIntegral_eq_iff_of_brunnMinkowski`.
- `memPhi_convexComb`, `strictConvexOn_convexComb_Ioi`,
  `nonvacuous_strict_orlicz_width_inequalities_finTwo`.

## Source correspondence

- Section 6, Lemma 6.1, eqs. (6.1)–(6.2) (lines 735–749):
  `profileWidthIntegral_orliczWidthAddProfile_eq_add`,
  `widthIntegral_eq_add_orliczMixedWidthIntegral_of_realizes`.
- Section 1, eq. (1.10) (lines 160–169) & Section 6, Theorem 6.2, eq. (6.3) (lines 751–772):
  `orliczWidthBrunnMinkowski_le_one`, `orliczWidthBrunnMinkowski_eq_one_iff`,
  `orliczWidthBrunnMinkowski_realizes_le_one`, `orliczWidthBrunnMinkowski_realizes_eq_one_iff`.
- Section 6, Corollary 6.3, eq. (6.4) & $i = 0$ (lines 774–788):
  `orlicz_corollary_lpWidthBrunnMinkowski_ge`, `orlicz_corollary_lpWidthBrunnMinkowski_eq_iff`,
  `lpWidthBrunnMinkowski_zero_ge`, `lpWidthBrunnMinkowski_zero_eq_iff`,
  `widthIntegral_lpWidth_zero_ge_of_realizes`, `widthIntegral_lpWidth_zero_eq_iff_of_realizes`.
- Section 6, Corollary 6.4, eqs. (6.5)–(6.6) (lines 790–827):
  `orliczMixedWidthIntegral_ge_via_brunnMinkowski`,
  `orliczMixedWidthIntegral_ge_of_brunnMinkowski`,
  `orliczMixedWidthIntegral_eq_iff_of_brunnMinkowski`.

## Formalization Notes

- **Section 6, Lemma 6.1 & Theorem 6.2 convex-body realization (lines 735–772)**: As shown in
  `not_exists_isOriginConvexBody_orliczWidthPerturb_finTwo` and
  `not_exists_isOriginConvexBody_lpWidth_finTwo`, the spherical profile $b(K +_\phi L, u)$ need not
  be the half-width of an origin convex body in $\mathbb{R}^n$. Both profile-level theorems (valid
  unconditionally for all origin convex bodies $K, L$) and realizing-convex-body corollaries are
  provided.
- **Section 6, Theorem 6.2 proof scope (lines 759–768)**: While Theorem 6.2 is stated for arbitrary
  $\varphi \in \Phi_2$, the proof in lines 760–768 writes
  $\varphi(x_1, x_2) = \varphi_1(x_1) + \varphi_2(x_2)$ via Lemma 6.1. Here Theorem 6.2 and its
  strict-convexity equality characterization are proved for all bivariate $\varphi \in \Phi_2$
  (`MemPhiMulti φ`) via multivariable positive-orthant Jensen's inequality.
- **Section 6, Corollary 6.4 limit sign and equality step (lines 809–823)**: For $\varepsilon > 0$,
  $b(K_\varepsilon, u) < b(K, u)$ implies $t = A_i(K) / A_i(K_\varepsilon) > 1$ approaches $1^+$
  rather than $1^-$; both numerator $1 - t < 0$ and prefactor $(\varphi_1)'_r(1) / (n - i) < 0$ are
  negative, so their product is positive and converges to $1$. Moreover, passing to $\varepsilon \to
  0^+$ preserves weak inequalities (`orliczMixedWidthIntegral_ge_via_brunnMinkowski`), whereas
  strict equality in eq. (6.5) is characterized via strict Jensen's inequality on the width
  probability measure (`orliczMixedWidthIntegral_eq_iff_of_brunnMinkowski`).
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2103_09751

/-! ### Private Spherical Profile Probability Measure Helpers -/

private lemma profileWidthIntegral_pos_of_pos {n i : ℕ} (hi : i < n)
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq_cont : Continuous q) (hq_pos : ∀ u, 0 < q u) :
    0 < profileWidthIntegral i q := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  rw [profileWidthIntegral_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (sphere_integral_pos_of_continuous_pos hn (hq_cont.pow _) fun u ↦ pow_pos (hq_pos u) _)

private lemma profileWidthIntegral_mul_const {n i : ℕ} (c : ℝ)
    {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hfg : ∀ u, f u = c * g u) :
    profileWidthIntegral i f = c ^ (n - i) * profileWidthIntegral i g := by
  rw [profileWidthIntegral_def, profileWidthIntegral_def]
  have hfun : (fun u ↦ f u ^ (n - i)) = fun u ↦ c ^ (n - i) * g u ^ (n - i) := by
    ext u; rw [hfg u, mul_pow]
  rw [hfun, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]

private def profileProbDensity {n : ℕ} (i : ℕ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ≥0∞ :=
  ENNReal.ofReal (q u ^ (n - i) / (n * profileWidthIntegral i q))

private lemma measurable_profileProbDensity {n i : ℕ}
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hq_cont : Continuous q) :
    Measurable (profileProbDensity i q) :=
  (((hq_cont.pow (n - i)).div_const _).measurable).ennreal_ofReal

private def profileProbMeasure {n : ℕ} (i : ℕ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity (profileProbDensity i q)

private lemma isProbabilityMeasure_profileProbMeasure {n i : ℕ} (hi : i < n)
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq_cont : Continuous q) (hq_pos : ∀ u, 0 < q u) :
    IsProbabilityMeasure (profileProbMeasure i q) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hAq : 0 < profileWidthIntegral i q := profileWidthIntegral_pos_of_pos hi hq_cont hq_pos
  have hcont : Continuous (fun u ↦ q u ^ (n - i) / (n * profileWidthIntegral i q)) :=
    (hq_cont.pow (n - i)).div_const _
  have hnn : ∀ u, 0 ≤ q u ^ (n - i) / (n * profileWidthIntegral i q) :=
    fun u ↦ div_nonneg (pow_nonneg (hq_pos u).le _) (by positivity)
  constructor
  rw [profileProbMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ u, ENNReal.ofReal (q u ^ (n - i) / (n * profileWidthIntegral i q))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sphere_continuous hcont) (ae_of_all _ hnn)]
  have heval : ∫ u, q u ^ (n - i) / (n * profileWidthIntegral i q)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 1 := by
    simp only [div_eq_mul_inv]; rw [integral_mul_const, show (∫ u, q u ^ (n - i)
      ∂(volume : Measure _).toSphere) = n * profileWidthIntegral i q from by
        rw [profileWidthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul],
      mul_inv_cancel₀ (mul_pos hn hAq).ne']
  rw [heval, ENNReal.ofReal_one]

private lemma integral_profileProbMeasure {n i : ℕ} (hi : i < n)
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq_cont : Continuous q) (hq_pos : ∀ u, 0 < q u)
    (F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u, F u ∂profileProbMeasure i q = (n * profileWidthIntegral i q)⁻¹ *
      ∫ u, F u * q u ^ (n - i) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hAq : 0 < profileWidthIntegral i q := profileWidthIntegral_pos_of_pos hi hq_cont hq_pos
  rw [profileProbMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_profileProbDensity hq_cont) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun u ↦ (profileProbDensity i q u).toReal • F u) =
      fun u ↦ (n * profileWidthIntegral i q)⁻¹ * (F u * q u ^ (n - i)) := by
    ext u
    rw [profileProbDensity, ENNReal.toReal_ofReal
      (div_nonneg (pow_nonneg (hq_pos u).le _) (by positivity)), smul_eq_mul]; ring
  rw [heq, integral_const_mul]

private lemma ae_profileProbMeasure_iff_ae_toSphere {n i : ℕ} (hi : i < n)
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq_cont : Continuous q) (hq_pos : ∀ u, 0 < q u)
    {P : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → Prop} :
    (∀ᵐ u ∂profileProbMeasure i q, P u) ↔
      (∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere, P u) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hAq : 0 < profileWidthIntegral i q := profileWidthIntegral_pos_of_pos hi hq_cont hq_pos
  rw [profileProbMeasure, ae_withDensity_iff (measurable_profileProbDensity hq_cont)]
  refine ⟨fun h ↦ h.mono fun u hu ↦ hu ?_, fun h ↦ h.mono fun _ hu _ ↦ hu⟩
  rw [profileProbDensity, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (pow_pos (hq_pos u) _) (by positivity)

private lemma integral_div_profile_le_rpow {n i : ℕ} (hi : i < n)
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq_cont : Continuous q) (hq_pos : ∀ u, 0 < q u)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : Convex.IsOriginConvexBody M) :
    0 < ∫ u, (halfWidth M u.1 / q u) ∂profileProbMeasure i q ∧
      ∫ u, (halfWidth M u.1 / q u) ∂profileProbMeasure i q ≤
        (widthIntegral i M / profileWidthIntegral i q) ^ (1 / (n - i : ℝ)) := by
  let ν := profileProbMeasure i q
  have : IsProbabilityMeasure ν := isProbabilityMeasure_profileProbMeasure hi hq_cont hq_pos
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hni : 0 < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hAq : 0 < profileWidthIntegral i q := profileWidthIntegral_pos_of_pos hi hq_cont hq_pos
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ halfWidth M u.1 / q u
  have hg_cont : Continuous g := (continuous_halfWidth_sphere hM).div hq_cont fun u ↦ (hq_pos u).ne'
  have hg_pos : ∀ u, 0 < g u :=
    fun u ↦ div_pos (halfWidth_pos_of_isOriginConvexBody hM u) (hq_pos u)
  have hg_int : Integrable g ν :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pos : 0 < ∫ u, g u ∂ν :=
    integral_mem_of_convex (convex_Ioi 0) hg_int (ae_of_all _ hg_pos)
  have hpow_int : Integrable (fun u ↦ g u ^ (n - i)) ν :=
    (hg_cont.pow (n - i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjens := jensen_inequality (convex_Ici 0) hg_int
    (ae_of_all _ fun u ↦ (hg_pos u).le) (convexOn_pow (n - i)) hpow_int
  have hpow_eval : ∫ u, g u ^ (n - i) ∂ν = widthIntegral i M / profileWidthIntegral i q := by
    rw [integral_profileProbMeasure hi hq_cont hq_pos,
      show (fun u ↦ g u ^ (n - i) * q u ^ (n - i)) = fun u ↦ halfWidth M u.1 ^ (n - i) from
        funext fun u ↦ by
          dsimp only [g]; rw [div_pow, div_mul_cancel₀ _ (pow_pos (hq_pos u) _).ne'],
      show (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth M u.1 ^ (n - i)
        ∂(volume : Measure _).toSphere) = n * widthIntegral i M from by
          rw [widthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]]
    field_simp [hn.ne', hAq.ne']
  rw [hpow_eval] at hjens
  have hrpow := Real.rpow_le_rpow (pow_nonneg hint_pos.le _) hjens (div_pos zero_lt_one hni).le
  rw [← Real.rpow_natCast (∫ u, g u ∂ν) (n - i), ← Real.rpow_mul hint_pos.le,
    mul_one_div_cancel hni.ne', Real.rpow_one, Nat.cast_sub hi.le] at hrpow
  exact ⟨hint_pos, hrpow⟩

/-! ### Additive Decomposition of Binary Orlicz Width Integrals -/

/-- Spherical profile decomposition of the $i$-th width integral of the binary Orlicz width
addition profile `orliczWidthAddProfile φ₁ φ₂ K L` for $i < n$, $\varphi_1, \varphi_2 \in \Phi$,
and origin convex bodies $K, L \subseteq \mathbb{R}^n$. -/
theorem profileWidthIntegral_orliczWidthAddProfile_eq_add {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    let q := orliczWidthAddProfile φ₁ φ₂ K L
    profileWidthIntegral i q =
      (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ₁ (halfWidth K u.1 / q u) * q u ^ (n - i)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere +
      (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ₂ (halfWidth L u.1 / q u) * q u ^ (n - i)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  dsimp only
  let q := orliczWidthAddProfile φ₁ φ₂ K L
  have h11 : 0 < (1 : ℝ) + 1 := add_pos zero_lt_one zero_lt_one
  have hq_eq : q = orliczWidthLinearProfile φ₁ φ₂ 1 1 K L :=
    funext fun u ↦ orliczWidthAddProfile_def φ₁ φ₂ K L u
  have hq_pos : ∀ u, 0 < q u := fun u ↦
    hq_eq ▸ orliczWidthLinearProfile_pos hφ₁ hφ₂ zero_le_one zero_le_one h11 hK hL u
  have hq_cont : Continuous q :=
    hq_eq ▸ continuous_orliczWidthLinearProfile hφ₁ hφ₂ zero_le_one zero_le_one h11 hK hL
  let ν := profileProbMeasure i q
  have : IsProbabilityMeasure ν := isProbabilityMeasure_profileProbMeasure hi hq_cont hq_pos
  have hAq : 0 < profileWidthIntegral i q := profileWidthIntegral_pos_of_pos hi hq_cont hq_pos
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hf1_cont : Continuous (fun u ↦ φ₁ (halfWidth K u.1 / q u)) :=
    hφ₁.continuousOn.comp_continuous ((continuous_halfWidth_sphere hK).div hq_cont
      fun u ↦ (hq_pos u).ne') fun u ↦ div_pos (halfWidth_pos_of_isOriginConvexBody hK u) (hq_pos u)
  have hf2_cont : Continuous (fun u ↦ φ₂ (halfWidth L u.1 / q u)) :=
    hφ₂.continuousOn.comp_continuous ((continuous_halfWidth_sphere hL).div hq_cont
      fun u ↦ (hq_pos u).ne') fun u ↦ div_pos (halfWidth_pos_of_isOriginConvexBody hL u) (hq_pos u)
  have hsum_one : ∀ u, φ₁ (halfWidth K u.1 / q u) + φ₂ (halfWidth L u.1 / q u) = 1 := fun u ↦ by
    simpa [one_mul, ← hq_eq] using linearComb_apply_div_orliczWidthLinearProfile_eq_one hφ₁ hφ₂
      zero_le_one zero_le_one h11 hK hL u
  have hint_prob : ∫ u, (φ₁ (halfWidth K u.1 / q u) + φ₂ (halfWidth L u.1 / q u)) ∂ν = 1 := by
    simp_rw [hsum_one]; rw [integral_const, probReal_univ, one_smul]
  rw [integral_add (hf1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_profileProbMeasure hi hq_cont hq_pos,
    integral_profileProbMeasure hi hq_cont hq_pos] at hint_prob
  have hmul := congrArg (· * profileWidthIntegral i q) hint_prob
  rw [one_mul, add_mul] at hmul
  exact hmul.symm.trans (by dsimp only [q] at hAq ⊢; field_simp [hn.ne', hAq.ne'])

/-- Realizing-convex-body decomposition of $A_i(Q)$ into Orlicz mixed width integrals: if $Q$ is
an origin convex body whose half-width on $S^{n-1}$ equals `orliczWidthAddProfile φ₁ φ₂ K L`, then
$A_i(Q) = A_{\varphi_1, i}(Q, K) + A_{\varphi_2, i}(Q, L)$. -/
theorem widthIntegral_eq_add_orliczMixedWidthIntegral_of_realizes {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQw : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 = orliczWidthAddProfile φ₁ φ₂ K L u) :
    widthIntegral i Q =
      orliczMixedWidthIntegral φ₁ i Q K + orliczMixedWidthIntegral φ₂ i Q L := by
  have hKL : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j) := Fin.forall_fin_two.mpr ⟨hK, hL⟩
  have hΦ := memPhiMulti_linearComb hφ₁ hφ₂ zero_le_one zero_le_one
    (add_pos zero_lt_one zero_lt_one)
  have hprof : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth Q u.1) =
      orliczWidthAddProfile φ₁ φ₂ K L := funext fun u ↦ by
        rw [orliczWidthAddProfile_def, orliczWidthLinearProfile_def]
        exact ((apply_div_eq_one_iff_orliczWidthProfile_eq hΦ hKL u
          (halfWidth_pos_of_isOriginConvexBody hQ u)).mp
          (by rw [hQw u, orliczWidthAddProfile_def, orliczWidthLinearProfile_def]
              exact apply_div_orliczWidthProfile_eq_one hΦ hKL u)).symm
  rw [widthIntegral_eq_profileWidthIntegral, hprof,
    profileWidthIntegral_orliczWidthAddProfile_eq_add hi hφ₁ hφ₂ hK hL,
    orliczMixedWidthIntegral_def, orliczMixedWidthIntegral_def]
  simp_rw [hQw]

/-! ### General Orlicz Width Brunn–Minkowski Inequality ($\Phi_2$) -/

private lemma orliczWidthProfile_pair_bounds {n : ℕ} {φ : (Fin 2 → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ j : Fin 2,
        (![halfWidth K u.1 / orliczWidthProfile φ ![K, L] u,
           halfWidth L u.1 / orliczWidthProfile φ ![K, L] u]) j ∈ Icc r R := by
  have hKL : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j) := Fin.forall_fin_two.mpr ⟨hK, hL⟩
  let q := orliczWidthProfile φ ![K, L]
  have hq_cont : Continuous q := continuous_orliczWidthProfile hφ hKL
  have hq_pos : ∀ u, 0 < q u := orliczWidthProfile_pos hφ hKL
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := nonempty_sphere_of_pos hn
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let g₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ halfWidth K u.1 / q u
  let g₁ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ halfWidth L u.1 / q u
  have hg₀_cont : Continuous g₀ :=
    (continuous_halfWidth_sphere hK).div hq_cont fun u ↦ (hq_pos u).ne'
  have hg₁_cont : Continuous g₁ :=
    (continuous_halfWidth_sphere hL).div hq_cont fun u ↦ (hq_pos u).ne'
  obtain ⟨umin₀, _, hmin₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg₀_cont.continuousOn
  obtain ⟨umax₀, _, hmax₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg₀_cont.continuousOn
  obtain ⟨umin₁, _, hmin₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg₁_cont.continuousOn
  obtain ⟨umax₁, _, hmax₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg₁_cont.continuousOn
  refine ⟨min (g₀ umin₀) (g₁ umin₁), max (g₀ umax₀) (g₁ umax₁),
    lt_min (div_pos (halfWidth_pos_of_isOriginConvexBody hK umin₀) (hq_pos umin₀))
      (div_pos (halfWidth_pos_of_isOriginConvexBody hL umin₁) (hq_pos umin₁)),
    (min_le_left _ _).trans ((hmin₀ (mem_univ umax₀)).trans (le_max_left _ _)), fun u j ↦ ?_⟩
  fin_cases j
  · exact ⟨(min_le_left _ _).trans (hmin₀ (mem_univ u)),
      (hmax₀ (mem_univ u)).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (hmin₁ (mem_univ u)),
      (hmax₁ (mem_univ u)).trans (le_max_right _ _)⟩

private lemma orliczWidthBrunnMinkowski_jensen_step {n i : ℕ} (hi : i < n)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    let q := orliczWidthProfile φ ![K, L]
    let ν := profileProbMeasure i q
    let G : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → (Fin 2 → ℝ) :=
      fun u ↦ ![halfWidth K u.1 / q u, halfWidth L u.1 / q u]
    φ ![(widthIntegral i K / profileWidthIntegral i q) ^ (1 / (n - i : ℝ)),
        (widthIntegral i L / profileWidthIntegral i q) ^ (1 / (n - i : ℝ))] ≤
      φ (∫ u, G u ∂ν) ∧
      φ (∫ u, G u ∂ν) ≤ 1 ∧
      ∫ u, φ (G u) ∂ν = 1 := by
  dsimp only
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hKL : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j) := Fin.forall_fin_two.mpr ⟨hK, hL⟩
  let q := orliczWidthProfile φ ![K, L]
  have hq_cont : Continuous q := continuous_orliczWidthProfile hφ hKL
  have hq_pos : ∀ u, 0 < q u := orliczWidthProfile_pos hφ hKL
  let ν := profileProbMeasure i q
  have : IsProbabilityMeasure ν := isProbabilityMeasure_profileProbMeasure hi hq_cont hq_pos
  let G : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → (Fin 2 → ℝ) :=
    fun u ↦ ![halfWidth K u.1 / q u, halfWidth L u.1 / q u]
  have hG_cont : Continuous G := continuous_pi <| Fin.forall_fin_two.mpr
    ⟨(continuous_halfWidth_sphere hK).div hq_cont fun u ↦ (hq_pos u).ne',
     (continuous_halfWidth_sphere hL).div hq_cont fun u ↦ (hq_pos u).ne'⟩
  have hG_int : Integrable G ν :=
    hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨r, R, hr, _, hG_box⟩ := orliczWidthProfile_pair_bounds hφ hn hK hL
  have hφG_one : ∀ u, φ (G u) = 1 := fun u ↦ by
    rw [show G u = fun j : Fin 2 ↦ halfWidth (![K, L] j) u.1 / q u from by
      ext j; fin_cases j <;> rfl]
    exact apply_div_orliczWidthProfile_eq_one hφ hKL u
  have hφ_int : Integrable (fun u ↦ φ (G u)) ν := by simp_rw [hφG_one]; exact integrable_const 1
  have hφ_eval : ∫ u, φ (G u) ∂ν = 1 := by
    simp_rw [hφG_one]; rw [integral_const, probReal_univ, one_smul]
  have hjens := jensen_orthant_inequality hr hG_int (ae_of_all _ hG_box) hφ.convexOn hφ_int
  have ⟨hcK_pos, hcK_le⟩ := integral_div_profile_le_rpow hi hq_cont hq_pos hK
  have ⟨hcL_pos, hcL_le⟩ := integral_div_profile_le_rpow hi hq_cont hq_pos hL
  have hcoord0 : (∫ u, G u ∂ν) 0 = ∫ u, (halfWidth K u.1 / q u) ∂ν :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).integral_comp_comm hG_int).symm
  have hcoord1 : (∫ u, G u ∂ν) 1 = ∫ u, (halfWidth L u.1 / q u) ∂ν :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).integral_comp_comm hG_int).symm
  have hc_pos : ∀ j : Fin 2, 0 < (∫ u, G u ∂ν) j := fun j ↦ by
    fin_cases j <;> [simpa [hcoord0] using hcK_pos; simpa [hcoord1] using hcL_pos]
  have hc_le : ∀ j : Fin 2, (∫ u, G u ∂ν) j ≤
      (![(widthIntegral i K / profileWidthIntegral i q) ^ (1 / (n - i : ℝ)),
         (widthIntegral i L / profileWidthIntegral i q) ^ (1 / (n - i : ℝ))]) j := fun j ↦ by
    fin_cases j <;> [simpa [hcoord0] using hcK_le; simpa [hcoord1] using hcL_le]
  exact ⟨hφ.antitone_of_le hc_pos hc_le, by rwa [hφ_eval] at hjens, hφ_eval⟩

/-- **Orlicz width Brunn–Minkowski inequality (spherical profile form)**: for $i < n$, any
bivariate Orlicz function $\varphi \in \Phi_2$ (`MemPhiMulti φ`), and origin convex bodies
$K, L \subseteq \mathbb{R}^n$, with $q = \mathrm{orliczWidthProfile}\,\varphi\,[K, L]$,
$\varphi\left(\left(\frac{A_i(K)}{A_i(q)}\right)^{1/(n-i)},
\left(\frac{A_i(L)}{A_i(q)}\right)^{1/(n-i)}\right) \le 1$. -/
theorem orliczWidthBrunnMinkowski_le_one {n i : ℕ} (hi : i < n)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    φ ![(widthIntegral i K / profileWidthIntegral i (orliczWidthProfile φ ![K, L])) ^
          (1 / (n - i : ℝ)),
        (widthIntegral i L / profileWidthIntegral i (orliczWidthProfile φ ![K, L])) ^
          (1 / (n - i : ℝ))] ≤ 1 := by
  obtain ⟨h1, h2, _⟩ := orliczWidthBrunnMinkowski_jensen_step hi hφ hK hL
  exact h1.trans h2

/-- **Equality characterization in the Orlicz width Brunn–Minkowski inequality (spherical profile
form)**: for $i < n$, $\varphi \in \Phi_2$ strictly convex on $(0, \infty)^2$, and origin convex
bodies $K, L \subseteq \mathbb{R}^n$, equality holds in `orliczWidthBrunnMinkowski_le_one` if and
only if $K$ and $L$ have similar width. -/
theorem orliczWidthBrunnMinkowski_eq_one_iff {n i : ℕ} (hi : i < n)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    (hφ_strict : StrictConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    (φ ![(widthIntegral i K / profileWidthIntegral i (orliczWidthProfile φ ![K, L])) ^
            (1 / (n - i : ℝ)),
          (widthIntegral i L / profileWidthIntegral i (orliczWidthProfile φ ![K, L])) ^
            (1 / (n - i : ℝ))] = 1) ↔
      HaveSimilarWidth K L := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hni : 0 < (n - i : ℝ) := by
    rw [← Nat.cast_sub hi.le]; exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hKL : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j) := Fin.forall_fin_two.mpr ⟨hK, hL⟩
  let q := orliczWidthProfile φ ![K, L]
  have hq_cont : Continuous q := continuous_orliczWidthProfile hφ hKL
  have hq_pos : ∀ u, 0 < q u := orliczWidthProfile_pos hφ hKL
  refine ⟨fun heq ↦ ?_, fun hsim ↦ ?_⟩
  · let ν := profileProbMeasure i q
    have : IsProbabilityMeasure ν := isProbabilityMeasure_profileProbMeasure hi hq_cont hq_pos
    let G : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → (Fin 2 → ℝ) :=
      fun u ↦ ![halfWidth K u.1 / q u, halfWidth L u.1 / q u]
    have hG_cont : Continuous G := continuous_pi <| Fin.forall_fin_two.mpr
      ⟨(continuous_halfWidth_sphere hK).div hq_cont fun u ↦ (hq_pos u).ne',
       (continuous_halfWidth_sphere hL).div hq_cont fun u ↦ (hq_pos u).ne'⟩
    have hG_int : Integrable G ν :=
      hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨r, R, hr, _, hG_box⟩ := orliczWidthProfile_pair_bounds hφ hn hK hL
    have hφG_one : ∀ u, φ (G u) = 1 := fun u ↦ by
      rw [show G u = fun j : Fin 2 ↦ halfWidth (![K, L] j) u.1 / q u from by
        ext j; fin_cases j <;> rfl]
      exact apply_div_orliczWidthProfile_eq_one hφ hKL u
    have hφ_int : Integrable (fun u ↦ φ (G u)) ν := by simp_rw [hφG_one]; exact integrable_const 1
    obtain ⟨hanti, hjens, hφ_eval⟩ := orliczWidthBrunnMinkowski_jensen_step hi hφ hK hL
    obtain ⟨d, hd_ae⟩ :=
      (jensen_orthant_eq_iff_ae_const hr hG_int (ae_of_all _ hG_box) hφ_strict hφ_int).mp
        (by linarith)
    have hd_sph := (ae_profileProbMeasure_iff_ae_toSphere hi hq_cont hq_pos).mp hd_ae
    have hd0 : ∀ u, halfWidth K u.1 / q u = d 0 :=
      eq_of_ae_toSphere_eq ((continuous_apply 0).comp hG_cont) continuous_const
        (hd_sph.mono fun _ hu ↦ congrFun hu 0)
    have hd1 : ∀ u, halfWidth L u.1 / q u = d 1 :=
      eq_of_ae_toSphere_eq ((continuous_apply 1).comp hG_cont) continuous_const
        (hd_sph.mono fun _ hu ↦ congrFun hu 1)
    obtain ⟨u₀⟩ := nonempty_sphere_of_pos hn
    have hd0_pos : 0 < d 0 :=
      hd0 u₀ ▸ div_pos (halfWidth_pos_of_isOriginConvexBody hK u₀) (hq_pos u₀)
    have hd1_pos : 0 < d 1 :=
      hd1 u₀ ▸ div_pos (halfWidth_pos_of_isOriginConvexBody hL u₀) (hq_pos u₀)
    rw [haveSimilarWidth_iff]
    refine ⟨d 0 / d 1, div_pos hd0_pos hd1_pos, fun u ↦ ?_⟩
    rw [(div_eq_iff (hq_pos u).ne').mp (hd0 u), (div_eq_iff (hq_pos u).ne').mp (hd1 u)]
    field_simp [hd1_pos.ne']
  · rw [haveSimilarWidth_iff] at hsim
    obtain ⟨c, hc, hsim⟩ := hsim
    have hc1_pos : ∀ j : Fin 2, 0 < (![c, 1]) j := Fin.forall_fin_two.mpr ⟨hc, zero_lt_one⟩
    let r₀ : ℝ := orliczRayRoot φ ![c, 1]
    have hr₀_pos : 0 < r₀ := hφ.orliczRayRoot_pos hc1_pos
    have hq_sim : ∀ u, q u = r₀ * halfWidth L u.1 := fun u ↦ by
      have hLu := halfWidth_pos_of_isOriginConvexBody hL u
      dsimp only [q]
      rw [orliczWidthProfile_def, orliczWidthExt_def,
        show (fun j : Fin 2 ↦ halfWidth (![K, L] j) u.1) = halfWidth L u.1 • ![c, 1] from by
          ext j; fin_cases j <;> simp [hsim u, mul_comm],
        hφ.orliczRayRoot_smul_pos hc1_pos hLu, mul_comm]
    have hAL_pos : 0 < widthIntegral i L := widthIntegral_pos hi hL
    have hAK_sim : widthIntegral i K = c ^ (n - i) * widthIntegral i L := by
      rw [widthIntegral_eq_profileWidthIntegral, widthIntegral_eq_profileWidthIntegral]
      exact profileWidthIntegral_mul_const c hsim
    have hAq_sim : profileWidthIntegral i q = r₀ ^ (n - i) * widthIntegral i L := by
      rw [widthIntegral_eq_profileWidthIntegral]; exact profileWidthIntegral_mul_const r₀ hq_sim
    have hquotK : (widthIntegral i K / profileWidthIntegral i q) ^ (1 / (n - i : ℝ)) = c / r₀ := by
      rw [hAK_sim, hAq_sim, mul_div_mul_right _ _ hAL_pos.ne', ← div_pow,
        ← Real.rpow_natCast (c / r₀) (n - i), ← Real.rpow_mul (div_pos hc hr₀_pos).le,
        Nat.cast_sub hi.le, mul_one_div_cancel hni.ne', Real.rpow_one]
    have hquotL : (widthIntegral i L / profileWidthIntegral i q) ^ (1 / (n - i : ℝ)) = 1 / r₀ := by
      rw [hAq_sim, show widthIntegral i L / (r₀ ^ (n - i) * widthIntegral i L) =
          (1 / r₀) ^ (n - i) from by rw [one_div, inv_pow]; field_simp [hAL_pos.ne', hr₀_pos.ne'],
        ← Real.rpow_natCast (1 / r₀) (n - i), ← Real.rpow_mul (div_pos zero_lt_one hr₀_pos).le,
        Nat.cast_sub hi.le, mul_one_div_cancel hni.ne', Real.rpow_one]
    rw [hquotK, hquotL, show ![c / r₀, 1 / r₀] = (fun j : Fin 2 ↦ (![c, 1] j) / r₀) from by
      ext j; fin_cases j <;> rfl]
    exact hφ.apply_div_orliczRayRoot hc1_pos

private lemma halfWidth_eq_orliczWidthProfile_of_realizes {n : ℕ}
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQw : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 = orliczWidthProfile φ ![K, L] u) :
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth Q u.1) =
      orliczWidthProfile φ ![K, L] := by
  have hKL : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j) := Fin.forall_fin_two.mpr ⟨hK, hL⟩
  exact funext fun u ↦ ((apply_div_eq_one_iff_orliczWidthProfile_eq hφ hKL u
    (halfWidth_pos_of_isOriginConvexBody hQ u)).mp
    (hQw u ▸ apply_div_orliczWidthProfile_eq_one hφ hKL u)).symm

/-- **Realizing-convex-body Orlicz width Brunn–Minkowski inequality**: if $Q$ is an origin convex
body whose half-width on $S^{n-1}$ equals `orliczWidthProfile φ ![K, L]`, then for $i < n$ and
$\varphi \in \Phi_2$,
$\varphi\left(\left(\frac{A_i(K)}{A_i(Q)}\right)^{1/(n-i)},
\left(\frac{A_i(L)}{A_i(Q)}\right)^{1/(n-i)}\right) \le 1$. -/
theorem orliczWidthBrunnMinkowski_realizes_le_one {n i : ℕ} (hi : i < n)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQw : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 = orliczWidthProfile φ ![K, L] u) :
    φ ![(widthIntegral i K / widthIntegral i Q) ^ (1 / (n - i : ℝ)),
        (widthIntegral i L / widthIntegral i Q) ^ (1 / (n - i : ℝ))] ≤ 1 := by
  rw [widthIntegral_eq_profileWidthIntegral i Q,
    halfWidth_eq_orliczWidthProfile_of_realizes hφ hK hL hQ hQw]
  exact orliczWidthBrunnMinkowski_le_one hi hφ hK hL

/-- **Realizing-convex-body equality characterization for the Orlicz width Brunn–Minkowski
inequality**: under strict convexity of $\varphi \in \Phi_2$ on $(0, \infty)^2$, equality holds in
`orliczWidthBrunnMinkowski_realizes_le_one` if and only if $K$ and $L$ have similar width. -/
theorem orliczWidthBrunnMinkowski_realizes_eq_one_iff {n i : ℕ} (hi : i < n)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    (hφ_strict : StrictConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} φ)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQw : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 = orliczWidthProfile φ ![K, L] u) :
    (φ ![(widthIntegral i K / widthIntegral i Q) ^ (1 / (n - i : ℝ)),
          (widthIntegral i L / widthIntegral i Q) ^ (1 / (n - i : ℝ))] = 1) ↔
      HaveSimilarWidth K L := by
  rw [widthIntegral_eq_profileWidthIntegral i Q,
    halfWidth_eq_orliczWidthProfile_of_realizes hφ hK hL hQ hQw]
  exact orliczWidthBrunnMinkowski_eq_one_iff hi hφ hφ_strict hK hL

/-! ### $L_p$-Harmonic Brunn–Minkowski Width Corollaries and $i = 0$ Specializations -/

/-- For $p > 0$ and origin convex bodies $K, L \subseteq \mathbb{R}^n$, the Orlicz width profile
under $(x_0, x_1) \mapsto x_0^{-p} + x_1^{-p}$ coincides with the $L_p$-harmonic width profile
`lpWidthProfile p K L`. -/
theorem orliczWidthProfile_rpow_neg_sum_eq_lpWidthProfile {n : ℕ} {p : ℝ} (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthProfile (fun x : Fin 2 → ℝ ↦ x 0 ^ (-p) + x 1 ^ (-p)) ![K, L] u =
      lpWidthProfile p K L u := by
  let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ (-p) + x 1 ^ (-p)
  have hΦ : MemPhiMulti Φ := by
    simpa [Φ, Fin.sum_univ_two] using memPhiMulti_sum (m := 2) two_pos (fun _ ↦ memPhi_rpow_neg hp)
  have hKL : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j) := Fin.forall_fin_two.mpr ⟨hK, hL⟩
  have hKu := halfWidth_pos_of_isOriginConvexBody hK u
  have hLu := halfWidth_pos_of_isOriginConvexBody hL u
  have hsum_pos := add_pos (Real.rpow_pos_of_pos hKu (-p)) (Real.rpow_pos_of_pos hLu (-p))
  have ht_pos : 0 < lpWidthProfile p K L u := lpWidthProfile_def p K L u ▸
    Real.rpow_pos_of_pos hsum_pos _
  refine (apply_div_eq_one_iff_orliczWidthProfile_eq hΦ hKL u ht_pos).mp ?_
  dsimp only [Φ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.div_rpow hKu.le ht_pos.le, Real.div_rpow hLu.le ht_pos.le, ← add_div,
    show lpWidthProfile p K L u ^ (-p) = halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p) from by
      rw [lpWidthProfile_def, ← Real.rpow_mul hsum_pos.le,
        show (-1 / p) * (-p) = 1 by field_simp [hp.ne'], Real.rpow_one],
    div_self hsum_pos.ne']

private lemma lpWidthProfile_brunnMinkowski_lhs_eq {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 0 < p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ (-p) + x 1 ^ (-p)
    MemPhiMulti Φ ∧ 0 < profileWidthIntegral i (lpWidthProfile p K L) ∧
      ((widthIntegral i K / profileWidthIntegral i (orliczWidthProfile Φ ![K, L])) ^
          (1 / (n - i : ℝ))) ^ (-p) +
        ((widthIntegral i L / profileWidthIntegral i (orliczWidthProfile Φ ![K, L])) ^
          (1 / (n - i : ℝ))) ^ (-p) =
        (widthIntegral i K ^ (-p / (n - i : ℝ)) + widthIntegral i L ^ (-p / (n - i : ℝ))) /
          profileWidthIntegral i (lpWidthProfile p K L) ^ (-p / (n - i : ℝ)) := by
  dsimp only
  let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ (-p) + x 1 ^ (-p)
  have hΦ : MemPhiMulti Φ := by
    simpa [Φ, Fin.sum_univ_two] using memPhiMulti_sum (m := 2) two_pos (fun _ ↦ memPhi_rpow_neg hp)
  have hKL : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j) := Fin.forall_fin_two.mpr ⟨hK, hL⟩
  have hprof := funext (orliczWidthProfile_rpow_neg_sum_eq_lpWidthProfile hp hK hL)
  have hAq : 0 < profileWidthIntegral i (lpWidthProfile p K L) := hprof ▸
    profileWidthIntegral_pos_of_pos hi (continuous_orliczWidthProfile hΦ hKL)
      (orliczWidthProfile_pos hΦ hKL)
  let Aq := profileWidthIntegral i (lpWidthProfile p K L)
  have hpow_eq : ∀ {a : ℝ}, 0 < a → ((a / Aq) ^ (1 / (n - i : ℝ))) ^ (-p) =
      a ^ (-p / (n - i : ℝ)) / Aq ^ (-p / (n - i : ℝ)) := fun ha ↦ by
    rw [← Real.rpow_mul (div_pos ha hAq).le,
      show (1 / (n - i : ℝ)) * (-p) = -p / (n - i : ℝ) by ring, Real.div_rpow ha.le hAq.le]
  exact ⟨hΦ, hAq, by rw [hprof, hpow_eq (widthIntegral_pos hi hK),
    hpow_eq (widthIntegral_pos hi hL), add_div]⟩

/-- **Orlicz specialization to the $L_p$-harmonic Brunn–Minkowski width inequality**: for $i < n$,
$p \ge 1$, and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
$A_i(K)^{-p / (n - i)} + A_i(L)^{-p / (n - i)} \le A_i(w_p(K, L))^{-p / (n - i)}$. -/
theorem orlicz_corollary_lpWidthBrunnMinkowski_ge {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral i K ^ (-p / (n - i : ℝ)) + widthIntegral i L ^ (-p / (n - i : ℝ)) ≤
      profileWidthIntegral i (lpWidthProfile p K L) ^ (-p / (n - i : ℝ)) := by
  obtain ⟨hΦ, hAq, hlhs⟩ := lpWidthProfile_brunnMinkowski_lhs_eq hi (zero_lt_one.trans_le hp) hK hL
  have hbm := orliczWidthBrunnMinkowski_le_one hi hΦ hK hL
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbm
  exact (div_le_one (Real.rpow_pos_of_pos hAq _)).mp (hlhs ▸ hbm)

/-- **Orlicz specialization to equality in the $L_p$-harmonic Brunn–Minkowski width inequality**:
equality holds in `orlicz_corollary_lpWidthBrunnMinkowski_ge` iff $K$ and $L$ have similar width. -/
theorem orlicz_corollary_lpWidthBrunnMinkowski_eq_iff {n i : ℕ} {p : ℝ} (hi : i < n) (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    profileWidthIntegral i (lpWidthProfile p K L) ^ (-p / (n - i : ℝ)) =
      widthIntegral i K ^ (-p / (n - i : ℝ)) + widthIntegral i L ^ (-p / (n - i : ℝ)) ↔
        HaveSimilarWidth K L := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hΦ, hAq, hlhs⟩ := lpWidthProfile_brunnMinkowski_lhs_eq hi hp_pos hK hL
  have hbm_iff := orliczWidthBrunnMinkowski_eq_one_iff hi hΦ
    (strictConvexOn_rpow_neg_sum_two hp_pos) hK hL
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbm_iff
  rwa [hlhs, div_eq_one_iff_eq (Real.rpow_pos_of_pos hAq _).ne', eq_comm] at hbm_iff

/-- **$i = 0$ specialization of the $L_p$-harmonic Brunn–Minkowski width inequality**: for $n > 0$
and $p \ge 1$, $A_0(K)^{-p / n} + A_0(L)^{-p / n} \le A_0(w_p(K, L))^{-p / n}$. -/
theorem lpWidthBrunnMinkowski_zero_ge {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral 0 K ^ (-p / (n : ℝ)) + widthIntegral 0 L ^ (-p / (n : ℝ)) ≤
      profileWidthIntegral 0 (lpWidthProfile p K L) ^ (-p / (n : ℝ)) := by
  simpa using orlicz_corollary_lpWidthBrunnMinkowski_ge hn hp hK hL

/-- **$i = 0$ equality characterization for the $L_p$-harmonic Brunn–Minkowski width inequality**:
equality holds in `lpWidthBrunnMinkowski_zero_ge` iff $K$ and $L$ have similar width. -/
theorem lpWidthBrunnMinkowski_zero_eq_iff {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    profileWidthIntegral 0 (lpWidthProfile p K L) ^ (-p / (n : ℝ)) =
      widthIntegral 0 K ^ (-p / (n : ℝ)) + widthIntegral 0 L ^ (-p / (n : ℝ)) ↔
        HaveSimilarWidth K L := by
  simpa using orlicz_corollary_lpWidthBrunnMinkowski_eq_iff hn hp hK hL

private lemma halfWidth_eq_lpWidthProfile_of_rpow_neg {n : ℕ} {p : ℝ} (hp : 0 < p)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsOriginConvexBody Q)
    (hQ_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 ^ (-p) = halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p)) :
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfWidth Q u.1) = lpWidthProfile p K L :=
  funext fun u ↦ by
    have hQu := halfWidth_pos_of_isOriginConvexBody hQ u
    rw [lpWidthProfile_def, ← hQ_eq u, ← Real.rpow_mul hQu.le,
      show (-p) * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]

/-- **Realizing-convex-body $i = 0$ $L_p$-harmonic Brunn–Minkowski width inequality**: for $n > 0$,
$p \ge 1$, and $b(Q, u)^{-p} = b(K, u)^{-p} + b(L, u)^{-p}$ on $S^{n-1}$,
$A_0(K)^{-p / n} + A_0(L)^{-p / n} \le A_0(Q)^{-p / n}$. -/
theorem widthIntegral_lpWidth_zero_ge_of_realizes {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQ_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 ^ (-p) = halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p)) :
    widthIntegral 0 K ^ (-p / (n : ℝ)) + widthIntegral 0 L ^ (-p / (n : ℝ)) ≤
      widthIntegral 0 Q ^ (-p / (n : ℝ)) := by
  rw [widthIntegral_eq_profileWidthIntegral 0 Q,
    halfWidth_eq_lpWidthProfile_of_rpow_neg (zero_lt_one.trans_le hp) hQ hQ_eq]
  exact lpWidthBrunnMinkowski_zero_ge hn hp hK hL

/-- **Realizing-convex-body $i = 0$ equality characterization**: under the hypotheses of
`widthIntegral_lpWidth_zero_ge_of_realizes`, equality holds if and only if $K$ and $L$ have similar
width. -/
theorem widthIntegral_lpWidth_zero_eq_iff_of_realizes {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 1 ≤ p)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQ_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 ^ (-p) = halfWidth K u.1 ^ (-p) + halfWidth L u.1 ^ (-p)) :
    widthIntegral 0 Q ^ (-p / (n : ℝ)) =
      widthIntegral 0 K ^ (-p / (n : ℝ)) + widthIntegral 0 L ^ (-p / (n : ℝ)) ↔
        HaveSimilarWidth K L := by
  rw [widthIntegral_eq_profileWidthIntegral 0 Q,
    halfWidth_eq_lpWidthProfile_of_rpow_neg (zero_lt_one.trans_le hp) hQ hQ_eq]
  exact lpWidthBrunnMinkowski_zero_eq_iff hn hp hK hL

/-! ### Variational Derivation of the Orlicz Width Minkowski Inequality -/

private lemma tendsto_one_sub_pow_div_one_sub_phi {φ₁ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (k : ℕ) :
    Tendsto (fun u : ℝ ↦ (1 - u ^ k) / (1 - φ₁ u))
      (nhdsWithin 1 (Ioi 1)) (𝓝 ((k : ℝ) / rightDeriv φ₁ 1)) := by
  have hpow : Tendsto (slope (fun u : ℝ ↦ u ^ k) 1) (nhdsWithin 1 (Ioi 1)) (𝓝 (k : ℝ)) := by
    have hd : HasDerivWithinAt (fun u : ℝ ↦ u ^ k) ((k : ℝ) * (1 : ℝ) ^ (k - 1)) (Ioi 1) 1 :=
      (hasDerivAt_pow k (1 : ℝ)).hasDerivWithinAt
    rw [one_pow, mul_one] at hd
    exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  have hphi : Tendsto (slope φ₁ 1) (nhdsWithin 1 (Ioi 1)) (𝓝 (rightDeriv φ₁ 1)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hφ₁.hasDerivWithinAt_rightDeriv zero_lt_one)
  refine (Tendsto.div hpow hphi hφ₁.rightDeriv_one_neg.ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 1 < u)
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu.ne'
  rw [Pi.div_apply, slope_def_field, slope_def_field, one_pow, hφ₁.map_one,
    div_div_div_cancel_right₀ hu1, ← neg_sub (1 : ℝ) (u ^ k), ← neg_sub (1 : ℝ) (φ₁ u),
    neg_div_neg_eq]

/-- **Variational derivation of the two-function Orlicz width Minkowski inequality**: for $i < n$,
$\varphi_1, \varphi_2 \in \Phi$, and origin convex bodies $K, L \subseteq \mathbb{R}^n$, combining
`orliczWidthBrunnMinkowski_le_one` on $\varphi_\varepsilon(x_0, x_1) = \varphi_1(x_0) + \varepsilon
\varphi_2(x_1)$ with the first-order right-variational limit
`tendsto_orliczWidthPerturb_profileWidthIntegral` yields
$A_i(K) \, \varphi_2\left(\left(\frac{A_i(L)}{A_i(K)}\right)^{1/(n-i)}\right) \le
A_{\varphi_2, i}(K, L)$. -/
theorem orliczMixedWidthIntegral_ge_via_brunnMinkowski {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral i K * φ₂ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) ≤
      orliczMixedWidthIntegral φ₂ i K L := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hni_nat : 0 < n - i := Nat.sub_pos_of_lt hi
  have hni : 0 < (n - i : ℝ) := by rw [← Nat.cast_sub hi.le]; exact Nat.cast_pos.mpr hni_nat
  let AK := widthIntegral i K
  let AL := widthIntegral i L
  have hAK : 0 < AK := widthIntegral_pos hi hK
  have hAL : 0 < AL := widthIntegral_pos hi hL
  let Aε : ℝ → ℝ := fun ε ↦ profileWidthIntegral i (orliczWidthPerturbProfile φ₁ φ₂ ε K L)
  have hAε_pos : ∀ ε, 0 < Aε ε := fun ε ↦
    profileWidthIntegral_pos_of_pos hi (continuous_orliczWidthPerturbProfile hφ₁ hφ₂ ε hK hL)
      (orliczWidthPerturbProfile_pos hφ₁ hφ₂ ε hK hL)
  have hAε_lt : ∀ {ε : ℝ}, 0 < ε → Aε ε < AK := fun {ε} hε ↦ by
    have hdiff_pos := sphere_integral_pos_of_continuous_pos hn
      (((continuous_halfWidth_sphere hK).pow (n - i)).sub
        ((continuous_orliczWidthPerturbProfile hφ₁ hφ₂ ε hK hL).pow (n - i)))
      fun u ↦ sub_pos.mpr (pow_lt_pow_left₀
        (orliczWidthPerturbProfile_def φ₁ φ₂ ε K L u ▸ orliczPerturbRoot_lt_left hφ₁ hφ₂ hε
          (halfWidth_pos_of_isOriginConvexBody hK u) (halfWidth_pos_of_isOriginConvexBody hL u))
        (orliczWidthPerturbProfile_pos hφ₁ hφ₂ ε hK hL u).le hni_nat.ne')
    have hintK : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        halfWidth K u.1 ^ (n - i)) (volume : Measure _).toSphere :=
      integrable_sphere_continuous ((continuous_halfWidth_sphere hK).pow (n - i))
    have hintq : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ (n - i)) (volume : Measure _).toSphere :=
      integrable_sphere_continuous
        ((continuous_orliczWidthPerturbProfile hφ₁ hφ₂ ε hK hL).pow (n - i))
    change 0 < ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (halfWidth K u.1 ^ (n - i) - orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ (n - i))
        ∂(volume : Measure _).toSphere at hdiff_pos
    rw [integral_sub hintK hintq] at hdiff_pos
    have hmul := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hdiff_pos
    dsimp only [Aε, AK]; rw [profileWidthIntegral_def, widthIntegral_def]
    linarith [mul_sub (n : ℝ)⁻¹ (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth K u.1 ^ (n - i) ∂(volume : Measure _).toSphere)
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ (n - i) ∂(volume : Measure _).toSphere)]
  let t : ℝ → ℝ := fun ε ↦ AK / Aε ε
  let s : ℝ → ℝ := fun ε ↦ (t ε) ^ (1 / (n - i : ℝ))
  let κ : ℝ → ℝ := fun ε ↦ (rightDeriv φ₁ 1 / (n - i : ℝ)) * ((1 - t ε) / (1 - φ₁ (s ε)))
  have ht_pos : ∀ ε, 0 < t ε := fun ε ↦ div_pos hAK (hAε_pos ε)
  have hs_gt1 : ∀ {ε : ℝ}, 0 < ε → 1 < s ε := fun {ε} hε ↦
    Real.one_lt_rpow ((one_lt_div (hAε_pos ε)).mpr (hAε_lt hε)) (one_div_pos.mpr hni)
  have hstep : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      κ ε * φ₂ ((AL / Aε ε) ^ (1 / (n - i : ℝ))) * Aε ε ≤
        (rightDeriv φ₁ 1 / (n - i : ℝ)) * ((Aε ε - AK) / ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have ht1 : 1 < t ε := (one_lt_div (hAε_pos ε)).mpr (hAε_lt hε)
    have hs1 : 1 < s ε := hs_gt1 hε
    have h1mφ : 0 < 1 - φ₁ (s ε) := sub_pos.mpr ((hφ₁.lt_one_iff (zero_lt_one.trans hs1)).mpr hs1)
    have hκ_pos : 0 < κ ε := mul_pos_of_neg_of_neg
      (div_neg_of_neg_of_pos hφ₁.rightDeriv_one_neg hni)
      (div_neg_of_neg_of_pos (sub_neg.mpr ht1) h1mφ)
    have hΦε := memPhiMulti_linearComb hφ₁ hφ₂ zero_le_one hε.le (by linarith)
    have hbm := orliczWidthBrunnMinkowski_le_one hi hΦε hK hL
    rw [show orliczWidthProfile (fun x : Fin 2 → ℝ ↦ 1 * φ₁ (x 0) + ε * φ₂ (x 1)) ![K, L] =
        orliczWidthPerturbProfile φ₁ φ₂ ε K L from
      funext fun u ↦ (orliczWidthPerturbProfile_of_pos hε K L u).symm] at hbm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hbm
    have hquot_le : φ₂ ((AL / Aε ε) ^ (1 / (n - i : ℝ))) ≤ (1 - φ₁ (s ε)) / ε :=
      (le_div_iff₀ hε).mpr (by dsimp only [AL, Aε, s, t] at hbm ⊢; linarith)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquot_le hκ_pos.le)
      (hAε_pos ε).le).trans_eq ?_
    dsimp only [κ, t]; field_simp [hni.ne', h1mφ.ne', hε.ne', (hAε_pos ε).ne']
  have hAε_lim := tendsto_profileWidthIntegral_orliczWidthPerturbProfile hi hφ₁ hφ₂ hK hL
  have ht_lim : Tendsto t (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := AK)).div hAε_lim hAK.ne'; rwa [div_self hAK.ne'] at h
  have hs_lim : Tendsto s (nhdsWithin 0 (Ioi 0)) (nhdsWithin 1 (Ioi 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun _ hε ↦ hs_gt1 hε⟩
    have h := (Real.continuousAt_rpow_const 1 (1 / (n - i : ℝ))
      (Or.inl one_ne_zero)).tendsto.comp ht_lim
    rwa [Real.one_rpow] at h
  have hκ_lim : Tendsto κ (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have hcomp := (tendsto_one_sub_pow_div_one_sub_phi hφ₁ (n - i)).comp hs_lim
    rw [Nat.cast_sub hi.le] at hcomp
    have hmul := hcomp.const_mul (rightDeriv φ₁ 1 / (n - i : ℝ))
    rw [show (rightDeriv φ₁ 1 / (n - i : ℝ)) * ((n - i : ℝ) / rightDeriv φ₁ 1) = 1 from by
      field_simp [hni.ne', hφ₁.rightDeriv_one_neg.ne]] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
    dsimp only [Function.comp_apply, κ, s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ht_pos ε).le, Nat.cast_sub hi.le,
      one_div_mul_cancel hni.ne', Real.rpow_one]
  have hφ₂_lim : Tendsto (fun ε ↦ φ₂ ((AL / Aε ε) ^ (1 / (n - i : ℝ))))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (φ₂ ((AL / AK) ^ (1 / (n - i : ℝ))))) :=
    (hφ₂.continuousOn.continuousAt (Ioi_mem_nhds (Real.rpow_pos_of_pos (div_pos hAL hAK) _))
      ).tendsto.comp ((Real.continuousAt_rpow_const _ _ (Or.inl (div_pos hAL hAK).ne')).tendsto.comp
        ((tendsto_const_nhds (x := AL)).div hAε_lim hAK.ne'))
  have hlhs_lim : Tendsto (fun ε ↦ κ ε * φ₂ ((AL / Aε ε) ^ (1 / (n - i : ℝ))) * Aε ε)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (AK * φ₂ ((AL / AK) ^ (1 / (n - i : ℝ))))) := by
    simpa [one_mul, mul_comm] using (hκ_lim.mul hφ₂_lim).mul hAε_lim
  have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioi])
  exact le_of_tendsto_of_tendsto hlhs_lim
    (tendsto_orliczWidthPerturb_profileWidthIntegral hi hφ₁ hφ₂ hK hL) hstep

/-- **Diagonal variational corollary (Orlicz width Minkowski inequality)**: for $i < n$,
$\varphi \in \Phi$, and origin convex bodies $K, L \subseteq \mathbb{R}^n$,
$A_i(K) \, \varphi\left(\left(\frac{A_i(L)}{A_i(K)}\right)^{1/(n-i)}\right) \le
A_{\varphi, i}(K, L)$. -/
theorem orliczMixedWidthIntegral_ge_of_brunnMinkowski {n i : ℕ} (hi : i < n)
    {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    widthIntegral i K * φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) ≤
      orliczMixedWidthIntegral φ i K L :=
  orliczMixedWidthIntegral_ge_via_brunnMinkowski hi hφ hφ hK hL

/-- **Strict equality characterization for the Orlicz width Minkowski inequality**: for $i < n$,
$\varphi \in \Phi$ strictly convex on $(0, \infty)$, and origin convex bodies
$K, L \subseteq \mathbb{R}^n$, equality holds in `orliczMixedWidthIntegral_ge_of_brunnMinkowski`
if and only if $K$ and $L$ have similar width. -/
theorem orliczMixedWidthIntegral_eq_iff_of_brunnMinkowski {n i : ℕ} (hi : i < n)
    {φ : ℝ → ℝ} (hφ : MemPhi φ) (hφ_strict : StrictConvexOn ℝ (Ioi 0) φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    orliczMixedWidthIntegral φ i K L =
      widthIntegral i K * φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) ↔
        HaveSimilarWidth K L := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hni : 0 < (n - i : ℝ) := by
    rw [← Nat.cast_sub hi.le]; exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hAK : 0 < widthIntegral i K := widthIntegral_pos hi hK
  have hAL : 0 < widthIntegral i L := widthIntegral_pos hi hL
  refine ⟨fun heq ↦ ?_, fun hsim ↦ ?_⟩
  · let qK : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ halfWidth K u.1
    have hqK_cont : Continuous qK := continuous_halfWidth_sphere hK
    have hqK_pos : ∀ u, 0 < qK u := halfWidth_pos_of_isOriginConvexBody hK
    let μ := profileProbMeasure i qK
    have : IsProbabilityMeasure μ := isProbabilityMeasure_profileProbMeasure hi hqK_cont hqK_pos
    let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ halfWidth L u.1 / qK u
    have hg_cont : Continuous g :=
      (continuous_halfWidth_sphere hL).div hqK_cont fun u ↦ (hqK_pos u).ne'
    have hg_pos : ∀ u, 0 < g u := fun u ↦ div_pos (halfWidth_pos_of_isOriginConvexBody hL u)
      (hqK_pos u)
    have hg_int : Integrable g μ :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hφ_int : Integrable (fun u ↦ φ (g u)) μ :=
      (hφ.continuousOn.comp_continuous hg_cont hg_pos).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hφ_eval : ∫ u, φ (g u) ∂μ = orliczMixedWidthIntegral φ i K L / widthIntegral i K := by
      rw [integral_profileProbMeasure hi hqK_cont hqK_pos, ← widthIntegral_eq_profileWidthIntegral]
      have hdef : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          φ (g u) * qK u ^ (n - i) ∂(volume : Measure _).toSphere =
            n * orliczMixedWidthIntegral φ i K L := by
        rw [orliczMixedWidthIntegral_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      rw [hdef]; field_simp [hn.ne', hAK.ne']
    obtain ⟨hc_pos, hc_le⟩ := integral_div_profile_le_rpow hi hqK_cont hqK_pos hL
    rw [← widthIntegral_eq_profileWidthIntegral] at hc_le
    have hjens := jensen_inequality (convex_Ioi 0) hg_int (ae_of_all _ hg_pos) hφ.convexOn hφ_int
    have hanti := hφ.strictAntiOn.antitoneOn hc_pos (Real.rpow_pos_of_pos (div_pos hAL hAK) _) hc_le
    have hdiv_eq : orliczMixedWidthIntegral φ i K L / widthIntegral i K =
        φ ((widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ))) := by
      rw [heq, mul_div_cancel_left₀ _ hAK.ne']
    obtain ⟨c, hc_ae⟩ :=
      (jensen_eq_iff_ae_const (convex_Ioi 0) hg_int (ae_of_all _ hg_pos) hφ_strict hφ_int).mp
        (by linarith)
    have hall : ∀ u, g u = c := eq_of_ae_toSphere_eq hg_cont continuous_const
      ((ae_profileProbMeasure_iff_ae_toSphere hi hqK_cont hqK_pos).mp hc_ae)
    obtain ⟨u₀⟩ := nonempty_sphere_of_pos (Nat.zero_lt_of_lt hi)
    exact (haveSimilarWidth_iff.mpr ⟨c, hall u₀ ▸ hg_pos u₀, fun u ↦
      (div_eq_iff (hqK_pos u).ne').mp (hall u)⟩).symm
  · rw [haveSimilarWidth_iff] at hsim
    obtain ⟨c, hc, hsim⟩ := hsim
    have hAK_sim : widthIntegral i K = c ^ (n - i) * widthIntegral i L := by
      rw [widthIntegral_eq_profileWidthIntegral, widthIntegral_eq_profileWidthIntegral]
      exact profileWidthIntegral_mul_const c hsim
    have hquot : (widthIntegral i L / widthIntegral i K) ^ (1 / (n - i : ℝ)) = c⁻¹ := by
      rw [hAK_sim, show widthIntegral i L / (c ^ (n - i) * widthIntegral i L) = c⁻¹ ^ (n - i) from
          by rw [inv_pow]; field_simp [hAL.ne', hc.ne'],
        ← Real.rpow_natCast c⁻¹ (n - i), ← Real.rpow_mul (inv_pos.mpr hc).le,
        Nat.cast_sub hi.le, mul_one_div_cancel hni.ne', Real.rpow_one]
    rw [hquot, orliczMixedWidthIntegral_def, widthIntegral_def,
      show (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)) =
          fun u ↦ φ c⁻¹ * halfWidth K u.1 ^ (n - i) from funext fun u ↦ by
        congr 2; rw [hsim u]; field_simp [hc.ne', (halfWidth_pos_of_isOriginConvexBody hL u).ne'],
      integral_const_mul]; ring

/-! ### Joint Intended-Domain Non-Vacuity and Strict-Inequality Benchmarks -/

/-- Convex combinations $t \mapsto \alpha \varphi_1(t) + \beta \varphi_2(t)$ ($\alpha, \beta \ge 0$,
$\alpha + \beta = 1$) of univariate Orlicz functions $\varphi_1, \varphi_2 \in \Phi$ belong to
$\Phi$. -/
theorem memPhi_convexComb {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    MemPhi (fun t ↦ α * φ₁ t + β * φ₂ t) := by
  rw [memPhi_iff]
  refine ⟨⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩, fun x hx y hy hxy ↦ ?_, ?_,
    by simpa using (hφ₁.tendsto_atTop.const_mul α).add (hφ₂.tendsto_atTop.const_mul β),
    by simp [hφ₁.map_one, hφ₂.map_one, hαβ]⟩
  · have h1 := hφ₁.convexOn.2 hx hy hu hv huv; have h2 := hφ₂.convexOn.2 hx hy hu hv huv
    simp only [smul_eq_mul] at h1 h2 ⊢; nlinarith
  · have h1 := hφ₁.strictAntiOn hx hy hxy; have h2 := hφ₂.strictAntiOn hx hy hxy
    rcases eq_or_lt_of_le hα with rfl | hα' <;> dsimp only <;> nlinarith
  · rcases eq_or_lt_of_le hα with rfl | hα'
    · simp only [zero_add] at hαβ; subst hαβ; simpa using hφ₂.tendsto_zero
    · refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop hα' hφ₁.tendsto_zero)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      linarith [mul_nonneg hβ (hφ₂.pos ht).le]

/-- Positive convex combinations $t \mapsto \alpha \varphi_1(t) + \beta \varphi_2(t)$
($\alpha, \beta > 0$) of strictly convex functions on $(0, \infty)$ are strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_convexComb_Ioi {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : StrictConvexOn ℝ (Ioi 0) φ₁) (hφ₂ : StrictConvexOn ℝ (Ioi 0) φ₂)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictConvexOn ℝ (Ioi 0) (fun t ↦ α * φ₁ t + β * φ₂ t) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have h1 := hφ₁.2 hx hy hxy hu hv huv; have h2 := hφ₂.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at h1 h2 ⊢; nlinarith

/-- **Joint intended-domain non-vacuity and strict-inequality benchmark on $\mathbb{R}^2$**: the
origin convex bodies $K = \overline{B}(0, 1)$ and $L = [-1, 1] \times [-2, 2]$ do not have similar
width, the non-power univariate Orlicz function $\varphi_{\mathrm{mix}}(t) = (t^{-1} + t^{-2}) / 2$
belongs to $\Phi$ and is strictly convex on $(0, \infty)$, the bivariate Orlicz functions
$\Phi_{\mathrm{biv}}(x_0, x_1) = x_0^{-2} + x_1^{-2}$ and
$\Phi_{\mathrm{mix}}(x_0, x_1) = \varphi_{\mathrm{mix}}(x_0) + \varphi_{\mathrm{mix}}(x_1)$ belong
to $\Phi_2$ and are strictly convex on $(0, \infty)^2$, and both the Orlicz width Minkowski
inequality and the Orlicz width Brunn–Minkowski inequality hold **strictly** on $(K, L)$ at
$i = 0$. -/
theorem nonvacuous_strict_orlicz_width_inequalities_finTwo :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 2}
    let φ_mix : ℝ → ℝ := fun t ↦ (t ^ (-1 : ℝ) + t ^ (-2 : ℝ)) / 2
    let Φ_biv : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ (-2 : ℝ) + x 1 ^ (-2 : ℝ)
    let Φ_mix : (Fin 2 → ℝ) → ℝ := fun x ↦ φ_mix (x 0) + φ_mix (x 1)
    Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧ ¬ HaveSimilarWidth K L ∧
      MemPhi φ_mix ∧ StrictConvexOn ℝ (Ioi 0) φ_mix ∧
      MemPhiMulti Φ_biv ∧ StrictConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} Φ_biv ∧
      MemPhiMulti Φ_mix ∧ StrictConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} Φ_mix ∧
      widthIntegral 0 K * φ_mix ((widthIntegral 0 L / widthIntegral 0 K) ^ (1 / (2 : ℝ))) <
        orliczMixedWidthIntegral φ_mix 0 K L ∧
      Φ_biv ![(widthIntegral 0 K /
          profileWidthIntegral 0 (orliczWidthProfile Φ_biv ![K, L])) ^ (1 / (2 : ℝ)),
        (widthIntegral 0 L /
          profileWidthIntegral 0 (orliczWidthProfile Φ_biv ![K, L])) ^ (1 / (2 : ℝ))] < 1 ∧
      Φ_mix ![(widthIntegral 0 K /
          profileWidthIntegral 0 (orliczWidthProfile Φ_mix ![K, L])) ^ (1 / (2 : ℝ)),
        (widthIntegral 0 L /
          profileWidthIntegral 0 (orliczWidthProfile Φ_mix ![K, L])) ^ (1 / (2 : ℝ))] < 1 := by
  dsimp only
  let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 2}
  let φ_mix : ℝ → ℝ := fun t ↦ (t ^ (-1 : ℝ) + t ^ (-2 : ℝ)) / 2
  let Φ_biv : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ (-2 : ℝ) + x 1 ^ (-2 : ℝ)
  let Φ_mix : (Fin 2 → ℝ) → ℝ := fun x ↦ φ_mix (x 0) + φ_mix (x 1)
  have hK : Convex.IsOriginConvexBody K := Convex.isOriginConvexBody_closedBall zero_lt_one
  have hL : Convex.IsOriginConvexBody L := isOriginConvexBody_box_finTwo zero_lt_one two_pos
  have hnot_sim : ¬ HaveSimilarWidth K L := fun hsim ↦ by
    obtain ⟨c, _, hsim⟩ := haveSimilarWidth_iff.mp hsim
    have h0 := hsim ⟨EuclideanSpace.single 0 1, by simp⟩
    have h1 := hsim ⟨EuclideanSpace.single 1 1, by simp⟩
    rw [halfWidth_unitClosedBall_sphere, halfWidth_box_finTwo zero_lt_one two_pos] at h0 h1
    simp at h0 h1; linarith
  have hφ_eq : φ_mix = fun t ↦ (1 / 2 : ℝ) * t ^ (-1 : ℝ) + (1 / 2 : ℝ) * t ^ (-2 : ℝ) := by
    ext t; dsimp only [φ_mix]; ring
  have hφ_mem : MemPhi φ_mix := hφ_eq ▸ memPhi_convexComb (memPhi_rpow_neg zero_lt_one)
    (memPhi_rpow_neg two_pos) (by positivity) (by positivity) (by norm_num)
  have hφ_strict : StrictConvexOn ℝ (Ioi 0) φ_mix := hφ_eq ▸ strictConvexOn_convexComb_Ioi
    (strictConvexOn_rpow_neg zero_lt_one) (strictConvexOn_rpow_neg two_pos)
    (by positivity) (by positivity)
  have hΦ_biv_mem : MemPhiMulti Φ_biv := by
    simpa [Φ_biv, Fin.sum_univ_two] using
      memPhiMulti_sum (m := 2) two_pos (fun _ ↦ memPhi_rpow_neg two_pos)
  have hΦ_biv_strict := strictConvexOn_rpow_neg_sum_two two_pos
  have hΦ_mix_mem : MemPhiMulti Φ_mix := by
    simpa [Φ_mix, Fin.sum_univ_two] using memPhiMulti_sum (m := 2) two_pos (fun _ ↦ hφ_mem)
  have hΦ_mix_strict : StrictConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} Φ_mix := by
    simpa [Φ_mix, one_mul] using strictConvexOn_sum_two hφ_strict hφ_strict zero_lt_one zero_lt_one
  have hmink_lt :
      widthIntegral 0 K * φ_mix ((widthIntegral 0 L / widthIntegral 0 K) ^ (1 / (2 : ℝ))) <
        orliczMixedWidthIntegral φ_mix 0 K L := by
    have hle := orliczMixedWidthIntegral_ge_of_brunnMinkowski two_pos hφ_mem hK hL
    have hne := mt (orliczMixedWidthIntegral_eq_iff_of_brunnMinkowski two_pos hφ_mem hφ_strict
      hK hL).mp hnot_sim
    norm_num at hle hne ⊢; exact lt_of_le_of_ne hle (Ne.symm hne)
  have hbm_lt : ∀ {Φ : (Fin 2 → ℝ) → ℝ}, MemPhiMulti Φ →
      StrictConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} Φ →
      Φ ![(widthIntegral 0 K / profileWidthIntegral 0 (orliczWidthProfile Φ ![K, L])) ^
            (1 / (2 : ℝ)),
          (widthIntegral 0 L / profileWidthIntegral 0 (orliczWidthProfile Φ ![K, L])) ^
            (1 / (2 : ℝ))] < 1 := fun hΦ hΦs ↦ by
    have hle := orliczWidthBrunnMinkowski_le_one two_pos hΦ hK hL
    have hne := mt (orliczWidthBrunnMinkowski_eq_one_iff two_pos hΦ hΦs hK hL).mp hnot_sim
    norm_num at hle hne ⊢; exact lt_of_le_of_ne hle hne
  exact ⟨hK, hL, hnot_sim, hφ_mem, hφ_strict, hΦ_biv_mem, hΦ_biv_strict, hΦ_mix_mem,
    hΦ_mix_strict, hmink_lt, hbm_lt hΦ_biv_mem hΦ_biv_strict, hbm_lt hΦ_mix_mem hΦ_mix_strict⟩

end Papers.arxiv_2103_09751
