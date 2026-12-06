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

public import Papers.arxiv_2103_09751.LpWidthIntegrals
public import Papers.arxiv_2103_09751.OrliczFunctions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Orlicz Width Addition and Orlicz Mixed Width Integrals

This module formalizes Sections 3 and 4 of *Orlicz version of the mixed width integrals*
(`arXiv:2103.09751v1`) under standard Lean axioms:

- **Orlicz width addition and spherical profiles**: directional extension `orliczWidthExt`,
  spherical profile `orliczWidthProfile`, star body realization `orliczWidthStarBody`, separable
  sum profile `orliczWidthSumProfile`, monotonicity, diagonal identity and scaling discrepancy,
  $\mathrm{GL}(n)$ covariance, implicit characterization, sandwich bounds, Hausdorff continuity,
  and linear/perturbation combinations.
- **Orlicz mixed width integrals and first-order variational calculus**: star-body continuity,
  planar non-convexity counterexample, uniform convergence as $\varepsilon \to 0^+$, pointwise and
  uniform right-variational derivatives, Orlicz mixed width integrals `orliczMixedWidthIntegral`,
  integral variational formulas, $\mathrm{O}(n)$ invariance, and an $\mathrm{SL}(2)$ counterexample.

## Main declarations

- `orliczWidthExt`, `orliczWidthProfile`, `orliczWidthProfile_eq_sSup`, `orliczWidthProfile_pos`,
  `apply_div_orliczWidthProfile_eq_one`, `orliczWidthProfile_neg`,
  `continuous_orliczWidthProfile`, `orliczWidthStarBody`, `isStarBody_orliczWidthStarBody`,
  `radialFun_orliczWidthStarBody`, `orliczWidthSumProfile`, `orliczWidthSumProfile_eq_sSup`,
  `sum_apply_div_orliczWidthSumProfile_eq_one`.
- `orliczWidthProfile_mono`, `orliczWidthStarBody_mono`,
  `centralSymmetral_subset_of_orliczWidthProfile_mono`, `orliczWidthProfile_const_of_apply_one`,
  `orliczWidthSumProfile_const_eq_div_phiInv`, `orliczWidthSumProfile_const_ne_halfWidth`,
  `orliczWidthExt_smul_pos`, `orliczWidthExt_image_linearEquiv`,
  `halfWidth_image_eq_orliczWidthProfile`, `apply_div_eq_one_iff_orliczWidthProfile_eq`,
  `sum_phi_div_eq_one_iff_orliczWidthSumProfile_eq`, `orliczWidthSumProfile_bounds`,
  `tendstoUniformly_orliczWidthProfile_of_hausdorffDist`.
- `orliczWidthLinearProfile`, `linearComb_apply_div_orliczWidthLinearProfile_eq_one`,
  `orliczWidthAddProfile`, `orliczWidthPerturbProfile`, `orliczWidthPerturbProfile_of_pos`,
  `orliczWidthPerturbProfile_of_nonpos`, `continuous_orliczWidthPerturbProfile`,
  `isStarBody_orliczWidthPerturbStarBody`,
  `not_exists_isOriginConvexBody_orliczWidthPerturb_finTwo`.
- `tendstoUniformly_orliczWidthPerturbProfile`,
  `tendsto_profileWidthIntegral_orliczWidthPerturbProfile`,
  `tendsto_hausdorffDist_of_realizes_orliczWidthPerturbProfile`,
  `hasDerivWithinAt_orliczWidthPerturbProfile_pow`, `tendsto_orliczWidthPerturbProfile_pow_slope`.
- `orliczMixedWidthIntegral`, `orliczMixedWidthIntegral_self`, `orliczMixedWidthIntegral_pos`,
  `orliczMixedWidthIntegral_rpow_neg_eq_lpMixedWidthIntegral`,
  `hasDerivWithinAt_profileWidthIntegral_orliczWidthPerturb`,
  `tendsto_orliczWidthPerturb_profileWidthIntegral`,
  `tendsto_widthIntegral_orliczWidthPerturb_of_realizes`, `orliczWidthPerturbExt`,
  `orliczWidthPerturbExt_image_linearEquiv`, `halfWidth_image_eq_orliczWidthPerturbProfile`,
  `orliczMixedWidthIntegral_image_linearIsometryEquiv`, `exists_sl2_orliczMixedWidthIntegral_ne`.

## Source correspondence

- `main.tex`, Section 3 (Definition 3.1, eqs. 3.1–3.3,
  Lemmas 3.2–3.6, Definition 3.7, lines 269–436): `orliczWidthExt` through
  `orliczWidthPerturbProfile`.
- `main.tex`, Section 4 (Lemmas 4.1–4.4, Definition 4.5,
  Lemmas 4.6–4.8, eqs. 1.6–1.8, 4.1–4.8, lines 139–153, 437–599):
  `continuous_orliczWidthPerturbProfile` through `exists_sl2_orliczMixedWidthIntegral_ne`.

## Formalization Notes

- **Section 3, Lemma 3.2 (lines 308–328)**: Under $\varphi(e_j) = 1$, a coordinatewise strictly
  decreasing function on $[0, \infty)^m$ ($m \ge 2$) cannot satisfy $\varphi(1, \dots, 1) = 1$;
  separable sums $\sum_{j=1}^m \varphi_0(x_j)$ scale by $(\varphi_0^{-1}(1/m))^{-1} \ne 1$ on
  constant tuples (`orliczWidthSumProfile_const_eq_div_phiInv`,
  `orliczWidthSumProfile_const_ne_halfWidth`). Identity recovery holds under
  $\varphi(1, \dots, 1) = 1$ (`orliczWidthProfile_const_of_apply_one`).
- **Section 3, Lemma 3.3 (line 341)**: The proof writes
  $b(+_\phi(K_1, \dots, K_m), A^t u) = b(+_\phi(K_1, \dots, K_m), u)$ directly instead of
  identifying $b(A Q, u) = b(Q, A^t u)$ (`halfWidth_image_eq_orliczWidthProfile`).
- **Section 4, Lemma 4.1 (lines 443–481)**: Line 444 states $K +_\phi \varepsilon \cdot L \in
  \mathcal{K}^n$ whereas line 480 concludes star-body membership $\in \mathcal{S}^n$. For any
  strictly convex $\varphi_1 \in \Phi$, any $\varphi_2 \in \Phi$, and any $\varepsilon > 0$,
  $K = [-1, 1] \times [-2, 2]$ and $L = [-2, 2] \times [-1, 1]$ admit no realizing origin convex
  body (`not_exists_isOriginConvexBody_orliczWidthPerturb_finTwo`).
- **Section 4, Lemma 4.8 (lines 579–598, eq. 4.8)**: The paper asserts
  $A_{\phi, i}(AK, AL) = A_{\phi, i}(K, L)$ for all $A \in \mathrm{SL}(n)$. While
  `orliczMixedWidthIntegral` is $\mathrm{O}(n)$-invariant
  (`orliczMixedWidthIntegral_image_linearIsometryEquiv`), it fails $\mathrm{SL}(2)$-invariance on
  the unit disk $B$ and $A = \mathrm{diag}(2, 1/2)$ for every $\varphi \in \Phi$
  (`exists_sl2_orliczMixedWidthIntegral_ne`).
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2103_09751

/-! ### Private analytic and geometric helpers -/

private lemma sphere_ne_zero {n : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u.1 ≠ 0 := fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere u

private def unitSphereDir {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma norm_smul_unitSphereDir {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖x‖ • (unitSphereDir hx).1 = x := by
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma halfWidth_pos_of_ne_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < halfWidth K x := by
  rw [halfWidth_def]
  linarith [hK.supportFun_pos hx, hK.supportFun_pos (neg_ne_zero.mpr hx)]

private lemma adjoint_ne_zero_of_ne_zero {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    A.toContinuousLinearMap.adjoint x ≠ 0 := by
  intro h0
  have hinner : ⟪A.symm x, A.toContinuousLinearMap.adjoint x⟫ = 0 := by
    rw [h0, inner_zero_right]
  rw [ContinuousLinearMap.adjoint_inner_right] at hinner
  change ⟪A (A.symm x), x⟫ = 0 at hinner
  rw [A.apply_symm_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner
  exact hx hinner

private lemma tendsto_integral_of_tendstoUniformly {ι α : Type*} {l : Filter ι}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : ι → α → ℝ} {G : α → ℝ}
    (hF_int : ∀ᶠ m in l, Integrable (F m) μ) (hG_int : Integrable G μ)
    (hunif : TendstoUniformly F G l) :
    Tendsto (fun m ↦ ∫ u, F m u ∂μ) l (𝓝 (∫ u, G u ∂μ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  by_cases hμ : μ univ = 0
  · exact hF_int.mono fun m _ ↦ by simp [Measure.measure_univ_eq_zero.mp hμ, hε]
  · have hμ_pos : 0 < μ.real univ := ENNReal.toReal_pos hμ (measure_lt_top μ univ).ne
    filter_upwards [hF_int, (Metric.tendstoUniformly_iff.mp hunif) _
      (div_pos hε (mul_pos two_pos hμ_pos))] with m hm_int hm_unif
    have hsub : ‖∫ u, F m u ∂μ - ∫ u, G u ∂μ‖ ≤ ε / 2 := calc
      ‖∫ u, F m u ∂μ - ∫ u, G u ∂μ‖
          = ‖∫ u, (F m u - G u) ∂μ‖ := by rw [integral_sub hm_int hG_int]
      _ ≤ ∫ u, ‖F m u - G u‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / (2 * μ.real univ)) ∂μ := integral_mono (hm_int.sub hG_int).norm
            (integrable_const _) fun u ↦ ((dist_comm (G u) (F m u)).symm ▸ hm_unif u).le
      _ = ε / 2 := by rw [integral_const, smul_eq_mul, mul_comm]; field_simp [hμ_pos.ne']
    rw [Real.dist_eq, ← Real.norm_eq_abs]; exact hsub.trans_lt (half_lt_self hε)

private lemma supportFun_eq_halfWidth_of_symm {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hsym : -K = K) (x : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun K x = halfWidth K x := by
  have hneg : Convex.supportFun K (-x) = Convex.supportFun K x := by
    rw [← Convex.supportFun_neg, hsym]
  rw [halfWidth_def, hneg]; ring

private lemma halfWidth_eq_of_forall_sphere_le_extend {n : ℕ}
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, halfWidth K u.1 ≤ halfWidth L u.1)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfWidth K x ≤ halfWidth L x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hK.nonempty, hL.nonempty]
  · let u := unitSphereDir hx
    rw [← norm_smul_unitSphereDir hx,
      halfWidth_smul_nonneg hK.nonempty hK.isBounded (norm_nonneg x),
      halfWidth_smul_nonneg hL.nonempty hL.isBounded (norm_nonneg x)]
    exact mul_le_mul_of_nonneg_left (hle u) (norm_nonneg x)

private lemma halfWidth_pair_mem_box {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (halfWidth K u.1, halfWidth L u.1) ∈
      Set.Icc (min (minHalfWidth K) (minHalfWidth L)) (max (maxHalfWidth K) (maxHalfWidth L)) ×ˢ
      Set.Icc (min (minHalfWidth K) (minHalfWidth L)) (max (maxHalfWidth K) (maxHalfWidth L)) :=
  ⟨⟨(min_le_left _ _).trans (minHalfWidth_le_halfWidth hK u),
    (halfWidth_le_maxHalfWidth hK u).trans (le_max_left _ _)⟩,
   ⟨(min_le_right _ _).trans (minHalfWidth_le_halfWidth hL u),
    (halfWidth_le_maxHalfWidth hL u).trans (le_max_right _ _)⟩⟩

private lemma tendstoUniformly_pow_of_bdd {α ι : Type*} {l : Filter ι}
    {f : ι → α → ℝ} {f₀ : α → ℝ} (hf : TendstoUniformly f f₀ l)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x, |f₀ x| ≤ B) :
    ∀ k : ℕ, TendstoUniformly (fun i x ↦ f i x ^ k) (fun x ↦ f₀ x ^ k) l
  | 0 => Metric.tendstoUniformly_iff.mpr fun _ hε ↦ Filter.Eventually.of_forall fun _ _ ↦ by simpa
  | k + 1 => by
      have ih := tendstoUniformly_pow_of_bdd hf hB₀ hB k
      rw [Metric.tendstoUniformly_iff] at ih hf ⊢
      intro ε hε
      let C : ℝ := B ^ k + B + 1
      have hC_pos : 0 < C := by positivity
      let η : ℝ := min 1 (ε / (2 * C))
      have hη : 0 < η := lt_min zero_lt_one (by positivity)
      filter_upwards [ih η hη, hf η hη] with i hih hfi x
      have hdf : |f₀ x - f i x| < η := by simpa [Real.dist_eq] using hfi x
      have hdk : |f₀ x ^ k - f i x ^ k| < η := by simpa [Real.dist_eq] using hih x
      have hfi_le : |f i x| ≤ B + 1 := by
        have h := abs_add_le (f i x - f₀ x) (f₀ x)
        rw [sub_add_cancel, abs_sub_comm] at h
        linarith [hB x, min_le_left (1 : ℝ) (ε / (2 * C))]
      have hBk : |f₀ x ^ k| ≤ B ^ k := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) k
      have hprod : |f₀ x ^ (k + 1) - f i x ^ (k + 1)| ≤
          B ^ k * |f₀ x - f i x| + (B + 1) * |f₀ x ^ k - f i x ^ k| := calc
        |f₀ x ^ (k + 1) - f i x ^ (k + 1)|
            = |f₀ x ^ k * (f₀ x - f i x) + f i x * (f₀ x ^ k - f i x ^ k)| := by
                rw [pow_succ, pow_succ]; ring_nf
        _ ≤ |f₀ x ^ k| * |f₀ x - f i x| + |f i x| * |f₀ x ^ k - f i x ^ k| := by
              simpa [abs_mul] using
                abs_add_le (f₀ x ^ k * (f₀ x - f i x)) (f i x * (f₀ x ^ k - f i x ^ k))
        _ ≤ B ^ k * |f₀ x - f i x| + (B + 1) * |f₀ x ^ k - f i x ^ k| :=
              add_le_add (mul_le_mul_of_nonneg_right hBk (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hfi_le (abs_nonneg _))
      have hηC : C * η ≤ ε / 2 := calc
        C * η ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
        _ = ε / 2 := by field_simp [hC_pos.ne']
      have h1 : B ^ k * |f₀ x - f i x| ≤ B ^ k * η :=
        mul_le_mul_of_nonneg_left hdf.le (pow_nonneg hB₀ k)
      have h2 : (B + 1) * |f₀ x ^ k - f i x ^ k| < (B + 1) * η :=
        mul_lt_mul_of_pos_left hdk (by positivity)
      rw [Real.dist_eq]
      calc |f₀ x ^ (k + 1) - f i x ^ (k + 1)|
          ≤ B ^ k * |f₀ x - f i x| + (B + 1) * |f₀ x ^ k - f i x ^ k| := hprod
        _ < (B ^ k + B + 1) * η := by linarith
        _ = C * η := rfl
        _ ≤ ε / 2 := hηC
        _ < ε := half_lt_self hε

/-! ### Orlicz Width Addition and Separable Sums -/

/-- The $1$-homogeneous directional extension of the Orlicz width addition of $K_1, \dots, K_m$
under $\varphi : (\mathrm{Fin}\, m \to \mathbb{R}) \to \mathbb{R}$, given by
`orliczRayRoot φ (fun j ↦ halfWidth (K j) x)`. -/
@[expose, nolint defsWithUnderscore]
def orliczWidthExt {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  orliczRayRoot φ (fun j ↦ halfWidth (K j) x)

/-- Definitional unfolding of `orliczWidthExt`. -/
theorem orliczWidthExt_def {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    orliczWidthExt φ K x = orliczRayRoot φ (fun j ↦ halfWidth (K j) x) := rfl

/-- Strict positivity of `orliczWidthExt φ K x` for $\varphi \in \Phi_m$, origin convex bodies
$K_j$, and $x \ne 0$. -/
theorem orliczWidthExt_pos {n m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < orliczWidthExt φ K x := by
  rw [orliczWidthExt_def]
  exact hφ.orliczRayRoot_pos fun j ↦ halfWidth_pos_of_ne_zero (hK j) hx

/-- Directional evenness of `orliczWidthExt`: `orliczWidthExt φ K (-x) = orliczWidthExt φ K x`. -/
theorem orliczWidthExt_neg {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    orliczWidthExt φ K (-x) = orliczWidthExt φ K x := by
  simp only [orliczWidthExt_def, halfWidth_neg_right]

/-- The spherical Orlicz width profile of $K_1, \dots, K_m$ under $\varphi$ on the unit sphere
$S^{n-1}$. -/
@[expose, nolint defsWithUnderscore]
def orliczWidthProfile {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  orliczWidthExt φ K u.1

/-- Definitional unfolding of `orliczWidthProfile`. -/
theorem orliczWidthProfile_def {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthProfile φ K u = orliczWidthExt φ K u.1 := rfl

/-- Supremum characterization of `orliczWidthProfile`:
`orliczWidthProfile φ K u = sSup {t : ℝ | 0 < t ∧ φ (fun j ↦ halfWidth (K j) u.1 / t) ≤ 1}`. -/
theorem orliczWidthProfile_eq_sSup {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthProfile φ K u =
      sSup {t : ℝ | 0 < t ∧ φ (fun j ↦ halfWidth (K j) u.1 / t) ≤ 1} := by
  rw [orliczWidthProfile_def, orliczWidthExt_def, orliczRayRoot_def]

/-- Strict positivity of `orliczWidthProfile φ K u` on $S^{n-1}$ for $\varphi \in \Phi_m$ and
origin convex bodies $K_j$. -/
theorem orliczWidthProfile_pos {n m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < orliczWidthProfile φ K u :=
  orliczWidthExt_pos hφ hK (sphere_ne_zero u)

/-- Implicit equation satisfied by `orliczWidthProfile φ K u` for $\varphi \in \Phi_m$ and origin
convex bodies $K_j$: $\varphi(b(K_1, u) / w(u), \dots, b(K_m, u) / w(u)) = 1$. -/
theorem apply_div_orliczWidthProfile_eq_one {n m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : MemPhiMulti φ) {K : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    φ (fun j ↦ halfWidth (K j) u.1 / orliczWidthProfile φ K u) = 1 := by
  rw [orliczWidthProfile_def, orliczWidthExt_def]
  exact hφ.apply_div_orliczRayRoot fun j ↦ halfWidth_pos_of_isOriginConvexBody (hK j) u

/-- Antipodal symmetry of `orliczWidthProfile`: `orliczWidthProfile φ K (-u) =
orliczWidthProfile φ K u`. -/
theorem orliczWidthProfile_neg {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthProfile φ K (-u) = orliczWidthProfile φ K u := by
  rw [orliczWidthProfile_def, orliczWidthProfile_def, coe_neg_sphere, orliczWidthExt_neg]

/-- Continuity of `orliczWidthProfile φ K` on the unit sphere $S^{n-1}$ for $\varphi \in \Phi_m$
and origin convex bodies $K_j$. -/
theorem continuous_orliczWidthProfile {n m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ j, Convex.IsOriginConvexBody (K j)) :
    Continuous (orliczWidthProfile φ K) :=
  hφ.continuousOn_orliczRayRoot.comp_continuous
    (continuous_pi fun j ↦ continuous_halfWidth_sphere (hK j))
    fun u j ↦ halfWidth_pos_of_isOriginConvexBody (hK j) u

/-- The star-shaped set in $\mathbb{R}^n$ whose radial function on $S^{n-1}$ is
`orliczWidthProfile φ K`. -/
@[expose, nolint defsWithUnderscore]
def orliczWidthStarBody {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  Convex.starSetOfSphereFun (orliczWidthProfile φ K)

/-- Definitional unfolding of `orliczWidthStarBody`. -/
theorem orliczWidthStarBody_def {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    orliczWidthStarBody φ K = Convex.starSetOfSphereFun (orliczWidthProfile φ K) := rfl

/-- `orliczWidthStarBody φ K` is a star body (`Convex.IsStarBody`) for $\varphi \in \Phi_m$ and
origin convex bodies $K_j$. -/
theorem isStarBody_orliczWidthStarBody {n m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ j, Convex.IsOriginConvexBody (K j)) :
    Convex.IsStarBody (orliczWidthStarBody φ K) :=
  Convex.isStarBody_starSetOfSphereFun (continuous_orliczWidthProfile hφ hK)
    (orliczWidthProfile_pos hφ hK)

/-- Recovery of `orliczWidthProfile φ K u` as the radial function of `orliczWidthStarBody φ K`. -/
theorem radialFun_orliczWidthStarBody {n m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Convex.radialFun (orliczWidthStarBody φ K) u.1 = orliczWidthProfile φ K u :=
  Convex.radialFun_starSetOfSphereFun (fun v ↦ (orliczWidthProfile_pos hφ hK v).le) u

/-- Separable Orlicz width addition profile corresponding to $\sum_{j=1}^m \varphi_j(x_j)$. -/
@[expose, nolint defsWithUnderscore]
def orliczWidthSumProfile {n m : ℕ} (φ : Fin m → ℝ → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  orliczWidthProfile (fun x ↦ ∑ j, φ j (x j)) K u

/-- Definitional unfolding of `orliczWidthSumProfile`. -/
theorem orliczWidthSumProfile_def {n m : ℕ} (φ : Fin m → ℝ → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthSumProfile φ K u = orliczWidthProfile (fun x ↦ ∑ j, φ j (x j)) K u := rfl

/-- Supremum characterization of `orliczWidthSumProfile`. -/
theorem orliczWidthSumProfile_eq_sSup {n m : ℕ} (φ : Fin m → ℝ → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthSumProfile φ K u =
      sSup {t : ℝ | 0 < t ∧ ∑ j : Fin m, φ j (halfWidth (K j) u.1 / t) ≤ 1} := by
  rw [orliczWidthSumProfile_def, orliczWidthProfile_eq_sSup]

/-- Strict positivity of `orliczWidthSumProfile` for $m > 0$, $\varphi_j \in \Phi$, and origin
convex bodies $K_j$. -/
theorem orliczWidthSumProfile_pos {n m : ℕ} (hm : 0 < m) {φ : Fin m → ℝ → ℝ}
    (hφ : ∀ j, MemPhi (φ j)) {K : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j)) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < orliczWidthSumProfile φ K u := orliczWidthProfile_pos (memPhiMulti_sum hm hφ) hK u

/-- Implicit normalization equation for `orliczWidthSumProfile`:
$\sum_{j=1}^m \varphi_j(b(K_j, u) / w(u)) = 1$. -/
theorem sum_apply_div_orliczWidthSumProfile_eq_one {n m : ℕ} (hm : 0 < m)
    {φ : Fin m → ℝ → ℝ} (hφ : ∀ j, MemPhi (φ j))
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ j : Fin m, φ j (halfWidth (K j) u.1 / orliczWidthSumProfile φ K u) = 1 :=
  apply_div_orliczWidthProfile_eq_one (memPhiMulti_sum hm hφ) hK u

/-- Continuity of `orliczWidthSumProfile φ K` on $S^{n-1}$. -/
theorem continuous_orliczWidthSumProfile {n m : ℕ} (hm : 0 < m) {φ : Fin m → ℝ → ℝ}
    (hφ : ∀ j, MemPhi (φ j)) {K : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j)) : Continuous (orliczWidthSumProfile φ K) :=
  continuous_orliczWidthProfile (memPhiMulti_sum hm hφ) hK

/-! ### Monotonicity and Identity Property -/

/-- Monotonicity of `orliczWidthProfile`: if $K_j \subseteq L_j$ for all $j$, then
`orliczWidthProfile φ K u ≤ orliczWidthProfile φ L u` on $S^{n-1}$. -/
theorem orliczWidthProfile_mono {n m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K L : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j)) (hL : ∀ j, Convex.IsOriginConvexBody (L j))
    (hKL : ∀ j, K j ⊆ L j) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthProfile φ K u ≤ orliczWidthProfile φ L u := by
  rw [orliczWidthProfile_def, orliczWidthProfile_def, orliczWidthExt_def, orliczWidthExt_def]
  exact hφ.orliczRayRoot_mono (fun j ↦ halfWidth_pos_of_isOriginConvexBody (hK j) u)
    fun j ↦ halfWidth_mono (hK j).nonempty (hL j).isBounded (hKL j) u.1

/-- Monotonicity of `orliczWidthStarBody`: if $K_j \subseteq L_j$ for all $j$, then
`orliczWidthStarBody φ K ⊆ orliczWidthStarBody φ L`. -/
theorem orliczWidthStarBody_mono {n m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K L : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j)) (hL : ∀ j, Convex.IsOriginConvexBody (L j))
    (hKL : ∀ j, K j ⊆ L j) :
    orliczWidthStarBody φ K ⊆ orliczWidthStarBody φ L :=
  fun _ hx u hxu ↦ (hx u hxu).trans (orliczWidthProfile_mono hφ hK hL hKL u)

/-- Monotonicity on central symmetrals for convex bodies realizing `orliczWidthProfile`: if
$K_j \subseteq L_j$ for all $j$ and $Q_1, Q_2$ realize `orliczWidthProfile φ K` and
`orliczWidthProfile φ L`, then `centralSymmetral Q₁ ⊆ centralSymmetral Q₂`. -/
theorem centralSymmetral_subset_of_orliczWidthProfile_mono {n m : ℕ}
    {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K L : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j)) (hL : ∀ j, Convex.IsOriginConvexBody (L j))
    (hKL : ∀ j, K j ⊆ L j) {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hQ₁ : Convex.IsOriginConvexBody Q₁) (hQ₂ : Convex.IsOriginConvexBody Q₂)
    (hw₁ : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q₁ u.1 = orliczWidthProfile φ K u)
    (hw₂ : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q₂ u.1 = orliczWidthProfile φ L u) :
    centralSymmetral Q₁ ⊆ centralSymmetral Q₂ := by
  have hQ₁c := isOriginConvexBody_centralSymmetral hQ₁
  have hQ₂c := isOriginConvexBody_centralSymmetral hQ₂
  intro y hy
  rw [Convex.mem_iff_forall_inner_le_supportFun hQ₂c.isClosed hQ₂c.convex hQ₂c.nonempty
    hQ₂c.isBounded]
  intro x
  have hinner := Convex.inner_le_supportFun hQ₁c.isBounded hy x
  rw [supportFun_centralSymmetral hQ₁.nonempty hQ₁.isBounded] at hinner
  rw [supportFun_centralSymmetral hQ₂.nonempty hQ₂.isBounded]
  refine hinner.trans (halfWidth_eq_of_forall_sphere_le_extend hQ₁ hQ₂ (fun u ↦ ?_) x)
  rw [hw₁ u, hw₂ u]; exact orliczWidthProfile_mono hφ hK hL hKL u

/-- Identity property under diagonal normalization: if $\varphi(1, \dots, 1) = 1$, then
`orliczWidthProfile φ (fun _ ↦ K) u = halfWidth K u.1`. -/
theorem orliczWidthProfile_const_of_apply_one {n m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : MemPhiMulti φ) (hone : φ (fun _ ↦ 1) = 1)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthProfile φ (fun _ ↦ K) u = halfWidth K u.1 := by
  rw [orliczWidthProfile_def, orliczWidthExt_def]
  exact hφ.orliczRayRoot_const_of_apply_one (halfWidth_pos_of_isOriginConvexBody hK u) hone

/-- Realizing-body identity property for origin-symmetric convex bodies when
$\varphi(1, \dots, 1) = 1$. -/
theorem eq_of_halfWidth_eq_orliczWidthProfile_const_of_symm {n m : ℕ}
    {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ) (hone : φ (fun _ ↦ 1) = 1)
    {K Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hQ : Convex.IsOriginConvexBody Q)
    (hsymK : -K = K) (hsymQ : -Q = Q)
    (hQw : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 = orliczWidthProfile φ (fun _ ↦ K) u) :
    Q = K := by
  refine eq_of_forall_sphere_halfWidth_eq_of_symm hQ hK hsymQ hsymK fun u ↦ ?_
  rw [hQw u, orliczWidthProfile_const_of_apply_one hφ hone hK u]

/-- Exact scaling formula on constant tuples for separable sums $\sum_{j=1}^m \varphi_0(x_j)$:
`orliczWidthSumProfile (fun _ ↦ φ₀) (fun _ ↦ K) u = halfWidth K u.1 / phiInv φ₀ (1 / (m : ℝ))`. -/
theorem orliczWidthSumProfile_const_eq_div_phiInv {n m : ℕ} (hm : 0 < m)
    {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthSumProfile (fun _ : Fin m ↦ φ₀) (fun _ : Fin m ↦ K) u =
      halfWidth K u.1 / phiInv φ₀ (1 / (m : ℝ)) := by
  rw [orliczWidthSumProfile_def, orliczWidthProfile_def, orliczWidthExt_def]
  exact orliczRayRoot_sum_const hm hφ (halfWidth_pos_of_isOriginConvexBody hK u)

/-- For $m \ge 2$, $n > 0$, $\varphi_0 \in \Phi$, and any origin convex body $K$, the unnormalized
separable sum profile `orliczWidthSumProfile (fun _ ↦ φ₀) (fun _ ↦ K)` differs from
`halfWidth K` on the unit sphere (scaling by $(\varphi_0^{-1}(1/m))^{-1} \ne 1$). -/
theorem orliczWidthSumProfile_const_ne_halfWidth {n m : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      orliczWidthSumProfile (fun _ : Fin m ↦ φ₀) (fun _ : Fin m ↦ K) u ≠ halfWidth K u.1 := by
  obtain ⟨u⟩ := nonempty_sphere_of_pos hn
  refine ⟨u, ?_⟩
  rw [orliczWidthSumProfile_const_eq_div_phiInv (by omega) hφ hK u, div_eq_mul_inv]
  have hne : (phiInv φ₀ (1 / (m : ℝ)))⁻¹ ≠ 1 := by
    simpa [orliczRayRoot_sum_ones (by omega : 0 < m) hφ] using
      orliczRayRoot_sum_ones_ne_one hm hφ
  have hpos := halfWidth_pos_of_isOriginConvexBody hK u
  intro heq
  exact hne (mul_left_cancel₀ hpos.ne' (heq.trans (mul_one _).symm))

/-! ### $\mathrm{GL}(n)$ Covariance, Implicit Characterization, and Sandwich Bounds -/

/-- Positive $1$-homogeneity of `orliczWidthExt` in direction:
`orliczWidthExt φ K (r • x) = r * orliczWidthExt φ K x` for $r > 0$ and $x \ne 0$. -/
theorem orliczWidthExt_smul_pos {n m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    orliczWidthExt φ K (r • x) = r * orliczWidthExt φ K x := by
  rw [orliczWidthExt_def, orliczWidthExt_def,
    show (fun j : Fin m ↦ halfWidth (K j) (r • x)) = r • (fun j : Fin m ↦ halfWidth (K j) x) from by
      ext j; exact halfWidth_smul_nonneg (hK j).nonempty (hK j).isBounded hr.le x]
  exact hφ.orliczRayRoot_smul_pos (fun j ↦ halfWidth_pos_of_ne_zero (hK j) hx) hr

/-- Adjoint pullback covariance of `orliczWidthExt` under invertible linear maps $A \in
\mathrm{GL}(n)$: `orliczWidthExt φ (fun j ↦ A '' K j) x =
orliczWidthExt φ K (A.toContinuousLinearMap.adjoint x)`. -/
theorem orliczWidthExt_image_linearEquiv {n m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (K : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    orliczWidthExt φ (fun j ↦ A '' K j) x =
      orliczWidthExt φ K (A.toContinuousLinearMap.adjoint x) := by
  rw [orliczWidthExt_def, orliczWidthExt_def]; congr 1; ext j
  exact halfWidth_image_linearEquiv A (K j) x

/-- Realizing-convex-body $\mathrm{GL}(n)$ covariance: if $Q$ is an origin convex body whose
half-width on $S^{n-1}$ equals `orliczWidthProfile φ K`, then $A Q$ is an origin convex body whose
half-width on $S^{n-1}$ equals `orliczWidthProfile φ (fun j ↦ A '' K j)`. -/
theorem halfWidth_image_eq_orliczWidthProfile {n m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : MemPhiMulti φ) {K : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsOriginConvexBody Q)
    (hQw : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 = orliczWidthProfile φ K u)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Convex.IsOriginConvexBody (A '' Q) ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        halfWidth (A '' Q) u.1 = orliczWidthProfile φ (fun j ↦ A '' K j) u := by
  refine ⟨isOriginConvexBody_image_linearEquiv hQ A, fun u ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := A.toContinuousLinearMap.adjoint u.1
  have hv : v ≠ 0 := adjoint_ne_zero_of_ne_zero A (sphere_ne_zero u)
  let u' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := unitSphereDir hv
  rw [halfWidth_image_linearEquiv A Q u.1, orliczWidthProfile_def,
    orliczWidthExt_image_linearEquiv φ K A u.1]
  change halfWidth Q v = orliczWidthExt φ K v
  rw [← norm_smul_unitSphereDir hv, halfWidth_smul_nonneg hQ.nonempty hQ.isBounded (norm_nonneg v),
    orliczWidthExt_smul_pos hφ hK (norm_pos_iff.mpr hv) (sphere_ne_zero u'),
    hQw u', orliczWidthProfile_def]

/-- Implicit uniqueness characterization for `orliczWidthProfile`. -/
theorem apply_div_eq_one_iff_orliczWidthProfile_eq {n m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : MemPhiMulti φ) {K : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : 0 < t) :
    φ (fun j ↦ halfWidth (K j) u.1 / t) = 1 ↔ orliczWidthProfile φ K u = t := by
  rw [orliczWidthProfile_def, orliczWidthExt_def]
  exact hφ.apply_div_eq_one_iff (fun j ↦ halfWidth_pos_of_isOriginConvexBody (hK j) u) ht

/-- Implicit uniqueness characterization for the diagonal separable Orlicz width sum. -/
theorem sum_phi_div_eq_one_iff_orliczWidthSumProfile_eq {n m : ℕ} (hm : 0 < m)
    {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀) {K : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : 0 < t) :
    (∑ j : Fin m, φ₀ (halfWidth (K j) u.1 / t) = 1) ↔
      orliczWidthSumProfile (fun _ ↦ φ₀) K u = t :=
  apply_div_eq_one_iff_orliczWidthProfile_eq (memPhiMulti_sum hm fun _ ↦ hφ) hK u ht

/-- Uniform sandwich bounds for `orliczWidthSumProfile`:
$(\inf_j r_{K_j}) / \varphi_0^{-1}(1/m) \le w(u) \le (\sup_j R_{K_j}) / \varphi_0^{-1}(1/m)$. -/
theorem orliczWidthSumProfile_bounds {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hK : ∀ j, Convex.IsOriginConvexBody (K j))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (⨅ j : Fin m, minHalfWidth (K j)) / phiInv φ₀ (1 / (m : ℝ)) ≤
        orliczWidthSumProfile (fun _ ↦ φ₀) K u ∧
      orliczWidthSumProfile (fun _ ↦ φ₀) K u ≤
        (⨆ j : Fin m, maxHalfWidth (K j)) / phiInv φ₀ (1 / (m : ℝ)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hinf_pos : 0 < ⨅ j : Fin m, minHalfWidth (K j) :=
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ minHalfWidth_pos hn (hK j)).trans_le
      (le_ciInf fun j ↦ Finset.inf'_le (fun k ↦ minHalfWidth (K k)) (Finset.mem_univ j))
  have hr_le : ∀ j : Fin m, (⨅ k : Fin m, minHalfWidth (K k)) ≤ halfWidth (K j) u.1 := fun j ↦
    (ciInf_le (Set.finite_range _).bddBelow j).trans (minHalfWidth_le_halfWidth (hK j) u)
  have hR_le : ∀ j : Fin m, halfWidth (K j) u.1 ≤ ⨆ k : Fin m, maxHalfWidth (K k) := fun j ↦
    (halfWidth_le_maxHalfWidth (hK j) u).trans
      (le_ciSup (Set.finite_range (fun k : Fin m ↦ maxHalfWidth (K k))).bddAbove j)
  rw [orliczWidthSumProfile_def, orliczWidthProfile_def, orliczWidthExt_def]
  exact orliczRayRoot_sum_const_bounds hm hφ hinf_pos hr_le hR_le

/-! ### Hausdorff Continuity and Orlicz Linear/Perturbation Profiles -/

/-- Uniform Hausdorff continuity of `orliczWidthProfile`: if `K i j → K₀ j` in the Hausdorff
metric for each $j$, then `orliczWidthProfile φ (K i)` converges uniformly on $S^{n-1}$ to
`orliczWidthProfile φ K₀`. -/
theorem tendstoUniformly_orliczWidthProfile_of_hausdorffDist {n m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : MemPhiMulti φ) {K : ℕ → Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {K₀ : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ i j, Convex.IsOriginConvexBody (K i j))
    (hK₀ : ∀ j, Convex.IsOriginConvexBody (K₀ j))
    (htend : ∀ j, Filter.Tendsto (fun i : ℕ ↦ Metric.hausdorffDist (K i j) (K₀ j))
      Filter.atTop (nhds 0)) :
    TendstoUniformly (fun i u ↦ orliczWidthProfile φ (K i) u)
      (orliczWidthProfile φ K₀) Filter.atTop := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Metric.tendstoUniformly_iff]; intro ε _
    exact Filter.Eventually.of_forall fun _ u ↦
      False.elim (sphere_ne_zero u (Subsingleton.elim _ _))
  · have : Nonempty (Fin m) := ⟨⟨0, hφ.dim_pos⟩⟩
    have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
    let r₀ : ℝ := Finset.univ.inf' hne_fin fun j ↦ minHalfWidth (K₀ j)
    let R₀ : ℝ := Finset.univ.sup' hne_fin fun j ↦ maxHalfWidth (K₀ j)
    have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hne_fin).mpr fun j _ ↦ minHalfWidth_pos hn (hK₀ j)
    have hK₀_bounds : ∀ j (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        r₀ ≤ halfWidth (K₀ j) u.1 ∧ halfWidth (K₀ j) u.1 ≤ R₀ := fun j u ↦
      ⟨(Finset.inf'_le (fun k ↦ minHalfWidth (K₀ k)) (Finset.mem_univ j)).trans
          (minHalfWidth_le_halfWidth (hK₀ j) u),
        (halfWidth_le_maxHalfWidth (hK₀ j) u).trans
          (Finset.le_sup' (fun k ↦ maxHalfWidth (K₀ k)) (Finset.mem_univ j))⟩
    let r : ℝ := r₀ / 2
    let R : ℝ := R₀ + r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    let B : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc r R
    have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hB_sub : B ⊆ {a : Fin m → ℝ | ∀ j, 0 < a j} :=
      fun a ha j ↦ hr_pos.trans_le (ha j (Set.mem_univ j)).1
    have huc := Metric.uniformContinuousOn_iff.mp
      (hB_cpt.uniformContinuousOn_of_continuous (hφ.continuousOn_orliczRayRoot.mono hB_sub))
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := huc ε hε
    let δ : ℝ := min (r₀ / 2) η
    have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) hη_pos
    have hev : ∀ᶠ i : ℕ in Filter.atTop,
        ∀ j : Fin m, Metric.hausdorffDist (K i j) (K₀ j) < δ := by
      rw [Filter.eventually_all]; intro j
      refine ((Metric.tendsto_nhds.mp (htend j)) δ hδ_pos).mono fun i hi ↦ ?_
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hi
    filter_upwards [hev] with i hi u
    let a : Fin m → ℝ := fun j ↦ halfWidth (K i j) u.1
    let b : Fin m → ℝ := fun j ↦ halfWidth (K₀ j) u.1
    have ha_mem : a ∈ B := fun j _ ↦ by
      have hdiff : |a j - b j| < r₀ / 2 :=
        (abs_halfWidth_sub_le_hausdorffDist (hK i j) (hK₀ j) u).trans_lt
          ((hi j).trans_le (min_le_left _ _))
      have hb_j := hK₀_bounds j u; dsimp only [r, R]
      exact ⟨by linarith [(abs_lt.mp hdiff).1], by linarith [(abs_lt.mp hdiff).2]⟩
    have hb_mem : b ∈ B := fun j _ ↦ by
      have hb_j := hK₀_bounds j u; dsimp only [r, R]; exact ⟨by linarith, by linarith⟩
    have hdist_ab : dist a b < η := by
      rw [dist_pi_lt_iff hη_pos]; intro j; rw [Real.dist_eq]
      exact (abs_halfWidth_sub_le_hausdorffDist (hK i j) (hK₀ j) u).trans_lt
        ((hi j).trans_le (min_le_right _ _))
    rw [orliczWidthProfile_def, orliczWidthProfile_def, orliczWidthExt_def, orliczWidthExt_def,
      dist_comm]
    exact hη a ha_mem b hb_mem hdist_ab

/-- Orlicz width linear combination profile $b(+_\phi(K, L, \alpha, \beta), u)$ on $S^{n-1}$. -/
@[expose, nolint defsWithUnderscore]
def orliczWidthLinearProfile {n : ℕ} (φ₁ φ₂ : ℝ → ℝ) (α β : ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  orliczWidthProfile (fun x : Fin 2 → ℝ ↦ α * φ₁ (x 0) + β * φ₂ (x 1)) ![K, L] u

/-- Definitional unfolding of `orliczWidthLinearProfile`. -/
theorem orliczWidthLinearProfile_def {n : ℕ} (φ₁ φ₂ : ℝ → ℝ) (α β : ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthLinearProfile φ₁ φ₂ α β K L u =
      orliczWidthProfile (fun x : Fin 2 → ℝ ↦ α * φ₁ (x 0) + β * φ₂ (x 1)) ![K, L] u := rfl

/-- Strict positivity of `orliczWidthLinearProfile` for $\varphi_1, \varphi_2 \in \Phi$,
$\alpha, \beta \ge 0$ with $\alpha + \beta > 0$, and origin convex bodies $K, L$. -/
theorem orliczWidthLinearProfile_pos {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < orliczWidthLinearProfile φ₁ φ₂ α β K L u :=
  orliczWidthProfile_pos (memPhiMulti_linearComb hφ₁ hφ₂ hα hβ hαβ)
    (Fin.forall_fin_two.mpr ⟨hK, hL⟩ : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j)) u

/-- Implicit equation satisfied by `orliczWidthLinearProfile`:
$\alpha \varphi_1(b(K, u) / w(u)) + \beta \varphi_2(b(L, u) / w(u)) = 1$. -/
theorem linearComb_apply_div_orliczWidthLinearProfile_eq_one {n : ℕ}
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    α * φ₁ (halfWidth K u.1 / orliczWidthLinearProfile φ₁ φ₂ α β K L u) +
      β * φ₂ (halfWidth L u.1 / orliczWidthLinearProfile φ₁ φ₂ α β K L u) = 1 :=
  apply_div_orliczWidthProfile_eq_one (memPhiMulti_linearComb hφ₁ hφ₂ hα hβ hαβ)
    (Fin.forall_fin_two.mpr ⟨hK, hL⟩ : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j)) u

/-- Continuity of `orliczWidthLinearProfile` on $S^{n-1}$. -/
theorem continuous_orliczWidthLinearProfile {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    Continuous (orliczWidthLinearProfile φ₁ φ₂ α β K L) :=
  continuous_orliczWidthProfile (memPhiMulti_linearComb hφ₁ hφ₂ hα hβ hαβ)
    (Fin.forall_fin_two.mpr ⟨hK, hL⟩ : ∀ j : Fin 2, Convex.IsOriginConvexBody (![K, L] j))

/-- Binary Orlicz width addition profile on $S^{n-1}$, defined as
`orliczWidthLinearProfile φ₁ φ₂ 1 1 K L u`. -/
@[expose, nolint defsWithUnderscore]
def orliczWidthAddProfile {n : ℕ} (φ₁ φ₂ : ℝ → ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  orliczWidthLinearProfile φ₁ φ₂ 1 1 K L u

/-- Definitional unfolding of `orliczWidthAddProfile`. -/
theorem orliczWidthAddProfile_def {n : ℕ} (φ₁ φ₂ : ℝ → ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthAddProfile φ₁ φ₂ K L u = orliczWidthLinearProfile φ₁ φ₂ 1 1 K L u := rfl

/-- Perturbed Orlicz width profile $u \mapsto \mathrm{orliczPerturbRoot}\,\varphi_1\,\varphi_2\,
\varepsilon\, b(K, u)\, b(L, u)$ on $S^{n-1}$, agreeing with
`orliczWidthLinearProfile φ₁ φ₂ 1 ε K L u` for $\varepsilon > 0$ and `halfWidth K u.1` for
$\varepsilon \le 0$. -/
@[expose, nolint defsWithUnderscore]
def orliczWidthPerturbProfile {n : ℕ} (φ₁ φ₂ : ℝ → ℝ) (ε : ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  orliczPerturbRoot φ₁ φ₂ ε (halfWidth K u.1) (halfWidth L u.1)

/-- Definitional unfolding of `orliczWidthPerturbProfile`. -/
theorem orliczWidthPerturbProfile_def {n : ℕ} (φ₁ φ₂ : ℝ → ℝ) (ε : ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthPerturbProfile φ₁ φ₂ ε K L u =
      orliczPerturbRoot φ₁ φ₂ ε (halfWidth K u.1) (halfWidth L u.1) := rfl

/-- For $\varepsilon > 0$, `orliczWidthPerturbProfile φ₁ φ₂ ε K L u` coincides with
`orliczWidthLinearProfile φ₁ φ₂ 1 ε K L u`. -/
theorem orliczWidthPerturbProfile_of_pos {n : ℕ} {φ₁ φ₂ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthPerturbProfile φ₁ φ₂ ε K L u = orliczWidthLinearProfile φ₁ φ₂ 1 ε K L u := by
  rw [orliczWidthPerturbProfile_def, orliczPerturbRoot_of_pos hε,
    orliczWidthLinearProfile_def, orliczWidthProfile_def, orliczWidthExt_def,
    show (fun x : Fin 2 → ℝ ↦ 1 * φ₁ (x 0) + ε * φ₂ (x 1)) =
      fun x : Fin 2 → ℝ ↦ φ₁ (x 0) + ε * φ₂ (x 1) from by ext x; simp [one_mul],
    show (fun j : Fin 2 ↦ halfWidth ((![K, L]) j) u.1) =
      ![halfWidth K u.1, halfWidth L u.1] from by ext j; fin_cases j <;> rfl]

/-- For $\varepsilon \le 0$, `orliczWidthPerturbProfile φ₁ φ₂ ε K L u = halfWidth K u.1`. -/
theorem orliczWidthPerturbProfile_of_nonpos {n : ℕ} {φ₁ φ₂ : ℝ → ℝ} {ε : ℝ} (hε : ε ≤ 0)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orliczWidthPerturbProfile φ₁ φ₂ ε K L u = halfWidth K u.1 := by
  rw [orliczWidthPerturbProfile_def, orliczPerturbRoot_of_nonpos hε]

/-- Strict positivity of `orliczWidthPerturbProfile` on $S^{n-1}$ for $\varphi_1, \varphi_2 \in
\Phi$, origin convex bodies $K, L$, and any $\varepsilon \in \mathbb{R}$. -/
theorem orliczWidthPerturbProfile_pos {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) (ε : ℝ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < orliczWidthPerturbProfile φ₁ φ₂ ε K L u :=
  orliczPerturbRoot_pos hφ₁ hφ₂
    (halfWidth_pos_of_isOriginConvexBody hK u) (halfWidth_pos_of_isOriginConvexBody hL u)

/-- Implicit equation satisfied by `orliczWidthPerturbProfile` when $\varepsilon > 0$. -/
theorem perturb_apply_div_orliczWidthPerturbProfile_eq_one {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) {ε : ℝ} (hε : 0 < ε)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    φ₁ (halfWidth K u.1 / orliczWidthPerturbProfile φ₁ φ₂ ε K L u) +
      ε * φ₂ (halfWidth L u.1 / orliczWidthPerturbProfile φ₁ φ₂ ε K L u) = 1 :=
  orliczPerturbRoot_eq hφ₁ hφ₂ hε
    (halfWidth_pos_of_isOriginConvexBody hK u) (halfWidth_pos_of_isOriginConvexBody hL u)

/-! ### Star-Body Continuity and Planar Non-Convexity Counterexample -/

/-- Continuity of `orliczWidthPerturbProfile φ₁ φ₂ ε K L` on the unit sphere $S^{n-1}$ for all
$\varepsilon \in \mathbb{R}$, $\varphi_1, \varphi_2 \in \Phi$, and origin convex bodies $K, L$. -/
theorem continuous_orliczWidthPerturbProfile {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) (ε : ℝ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    Continuous (orliczWidthPerturbProfile φ₁ φ₂ ε K L) := by
  rcases lt_or_ge 0 ε with hε | hε
  · rw [show orliczWidthPerturbProfile φ₁ φ₂ ε K L = orliczWidthLinearProfile φ₁ φ₂ 1 ε K L from
      funext fun u ↦ orliczWidthPerturbProfile_of_pos hε K L u]
    exact continuous_orliczWidthLinearProfile hφ₁ hφ₂ zero_le_one hε.le (by linarith) hK hL
  · rw [show orliczWidthPerturbProfile φ₁ φ₂ ε K L = fun u ↦ halfWidth K u.1 from
      funext fun u ↦ orliczWidthPerturbProfile_of_nonpos hε K L u]
    exact continuous_halfWidth_sphere hK

/-- For $\varphi_1, \varphi_2 \in \Phi$, origin convex bodies $K, L \subseteq \mathbb{R}^n$, and
any $\varepsilon \in \mathbb{R}$, the radial set defined by `orliczWidthPerturbProfile φ₁ φ₂ ε K L`
is a star body (`Convex.IsStarBody`). -/
theorem isStarBody_orliczWidthPerturbStarBody {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) (ε : ℝ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    Convex.IsStarBody (Convex.starSetOfSphereFun (orliczWidthPerturbProfile φ₁ φ₂ ε K L)) :=
  Convex.isStarBody_starSetOfSphereFun (continuous_orliczWidthPerturbProfile hφ₁ hφ₂ ε hK hL)
    (orliczWidthPerturbProfile_pos hφ₁ hφ₂ ε hK hL)

/-- **Planar non-convexity counterexample for perturbed Orlicz width addition**: for ANY
$\varphi_1, \varphi_2 \in \Phi$ with $\varphi_1$ strictly convex on $(0, \infty)$ and ANY
$\varepsilon > 0$, the origin convex bodies $K = [-1, 1] \times [-2, 2]$ and
$L = [-2, 2] \times [-1, 1]$ in $\mathbb{R}^2$ admit no origin convex body $Q \subseteq
\mathbb{R}^2$ whose half-width on $S^1$ equals `orliczWidthPerturbProfile φ₁ φ₂ ε K L`. -/
theorem not_exists_isOriginConvexBody_orliczWidthPerturb_finTwo
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₁_strict : StrictConvexOn ℝ (Set.Ioi 0) φ₁)
    (hφ₂ : MemPhi φ₂) {ε : ℝ} (hε : 0 < ε) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 2}
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 2 ∧ |x 1| ≤ 1}
    Convex.IsOriginConvexBody K ∧ Convex.IsOriginConvexBody L ∧
      ¬ ∃ Q : Set (EuclideanSpace ℝ (Fin 2)), Convex.IsOriginConvexBody Q ∧
        ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          halfWidth Q u.1 = orliczWidthPerturbProfile φ₁ φ₂ ε K L u := by
  dsimp only
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 2}
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 2 ∧ |x 1| ≤ 1}
  refine ⟨isOriginConvexBody_box_finTwo zero_lt_one two_pos,
    isOriginConvexBody_box_finTwo two_pos zero_lt_one, ?_⟩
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
    rw [halfWidth_box_finTwo zero_lt_one two_pos]; simp [u₀, e₀]
  have hbL0 : halfWidth L u₀.1 = 2 := by
    rw [halfWidth_box_finTwo two_pos zero_lt_one]; simp [u₀, e₀]
  have hbK1 : halfWidth K u₁.1 = 2 := by
    rw [halfWidth_box_finTwo zero_lt_one two_pos]; simp [u₁, e₁]
  have hbL1 : halfWidth L u₁.1 = 1 := by
    rw [halfWidth_box_finTwo two_pos zero_lt_one]; simp [u₁, e₁]
  have hud0 : ud.1 0 = (√(2 : ℝ))⁻¹ := by simp [ud, e₀, e₁]
  have hud1 : ud.1 1 = (√(2 : ℝ))⁻¹ := by simp [ud, e₀, e₁]
  have hbKd : halfWidth K ud.1 = 3 * (√(2 : ℝ))⁻¹ := by
    rw [halfWidth_box_finTwo zero_lt_one two_pos, hud0, hud1,
      abs_of_pos (inv_pos.mpr hsqrt2_pos)]; ring
  have hbLd : halfWidth L ud.1 = 3 * (√(2 : ℝ))⁻¹ := by
    rw [halfWidth_box_finTwo two_pos zero_lt_one, hud0, hud1,
      abs_of_pos (inv_pos.mpr hsqrt2_pos)]; ring
  let t₀ : ℝ := orliczPerturbRoot φ₁ φ₂ ε 1 2
  let t₁ : ℝ := orliczPerturbRoot φ₁ φ₂ ε 2 1
  let td : ℝ := orliczPerturbRoot φ₁ φ₂ ε (3 * (√(2 : ℝ))⁻¹) (3 * (√(2 : ℝ))⁻¹)
  have ht₀_pos : 0 < t₀ := orliczPerturbRoot_pos hφ₁ hφ₂ zero_lt_one two_pos
  have ht₁_pos : 0 < t₁ := orliczPerturbRoot_pos hφ₁ hφ₂ two_pos zero_lt_one
  have htd_pos : 0 < td := orliczPerturbRoot_pos hφ₁ hφ₂
    (mul_pos three_pos (inv_pos.mpr hsqrt2_pos)) (mul_pos three_pos (inv_pos.mpr hsqrt2_pos))
  have heq₀ := orliczPerturbRoot_eq hφ₁ hφ₂ hε zero_lt_one two_pos
  have heq₁ := orliczPerturbRoot_eq hφ₁ hφ₂ hε two_pos zero_lt_one
  have hne : 1 / t₀ ≠ 2 / t₁ := by
    intro h
    have ht₁_eq : t₁ = 2 * t₀ := by
      have := congrArg (· * (t₀ * t₁)) h
      field_simp [ht₀_pos.ne', ht₁_pos.ne'] at this; linarith
    have h21_lt : 1 / t₁ < 2 / t₀ := by
      rw [ht₁_eq, div_lt_div_iff₀ (by positivity) ht₀_pos]; linarith
    have hφ₂_lt := hφ₂.strictAntiOn (div_pos one_pos ht₁_pos) (div_pos two_pos ht₀_pos) h21_lt
    have hφ₁_eq : φ₁ (1 / t₀) = φ₁ (2 / t₁) := congrArg φ₁ h
    nlinarith [heq₀, heq₁]
  let w₀ : ℝ := t₀ / (t₀ + t₁)
  let w₁ : ℝ := t₁ / (t₀ + t₁)
  have hw₀_pos : 0 < w₀ := div_pos ht₀_pos (add_pos ht₀_pos ht₁_pos)
  have hw₁_pos : 0 < w₁ := div_pos ht₁_pos (add_pos ht₀_pos ht₁_pos)
  have hw_sum : w₀ + w₁ = 1 := by
    dsimp only [w₀, w₁]; rw [← add_div, div_self (add_pos ht₀_pos ht₁_pos).ne']
  have hc₁_eq : w₀ * (1 / t₀) + w₁ * (2 / t₁) = 3 / (t₀ + t₁) := by
    dsimp only [w₀, w₁]; field_simp [ht₀_pos.ne', ht₁_pos.ne', (add_pos ht₀_pos ht₁_pos).ne']; ring
  have hc₂_eq : w₀ * (2 / t₀) + w₁ * (1 / t₁) = 3 / (t₀ + t₁) := by
    dsimp only [w₀, w₁]; field_simp [ht₀_pos.ne', ht₁_pos.ne', (add_pos ht₀_pos ht₁_pos).ne']; ring
  have hconv₁ : φ₁ (3 / (t₀ + t₁)) < w₀ * φ₁ (1 / t₀) + w₁ * φ₁ (2 / t₁) := by
    have h := hφ₁_strict.2 (div_pos one_pos ht₀_pos) (div_pos two_pos ht₁_pos) hne
      hw₀_pos hw₁_pos hw_sum
    simp only [smul_eq_mul] at h; rwa [hc₁_eq] at h
  have hconv₂ : φ₂ (3 / (t₀ + t₁)) ≤ w₀ * φ₂ (2 / t₀) + w₁ * φ₂ (1 / t₁) := by
    have h := hφ₂.convexOn.2 (div_pos two_pos ht₀_pos) (div_pos one_pos ht₁_pos)
      hw₀_pos.le hw₁_pos.le hw_sum
    simp only [smul_eq_mul] at h; rwa [hc₂_eq] at h
  have hcomb_lt : φ₁ (3 / (t₀ + t₁)) + ε * φ₂ (3 / (t₀ + t₁)) < 1 := by
    have hmul₂ := mul_le_mul_of_nonneg_left hconv₂ hε.le
    calc φ₁ (3 / (t₀ + t₁)) + ε * φ₂ (3 / (t₀ + t₁))
        < (w₀ * φ₁ (1 / t₀) + w₁ * φ₁ (2 / t₁)) + ε * (w₀ * φ₂ (2 / t₀) + w₁ * φ₂ (1 / t₁)) :=
          by linarith
      _ = w₀ * (φ₁ (1 / t₀) + ε * φ₂ (2 / t₀)) + w₁ * (φ₁ (2 / t₁) + ε * φ₂ (1 / t₁)) := by ring
      _ = 1 := by rw [heq₀, heq₁]; linarith
  let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ φ₁ (x 0) + ε * φ₂ (x 1)
  have hΦ : MemPhiMulti Φ := by
    simpa [Φ, one_mul] using memPhiMulti_linearComb hφ₁ hφ₂ zero_le_one hε.le (by linarith)
  let a : Fin 2 → ℝ := fun _ ↦ 3 * (√(2 : ℝ))⁻¹
  have ha_pos : ∀ j : Fin 2, 0 < a j := fun _ ↦ mul_pos three_pos (inv_pos.mpr hsqrt2_pos)
  let tstar : ℝ := (t₀ + t₁) * (√(2 : ℝ))⁻¹
  have htstar_pos : 0 < tstar := mul_pos (add_pos ht₀_pos ht₁_pos) (inv_pos.mpr hsqrt2_pos)
  have ha_div_star : ∀ j : Fin 2, a j / tstar = 3 / (t₀ + t₁) := fun _ ↦ by
    dsimp only [a, tstar]; field_simp [hsqrt2_pos.ne', (add_pos ht₀_pos ht₁_pos).ne']
  have hΦ_star : Φ (fun j ↦ a j / tstar) < Φ (fun j ↦ a j / td) := by
    have h_at_td : Φ (fun j ↦ a j / td) = 1 := by
      dsimp only [td]; rw [orliczPerturbRoot_of_pos hε]
      rw [show (fun x : Fin 2 → ℝ ↦ φ₁ (x 0) + ε * φ₂ (x 1)) = Φ from rfl,
        show ![3 * (√(2 : ℝ))⁻¹, 3 * (√(2 : ℝ))⁻¹] = a from by ext j; fin_cases j <;> rfl]
      exact hΦ.apply_div_orliczRayRoot ha_pos
    rw [h_at_td]; simpa [Φ, ha_div_star] using hcomb_lt
  have htd_gt : tstar < td :=
    ((hΦ.strictMonoOn_ray ha_pos).lt_iff_lt htstar_pos htd_pos).mp hΦ_star
  have hQ0 : halfWidth Q e₀ = t₀ := by
    change halfWidth Q u₀.1 = t₀; rw [hQ_eq u₀, orliczWidthPerturbProfile_def, hbK0, hbL0]
  have hQ1 : halfWidth Q e₁ = t₁ := by
    change halfWidth Q u₁.1 = t₁; rw [hQ_eq u₁, orliczWidthPerturbProfile_def, hbK1, hbL1]
  have hQd : halfWidth Q ud.1 = td := by rw [hQ_eq ud, orliczWidthPerturbProfile_def, hbKd, hbLd]
  have hQsum : halfWidth Q (e₀ + e₁) = √(2 : ℝ) * td := by
    rw [show e₀ + e₁ = √(2 : ℝ) • ud.1 from by
        dsimp only [ud]; rw [smul_smul, mul_inv_cancel₀ hsqrt2_pos.ne', one_smul],
      halfWidth_smul_nonneg hQ.nonempty hQ.isBounded hsqrt2_pos.le, hQd]
  have hsub := halfWidth_add_le hQ.nonempty hQ.isBounded e₀ e₁
  have hlt_mul : t₀ + t₁ < √(2 : ℝ) * td := by
    have h1 := mul_lt_mul_of_pos_left htd_gt hsqrt2_pos
    have h2 : √(2 : ℝ) * tstar = t₀ + t₁ := by
      dsimp only [tstar]; field_simp [hsqrt2_pos.ne']
    linarith
  linarith

/-! ### Uniform $\varepsilon \to 0^+$ Convergence and Variational Formulas -/

/-- Uniform convergence on $S^{n-1}$ of `orliczWidthPerturbProfile φ₁ φ₂ ε K L` to
`fun u ↦ halfWidth K u.1` as $\varepsilon \to 0^+$. -/
theorem tendstoUniformly_orliczWidthPerturbProfile {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    TendstoUniformly (fun ε ↦ orliczWidthPerturbProfile φ₁ φ₂ ε K L)
      (fun u ↦ halfWidth K u.1) (nhdsWithin 0 (Set.Ioi 0)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Metric.tendstoUniformly_iff]; intro ε _
    exact Filter.Eventually.of_forall fun _ u ↦
      False.elim (sphere_ne_zero u (Subsingleton.elim _ _))
  · let r : ℝ := min (minHalfWidth K) (minHalfWidth L)
    let R : ℝ := max (maxHalfWidth K) (maxHalfWidth L)
    have hr : 0 < r := lt_min (minHalfWidth_pos hn hK) (minHalfWidth_pos hn hL)
    have hrR : r ≤ R :=
      (min_le_left _ _).trans ((minHalfWidth_le_maxHalfWidth hn hK).trans (le_max_left _ _))
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_orliczPerturbRoot hφ₁ hφ₂ hr hrR)
    rw [Metric.tendstoUniformly_iff]; intro δ hδ
    exact (hunif δ hδ).mono fun ε hε u ↦ hε (halfWidth K u.1, halfWidth L u.1)
      (halfWidth_pair_mem_box hK hL u)

/-- Convergence of the width integral of `orliczWidthPerturbProfile φ₁ φ₂ ε K L` to
`widthIntegral i K` as $\varepsilon \to 0^+$ for $i < n$. -/
theorem tendsto_profileWidthIntegral_orliczWidthPerturbProfile {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    Filter.Tendsto (fun ε ↦ profileWidthIntegral i (orliczWidthPerturbProfile φ₁ φ₂ ε K L))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (widthIntegral i K)) := by
  have hmax_nn : 0 ≤ maxHalfWidth K :=
    (minHalfWidth_pos (Nat.zero_lt_of_lt hi) hK).le.trans
      (minHalfWidth_le_maxHalfWidth (Nat.zero_lt_of_lt hi) hK)
  have hunif_pow := tendstoUniformly_pow_of_bdd
    (tendstoUniformly_orliczWidthPerturbProfile hφ₁ hφ₂ hK hL) hmax_nn
    (fun u ↦ by
      rw [abs_of_pos (halfWidth_pos_of_isOriginConvexBody hK u)]
      exact halfWidth_le_maxHalfWidth hK u) (n - i)
  have hint_F : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ (n - i))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    Filter.Eventually.of_forall fun ε ↦ integrable_sphere_continuous
      ((continuous_orliczWidthPerturbProfile hφ₁ hφ₂ ε hK hL).pow (n - i))
  have hint_G := integrable_sphere_continuous ((continuous_halfWidth_sphere hK).pow (n - i))
  simpa [profileWidthIntegral_def, widthIntegral_def] using
    (tendsto_integral_of_tendstoUniformly hint_F hint_G hunif_pow).const_mul (n : ℝ)⁻¹

/-- Hausdorff convergence of any family of origin-symmetric origin convex bodies $Q_\varepsilon$
realizing `orliczWidthPerturbProfile φ₁ φ₂ ε K L` to an origin-symmetric origin convex body $K$
as $\varepsilon \to 0^+$. -/
theorem tendsto_hausdorffDist_of_realizes_orliczWidthPerturbProfile {n : ℕ}
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) (hsymK : -K = K)
    {Q : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    (hQ : ∀ ε ∈ Set.Ioi (0 : ℝ), Convex.IsOriginConvexBody (Q ε))
    (hsymQ : ∀ ε ∈ Set.Ioi (0 : ℝ), -Q ε = Q ε)
    (hQw : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth (Q ε) u.1 = orliczWidthPerturbProfile φ₁ φ₂ ε K L u) :
    Filter.Tendsto (fun ε ↦ Metric.hausdorffDist (Q ε) K)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hunif := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_orliczWidthPerturbProfile hφ₁ hφ₂ hK hL)
  rw [Metric.tendsto_nhds]; intro δ hδ
  refine (Filter.Eventually.and self_mem_nhdsWithin (hunif (δ / 2) (half_pos hδ))).mono
    fun ε ⟨hε_pos, hε⟩ ↦ ?_
  have hQε := hQ ε hε_pos
  have hsup_diff : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |Convex.supportFun (Q ε) u.1 - Convex.supportFun K u.1| ≤ δ / 2 := fun u ↦ by
    rw [supportFun_eq_halfWidth_of_symm (hsymQ ε hε_pos), supportFun_eq_halfWidth_of_symm hsymK,
      hQw ε hε_pos u]
    have hdu := hε u; rw [Real.dist_eq, abs_sub_comm] at hdu; exact hdu.le
  have hsup_all : ∀ A B : Set (EuclideanSpace ℝ (Fin n)),
      Convex.IsOriginConvexBody A → Convex.IsOriginConvexBody B →
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.supportFun A u.1 ≤ Convex.supportFun B u.1 + δ / 2) →
      ∀ y ∈ A, ∃ z ∈ B, dist y z ≤ δ / 2 := by
    intro A B hA hB hAB y hy
    let W : Set (EuclideanSpace ℝ (Fin n)) := B + Metric.closedBall 0 (δ / 2)
    have hW_cpt : IsCompact W := hB.isCompact.add (isCompact_closedBall 0 (δ / 2))
    have hW_ne : W.Nonempty := hB.nonempty.add (nonempty_closedBall.mpr (half_pos hδ).le)
    have hyW : y ∈ W := by
      rw [Convex.mem_iff_forall_inner_le_supportFun hW_cpt.isClosed
        (hB.convex.add (convex_closedBall 0 (δ / 2))) hW_ne hW_cpt.isBounded]
      intro x
      have h1 : ⟪y, x⟫ ≤ Convex.supportFun A x := Convex.inner_le_supportFun hA.isBounded hy x
      have h2 : Convex.supportFun A x ≤ Convex.supportFun B x + (δ / 2) * ‖x‖ := by
        rcases eq_or_ne x 0 with rfl | hx0
        · simp [Convex.supportFun_zero_right hA.nonempty, Convex.supportFun_zero_right hB.nonempty]
        · let u := unitSphereDir hx0
          rw [← norm_smul_unitSphereDir hx0,
            Convex.supportFun_smul_of_nonneg hA.nonempty hA.isBounded u.1 (norm_nonneg x),
            Convex.supportFun_smul_of_nonneg hB.nonempty hB.isBounded u.1 (norm_nonneg x)]
          have hu := mul_le_mul_of_nonneg_left (hAB u) (norm_nonneg x)
          rw [norm_smul_unitSphereDir hx0]; linarith
      rw [Convex.supportFun_add hB.nonempty hB.isBounded
        (nonempty_closedBall.mpr (half_pos hδ).le) isBounded_closedBall x,
        Convex.supportFun_closedBall (half_pos hδ).le x]; linarith
    rcases hyW with ⟨z, hzB, w, hw, rfl⟩
    exact ⟨z, hzB, by simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp hw⟩
  have hd_le : Metric.hausdorffDist (Q ε) K ≤ δ / 2 :=
    Metric.hausdorffDist_le_of_mem_dist (half_pos hδ).le
      (hsup_all (Q ε) K hQε hK fun u ↦ by linarith [(abs_le.mp (hsup_diff u)).2])
      (hsup_all K (Q ε) hK hQε fun u ↦ by linarith [(abs_le.mp (hsup_diff u)).1])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact hd_le.trans_lt (half_lt_self hδ)

/-- Uniform convergence on $S^{n-1}$ of the $k$-th power right difference quotient of
`orliczWidthPerturbProfile φ₁ φ₂ ε K L` as $\varepsilon \to 0^+$. -/
theorem tendstoUniformly_orliczWidthPerturbProfile_pow_slope {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) (k : ℕ) :
    TendstoUniformly
      (fun ε (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        (orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ k - halfWidth K u.1 ^ k) / ε)
      (fun u ↦ ((k : ℝ) / rightDeriv φ₁ 1) *
        φ₂ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Metric.tendstoUniformly_iff]; intro ε _
    exact Filter.Eventually.of_forall fun _ u ↦
      False.elim (sphere_ne_zero u (Subsingleton.elim _ _))
  · let r : ℝ := min (minHalfWidth K) (minHalfWidth L)
    let R : ℝ := max (maxHalfWidth K) (maxHalfWidth L)
    have hr : 0 < r := lt_min (minHalfWidth_pos hn hK) (minHalfWidth_pos hn hL)
    have hrR : r ≤ R :=
      (min_le_left _ _).trans ((minHalfWidth_le_maxHalfWidth hn hK).trans (le_max_left _ _))
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_orliczPerturbRoot_pow_slope hφ₁ hφ₂ hr hrR k)
    rw [Metric.tendstoUniformly_iff]; intro δ hδ
    exact (hunif δ hδ).mono fun ε hε u ↦ hε (halfWidth K u.1, halfWidth L u.1)
      (halfWidth_pair_mem_box hK hL u)

/-- Pointwise convergence as $\varepsilon \to 0^+$ of the $(n - i)$-th power right difference
quotient of `orliczWidthPerturbProfile φ₁ φ₂ ε K L u` for $i < n$. -/
theorem tendsto_orliczWidthPerturbProfile_pow_slope {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ (n - i) -
        halfWidth K u.1 ^ (n - i)) / ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((((n - i : ℝ) / rightDeriv φ₁ 1) *
        φ₂ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)))) := by
  rw [← Nat.cast_sub hi.le]
  exact (tendstoUniformly_orliczWidthPerturbProfile_pow_slope hφ₁ hφ₂ hK hL (n - i)).tendsto_at u

/-- Pointwise right-derivative formula at $\varepsilon = 0^+$ for the $(n - i)$-th power of
`orliczWidthPerturbProfile φ₁ φ₂ ε K L u` for $i < n$. -/
theorem hasDerivWithinAt_orliczWidthPerturbProfile_pow {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasDerivWithinAt (fun ε : ℝ ↦ orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ (n - i))
      (((n - i : ℝ) / rightDeriv φ₁ 1) *
        φ₂ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i))
      (Set.Ioi 0) 0 := by
  rw [← Nat.cast_sub hi.le]; simp_rw [orliczWidthPerturbProfile_def]
  exact hasDerivWithinAt_orliczPerturbRoot_pow hφ₁ hφ₂
    (halfWidth_pos_of_isOriginConvexBody hK u) (halfWidth_pos_of_isOriginConvexBody hL u) (n - i)

/-! ### Orlicz Mixed Width Integrals and Variational Formulas -/

/-- The Orlicz mixed width integral
$A_{\varphi, i}(K, L) = \frac{1}{n} \int_{S^{n-1}} \varphi\left(\frac{b(L, u)}{b(K, u)}\right)
b(K, u)^{n - i} \, dS(u)$ of two subsets $K, L \subseteq \mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore]
def orliczMixedWidthIntegral {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (K L : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `orliczMixedWidthIntegral`. -/
theorem orliczMixedWidthIntegral_def {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (K L : Set (EuclideanSpace ℝ (Fin n))) :
    orliczMixedWidthIntegral φ i K L = (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

/-- Diagonal recovery $A_{\varphi, i}(K, K) = A_i(K)$ whenever $\varphi(1) = 1$ and $K$ is an
origin convex body. -/
theorem orliczMixedWidthIntegral_self {n : ℕ} {φ : ℝ → ℝ} (hφ : φ 1 = 1) (i : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsOriginConvexBody K) :
    orliczMixedWidthIntegral φ i K K = widthIntegral i K := by
  rw [orliczMixedWidthIntegral_def, widthIntegral_def]
  congr 2; ext u; rw [div_self (halfWidth_pos_of_isOriginConvexBody hK u).ne', hφ, one_mul]

/-- Strict positivity of `orliczMixedWidthIntegral φ i K L` for $i < n$, any function
$\varphi$ continuous and positive on $(0, \infty)$, and origin convex bodies $K, L$. -/
theorem orliczMixedWidthIntegral_pos_of_continuousOn {n i : ℕ} (hi : i < n)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ioi (0 : ℝ)))
    (hφ_pos : ∀ t : ℝ, 0 < t → 0 < φ t)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    0 < orliczMixedWidthIntegral φ i K L := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hq_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth L u.1 / halfWidth K u.1) :=
    (continuous_halfWidth_sphere hL).div (continuous_halfWidth_sphere hK)
      fun u ↦ (halfWidth_pos_of_isOriginConvexBody hK u).ne'
  have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)) :=
    (hφ_cont.comp_continuous hq_cont fun u ↦ div_pos
      (halfWidth_pos_of_isOriginConvexBody hL u) (halfWidth_pos_of_isOriginConvexBody hK u)).mul
      ((continuous_halfWidth_sphere hK).pow _)
  rw [orliczMixedWidthIntegral_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (sphere_integral_pos_of_continuous_pos hn hcont fun u ↦ mul_pos
      (hφ_pos _ (div_pos (halfWidth_pos_of_isOriginConvexBody hL u)
        (halfWidth_pos_of_isOriginConvexBody hK u)))
      (pow_pos (halfWidth_pos_of_isOriginConvexBody hK u) _))

/-- Strict positivity of `orliczMixedWidthIntegral φ i K L` for $i < n$, $\varphi \in \Phi$,
and origin convex bodies $K, L$. -/
theorem orliczMixedWidthIntegral_pos {n i : ℕ} (hi : i < n) {φ : ℝ → ℝ} (hφ : MemPhi φ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    0 < orliczMixedWidthIntegral φ i K L :=
  orliczMixedWidthIntegral_pos_of_continuousOn hi hφ.continuousOn (fun _ ht ↦ hφ.pos ht) hK hL

/-- Specialization to $\varphi(t) = t^{-p}$:
`orliczMixedWidthIntegral (fun t ↦ t ^ (-p)) i K L = lpMixedWidthIntegral p i K L` for origin
convex bodies $K, L$. -/
theorem orliczMixedWidthIntegral_rpow_neg_eq_lpMixedWidthIntegral {n : ℕ} (p : ℝ) (i : ℕ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    orliczMixedWidthIntegral (fun t ↦ t ^ (-p)) i K L = lpMixedWidthIntegral p i K L := by
  rw [orliczMixedWidthIntegral_def, lpMixedWidthIntegral_def]
  congr 2; ext u
  have hKu := halfWidth_pos_of_isOriginConvexBody hK u
  have hLu := halfWidth_pos_of_isOriginConvexBody hL u
  rw [Real.div_rpow hLu.le hKu.le, div_eq_mul_inv, ← Real.rpow_neg hKu.le, neg_neg,
    ← Real.rpow_natCast (halfWidth K u.1) (n - i)]
  calc halfWidth L u.1 ^ (-p) * halfWidth K u.1 ^ p * halfWidth K u.1 ^ ((n - i : ℕ) : ℝ)
      = (halfWidth K u.1 ^ ((n - i : ℕ) : ℝ) * halfWidth K u.1 ^ p) * halfWidth L u.1 ^ (-p) := by
          ring
    _ = halfWidth K u.1 ^ ((n - i : ℕ) + p) * halfWidth L u.1 ^ (-p) := by
          rw [← Real.rpow_add hKu]

/-- First-order right derivative of the perturbed width integral at $\varepsilon = 0^+$:
for $i < n$, $\varphi_1, \varphi_2 \in \Phi$, and origin convex bodies $K, L$,
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0^+} A_i(w_\varepsilon) =
\frac{n - i}{(\varphi_1)'_r(1)} A_{\varphi_2, i}(K, L)$. -/
theorem hasDerivWithinAt_profileWidthIntegral_orliczWidthPerturb {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    HasDerivWithinAt (fun ε : ℝ ↦ profileWidthIntegral i (orliczWidthPerturbProfile φ₁ φ₂ ε K L))
      (((n - i : ℝ) / rightDeriv φ₁ 1) * orliczMixedWidthIntegral φ₂ i K L) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  let F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun ε u ↦
    (orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ (n - i) - halfWidth K u.1 ^ (n - i)) / ε
  let G : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦
    (((n - i : ℕ) : ℝ) / rightDeriv φ₁ 1) *
      φ₂ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)
  have hint_F : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Integrable (F ε) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    Filter.Eventually.of_forall fun ε ↦ integrable_sphere_continuous <|
      (((continuous_orliczWidthPerturbProfile hφ₁ hφ₂ ε hK hL).pow (n - i)).sub
        ((continuous_halfWidth_sphere hK).pow (n - i))).div_const ε
  have hcont_G : Continuous G := by
    have hq_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        halfWidth L u.1 / halfWidth K u.1) :=
      (continuous_halfWidth_sphere hL).div (continuous_halfWidth_sphere hK)
        fun u ↦ (halfWidth_pos_of_isOriginConvexBody hK u).ne'
    exact (continuous_const.mul (hφ₂.continuousOn.comp_continuous hq_cont fun u ↦
      div_pos (halfWidth_pos_of_isOriginConvexBody hL u)
        (halfWidth_pos_of_isOriginConvexBody hK u))).mul
      ((continuous_halfWidth_sphere hK).pow (n - i))
  have hlim := (tendsto_integral_of_tendstoUniformly hint_F
    (integrable_sphere_continuous hcont_G)
    (tendstoUniformly_orliczWidthPerturbProfile_pow_slope hφ₁ hφ₂ hK hL (n - i))).const_mul
    (n : ℝ)⁻¹
  have hlim_eq : (n : ℝ)⁻¹ * ∫ u, G u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((n - i : ℝ) / rightDeriv φ₁ 1) * orliczMixedWidthIntegral φ₂ i K L := by
    have hG_eq : G = fun u ↦ (((n - i : ℝ) / rightDeriv φ₁ 1)) *
        (φ₂ (halfWidth L u.1 / halfWidth K u.1) * halfWidth K u.1 ^ (n - i)) := by
      ext u; dsimp only [G]; rw [Nat.cast_sub hi.le]; ring
    rw [hG_eq, integral_const_mul, orliczMixedWidthIntegral_def]; ring
  rw [hlim_eq] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
  have h0_eq : profileWidthIntegral i (orliczWidthPerturbProfile φ₁ φ₂ 0 K L) =
      widthIntegral i K := by
    rw [profileWidthIntegral_def, widthIntegral_def]
    congr 2; ext u; rw [orliczWidthPerturbProfile_of_nonpos le_rfl]
  have hint1 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      orliczWidthPerturbProfile φ₁ φ₂ ε K L u ^ (n - i))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integrable_sphere_continuous ((continuous_orliczWidthPerturbProfile hφ₁ hφ₂ ε hK hL).pow _)
  have hint2 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      halfWidth K u.1 ^ (n - i)) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integrable_sphere_continuous ((continuous_halfWidth_sphere hK).pow _)
  rw [slope_def_field, sub_zero, h0_eq, profileWidthIntegral_def, widthIntegral_def,
    ← mul_sub, mul_div_assoc, ← integral_sub hint1 hint2, ← integral_div]

/-- Right-hand variational limit formula expressing the Orlicz mixed width integral
$A_{\varphi_2, i}(K, L)$ as the rescaled first-order variation of `profileWidthIntegral`. -/
theorem tendsto_orliczWidthPerturb_profileWidthIntegral {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L) :
    Filter.Tendsto (fun ε : ℝ ↦ (rightDeriv φ₁ 1 / (n - i : ℝ)) *
      ((profileWidthIntegral i (orliczWidthPerturbProfile φ₁ φ₂ ε K L) -
        widthIntegral i K) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (orliczMixedWidthIntegral φ₂ i K L)) := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
    (hasDerivWithinAt_profileWidthIntegral_orliczWidthPerturb hi hφ₁ hφ₂ hK hL)
  have h0_eq : profileWidthIntegral i (orliczWidthPerturbProfile φ₁ φ₂ 0 K L) =
      widthIntegral i K := by
    rw [profileWidthIntegral_def, widthIntegral_def]
    congr 2; ext u; rw [orliczWidthPerturbProfile_of_nonpos le_rfl]
  have hni_pos : 0 < (n - i : ℝ) := by
    rw [← Nat.cast_sub hi.le]; exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hlim := hslope.const_mul (rightDeriv φ₁ 1 / (n - i : ℝ))
  rw [show (rightDeriv φ₁ 1 / (n - i : ℝ)) *
      (((n - i : ℝ) / rightDeriv φ₁ 1) * orliczMixedWidthIntegral φ₂ i K L) =
      orliczMixedWidthIntegral φ₂ i K L from by
      field_simp [hni_pos.ne', hφ₁.rightDeriv_one_neg.ne]] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
  simp [slope_def_field, h0_eq]

/-- Realizing-family corollary of the variational formula: whenever a family $Q_\varepsilon$
realizes `orliczWidthPerturbProfile φ₁ φ₂ ε K L` on $S^{n-1}$ for $\varepsilon > 0$,
$\frac{(\varphi_1)'_r(1)}{n - i} \lim_{\varepsilon \to 0^+}
\frac{A_i(Q_\varepsilon) - A_i(K)}{\varepsilon} = A_{\varphi_2, i}(K, L)$. -/
theorem tendsto_widthIntegral_orliczWidthPerturb_of_realizes {n i : ℕ} (hi : i < n)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    {Q : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    (hQw : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth (Q ε) u.1 = orliczWidthPerturbProfile φ₁ φ₂ ε K L u) :
    Filter.Tendsto (fun ε : ℝ ↦ (rightDeriv φ₁ 1 / (n - i : ℝ)) *
      ((widthIntegral i (Q ε) - widthIntegral i K) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (orliczMixedWidthIntegral φ₂ i K L)) := by
  refine (tendsto_orliczWidthPerturb_profileWidthIntegral hi hφ₁ hφ₂ hK hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [show widthIntegral i (Q ε) =
      profileWidthIntegral i (orliczWidthPerturbProfile φ₁ φ₂ ε K L) from by
      rw [widthIntegral_eq_profileWidthIntegral, profileWidthIntegral_def, profileWidthIntegral_def]
      congr 2; ext u; rw [hQw ε hε u]]

/-! ### Linear Equivariance, Orthogonal Invariance, and $\mathrm{SL}(2)$ Counterexample -/

/-- The $1$-homogeneous directional extension of the perturbed Orlicz width addition of $K$ and $L$,
defined by `orliczPerturbRoot φ₁ φ₂ ε (halfWidth K x) (halfWidth L x)`. -/
@[expose, nolint defsWithUnderscore]
def orliczWidthPerturbExt {n : ℕ} (φ₁ φ₂ : ℝ → ℝ) (ε : ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  orliczPerturbRoot φ₁ φ₂ ε (halfWidth K x) (halfWidth L x)

/-- Definitional unfolding of `orliczWidthPerturbExt`. -/
theorem orliczWidthPerturbExt_def {n : ℕ} (φ₁ φ₂ : ℝ → ℝ) (ε : ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    orliczWidthPerturbExt φ₁ φ₂ ε K L x =
      orliczPerturbRoot φ₁ φ₂ ε (halfWidth K x) (halfWidth L x) := rfl

/-- Positive $1$-homogeneity of `orliczWidthPerturbExt` in direction for $r > 0$ and $x \ne 0$. -/
theorem orliczWidthPerturbExt_smul_pos {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) (ε : ℝ)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    orliczWidthPerturbExt φ₁ φ₂ ε K L (r • x) = r * orliczWidthPerturbExt φ₁ φ₂ ε K L x := by
  rw [orliczWidthPerturbExt_def, orliczWidthPerturbExt_def,
    halfWidth_smul_nonneg hK.nonempty hK.isBounded hr.le x,
    halfWidth_smul_nonneg hL.nonempty hL.isBounded hr.le x]
  rcases lt_or_ge 0 ε with hε | hε
  · rw [orliczPerturbRoot_of_pos hε, orliczPerturbRoot_of_pos hε,
      show ![r * halfWidth K x, r * halfWidth L x] = r • ![halfWidth K x, halfWidth L x] from by
        ext j; fin_cases j <;> rfl]
    have hΦ : MemPhiMulti (fun y : Fin 2 → ℝ ↦ φ₁ (y 0) + ε * φ₂ (y 1)) := by
      simpa [one_mul] using memPhiMulti_linearComb hφ₁ hφ₂ zero_le_one hε.le (by linarith)
    exact hΦ.orliczRayRoot_smul_pos
      (Fin.forall_fin_two.mpr ⟨halfWidth_pos_of_ne_zero hK hx, halfWidth_pos_of_ne_zero hL hx⟩) hr
  · rw [orliczPerturbRoot_of_nonpos hε, orliczPerturbRoot_of_nonpos hε]

/-- Adjoint pullback covariance of `orliczWidthPerturbExt` under invertible linear maps
$A \in \mathrm{GL}(n)$. -/
theorem orliczWidthPerturbExt_image_linearEquiv {n : ℕ} (φ₁ φ₂ : ℝ → ℝ) (ε : ℝ)
    (K L : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    orliczWidthPerturbExt φ₁ φ₂ ε (A '' K) (A '' L) x =
      orliczWidthPerturbExt φ₁ φ₂ ε K L (A.toContinuousLinearMap.adjoint x) := by
  rw [orliczWidthPerturbExt_def, orliczWidthPerturbExt_def,
    halfWidth_image_linearEquiv, halfWidth_image_linearEquiv]

/-- Realizing-convex-body $\mathrm{GL}(n)$ covariance for the perturbed Orlicz width profile: if
$Q$ realizes `orliczWidthPerturbProfile φ₁ φ₂ ε K L` on $S^{n-1}$, then $A Q$ is an origin convex
body realizing `orliczWidthPerturbProfile φ₁ φ₂ ε (A '' K) (A '' L)` on $S^{n-1}$. -/
theorem halfWidth_image_eq_orliczWidthPerturbProfile {n : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) (ε : ℝ)
    {K L Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsOriginConvexBody K) (hL : Convex.IsOriginConvexBody L)
    (hQ : Convex.IsOriginConvexBody Q)
    (hQw : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      halfWidth Q u.1 = orliczWidthPerturbProfile φ₁ φ₂ ε K L u)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Convex.IsOriginConvexBody (A '' Q) ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        halfWidth (A '' Q) u.1 =
          orliczWidthPerturbProfile φ₁ φ₂ ε (A '' K) (A '' L) u := by
  refine ⟨isOriginConvexBody_image_linearEquiv hQ A, fun u ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := A.toContinuousLinearMap.adjoint u.1
  have hv : v ≠ 0 := adjoint_ne_zero_of_ne_zero A (sphere_ne_zero u)
  let u' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := unitSphereDir hv
  rw [halfWidth_image_linearEquiv A Q u.1, orliczWidthPerturbProfile_def,
    ← orliczWidthPerturbExt_def φ₁ φ₂ ε (A '' K) (A '' L) u.1,
    orliczWidthPerturbExt_image_linearEquiv φ₁ φ₂ ε K L A u.1]
  change halfWidth Q v = orliczWidthPerturbExt φ₁ φ₂ ε K L v
  rw [← norm_smul_unitSphereDir hv, halfWidth_smul_nonneg hQ.nonempty hQ.isBounded (norm_nonneg v),
    orliczWidthPerturbExt_smul_pos hφ₁ hφ₂ ε hK hL (norm_pos_iff.mpr hv) (sphere_ne_zero u'),
    hQw u', orliczWidthPerturbProfile_def, orliczWidthPerturbExt_def]

/-- Orthogonal invariance of `orliczMixedWidthIntegral`:
$A_{\varphi, i}(U K, U L) = A_{\varphi, i}(K, L)$ for every $U \in \mathrm{O}(n)$. -/
theorem orliczMixedWidthIntegral_image_linearIsometryEquiv {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K L : Set (EuclideanSpace ℝ (Fin n))) :
    orliczMixedWidthIntegral φ i (U '' K) (U '' L) = orliczMixedWidthIntegral φ i K L := by
  rw [orliczMixedWidthIntegral_def, orliczMixedWidthIntegral_def]; congr 1
  have hinv := (Convex.toSphere_addHaar_isGroupInvariantMeasure
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤)
    |>.integral_comp_toHomeomorphSphere (Subgroup.mem_top U)
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ (halfWidth (U '' L) u.1 / halfWidth (U '' K) u.1) *
        halfWidth (U '' K) u.1 ^ (n - i))
  refine hinv.symm.trans (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only; rw [Convex.toHomeomorphSphere_apply]
  change φ (halfWidth (U.toContinuousLinearEquiv '' L) (U u.1) /
      halfWidth (U.toContinuousLinearEquiv '' K) (U u.1)) *
      halfWidth (U.toContinuousLinearEquiv '' K) (U u.1) ^ (n - i) = _
  rw [halfWidth_image_linearEquiv U.toContinuousLinearEquiv K,
    halfWidth_image_linearEquiv U.toContinuousLinearEquiv L]
  rw [show U.toContinuousLinearEquiv.toContinuousLinearMap.adjoint (U u.1) = u.1 from
    ext_inner_left ℝ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]; exact U.inner_map_map x u.1]

/-- **Failure of $\mathrm{SL}(n)$-invariance for `orliczMixedWidthIntegral`**: in $\mathbb{R}^2$
with $i = 0$ and the area-preserving diagonal shear $A(x_0, x_1) = (2 x_0, x_1 / 2)$
($\det A = 1$), the unit ball $B = \overline{B}(0, 1)$ satisfies
$A_{\varphi, 0}(A B, A B) = \frac{17}{8} A_{\varphi, 0}(B, B) \ne A_{\varphi, 0}(B, B)$ for
every $\varphi \in \Phi$. -/
theorem exists_sl2_orliczMixedWidthIntegral_ne :
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      LinearMap.det A.toLinearMap = 1 ∧
      Convex.IsOriginConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ∀ {φ : ℝ → ℝ}, MemPhi φ →
        orliczMixedWidthIntegral φ 0
            (A '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
            (A '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
          (17 / 8 : ℝ) * orliczMixedWidthIntegral φ 0
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
        orliczMixedWidthIntegral φ 0
            (A '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
            (A '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠
          orliczMixedWidthIntegral φ 0
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let A₀ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ e.symm ![2 * x 0, (1 / 2 : ℝ) * x 1]
      invFun := fun x ↦ e.symm ![(1 / 2 : ℝ) * x 0, 2 * x 1]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [e] <;> ring
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp [e] <;> ring
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp [e]
      right_inv := fun x ↦ by ext j; fin_cases j <;> simp [e] }
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := A₀.toContinuousLinearEquiv
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hB : Convex.IsOriginConvexBody B := Convex.isOriginConvexBody_closedBall zero_lt_one
  have hAB : Convex.IsOriginConvexBody (A '' B) := isOriginConvexBody_image_linearEquiv hB A
  have hdet : LinearMap.det A.toLinearMap = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hM : ∀ i j : Fin 2, LinearMap.toMatrix b b A.toLinearMap i j =
        Matrix.of ![![(2 : ℝ), 0], ![0, 1 / 2]] i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply, A, A₀, e]
    rw [hM 0 0, hM 0 1, hM 1 0, hM 1 1]; simp
  have hadj : ∀ x : EuclideanSpace ℝ (Fin 2), A.toContinuousLinearMap.adjoint x = A x := by
    intro x; refine ext_inner_left ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]; change ⟪A y, x⟫ = ⟪y, A x⟫
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      A, A₀, e]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let R₀ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ e.symm ![-x 1, x 0]
      invFun := fun x ↦ e.symm ![x 1, -x 0]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [e, add_comm]
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp [e]
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp [e]
      right_inv := fun x ↦ by ext j; fin_cases j <;> simp [e] }
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { R₀ with
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [R₀, e, Real.norm_eq_abs, sq_abs]; ring }
  let I₀ : ℝ := ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (u.1 0) ^ 2
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  let I₁ : ℝ := ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (u.1 1) ^ 2
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  let I : ℝ := ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 : ℝ)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hI_rot : I₀ = I₁ := by
    have hinv := (Convex.toSphere_addHaar_isGroupInvariantMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤)
      |>.integral_comp_toHomeomorphSphere (Subgroup.mem_top R)
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (u.1 0) ^ 2)
    refine hinv.symm.trans (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
    dsimp only; rw [Convex.toHomeomorphSphere_apply, show (R u.1) 0 = -u.1 1 by simp [R, R₀, e],
      neg_sq]
  have hint0 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (u.1 0) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere :=
    integrable_sphere_continuous
      (((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).pow 2)
  have hint1 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (u.1 1) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere :=
    integrable_sphere_continuous
      (((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val).pow 2)
  have hI_sum : I₀ + I₁ = I := by
    dsimp only [I₀, I₁, I]; rw [← integral_add hint0 hint1]; congr 1; ext u
    have hnorm1 : ‖u.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hnorm1
    exact hnorm1
  have hI0_eq : I₀ = (1 / 2 : ℝ) * I := by linarith
  have hI1_eq : I₁ = (1 / 2 : ℝ) * I := by linarith
  have hwAB_eq : widthIntegral 0 (A '' B) = (17 / 8 : ℝ) * widthIntegral 0 B := by
    rw [widthIntegral_def, widthIntegral_def]
    have hfunAB : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        halfWidth (A '' B) u.1 ^ (2 - 0)) =
        fun u ↦ (4 : ℝ) * (u.1 0) ^ 2 + (1 / 4 : ℝ) * (u.1 1) ^ 2 := by
      ext u
      rw [Nat.sub_zero, halfWidth_image_linearEquiv, hadj, halfWidth_closedBall zero_le_one,
        one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, show (A u.1) 0 = 2 * u.1 0 by simp [A, A₀, e],
        show (A u.1) 1 = (1 / 2 : ℝ) * u.1 1 by simp [A, A₀, e]]; ring
    have hfunB : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        halfWidth B u.1 ^ (2 - 0)) = fun _ ↦ (1 : ℝ) := by ext u; simp [B]
    rw [hfunAB, hfunB, integral_add (hint0.const_mul 4) (hint1.const_mul (1 / 4 : ℝ)),
      integral_const_mul, integral_const_mul]
    change (2 : ℝ)⁻¹ * (4 * I₀ + (1 / 4 : ℝ) * I₁) = (17 / 8 : ℝ) * ((2 : ℝ)⁻¹ * I)
    rw [hI0_eq, hI1_eq]; ring
  refine ⟨A, hdet, hB, fun {φ} hφ ↦ ?_⟩
  rw [orliczMixedWidthIntegral_self hφ.map_one 0 hAB,
    orliczMixedWidthIntegral_self hφ.map_one 0 hB, hwAB_eq]
  have hpos : 0 < widthIntegral 0 B := widthIntegral_pos zero_lt_two hB
  exact ⟨rfl, by linarith⟩

end Papers.arxiv_2103_09751
