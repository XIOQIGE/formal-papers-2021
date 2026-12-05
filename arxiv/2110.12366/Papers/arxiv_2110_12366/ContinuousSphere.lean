module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.ContinuousFlowProperties
public import Papers.arxiv_2110_12366.DiscreteSphere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Continuous Lohe Sphere Model: Emergent Dynamics (Proposition 2.6)

Formalizes Proposition 2.6(i)–(ii) together with Remark 2.7(1)–(2) on
exponential aggregation for the homogeneous continuous Lohe sphere model `(B-5)` and `(B-6)`, plus
an explicit `d = 2, N = 2` analytic non-vacuity witness from Section 2.2 of `arXiv:2110.12366v3`,
proved under standard Lean axioms. (The `d = 2` Pauli reduction `(B-5-1)`/`(B-5-2)` resides in
`PauliReduction.lean`.)

## Main declarations

- Homogeneous sphere ODE identities, Proposition 2.6, and Remark 2.7:
  `sphereMinInner_le_sphereMinMeanInner`, `sphere_sum_dist_mean_sq`,
  `sphereDiam_le_two_sqrt_one_sub_orderParam_sq`, `sphereDiam_le_two_sqrt_one_sub_orderParam`,
  `hasDerivAt_inner_homogSphereSol`, `hasDerivAt_inner_mean_homogSphereSol`,
  `deriv_inner_mean_homogSphereSol_ge`, `hasDerivAt_sphereOrderParam_sq_homogSphereSol`,
  `deriv_sphereOrderParam_sq_homogSphereSol_ge`,
  `sphereMinMeanInner_le_inner_mean_continuousSphereSol`,
  `tendsto_sphereOrderParam_one_of_pos_minMeanInner`,
  `tendsto_sphereDiam_zero_of_pos_minMeanInner`, `tendsto_sphereMinInner_one_of_pos`,
  `exists_continuousSphere_prop24_witness`.

## Source correspondence

Corresponds to Section 2.2 (`\label{sec:2.2}`, lines 330–361) of
`main.tex` (`arXiv:2110.12366v3`):
- Order parameter `\rho`, Proposition 2.6, and Remark 2.7(1)–(2) (lines 330–361).

## Formalization notes

None in Proposition 2.6 or Remark 2.7 (for the `4 × 4` Pauli reduction matrix in
Section 2.2, see `PauliReduction.lean` and `Papers/arxiv_2110_12366/README.md`).
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix

/-! ### Proposition 2.6 & Remark 2.7 (`main.tex:334-361`) -/

section Proposition24

variable {N d : ℕ}

private lemma continuousOn_finset_sum {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      fun t _ ↦ by simp [Finset.sum_insert ha]

private lemma inner_mean_eq_avg' (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    inner ℝ (x i) (sphereMean x) = (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (x i) (x j) := by
  rw [sphereMean_def, inner_smul_right, inner_sum]

private lemma sum_inner_mean_eq [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, inner ℝ (x i) (sphereMean x) = (N : ℝ) * sphereOrderParam x ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [sphereOrderParam_def, ← real_inner_self_eq_norm_sq, ← sum_inner]
  have hsum : ∑ i : Fin N, x i = (N : ℝ) • sphereMean x := by
    rw [sphereMean_def, smul_smul, mul_inv_cancel₀ hN, one_smul]
  rw [hsum, inner_smul_left, conj_trivial]

private lemma sphereOrderParam_le_one' [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ = 1) : sphereOrderParam x ≤ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [sphereOrderParam_def, sphereMean_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hN)]
  have hsum : ‖∑ j : Fin N, x j‖ ≤ N := (norm_sum_le _ _).trans <| by
    rw [Finset.sum_congr rfl fun j _ ↦ hx j]; simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)).trans_eq (inv_mul_cancel₀ hN.ne')

private lemma inner_mean_le_sphereOrderParam' {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin N} (hxi : ‖x i‖ = 1) : inner ℝ (x i) (sphereMean x) ≤ sphereOrderParam x := by
  simpa [hxi, sphereOrderParam_def] using real_inner_le_norm (x i) (sphereMean x)

/-- **Remark 2.7(2)** (after Proposition 2.6): the minimum pairwise inner product
never exceeds the minimum inner product with the ensemble centroid. -/
theorem sphereMinInner_le_sphereMinMeanInner [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereMinInner x ≤ sphereMinMeanInner x := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine le_sphereMinMeanInner_iff.mpr fun i ↦ ?_
  have hsum : (N : ℝ) * sphereMinInner x ≤ ∑ j : Fin N, inner ℝ (x i) (x j) := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ sphereMinInner_le x i j
  rw [inner_mean_eq_avg', ← inv_mul_cancel_left₀ hN.ne' (sphereMinInner x)]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)

/-- Identity `\sum_{i=1}^N ‖\mathbf{x}_i - \mathbf{x}_c‖^2 = N(1 - \rho^2)` for unit vectors. -/
theorem sphere_sum_dist_mean_sq [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ = 1) :
    ∑ i : Fin N, ‖x i - sphereMean x‖ ^ 2 = (N : ℝ) * (1 - sphereOrderParam x ^ 2) := by
  have hterm : ∀ i : Fin N, ‖x i - sphereMean x‖ ^ 2 =
      1 - 2 * inner ℝ (x i) (sphereMean x) + sphereOrderParam x ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, hx i, sphereOrderParam_def]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_inner_mean_eq]
  simp; ring

/-- **Remark 2.7(1)** (after Proposition 2.6): diameter bound in terms of
`1 - \rho^2`. -/
theorem sphereDiam_le_two_sqrt_one_sub_orderParam_sq [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ = 1) :
    sphereDiam x ≤ 2 * Real.sqrt ((N : ℝ) * (1 - sphereOrderParam x ^ 2)) := by
  refine sphereDiam_le_iff.mpr fun i j ↦ ?_
  have hle (k : Fin N) : ‖x k - sphereMean x‖ ≤
      Real.sqrt ((N : ℝ) * (1 - sphereOrderParam x ^ 2)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← sphere_sum_dist_mean_sq hx]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖x m - sphereMean x‖) (Finset.mem_univ k))
  calc ‖x i - x j‖ = ‖(x i - sphereMean x) - (x j - sphereMean x)‖ := by
        congr 1; abel
    _ ≤ ‖x i - sphereMean x‖ + ‖x j - sphereMean x‖ := norm_sub_le _ _
    _ ≤ 2 * Real.sqrt ((N : ℝ) * (1 - sphereOrderParam x ^ 2)) := by linarith [hle i, hle j]

/-- **Remark 2.7(1)** (after Proposition 2.6): diameter bound in terms of
`1 - \rho`. -/
theorem sphereDiam_le_two_sqrt_one_sub_orderParam [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ = 1) :
    sphereDiam x ≤ 2 * Real.sqrt (2 * (N : ℝ) * (1 - sphereOrderParam x)) := by
  have hρ0 : 0 ≤ sphereOrderParam x := sphereOrderParam_nonneg x
  have hρ1 : sphereOrderParam x ≤ 1 := sphereOrderParam_le_one' hx
  have hsq : (N : ℝ) * (1 - sphereOrderParam x ^ 2) ≤ 2 * (N : ℝ) * (1 - sphereOrderParam x) := by
    have hid :
        1 - sphereOrderParam x ^ 2 = (1 + sphereOrderParam x) * (1 - sphereOrderParam x) := by
      ring
    rw [hid]
    have h0 : 0 ≤ (1 - sphereOrderParam x) := sub_nonneg.mpr hρ1
    have h2 : 1 + sphereOrderParam x ≤ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h2 h0
    exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg N) |>.trans_eq (by ring)
  exact (sphereDiam_le_two_sqrt_one_sub_orderParam_sq hx).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) zero_le_two)

/-- Pairwise inner product derivative along a homogeneous (`\Omega_i = 0`) continuous Lohe
sphere flow `(B-6)`. -/
theorem hasDerivAt_inner_homogSphereSol {κ : ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y)
    (hy₀ : ∀ k, ‖y k 0‖ = 1) (i j : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ inner ℝ (y i s) (y j s))
      (κ * inner ℝ (y i t + y j t) (sphereMean (fun k ↦ y k t)) *
        (1 - inner ℝ (y i t) (y j t))) t := by
  have hnorm : ∀ k, ‖y k t‖ = 1 := fun k ↦
    hy.norm_eq_one (fun _ ↦ by simp) hy₀ k ht.le
  have hy_d := (isContinuousLoheSphereSol_iff.1 hy).2
  have hi := hy_d i t ht
  have hj := hy_d j t ht
  simp only [map_zero, LinearMap.zero_apply, zero_add] at hi hj
  refine (hi.inner ℝ hj).congr_deriv ?_
  simp only [sphereTangentProj_def, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_add_left, conj_trivial]
  rw [real_inner_comm (sphereMean (fun k ↦ y k t)) (y j t)]
  ring

/-- Centroid inner product derivative along a homogeneous (`\Omega_i = 0`) continuous Lohe
sphere flow `(B-6)`. -/
theorem hasDerivAt_inner_mean_homogSphereSol {κ : ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y)
    (hy₀ : ∀ k, ‖y k 0‖ = 1) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ inner ℝ (y i s) (sphereMean (fun k ↦ y k s)))
      ((N : ℝ)⁻¹ * ∑ j : Fin N, κ * inner ℝ (y i t + y j t) (sphereMean (fun k ↦ y k t)) *
        (1 - inner ℝ (y i t) (y j t))) t := by
  have hfun : (fun s ↦ inner ℝ (y i s) (sphereMean (fun k ↦ y k s))) =
      fun s ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (y i s) (y j s) :=
    funext fun s ↦ inner_mean_eq_avg' (fun k ↦ y k s) i
  rw [hfun]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasDerivAt_inner_homogSphereSol hy hy₀ i j ht).const_mul ((N : ℝ)⁻¹)

/-- Lower bound `\frac{\mathrm{d}}{\mathrm{d}t}\langle y_i, y_c \rangle \ge \kappa a_i (1 - a_i)`
when `\kappa \ge 0` and all centroid inner products `a_j = \langle y_j, y_c \rangle` are
nonnegative. -/
theorem deriv_inner_mean_homogSphereSol_ge [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y)
    (hy₀ : ∀ k, ‖y k 0‖ = 1) (i : Fin N) {t : ℝ} (ht : 0 < t)
    (hnonneg : ∀ j, 0 ≤ inner ℝ (y j t) (sphereMean (fun k ↦ y k t))) :
    ∃ d_i : ℝ,
      HasDerivAt (fun s ↦ inner ℝ (y i s) (sphereMean (fun k ↦ y k s))) d_i t ∧
      κ * inner ℝ (y i t) (sphereMean (fun k ↦ y k t)) *
        (1 - inner ℝ (y i t) (sphereMean (fun k ↦ y k t))) ≤ d_i := by
  have hnorm : ∀ k, ‖y k t‖ = 1 := fun k ↦ hy.norm_eq_one (fun _ ↦ by simp) hy₀ k ht.le
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let yc := sphereMean (fun k ↦ y k t)
  refine ⟨_, hasDerivAt_inner_mean_homogSphereSol hy hy₀ i ht, ?_⟩
  have hsplit : (N : ℝ)⁻¹ * ∑ j : Fin N, κ * inner ℝ (y i t + y j t) yc *
      (1 - inner ℝ (y i t) (y j t)) =
      κ * inner ℝ (y i t) yc * (1 - inner ℝ (y i t) yc) +
        (N : ℝ)⁻¹ * ∑ j : Fin N, κ * inner ℝ (y j t) yc * (1 - inner ℝ (y i t) (y j t)) := by
    have hsum1 : ∑ j : Fin N, (1 - inner ℝ (y i t) (y j t)) =
        (N : ℝ) * (1 - inner ℝ (y i t) yc) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        show inner ℝ (y i t) yc = (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (y i t) (y j t) from
          inner_mean_eq_avg' (fun k ↦ y k t) i,
        mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    simp_rw [inner_add_left, mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
    have hcancel : (N : ℝ)⁻¹ * (κ * inner ℝ (y i t) yc) * (N : ℝ) * (1 - inner ℝ (y i t) yc) =
        κ * inner ℝ (y i t) yc * (1 - inner ℝ (y i t) yc) := by
      field_simp [hN.ne']
    linarith
  have hrest : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, κ * inner ℝ (y j t) yc *
      (1 - inner ℝ (y i t) (y j t)) := by
    refine mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hle1 : inner ℝ (y i t) (y j t) ≤ 1 := by
      simpa [hnorm i, hnorm j] using real_inner_le_norm (y i t) (y j t)
    exact mul_nonneg (mul_nonneg hκ (hnonneg j)) (sub_nonneg.mpr hle1)
  linarith

/-- Derivative of the squared order parameter `\rho(t)^2` along a homogeneous (`\Omega_i = 0`)
continuous Lohe sphere flow `(B-6)`. -/
theorem hasDerivAt_sphereOrderParam_sq_homogSphereSol {κ : ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ sphereOrderParam (fun k ↦ y k s) ^ 2)
      ((2 * κ / (N : ℝ)) * ∑ i : Fin N,
        (sphereOrderParam (fun k ↦ y k t) ^ 2 -
          inner ℝ (y i t) (sphereMean (fun k ↦ y k t)) ^ 2)) t := by
  have hy_d := (isContinuousLoheSphereSol_iff.1 hy).2
  have hmean_d : HasDerivAt (fun s ↦ sphereMean (fun k ↦ y k s))
      ((N : ℝ)⁻¹ • ∑ i : Fin N, κ • sphereTangentProj (y i t) (sphereMean (fun k ↦ y k t))) t := by
    have hfun : (fun s ↦ sphereMean (fun k ↦ y k s)) = fun s ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, y k s :=
      funext fun s ↦ sphereMean_def _
    rw [hfun]
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).const_smul ((N : ℝ)⁻¹)
    simpa using hy_d i t ht
  have hsq : (fun s ↦ sphereOrderParam (fun k ↦ y k s) ^ 2) =
      fun s ↦ ‖sphereMean (fun k ↦ y k s)‖ ^ 2 :=
    funext fun s ↦ by rw [sphereOrderParam_def]
  rw [hsq]
  refine hmean_d.norm_sq.congr_deriv ?_
  simp only [inner_smul_right, inner_sum, sphereTangentProj_def, inner_sub_right,
    sphereOrderParam_def, real_inner_self_eq_norm_sq]
  have hcomm_prod : ∀ i : Fin N,
      inner ℝ (y i t) (sphereMean (fun k ↦ y k t)) *
        inner ℝ (sphereMean (fun k ↦ y k t)) (y i t) =
      inner ℝ (y i t) (sphereMean (fun k ↦ y k t)) ^ 2 := fun i ↦ by
    rw [real_inner_comm (sphereMean (fun k ↦ y k t)) (y i t), sq]
  simp_rw [hcomm_prod]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← mul_assoc, div_eq_mul_inv, mul_assoc (2 * κ)]
  ring

/-- Lower bound `\frac{\mathrm{d}}{\mathrm{d}t} \rho(t)^2 \ge 2 \kappa \rho(t)^2 (1 - \rho(t))`
when `\kappa \ge 0` and all centroid inner products are nonnegative. -/
theorem deriv_sphereOrderParam_sq_homogSphereSol_ge [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y)
    (hy₀ : ∀ k, ‖y k 0‖ = 1) {t : ℝ} (ht : 0 < t)
    (hnonneg : ∀ j, 0 ≤ inner ℝ (y j t) (sphereMean (fun k ↦ y k t))) :
    ∃ dρ : ℝ,
      HasDerivAt (fun s ↦ sphereOrderParam (fun k ↦ y k s) ^ 2) dρ t ∧
      2 * κ * sphereOrderParam (fun k ↦ y k t) ^ 2 *
        (1 - sphereOrderParam (fun k ↦ y k t)) ≤ dρ := by
  have hnorm : ∀ k, ‖y k t‖ = 1 := fun k ↦ hy.norm_eq_one (fun _ ↦ by simp) hy₀ k ht.le
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨_, hasDerivAt_sphereOrderParam_sq_homogSphereSol hy ht, ?_⟩
  let ρ := sphereOrderParam (fun k ↦ y k t)
  let a (i : Fin N) := inner ℝ (y i t) (sphereMean (fun k ↦ y k t))
  have ha_sq : ∑ i : Fin N, a i ^ 2 ≤ ρ * ∑ i : Fin N, a i := by
    have hpt : ∀ i : Fin N, a i ^ 2 ≤ ρ * a i := fun i ↦ by
      have hai0 : 0 ≤ a i := hnonneg i
      have haiρ : a i ≤ ρ := inner_mean_le_sphereOrderParam' (hnorm i)
      nlinarith
    simpa only [Finset.mul_sum] using Finset.sum_le_sum fun i _ ↦ hpt i
  have hsum_a : ∑ i : Fin N, a i = (N : ℝ) * ρ ^ 2 := sum_inner_mean_eq (fun k ↦ y k t)
  have hsum_bd : (N : ℝ) * ρ ^ 2 * (1 - ρ) ≤ ∑ i : Fin N, (ρ ^ 2 - a i ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsub : (N : ℝ) * ρ ^ 2 * (1 - ρ) = (N : ℝ) * ρ ^ 2 - ρ * ((N : ℝ) * ρ ^ 2) := by ring
    rw [hsub, ← hsum_a]
    linarith
  have hmul : 2 * κ / (N : ℝ) * ((N : ℝ) * ρ ^ 2 * (1 - ρ)) ≤
      2 * κ / (N : ℝ) * ∑ i : Fin N, (ρ ^ 2 - a i ^ 2) :=
    mul_le_mul_of_nonneg_left hsum_bd (div_nonneg (by linarith) hN.le)
  have hsimp : 2 * κ / (N : ℝ) * ((N : ℝ) * ρ ^ 2 * (1 - ρ)) = 2 * κ * ρ ^ 2 * (1 - ρ) := by
    field_simp [hN.ne']
  linarith

private lemma toEuclideanLin_mul_apply' (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext a
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_exp_skew_toEuclideanLin' {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω)
    (r : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) u)
      (Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) v) = inner ℝ u v := by
  set Q := NormedSpace.exp (r • Ω)
  have hcomm : Commute ((-r) • Ω) (r • Ω) := by
    change ((-r) • Ω) * (r • Ω) = (r • Ω) * ((-r) • Ω)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  have horth : Qᵀ * Q = 1 := by
    rw [show Qᵀ = NormedSpace.exp ((-r) • Ω) by
        rw [← Matrix.exp_transpose, Matrix.transpose_smul, hΩ, smul_neg, ← neg_smul],
      ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hadj : inner ℝ (Matrix.toEuclideanLin Q u) (Matrix.toEuclideanLin Q v) =
      inner ℝ u (Matrix.toEuclideanLin Qᵀ (Matrix.toEuclideanLin Q v)) := by
    rw [show Qᵀ = Qᴴ from rfl, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (LinearMap.adjoint_inner_right _ u _).symm
  rw [hadj, ← toEuclideanLin_mul_apply', horth]; simp

private lemma norm_exp_skew_toEuclideanLin' {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω)
    (r : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, inner_exp_skew_toEuclideanLin' hΩ r u u,
      real_inner_self_eq_norm_sq]

private lemma sphereMean_exp_skew {Ω : Matrix (Fin d) (Fin d) ℝ} (r : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereMean (fun k ↦ Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) (x k)) =
      Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) (sphereMean x) := by
  simp [sphereMean_def, map_smul, map_sum]

private lemma inner_mean_exp_skew {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) (r : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    inner ℝ (Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) (x i))
        (sphereMean (fun k ↦ Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) (x k))) =
      inner ℝ (x i) (sphereMean x) := by
  rw [sphereMean_exp_skew, inner_exp_skew_toEuclideanLin' hΩ]

private lemma sphereOrderParam_exp_skew {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) (r : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereOrderParam (fun k ↦ Matrix.toEuclideanLin (NormedSpace.exp (r • Ω)) (x k)) =
      sphereOrderParam x := by
  rw [sphereOrderParam_def, sphereOrderParam_def, sphereMean_exp_skew,
    norm_exp_skew_toEuclideanLin' hΩ]

private lemma homogSphere_inner_mean_monotoneOn_aux [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y)
    (hy₀ : ∀ i, ‖y i 0‖ = 1) (ha_cont : ContinuousOn (fun s i ↦
      inner ℝ (y i s) (sphereMean (fun k ↦ y k s)) : ℝ → Fin N → ℝ) (Ici 0))
    {S : Set ℝ} (hS_conv : Convex ℝ S) (hS_sub : S ⊆ Ici 0)
    (hnonneg : ∀ s ∈ interior S, ∀ k : Fin N,
      0 ≤ inner ℝ (y k s) (sphereMean (fun j ↦ y j s))) (i : Fin N) :
    MonotoneOn (fun s ↦ inner ℝ (y i s) (sphereMean (fun k ↦ y k s))) S := by
  refine monotoneOn_of_deriv_nonneg hS_conv
    ((continuous_apply i).comp_continuousOn (ha_cont.mono hS_sub))
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · have hs0 : 0 < s := by
      have hsI : s ∈ interior (Ici (0 : ℝ)) := interior_mono hS_sub hs
      rwa [interior_Ici] at hsI
    exact (hasDerivAt_inner_mean_homogSphereSol
      hy hy₀ i hs0).differentiableAt.differentiableWithinAt
  · have hs0 : 0 < s := by
      have hsI : s ∈ interior (Ici (0 : ℝ)) := interior_mono hS_sub hs
      rwa [interior_Ici] at hsI
    obtain ⟨d_i, hd_i, hge⟩ :=
      deriv_inner_mean_homogSphereSol_ge hκ hy hy₀ i hs0 (hnonneg s hs)
    rw [hd_i.deriv]
    have hnorm : ‖y i s‖ = 1 := hy.norm_eq_one (fun _ ↦ by simp) hy₀ i hs0.le
    have hk_norm : ∀ k : Fin N, ‖y k s‖ = 1 :=
      fun k ↦ hy.norm_eq_one (fun _ ↦ by simp) hy₀ k hs0.le
    have ha1 : inner ℝ (y i s) (sphereMean (fun k ↦ y k s)) ≤ 1 :=
      (inner_mean_le_sphereOrderParam' (x := fun k ↦ y k s) hnorm).trans
        (sphereOrderParam_le_one' hk_norm)
    have hprod : 0 ≤ κ * inner ℝ (y i s) (sphereMean (fun k ↦ y k s)) *
        (1 - inner ℝ (y i s) (sphereMean (fun k ↦ y k s))) :=
      mul_nonneg (mul_nonneg hκ (hnonneg s hs i)) (sub_nonneg.mpr ha1)
    exact hprod.trans hge

private lemma homogSphereSol_inner_mean_pos [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y) (hy₀ : ∀ i, ‖y i 0‖ = 1)
    (hpos : 0 < sphereMinMeanInner (fun i ↦ y i 0))
    (ha_cont : ∀ i : Fin N,
      ContinuousOn (fun s ↦ inner ℝ (y i s) (sphereMean (fun k ↦ y k s))) (Ici 0)) :
    ∀ t ≥ 0, ∀ j : Fin N,
      (sphereMinMeanInner (fun k ↦ y k 0)) / 2 <
        inner ℝ (y j t) (sphereMean (fun k ↦ y k t)) := by
  let a (i : Fin N) (s : ℝ) : ℝ := inner ℝ (y i s) (sphereMean (fun k ↦ y k s))
  let c : ℝ := sphereMinMeanInner (fun k ↦ y k 0)
  have ha_pi : ContinuousOn (fun s i ↦ a i s) (Ici 0) := continuousOn_pi.2 ha_cont
  intro t ht j
  by_contra! hle
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hc0 : c ≤ a j 0 := sphereMinMeanInner_le (fun k ↦ y k 0) j
      linarith
    · exact ht_pos
  let K : Set ℝ := ⋃ k : Fin N, Icc 0 t ∩ (a k) ⁻¹' Iic (c / 2)
  have hK_closed : IsClosed K := isClosed_iUnion_of_finite fun k ↦
    ((ha_cont k).mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hK_ne : K.Nonempty := ⟨t, Set.mem_iUnion.2 ⟨j, ⟨⟨ht, le_rfl⟩, hle⟩⟩⟩
  have hK_bdd : BddBelow K := ⟨0, fun s hs ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hs; exact hk.1.1⟩
  let t₀ := sInf K
  obtain ⟨j₀, ⟨⟨ht₀_ge0, ht₀_let⟩, hj₀_le⟩⟩ := Set.mem_iUnion.1 (hK_closed.csInf_mem hK_ne hK_bdd)
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_ge0 with h0 | hpos0
    · have hc0 : c ≤ a j₀ 0 := sphereMinMeanInner_le (fun k ↦ y k 0) j₀
      have h0le : a j₀ 0 ≤ c / 2 := by simpa [t₀, ← h0] using hj₀_le
      linarith
    · exact hpos0
  have hnonneg : ∀ s ∈ interior (Icc 0 t₀), ∀ k : Fin N, 0 ≤ a k s := fun s hs k ↦ by
    rw [interior_Icc] at hs
    have hs_not : s ∉ K := fun hmem ↦ (csInf_le hK_bdd hmem).not_gt hs.2
    have hs_gt : c / 2 < a k s := by
      by_contra! haks
      exact hs_not (Set.mem_iUnion.2 ⟨k, ⟨⟨hs.1.le, hs.2.le.trans ht₀_let⟩, haks⟩⟩)
    linarith
  have ha_mono := homogSphere_inner_mean_monotoneOn_aux hκ hy hy₀ ha_pi (convex_Icc 0 t₀)
    (fun _ hs ↦ hs.1) hnonneg j₀
  have h0_le_t₀ : a j₀ 0 ≤ a j₀ t₀ := ha_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
  have hc0 : c ≤ a j₀ 0 := sphereMinMeanInner_le (fun k ↦ y k 0) j₀
  have hle_t₀ : a j₀ t₀ ≤ c / 2 := hj₀_le
  linarith

private lemma homogSphereSol_inner_mean_ge [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y)
    (hy₀ : ∀ i, ‖y i 0‖ = 1) (hpos : 0 < sphereMinMeanInner (fun i ↦ y i 0)) :
    ∀ i : Fin N, ∀ t ≥ 0,
      sphereMinMeanInner (fun k ↦ y k 0) ≤ inner ℝ (y i t) (sphereMean (fun k ↦ y k t)) := by
  have hy_cont := (isContinuousLoheSphereSol_iff.1 hy).1
  have hm_cont : ContinuousOn (fun s ↦ sphereMean (fun k ↦ y k s)) (Ici 0) := by
    simp only [sphereMean_def]
    exact (continuousOn_const (c := (N : ℝ)⁻¹)).smul
      (continuousOn_finset_sum Finset.univ fun k _ ↦ hy_cont k)
  have ha_cont : ∀ i, ContinuousOn (fun s ↦ inner ℝ (y i s) (sphereMean (fun k ↦ y k s))) (Ici 0) :=
    fun i ↦ (hy_cont i).inner hm_cont
  have hnonneg_all : ∀ t ≥ 0, ∀ j : Fin N,
      0 ≤ inner ℝ (y j t) (sphereMean (fun k ↦ y k t)) := fun t ht j ↦ by
    have hgt := homogSphereSol_inner_mean_pos hκ hy hy₀ hpos ha_cont t ht j
    linarith
  intro i t ht
  have ha_mono_all := homogSphere_inner_mean_monotoneOn_aux hκ hy hy₀ (continuousOn_pi.2 ha_cont)
    (convex_Ici 0) Subset.rfl (fun s _ k ↦ hnonneg_all s (interior_subset ‹_›) k) i
  exact (sphereMinMeanInner_le (fun k ↦ y k 0) i).trans
    (ha_mono_all (mem_Ici.2 le_rfl) ht ht)

private lemma homog_frame_setup [NeZero N]
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) {κ : ℝ} (hκ : 0 < κ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x)
    (hx₀ : ∀ i, ‖x i 0‖ = 1)
    (hpos : 0 < sphereMinMeanInner (fun i ↦ x i 0)) :
    let y : Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
      fun k t ↦ Matrix.toEuclideanLin (NormedSpace.exp ((-t) • Ω)) (x k t)
    IsContinuousLoheSphereSol (fun _ ↦ 0) κ y ∧
      (∀ k, y k 0 = x k 0) ∧
      (∀ k, ‖y k 0‖ = 1) ∧
      (∀ k, ∀ t ≥ 0, ‖y k t‖ = 1) ∧
      (∀ k, ∀ t ≥ 0,
        sphereMinMeanInner (fun j ↦ x j 0) ≤ inner ℝ (y k t) (sphereMean (fun j ↦ y j t))) := by
  obtain ⟨hy_sol, hy₀_eq, hy_norm⟩ := isContinuousLoheSphereSol_exp_neg_smul hΩ hx hx₀
  let y : Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun k t ↦ Matrix.toEuclideanLin (NormedSpace.exp ((-t) • Ω)) (x k t)
  have hy₀ : ∀ k, ‖y k 0‖ = 1 := fun k ↦ by dsimp [y]; rw [hy₀_eq k]; exact hx₀ k
  have hy_init : (fun k ↦ y k 0) = fun k ↦ x k 0 := funext fun k ↦ hy₀_eq k
  have hpos_y : 0 < sphereMinMeanInner (fun i ↦ y i 0) := by rwa [hy_init]
  refine ⟨hy_sol, hy₀_eq, hy₀, hy_norm, fun k t ht ↦ ?_⟩
  have hge := homogSphereSol_inner_mean_ge hκ.le hy_sol hy₀ hpos_y k t ht
  rwa [hy_init] at hge

/-- Under the hypotheses of Proposition 2.6(i), the centroid inner product of
every particle remains bounded below by
`\min_k \langle \mathbf{x}_k^0, \mathbf{x}_c^0 \rangle` for all `t \ge 0`. -/
theorem sphereMinMeanInner_le_inner_mean_continuousSphereSol [NeZero N]
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) {κ : ℝ} (hκ : 0 < κ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x)
    (hx₀ : ∀ i, ‖x i 0‖ = 1)
    (hpos : 0 < sphereMinMeanInner (fun i ↦ x i 0)) :
    ∀ i : Fin N, ∀ t ≥ 0,
      sphereMinMeanInner (fun k ↦ x k 0) ≤ inner ℝ (x i t) (sphereMean (fun k ↦ x k t)) := by
  obtain ⟨_, _, _, _, ha_ge⟩ := homog_frame_setup hΩ hκ hx hx₀ hpos
  intro i t ht
  have h := ha_ge i t ht
  dsimp only at h
  rw [inner_mean_exp_skew hΩ (-t) (fun k ↦ x k t) i] at h
  exact h

/-- **Proposition 2.6(i)**: for a homogeneous continuous Lohe sphere flow with
skew-symmetric `\Omega`, `\kappa > 0`, unit initial data, and
`\min_i \langle \mathbf{x}_i^0, \mathbf{x}_c^0 \rangle > 0`, the order parameter `\rho(t)`
converges exponentially to `1` as `t \to \infty`. -/
theorem tendsto_sphereOrderParam_one_of_pos_minMeanInner [NeZero N]
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) {κ : ℝ} (hκ : 0 < κ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x)
    (hx₀ : ∀ i, ‖x i 0‖ = 1)
    (hpos : 0 < sphereMinMeanInner (fun i ↦ x i 0)) :
    (∃ C ≥ 0, ∃ γ > 0, ∀ t ≥ 0,
      0 ≤ 1 - sphereOrderParam (fun i ↦ x i t) ∧
      1 - sphereOrderParam (fun i ↦ x i t) ≤ C * Real.exp (-γ * t)) ∧
    Tendsto (fun t ↦ sphereOrderParam (fun i ↦ x i t)) atTop (𝓝 1) := by
  obtain ⟨hy_sol, hy₀_eq, hy₀, hy_norm, ha_ge⟩ := homog_frame_setup hΩ hκ hx hx₀ hpos
  let y : Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun k t ↦ Matrix.toEuclideanLin (NormedSpace.exp ((-t) • Ω)) (x k t)
  have hy_init : (fun k ↦ y k 0) = fun k ↦ x k 0 := funext fun k ↦ hy₀_eq k
  have hnonneg : ∀ t ≥ 0, ∀ k : Fin N, 0 ≤ inner ℝ (y k t) (sphereMean (fun j ↦ y j t)) :=
    fun t ht k ↦ (hpos.le).trans (ha_ge k t ht)
  let ρ (t : ℝ) := sphereOrderParam (fun k ↦ y k t)
  have hρ_eq : ∀ t, ρ t = sphereOrderParam (fun k ↦ x k t) := fun t ↦
    sphereOrderParam_exp_skew hΩ (-t) (fun k ↦ x k t)
  have hρ_pos0 : 0 < ρ 0 := by
    have h0le := (sphereMinMeanInner_le (fun j ↦ y j 0) 0).trans
      (inner_mean_le_sphereOrderParam' (hy₀ 0))
    have h0' : (sphereMinMeanInner (fun j ↦ x j 0)) ≤ ρ 0 := by
      simpa [ρ, hy_init] using h0le
    exact hpos.trans_le h0'
  have hy_cont := (isContinuousLoheSphereSol_iff.1 hy_sol).1
  have hm_cont : ContinuousOn (fun s ↦ sphereMean (fun k ↦ y k s)) (Ici 0) := by
    simp only [sphereMean_def]
    exact (continuousOn_const (c := (N : ℝ)⁻¹)).smul
      (continuousOn_finset_sum Finset.univ fun k _ ↦ hy_cont k)
  have hρsq_cont : ContinuousOn (fun s ↦ ρ s ^ 2) (Ici 0) := by
    have hfun : (fun s ↦ ρ s ^ 2) = fun s ↦ ‖sphereMean (fun k ↦ y k s)‖ ^ 2 :=
      funext fun s ↦ by dsimp [ρ]; rw [sphereOrderParam_def]
    rw [hfun]
    exact (hm_cont.norm).pow 2
  have hρsq_mono : MonotoneOn (fun s ↦ ρ s ^ 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hρsq_cont
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hasDerivAt_sphereOrderParam_sq_homogSphereSol hy_sol hs)
          |>.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        obtain ⟨dρ, hdρ, hge⟩ :=
          deriv_sphereOrderParam_sq_homogSphereSol_ge hκ.le hy_sol hy₀ hs (hnonneg s hs.le)
        rw [hdρ.deriv]
        have hρ1 : ρ s ≤ 1 := sphereOrderParam_le_one' fun k ↦ hy_norm k s hs.le
        exact le_trans (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sub_nonneg.mpr hρ1))
          hge)
  let γ : ℝ := κ * ρ 0 ^ 2
  have hγ_pos : 0 < γ := mul_pos hκ (pow_pos hρ_pos0 2)
  let g (s : ℝ) : ℝ := Real.exp (γ * s) * (1 - ρ s ^ 2)
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_const.sub hρsq_cont)
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos hg_cont fun s hs ↦ ?_
    obtain ⟨dρ, hdρ, hge⟩ :=
      deriv_sphereOrderParam_sq_homogSphereSol_ge hκ.le hy_sol hy₀ hs (hnonneg s hs.le)
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (γ * τ)) (γ * Real.exp (γ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).exp
    have hd := hexp_d.mul (hdρ.const_sub (1 : ℝ))
    refine ⟨_, hd, ?_⟩
    have hρ0_le : ρ 0 ^ 2 ≤ ρ s ^ 2 := hρsq_mono (mem_Ici.2 le_rfl) hs.le hs.le
    have hρ1 : ρ s ≤ 1 := sphereOrderParam_le_one' fun k ↦ hy_norm k s hs.le
    have h1 : γ * (1 - ρ s ^ 2) ≤ 2 * κ * ρ s ^ 2 * (1 - ρ s) := by
      have hid : 1 - ρ s ^ 2 = (1 + ρ s) * (1 - ρ s) := by ring
      rw [hid]
      have h1ρ : 1 + ρ s ≤ 2 := by linarith
      have hκρ : κ * ρ 0 ^ 2 * (1 + ρ s) ≤ κ * ρ s ^ 2 * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hρ0_le hκ.le) h1ρ
          (by linarith [sphereOrderParam_nonneg (fun k ↦ y k s)]) (by positivity)
      nlinarith [sub_nonneg.mpr hρ1]
    have hle0 : γ * (1 - ρ s ^ 2) - dρ ≤ 0 := by linarith
    have halg : γ * Real.exp (γ * s) * (1 - ρ s ^ 2) + Real.exp (γ * s) * (-dρ) =
        Real.exp (γ * s) * (γ * (1 - ρ s ^ 2) - dρ) := by ring
    rw [halg]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle0
  have hsq_exp : ∀ t ≥ 0, 1 - ρ t ^ 2 ≤ (1 - ρ 0 ^ 2) * Real.exp (-γ * t) := fun t ht ↦ by
    have hle := hg_anti (mem_Ici.2 le_rfl) ht ht
    have hgt : g t ≤ 1 - ρ 0 ^ 2 := by simpa [g] using hle
    have hinv : 1 - ρ t ^ 2 ≤ (1 - ρ 0 ^ 2) * (Real.exp (γ * t))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
      exact hgt
    simpa [← Real.exp_neg, neg_mul] using hinv
  have hC_nonneg : 0 ≤ 1 - ρ 0 ^ 2 := by
    have hρ1 : ρ 0 ≤ 1 := sphereOrderParam_le_one' hy₀
    nlinarith [sphereOrderParam_nonneg (fun k ↦ y k 0)]
  have hbound : ∀ t ≥ 0, 0 ≤ 1 - sphereOrderParam (fun i ↦ x i t) ∧
      1 - sphereOrderParam (fun i ↦ x i t) ≤ (1 - ρ 0 ^ 2) * Real.exp (-γ * t) := fun t ht ↦ by
    rw [← hρ_eq t]
    have hρ0 : 0 ≤ ρ t := sphereOrderParam_nonneg _
    have hρ1 : ρ t ≤ 1 := sphereOrderParam_le_one' fun k ↦ hy_norm k t ht
    refine ⟨sub_nonneg.mpr hρ1, ?_⟩
    have hsq_le : 1 - ρ t ≤ 1 - ρ t ^ 2 := by nlinarith
    exact hsq_le.trans (hsq_exp t ht)
  have htend_sub : Tendsto (fun t ↦ 1 - sphereOrderParam (fun i ↦ x i t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        simpa using (tendsto_const_nhds (x := 1 - ρ 0 ^ 2)).mul
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos))))
      (eventually_atTop.2 ⟨0, fun t ht ↦ (hbound t ht).1⟩)
      (eventually_atTop.2 ⟨0, fun t ht ↦ (hbound t ht).2⟩)
  have htend : Tendsto (fun t ↦ sphereOrderParam (fun i ↦ x i t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_sub
  exact ⟨⟨1 - ρ 0 ^ 2, hC_nonneg, γ, hγ_pos, hbound⟩, htend⟩

/-- **Remark 2.7(1)** (after Proposition 2.6): under the hypotheses of
Proposition 2.6(i), the ensemble diameter converges exponentially to `0` as
`t \to \infty`. -/
theorem tendsto_sphereDiam_zero_of_pos_minMeanInner [NeZero N]
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) {κ : ℝ} (hκ : 0 < κ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x)
    (hx₀ : ∀ i, ‖x i 0‖ = 1)
    (hpos : 0 < sphereMinMeanInner (fun i ↦ x i 0)) :
    (∃ C ≥ 0, ∃ γ > 0, ∀ t ≥ 0,
      sphereDiam (fun i ↦ x i t) ≤ C * Real.exp (-γ * t)) ∧
    Tendsto (fun t ↦ sphereDiam (fun i ↦ x i t)) atTop (𝓝 0) := by
  obtain ⟨⟨C, hC0, γ, hγ, hbound⟩, _⟩ :=
    tendsto_sphereOrderParam_one_of_pos_minMeanInner hΩ hκ hx hx₀ hpos
  have hnorm : ∀ t ≥ 0, ∀ i, ‖x i t‖ = 1 := fun t ht i ↦
    hx.norm_eq_one (fun _ ↦ hΩ) hx₀ i ht
  let C' := 2 * Real.sqrt (2 * (N : ℝ) * C)
  have hC'_nonneg : 0 ≤ C' := by positivity
  have hdiam_le : ∀ t ≥ 0, sphereDiam (fun i ↦ x i t) ≤ C' * Real.exp (-(γ / 2) * t) := by
    intro t ht
    have h1 := sphereDiam_le_two_sqrt_one_sub_orderParam (hnorm t ht)
    have h2 : 2 * (N : ℝ) * (1 - sphereOrderParam (fun i ↦ x i t)) ≤
        2 * (N : ℝ) * C * Real.exp (-γ * t) := by
      have hN0 : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left (hbound t ht).2 hN0]
    have h3 : Real.sqrt (2 * (N : ℝ) * C * Real.exp (-γ * t)) =
        Real.sqrt (2 * (N : ℝ) * C) * Real.exp (-(γ / 2) * t) := by
      rw [Real.sqrt_mul (by positivity), ← Real.sqrt_sq (Real.exp_pos (-(γ / 2) * t)).le,
        ← Real.exp_nat_mul, show (2 : ℕ) * (-(γ / 2) * t) = -γ * t by push_cast; ring]
    calc sphereDiam (fun i ↦ x i t)
        ≤ 2 * Real.sqrt (2 * (N : ℝ) * (1 - sphereOrderParam (fun i ↦ x i t))) := h1
      _ ≤ 2 * Real.sqrt (2 * (N : ℝ) * C * Real.exp (-γ * t)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) zero_le_two
      _ = C' * Real.exp (-(γ / 2) * t) := by rw [h3]; dsimp [C']; ring
  have htend : Tendsto (fun t ↦ sphereDiam (fun i ↦ x i t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        simpa using (tendsto_const_nhds (x := C')).mul
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hγ)))))
      (eventually_atTop.2 ⟨0, fun t _ ↦ sphereDiam_nonneg _⟩)
      (eventually_atTop.2 ⟨0, fun t ht ↦ hdiam_le t ht⟩)
  exact ⟨⟨C', hC'_nonneg, γ / 2, half_pos hγ, hdiam_le⟩, htend⟩

/-- **Proposition 2.6(ii)**: for a homogeneous continuous Lohe sphere flow with
skew-symmetric `\Omega`, `\kappa > 0`, unit initial data, and
`\min_{i,j} \langle \mathbf{x}_i^0, \mathbf{x}_j^0 \rangle > 0`, all pairwise inner products
remain bounded below by their initial minimum and converge exponentially to `1` at rate
`2\kappa \min_{i,j} \langle \mathbf{x}_i^0, \mathbf{x}_j^0 \rangle`, and the ensemble diameter
converges to `0`. -/
theorem tendsto_sphereMinInner_one_of_pos [NeZero N]
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) {κ : ℝ} (hκ : 0 < κ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x)
    (hx₀ : ∀ i, ‖x i 0‖ = 1)
    (hpos : 0 < sphereMinInner (fun i ↦ x i 0)) :
    (∀ t ≥ 0, sphereMinInner (fun i ↦ x i 0) ≤ sphereMinInner (fun i ↦ x i t)) ∧
    (∀ i j : Fin N, ∀ t ≥ 0,
      0 ≤ 1 - inner ℝ (x i t) (x j t) ∧
      1 - inner ℝ (x i t) (x j t) ≤
        (1 - sphereMinInner (fun k ↦ x k 0)) *
          Real.exp (-(2 * κ * sphereMinInner (fun k ↦ x k 0)) * t)) ∧
    Tendsto (fun t ↦ sphereMinInner (fun i ↦ x i t)) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ sphereDiam (fun i ↦ x i t)) atTop (𝓝 0) := by
  have hmean_pos : 0 < sphereMinMeanInner (fun i ↦ x i 0) :=
    hpos.trans_le (sphereMinInner_le_sphereMinMeanInner _)
  obtain ⟨hy_sol, hy₀_eq, hy₀, hy_norm, ha_mean⟩ := homog_frame_setup hΩ hκ hx hx₀ hmean_pos
  let y : Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun k t ↦ Matrix.toEuclideanLin (NormedSpace.exp ((-t) • Ω)) (x k t)
  have hy_init : (fun k ↦ y k 0) = fun k ↦ x k 0 := funext fun k ↦ hy₀_eq k
  let B₀ : ℝ := sphereMinInner (fun k ↦ x k 0)
  have ha_ge : ∀ k : Fin N, ∀ t ≥ 0,
      B₀ ≤ inner ℝ (y k t) (sphereMean (fun j ↦ y j t)) := fun k t ht ↦
    (sphereMinInner_le_sphereMinMeanInner (fun m ↦ x m 0)).trans (ha_mean k t ht)
  have hy_cont := (isContinuousLoheSphereSol_iff.1 hy_sol).1
  let γ : ℝ := 2 * κ * B₀
  have hγ_pos : 0 < γ := mul_pos (mul_pos two_pos hκ) hpos
  have hpair : ∀ i j : Fin N, ∀ t ≥ 0,
      0 ≤ 1 - inner ℝ (x i t) (x j t) ∧
      1 - inner ℝ (x i t) (x j t) ≤ (1 - B₀) * Real.exp (-γ * t) := by
    intro i j t ht
    let g (s : ℝ) : ℝ := Real.exp (γ * s) * (1 - inner ℝ (y i s) (y j s))
    have hg_cont : ContinuousOn g (Ici 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (continuousOn_const.sub ((hy_cont i).inner (hy_cont j)))
    have hg_anti : AntitoneOn g (Ici 0) := by
      refine antitoneOn_Ici_of_hasDerivAt_nonpos hg_cont fun s hs ↦ ?_
      have hd_in := hasDerivAt_inner_homogSphereSol hy_sol hy₀ i j hs
      have hexp_d : HasDerivAt (fun τ ↦ Real.exp (γ * τ)) (γ * Real.exp (γ * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).exp
      refine ⟨_, hexp_d.mul (hd_in.const_sub (1 : ℝ)), ?_⟩
      have hle1 : inner ℝ (y i s) (y j s) ≤ 1 := by
        have hcs := real_inner_le_norm (y i s) (y j s)
        rwa [hy_norm i s hs.le, hy_norm j s hs.le, mul_one] at hcs
      have hsum_ge : 2 * B₀ ≤ inner ℝ (y i s + y j s) (sphereMean (fun k ↦ y k s)) := by
        rw [inner_add_left]
        linarith [ha_ge i s hs.le, ha_ge j s hs.le]
      have hderiv_ge : γ * (1 - inner ℝ (y i s) (y j s)) ≤
          κ * inner ℝ (y i s + y j s) (sphereMean (fun k ↦ y k s)) *
            (1 - inner ℝ (y i s) (y j s)) := by
        have hk : γ ≤ κ * inner ℝ (y i s + y j s) (sphereMean (fun k ↦ y k s)) := by
          dsimp [γ]; nlinarith [hκ]
        exact mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hle1)
      have halg : γ * Real.exp (γ * s) * (1 - inner ℝ (y i s) (y j s)) +
          Real.exp (γ * s) * (-(κ * inner ℝ (y i s + y j s) (sphereMean (fun k ↦ y k s)) *
            (1 - inner ℝ (y i s) (y j s)))) =
          Real.exp (γ * s) * (γ * (1 - inner ℝ (y i s) (y j s)) -
            κ * inner ℝ (y i s + y j s) (sphereMean (fun k ↦ y k s)) *
              (1 - inner ℝ (y i s) (y j s))) := by ring
      rw [halg]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hgt : g t ≤ g 0 := hg_anti (mem_Ici.2 le_rfl) ht ht
    have hg0 : g 0 ≤ 1 - B₀ := by
      have hB : B₀ ≤ inner ℝ (y i 0) (y j 0) := by
        rw [congrFun hy_init i, congrFun hy_init j]
        exact sphereMinInner_le (fun k ↦ x k 0) i j
      simpa [g] using sub_le_sub_left hB 1
    have hle_exp : 1 - inner ℝ (y i t) (y j t) ≤ (1 - B₀) * Real.exp (-γ * t) := by
      have h1 : Real.exp (γ * t) * (1 - inner ℝ (y i t) (y j t)) ≤ 1 - B₀ := hgt.trans hg0
      have h2 : 1 - inner ℝ (y i t) (y j t) ≤ (1 - B₀) * (Real.exp (γ * t))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
        exact h1
      simpa [← Real.exp_neg, neg_mul] using h2
    have hxy : inner ℝ (y i t) (y j t) = inner ℝ (x i t) (x j t) :=
      inner_exp_skew_toEuclideanLin' hΩ (-t) (x i t) (x j t)
    have hle1 : inner ℝ (x i t) (x j t) ≤ 1 := by
      simpa [hx.norm_eq_one (fun _ ↦ hΩ) hx₀ i ht, hx.norm_eq_one (fun _ ↦ hΩ) hx₀ j ht] using
        real_inner_le_norm (x i t) (x j t)
    rw [hxy] at hle_exp
    exact ⟨sub_nonneg.mpr hle1, hle_exp⟩
  have hB_mono : ∀ t ≥ 0, B₀ ≤ sphereMinInner (fun i ↦ x i t) := fun t ht ↦ by
    refine le_sphereMinInner_iff.mpr fun i j ↦ ?_
    have h2 := (hpair i j t ht).2
    have h1B : 0 ≤ 1 - B₀ := by
      have h00 := sphereMinInner_le (fun k ↦ x k 0) 0 0
      have hx00 : inner ℝ (x 0 0) (x 0 0) = 1 := by
        rw [real_inner_self_eq_norm_sq, hx₀ 0, one_pow]
      linarith
    have hexp1 : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hγ_pos])
    nlinarith
  have hB_le1 : ∀ t ≥ 0, sphereMinInner (fun i ↦ x i t) ≤ 1 := fun t ht ↦
    (sphereMinInner_le (fun i ↦ x i t) 0 0).trans (by
      rw [real_inner_self_eq_norm_sq, hx.norm_eq_one (fun _ ↦ hΩ) hx₀ 0 ht, one_pow])
  have hB_bound : ∀ t ≥ 0, 1 - (1 - B₀) * Real.exp (-γ * t) ≤
      sphereMinInner (fun i ↦ x i t) := fun t ht ↦
    le_sphereMinInner_iff.mpr fun i j ↦ by linarith [(hpair i j t ht).2]
  have htend_min : Tendsto (fun t ↦ sphereMinInner (fun i ↦ x i t)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := 1 - B₀)).mul
            (Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos)))))
      tendsto_const_nhds
      (eventually_atTop.2 ⟨0, fun t ht ↦ hB_bound t ht⟩)
      (eventually_atTop.2 ⟨0, fun t ht ↦ hB_le1 t ht⟩)
  exact ⟨hB_mono, hpair, htend_min,
    (tendsto_sphereDiam_zero_of_pos_minMeanInner hΩ hκ hx hx₀ hmean_pos).2⟩

/-- Concrete non-degenerate `d = 2, N = 2` analytic witness for Proposition 2.6
with nonzero homogeneous skew-symmetric matrix `\Omega = \mathrm{planarSkew}\,1`, `\kappa = 1`,
and distinct initial points on `\mathbb{S}^1` satisfying `0 < \mathrm{sphereMinInner}`. -/
theorem exists_continuousSphere_prop24_witness :
    ∃ (Ω : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ)
      (x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)),
      Ωᵀ = -Ω ∧ Ω ≠ 0 ∧ 0 < κ ∧ IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x ∧
        (∀ i, ‖x i 0‖ = 1) ∧ 0 < sphereDiam (fun i ↦ x i 0) ∧
        0 < sphereMinInner (fun i ↦ x i 0) ∧ 0 < sphereMinMeanInner (fun i ↦ x i 0) ∧
        Tendsto (fun t ↦ sphereOrderParam (fun i ↦ x i t)) atTop (𝓝 1) ∧
        Tendsto (fun t ↦ sphereMinInner (fun i ↦ x i t)) atTop (𝓝 1) ∧
        Tendsto (fun t ↦ sphereDiam (fun i ↦ x i t)) atTop (𝓝 0) := by
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := planarSkew 1
  let κ : ℝ := 1
  let u (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-t)
  let φ (t : ℝ) : ℝ := Real.arctan (u t)
  let θ₀ (t : ℝ) : ℝ := t + φ t
  let θ₁ (t : ℝ) : ℝ := t - φ t
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun i t ↦ if i = 0 then circlePoint (θ₀ t) else circlePoint (θ₁ t)
  have hx0_def : ∀ t, x 0 t = circlePoint (θ₀ t) := fun _ ↦ rfl
  have hx1_def : ∀ t, x 1 t = circlePoint (θ₁ t) := fun _ ↦ by simp [x]
  have hΩ : Ωᵀ = -Ω := transpose_planarSkew 1
  have hΩ_ne : Ω ≠ 0 := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [Ω, planarSkew_def] at h10
  have hκ : 0 < κ := zero_lt_one
  have hx₀ : ∀ i, ‖x i 0‖ = 1 := fun i ↦ by fin_cases i <;> simp [x]
  have hφ_cont : Continuous φ :=
    Real.continuous_arctan.comp (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hθ_cont : ∀ i : Fin 2, Continuous (fun t ↦ if i = 0 then θ₀ t else θ₁ t) := fun i ↦ by
    fin_cases i
    · exact continuous_id.add hφ_cont
    · exact continuous_id.sub hφ_cont
  have hx_cont : ∀ i, ContinuousOn (x i) (Ici 0) := fun i ↦ by
    have hfun : x i = fun t ↦ WithLp.toLp 2
        ![Real.cos (if i = 0 then θ₀ t else θ₁ t),
          Real.sin (if i = 0 then θ₀ t else θ₁ t)] := by
      ext t k; fin_cases i <;> simp [x, circlePoint_def]
    rw [hfun]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousOn.comp
      (continuousOn_pi.2 fun k ↦ ?_) (fun _ _ ↦ Set.mem_univ _)
    fin_cases k
    · exact (Real.continuous_cos.comp (hθ_cont i)).continuousOn
    · exact (Real.continuous_sin.comp (hθ_cont i)).continuousOn
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (-(1 / 2) * Real.sin (2 * φ t)) t := fun t ↦ by
    have hu_d : HasDerivAt u (-u t) t := by
      have hd := ((hasDerivAt_neg t).exp).const_mul (1 / 2 : ℝ)
      refine hd.congr_deriv ?_; dsimp [u]; ring
    have hatan := hu_d.arctan
    refine hatan.congr_deriv ?_
    have hpos_den : 0 < 1 + u t ^ 2 := by positivity
    have hsin2 : Real.sin (2 * φ t) = 2 * u t / (1 + u t ^ 2) := by
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hsq : Real.sqrt (1 + u t ^ 2) * Real.sqrt (1 + u t ^ 2) = 1 + u t ^ 2 :=
        Real.mul_self_sqrt hpos_den.le
      rw [mul_assoc 2 _ _, div_mul_div_comm, mul_one, hsq]
      ring
    rw [hsin2]
    field_simp [hpos_den.ne']
  have hx_sol : IsContinuousLoheSphereSol (fun _ ↦ Ω) κ x := by
    refine isContinuousLoheSphereSol_iff.2 ⟨hx_cont, fun i t _ ↦ ?_⟩
    have hcirc_d : ∀ (α : ℝ → ℝ) (α' : ℝ), HasDerivAt α α' t →
        HasDerivAt (fun s ↦ circlePoint (α s))
          (α' • WithLp.toLp 2 ![-Real.sin (α t), Real.cos (α t)]) t := fun α α' hα ↦ by
      have hf : HasFDerivAt (fun s ↦ circlePoint (α s))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (α' • WithLp.toLp 2 ![-Real.sin (α t), Real.cos (α t)])) t := by
        rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
        intro a; rw [hasFDerivWithinAt_univ]
        have hcomp : HasDerivAt (fun s ↦ (circlePoint (α s)).ofLp a)
            ((α' • WithLp.toLp 2 ![-Real.sin (α t), Real.cos (α t)]).ofLp a) t := by
          fin_cases a
          · simpa [circlePoint_def, mul_comm] using hα.cos
          · simpa [circlePoint_def, mul_comm] using hα.sin
        exact hcomp.hasFDerivAt.congr_fderiv (by ext; simp)
      simpa using hf.hasDerivAt
    have hskew_circ (α : ℝ) : Matrix.toEuclideanLin Ω (circlePoint α) =
        WithLp.toLp 2 ![-Real.sin α, Real.cos α] := by
      ext a; fin_cases a <;>
        simp [Ω, planarSkew_def, circlePoint_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hproj_circ (α β : ℝ) :
        circlePoint β - inner ℝ (circlePoint β) (circlePoint α) • circlePoint α =
          Real.sin (β - α) • WithLp.toLp 2 ![-Real.sin α, Real.cos α] := by
      rw [real_inner_comm, inner_circlePoint]
      have hsc := Real.sin_sq_add_cos_sq α
      ext a; fin_cases a <;>
        (simp only [circlePoint_def]; dsimp; rw [Real.sin_sub, Real.cos_sub])
      · linear_combination -Real.cos β * hsc
      · linear_combination -Real.sin β * hsc
    fin_cases i
    · have hθ₀_d : HasDerivAt θ₀ (1 - (1 / 2) * Real.sin (2 * φ t)) t :=
        ((hasDerivAt_id t).add (hφ_d t)).congr_deriv (by ring)
      have hx0_d : HasDerivAt (x 0)
          ((1 - (1 / 2) * Real.sin (2 * φ t)) •
            WithLp.toLp 2 ![-Real.sin (θ₀ t), Real.cos (θ₀ t)]) t := by
        simpa [x] using hcirc_d θ₀ _ hθ₀_d
      refine hx0_d.congr_deriv ?_
      have htan : sphereTangentProj (x 0 t) (sphereMean (fun k ↦ x k t)) =
          (-(1 / 2) * Real.sin (2 * φ t)) • WithLp.toLp 2 ![-Real.sin (θ₀ t), Real.cos (θ₀ t)] := by
        rw [sphereTangentProj_def, sphereMean_def, Fin.sum_univ_two]
        norm_num only
        have hid0 : (1 / 2 : ℝ) • (x 0 t + x 1 t) -
            inner ℝ (x 0 t) ((1 / 2 : ℝ) • (x 0 t + x 1 t)) • x 0 t =
            (1 / 2 : ℝ) • ((x 0 t - inner ℝ (x 0 t) (x 0 t) • x 0 t) +
              (x 1 t - inner ℝ (x 0 t) (x 1 t) • x 0 t)) := by
          simp only [inner_smul_right, inner_add_right, smul_add, smul_sub, smul_smul, add_smul]
          abel
        rw [hid0]
        have h00 : x 0 t - inner ℝ (x 0 t) (x 0 t) • x 0 t = 0 := by
          rw [real_inner_self_eq_norm_sq, show ‖x 0 t‖ = 1 by simp [x], one_pow, one_smul,
            sub_self]
        have h01 : x 1 t - inner ℝ (x 0 t) (x 1 t) • x 0 t =
            Real.sin (θ₁ t - θ₀ t) • WithLp.toLp 2 ![-Real.sin (θ₀ t), Real.cos (θ₀ t)] := by
          rw [real_inner_comm, hx0_def, hx1_def]; exact hproj_circ (θ₀ t) (θ₁ t)
        rw [h00, zero_add, h01, smul_smul]
        have hsin_eq : Real.sin (θ₁ t - θ₀ t) = -Real.sin (2 * φ t) := by
          have : θ₁ t - θ₀ t = -(2 * φ t) := by dsimp [θ₀, θ₁]; ring
          rw [this, Real.sin_neg]
        rw [hsin_eq]
        congr 1; ring
      change (1 - (1 / 2) * Real.sin (2 * φ t)) •
          WithLp.toLp 2 ![-Real.sin (θ₀ t), Real.cos (θ₀ t)] =
        Matrix.toEuclideanLin Ω (x 0 t) +
          κ • sphereTangentProj (x 0 t) (sphereMean (fun k ↦ x k t))
      rw [hx0_def, hskew_circ, ← hx0_def, htan, show κ = (1 : ℝ) from rfl, one_smul, sub_smul,
        one_smul, neg_mul, neg_smul, sub_eq_add_neg]
    · have hθ₁_d : HasDerivAt θ₁ (1 + (1 / 2) * Real.sin (2 * φ t)) t :=
        ((hasDerivAt_id t).sub (hφ_d t)).congr_deriv (by ring)
      have hx1_d : HasDerivAt (x 1)
          ((1 + (1 / 2) * Real.sin (2 * φ t)) •
            WithLp.toLp 2 ![-Real.sin (θ₁ t), Real.cos (θ₁ t)]) t := by
        simpa [x] using hcirc_d θ₁ _ hθ₁_d
      refine hx1_d.congr_deriv ?_
      have htan : sphereTangentProj (x 1 t) (sphereMean (fun k ↦ x k t)) =
          ((1 / 2) * Real.sin (2 * φ t)) • WithLp.toLp 2 ![-Real.sin (θ₁ t), Real.cos (θ₁ t)] := by
        rw [sphereTangentProj_def, sphereMean_def, Fin.sum_univ_two]
        norm_num only
        have hid1 : (1 / 2 : ℝ) • (x 0 t + x 1 t) -
            inner ℝ (x 1 t) ((1 / 2 : ℝ) • (x 0 t + x 1 t)) • x 1 t =
            (1 / 2 : ℝ) • ((x 0 t - inner ℝ (x 1 t) (x 0 t) • x 1 t) +
              (x 1 t - inner ℝ (x 1 t) (x 1 t) • x 1 t)) := by
          simp only [inner_smul_right, inner_add_right, smul_add, smul_sub, smul_smul, add_smul]
          abel
        rw [hid1]
        have h11 : x 1 t - inner ℝ (x 1 t) (x 1 t) • x 1 t = 0 := by
          rw [real_inner_self_eq_norm_sq, show ‖x 1 t‖ = 1 by simp [x], one_pow, one_smul,
            sub_self]
        have h10 : x 0 t - inner ℝ (x 1 t) (x 0 t) • x 1 t =
            Real.sin (θ₀ t - θ₁ t) • WithLp.toLp 2 ![-Real.sin (θ₁ t), Real.cos (θ₁ t)] := by
          rw [real_inner_comm, hx0_def, hx1_def]; exact hproj_circ (θ₁ t) (θ₀ t)
        rw [h11, add_zero, h10, smul_smul]
        have hsin_eq : Real.sin (θ₀ t - θ₁ t) = Real.sin (2 * φ t) := by
          congr 1; dsimp [θ₀, θ₁]; ring
        rw [hsin_eq]
      change (1 + (1 / 2) * Real.sin (2 * φ t)) •
          WithLp.toLp 2 ![-Real.sin (θ₁ t), Real.cos (θ₁ t)] =
        Matrix.toEuclideanLin Ω (x 1 t) +
          κ • sphereTangentProj (x 1 t) (sphereMean (fun k ↦ x k t))
      rw [hx1_def, hskew_circ, ← hx1_def, htan, show κ = (1 : ℝ) from rfl, one_smul, add_smul,
        one_smul]
  have hcos_init : inner ℝ (x 0 0) (x 1 0) = 3 / 5 := by
    have h01 : inner ℝ (x 0 0) (x 1 0) = Real.cos (θ₁ 0 - θ₀ 0) := by
      simpa [x] using inner_circlePoint (θ₀ 0) (θ₁ 0)
    rw [h01, show θ₁ 0 - θ₀ 0 = -(2 * φ 0) by dsimp [θ₀, θ₁]; ring, Real.cos_neg,
      Real.cos_two_mul, show φ 0 = Real.arctan (1 / 2 : ℝ) by simp [φ, u], Real.cos_arctan]
    have hsq : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) ^ 2 = 5 / 4 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [div_pow, one_pow, hsq]; norm_num
  have hdiam0 : 0 < sphereDiam (fun i ↦ x i 0) := by
    have hsub_sq : ‖x 0 0 - x 1 0‖ ^ 2 = 4 / 5 := by
      rw [norm_sub_sq_real, hx₀ 0, hx₀ 1, hcos_init]; norm_num
    exact (by nlinarith [norm_nonneg (x 0 0 - x 1 0)] : 0 < ‖x 0 0 - x 1 0‖).trans_le
      (norm_sub_le_sphereDiam (fun i ↦ x i 0) 0 1)
  have hmin0 : 0 < sphereMinInner (fun i ↦ x i 0) := lt_sphereMinInner_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j
    · change 0 < inner ℝ (x 0 0) (x 0 0)
      rw [real_inner_self_eq_norm_sq, hx₀ 0]; norm_num
    · change 0 < inner ℝ (x 0 0) (x 1 0)
      rw [hcos_init]; norm_num
    · change 0 < inner ℝ (x 1 0) (x 0 0)
      rw [real_inner_comm, hcos_init]; norm_num
    · change 0 < inner ℝ (x 1 0) (x 1 0)
      rw [real_inner_self_eq_norm_sq, hx₀ 1]; norm_num
  have hmin_mean0 : 0 < sphereMinMeanInner (fun i ↦ x i 0) :=
    hmin0.trans_le (sphereMinInner_le_sphereMinMeanInner _)
  exact ⟨Ω, κ, x, hΩ, hΩ_ne, hκ, hx_sol, hx₀, hdiam0, hmin0, hmin_mean0,
    (tendsto_sphereOrderParam_one_of_pos_minMeanInner hΩ hκ hx_sol hx₀ hmin_mean0).2,
    (tendsto_sphereMinInner_one_of_pos hΩ hκ hx_sol hx₀ hmin0).2.2.1,
    (tendsto_sphereMinInner_one_of_pos hΩ hκ hx_sol hx₀ hmin0).2.2.2⟩

end Proposition24

end Papers.arxiv_2110_12366
