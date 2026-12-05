module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04819.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Local Contextual Recommendation: Exponential Packing and Lower Bound (`thm:locallb`)

Formalization of Section `sec:loc-lb` (`contextual-search-not-worse.tex:134-154`, `intro.tex:31`)
from Gollapudi, Guruganesh, Kollias, Manurangsi, Paes Leme, and Schneider (`arXiv:2106.04819v1`):
constructing an exponential-in-dimension spherical cap packing orthogonal to `e₀` with pairwise
inner products at most `1 / 10`, and proving the `min(2^Ω(d), Ω(T))` minimax expected regret
lower bound for randomized local contextual recommendation algorithms with list size `2^Ω(d)`.

## Main declarations

- `Papers.arxiv_2106_04819.localAdvWeight`, `Papers.arxiv_2106_04819.localAdvFeedback`
- `Papers.arxiv_2106_04819.localAdvWeight_mem_unitBall`,
  `Papers.arxiv_2106_04819.localAdv_instance_properties`
- `Papers.arxiv_2106_04819.localAdvHistory`, `Papers.arxiv_2106_04819.localAdvList`
- `Papers.arxiv_2106_04819.local_contextual_lower_bound`,
  `Papers.arxiv_2106_04819.local_contextual_lower_bound_list_only`

## Source correspondence

- `contextual-search-not-worse.tex:139-154` and
  `intro.tex:31` (`thm:locallb`):
  `local_contextual_lower_bound`, `local_contextual_lower_bound_list_only`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Exponential-in-dimension spherical packing -/

section SphericalPacking

private def IsTenthInnerPacking {m : ℕ} (P : Finset (Vec m)) : Prop :=
  (∀ x ∈ P, x ∈ Metric.sphere (0 : Vec m) 1) ∧
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ⟪x, y⟫_ℝ ≤ 1 / 10)

private lemma norm_sub_sq_of_mem_sphere {m : ℕ} {x y : Vec m}
    (hx : x ∈ Metric.sphere (0 : Vec m) 1) (hy : y ∈ Metric.sphere (0 : Vec m) 1) :
    ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫_ℝ := by
  rw [Metric.mem_sphere, dist_zero_right] at hx hy
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy, real_inner_comm y x]; ring

private lemma volumeReal_closedBall_eq_rpow_mul {m : ℕ} (x : Vec m) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.closedBall x r) =
      r ^ m * volume.real (Metric.closedBall (0 : Vec m) 1) := by
  have hset : Metric.closedBall x r = x +ᵥ (r • Metric.closedBall (0 : Vec m) 1) := by
    ext z; simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero,
      mem_vadd_set, mem_smul_set, vadd_eq_add]
    refine ⟨fun hz ↦ ⟨z - x, ⟨r⁻¹ • (z - x), ?_, ?_⟩, add_sub_cancel x z⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr, mul_one]; exact hz
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
  rw [hset, measureReal_def, measure_vadd, ← measureReal_def, Convex.volumeReal_smul_nonneg hr.le]
  simp

private lemma isTenthInnerPacking_card_le {m : ℕ} {P : Finset (Vec m)}
    (hP : IsTenthInnerPacking P) : P.card ≤ 3 ^ m := by
  have hdisj : (P : Set (Vec m)).PairwiseDisjoint (fun x ↦ Metric.closedBall x (1 / 2 : ℝ)) := by
    intro x hx y hy hxy; rw [Finset.mem_coe] at hx hy; rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy; rw [Metric.mem_closedBall] at hzx hzy
    have hdist : dist x y ≤ 1 := by linarith [dist_triangle x z y, dist_comm z x, dist_comm z y]
    have hsq : ‖x - y‖ ^ 2 ≤ 1 := by rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := x) (y := y)]
    have hge : (9 / 5 : ℝ) ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_of_mem_sphere (hP.1 x hx) (hP.1 y hy)]; linarith [hP.2 x hx y hy hxy]
    linarith
  have hsub : (⋃ x ∈ P, Metric.closedBall x (1 / 2 : ℝ)) ⊆
      Metric.closedBall (0 : Vec m) (3 / 2 : ℝ) := by
    intro z hz; obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hzx ⊢
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hP.1 x hx
    calc ‖z - 0‖ = ‖x + (z - x)‖ := by simp
      _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by linarith
  have hvol_le : ∑ x ∈ P, volume.real (Metric.closedBall x (1 / 2 : ℝ)) ≤
      volume.real (Metric.closedBall (0 : Vec m) (3 / 2 : ℝ)) := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun x _ ↦ (isCompact_closedBall x (1 / 2)).measure_lt_top.ne,
      ← measure_biUnion_finset hdisj fun x _ ↦ Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.toReal_mono (isCompact_closedBall (0 : Vec m) (3 / 2)).measure_lt_top.ne
      (measure_mono hsub)
  rw [volumeReal_closedBall_eq_rpow_mul 0 (by norm_num : (0 : ℝ) < 3 / 2),
    Finset.sum_congr rfl fun x _ ↦ volumeReal_closedBall_eq_rpow_mul x (by norm_num),
    Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hpow : (P.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ m :=
    le_of_mul_le_mul_right (by linarith)
      (Convex.isConvexBody_closedBall (0 : Vec m) zero_lt_one).volumeReal_pos
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have hcardR : (P.card : ℝ) ≤ (3 : ℝ) ^ m := by
    calc (P.card : ℝ) = ((P.card : ℝ) * (1 / 2 : ℝ) ^ m) / (1 / 2 : ℝ) ^ m :=
          (mul_div_cancel_right₀ _ hhalf_pos.ne').symm
      _ ≤ (3 / 2 : ℝ) ^ m / (1 / 2 : ℝ) ^ m := div_le_div_of_nonneg_right hpow hhalf_pos.le
      _ = (3 : ℝ) ^ m := by rw [← div_pow]; norm_num
  exact_mod_cast hcardR

private lemma insert_tenthInnerPacking {m : ℕ} {P : Finset (Vec m)} (hP : IsTenthInnerPacking P)
    {y : Vec m} (hy : y ∈ Metric.sphere (0 : Vec m) 1) (hall : ∀ x ∈ P, ⟪x, y⟫_ℝ < 1 / 10) :
    y ∉ P ∧ IsTenthInnerPacking (by classical exact insert y P) := by
  have hy_notMem : y ∉ P := fun hyP ↦ by
    have h1 := hall y hyP; rw [Metric.mem_sphere, dist_zero_right] at hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow] at h1; linarith
  refine ⟨hy_notMem, fun x hx ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · classical rcases Finset.mem_insert.mp hx with rfl | hxP; exacts [hy, hP.1 x hxP]
  · classical rcases Finset.mem_insert.mp ha with rfl | haP <;>
      rcases Finset.mem_insert.mp hb with rfl | hbP
    · exact absurd rfl hab
    · rw [real_inner_comm]; exact (hall b hbP).le
    · exact (hall a haP).le
    · exact hP.2 a haP b hbP hab

private lemma exists_maximal_tenthInnerPacking (m : ℕ) [NeZero m] :
    ∃ P : Finset (Vec m), IsTenthInnerPacking P ∧
      ∀ y ∈ Metric.sphere (0 : Vec m) 1, ∃ x ∈ P, 1 / 10 ≤ ⟪x, y⟫_ℝ := by
  classical
  suffices h : ∀ k : ℕ, ∀ P : Finset (Vec m), IsTenthInnerPacking P → 3 ^ m - P.card ≤ k →
      ∃ Q : Finset (Vec m), IsTenthInnerPacking Q ∧
        ∀ y ∈ Metric.sphere (0 : Vec m) 1, ∃ x ∈ Q, 1 / 10 ≤ ⟪x, y⟫_ℝ from
    h (3 ^ m) {EuclideanSpace.single 0 1}
      ⟨by simp [PiLp.norm_single], fun x hx y hy hxy ↦ by
        simp only [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy⟩
      (Nat.sub_le _ _)
  intro k; induction k with
  | zero =>
    intro P hP hk; refine ⟨P, hP, fun y hy ↦ ?_⟩; by_contra! hall
    obtain ⟨hy_notMem, hP'⟩ := insert_tenthInnerPacking hP hy hall
    have := isTenthInnerPacking_card_le hP'; have := Finset.card_insert_of_notMem hy_notMem; omega
  | succ k ih =>
    intro P hP hk
    by_cases hmax : ∀ y ∈ Metric.sphere (0 : Vec m) 1, ∃ x ∈ P, 1 / 10 ≤ ⟪x, y⟫_ℝ
    · exact ⟨P, hP, hmax⟩
    · push Not at hmax; obtain ⟨y, hy, hall⟩ := hmax
      obtain ⟨hy_notMem, hP'⟩ := insert_tenthInnerPacking hP hy hall
      have := isTenthInnerPacking_card_le hP'; have := Finset.card_insert_of_notMem hy_notMem
      exact ih (insert y P) hP' (by omega)

private def sphericalCapCone {m : ℕ} (x : Vec m) : Set (Vec m) :=
  {z | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Metric.sphere (0 : Vec m) 1, 1 / 10 ≤ ⟪x, y⟫_ℝ ∧ z = t • y}

private noncomputable def capDilateMap {m : ℕ} (x : Vec m) : Vec m →ₗ[ℝ] Vec m where
  toFun z := (2 : ℝ) • (⟪z, x⟫_ℝ • x) + Real.sqrt (132 / 133) • (z - ⟪z, x⟫_ℝ • x)
  map_add' z₁ z₂ := by rw [inner_add_left, add_smul, smul_add, add_sub_add_comm, smul_add]; module
  map_smul' c z := by simp only [RingHom.id_apply, real_inner_smul_left, mul_smul]; module

private lemma sphericalCapCone_subset_capDilateMap {m : ℕ} {x : Vec m}
    (hx : x ∈ Metric.sphere (0 : Vec m) 1) :
    sphericalCapCone x ⊆ capDilateMap x '' Metric.closedBall (0 : Vec m) 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have hx_inner : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  set b : ℝ := Real.sqrt (132 / 133)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by norm_num)
  have hb_sq : b ^ 2 = 132 / 133 := Real.sq_sqrt (by norm_num)
  rintro z ⟨t, ht, y, hy, hxy, rfl⟩; rw [Metric.mem_sphere, dist_zero_right] at hy
  set α : ℝ := ⟪y, x⟫_ℝ
  have hα_ge : 1 / 10 ≤ α := by simpa [α, real_inner_comm] using hxy
  let yPerp : Vec m := y - α • x
  have hyPerp_orth : ⟪yPerp, x⟫_ℝ = 0 := by
    dsimp [yPerp, α]; rw [inner_sub_left, real_inner_smul_left, hx_inner, mul_one, sub_self]
  have hx_yPerp : ⟪x, yPerp⟫_ℝ = 0 := by rw [real_inner_comm, hyPerp_orth]
  have hyPerp_sq : ‖yPerp‖ ^ 2 = 1 - α ^ 2 := by
    have hpyth : ‖α • x + yPerp‖ ^ 2 = ‖α • x‖ ^ 2 + ‖yPerp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp_rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hyPerp_orth, hx_yPerp, norm_smul, Real.norm_eq_abs, hx, mul_one, sq_abs]; ring
    rw [show α • x + yPerp = y by dsimp [yPerp]; abel, hy, one_pow, norm_smul, hx, mul_one,
      Real.norm_eq_abs, sq_abs] at hpyth; linarith
  let w : Vec m := (t * (α / 2)) • x + (t / b) • yPerp
  have hw_inner : ⟪w, x⟫_ℝ = t * (α / 2) := by
    dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hx_inner, hyPerp_orth]; ring
  have hw_perp : w - ⟪w, x⟫_ℝ • x = (t / b) • yPerp := by rw [hw_inner]; dsimp [w]; abel
  refine ⟨w, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hpyth : ‖w‖ ^ 2 = t ^ 2 * ((α / 2) ^ 2 + (1 - α ^ 2) / b ^ 2) := by
      dsimp [w]; rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp_rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hyPerp_orth, hx_yPerp, hx, hyPerp_sq]; ring
    have hquad : (α / 2) ^ 2 + (1 - α ^ 2) / b ^ 2 ≤ 1 := by
      rw [div_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, hb_sq]; nlinarith
    have hw_sq : ‖w‖ ^ 2 ≤ 1 := by
      rw [hpyth]; nlinarith [ht.1, ht.2, sq_nonneg (α / 2),
        div_nonneg (show 0 ≤ 1 - α ^ 2 by nlinarith) (sq_nonneg b)]
    nlinarith [norm_nonneg w]
  · change (2 : ℝ) • (⟪w, x⟫_ℝ • x) + b • (w - ⟪w, x⟫_ℝ • x) = t • y
    rw [hw_perp, hw_inner, smul_smul, smul_smul,
      show (2 : ℝ) * (t * (α / 2)) = t * α by ring, mul_div_cancel₀ _ hb_pos.ne']
    dsimp [yPerp]; module

private lemma exists_linearIsometryEquiv_single_zero {m : ℕ} [NeZero m]
    {x : Vec m} (hx : x ∈ Metric.sphere (0 : Vec m) 1) :
    ∃ U : Vec m ≃ₗᵢ[ℝ] Vec m, U (EuclideanSpace.single 0 1) = x := by
  let e₀ : Vec m := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  rw [Metric.mem_sphere, dist_zero_right] at hx
  exact ⟨Submodule.reflection (ℝ ∙ (e₀ - x))ᗮ, Submodule.reflection_sub (he₀.trans hx.symm)⟩

private lemma det_capDilateMap {m : ℕ} [NeZero m] {x : Vec m}
    (hx : x ∈ Metric.sphere (0 : Vec m) 1) :
    |LinearMap.det (capDilateMap x)| = 2 * Real.sqrt (132 / 133) ^ (m - 1) := by
  let e₀ : Vec m := EuclideanSpace.single 0 1
  obtain ⟨U, hUe₀⟩ := exists_linearIsometryEquiv_single_zero hx
  have hconj : capDilateMap e₀ =
      U.symm.toLinearEquiv.toLinearMap ∘ₗ capDilateMap x ∘ₗ U.toLinearEquiv.toLinearMap := by
    refine LinearMap.ext fun z ↦ U.injective ?_
    simp only [LinearMap.comp_apply]; dsimp [capDilateMap]
    have hinner : ⟪U z, x⟫_ℝ = ⟪z, e₀⟫_ℝ := by rw [← hUe₀, U.inner_map_map]
    rw [map_add, map_smul, map_smul, map_smul, map_sub, map_smul, hUe₀, hinner]; simp
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let diagFn : Fin m → ℝ := fun i ↦ if i = 0 then (2 : ℝ) else Real.sqrt (132 / 133)
  have hmat : LinearMap.toMatrix b b (capDilateMap e₀) = Matrix.diagonal diagFn := by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hb_j : b j = EuclideanSpace.single j 1 := by simp [b, EuclideanSpace.basisFun_toBasis]
    have hrepr : ∀ w : Vec m, b.repr w i = w i :=
      fun w ↦ by simp [b, EuclideanSpace.basisFun_toBasis]
    rw [hrepr, hb_j]
    change ((2 : ℝ) • (⟪EuclideanSpace.single j (1 : ℝ), e₀⟫_ℝ • e₀) +
        Real.sqrt (132 / 133) • (EuclideanSpace.single j (1 : ℝ) -
          ⟪EuclideanSpace.single j (1 : ℝ), e₀⟫_ℝ • e₀)) i = if i = j then diagFn i else 0
    have hinner_je : ⟪EuclideanSpace.single j (1 : ℝ), e₀⟫_ℝ = if j = 0 then 1 else 0 := by
      dsimp [e₀]; rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
    rw [hinner_je]; by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte, one_smul, diagFn]; by_cases hi : i = 0 <;> simp [e₀, hi]
    · simp only [hj, ↓reduceIte, zero_smul, smul_zero, sub_zero, zero_add, diagFn]
      by_cases hij : i = j <;> simp [hj, hij]
  have hdet_e₀ : LinearMap.det (capDilateMap e₀) = 2 * Real.sqrt (132 / 133) ^ (m - 1) := by
    have hprod : ∏ i ∈ Finset.univ.erase (0 : Fin m), diagFn i = Real.sqrt (132 / 133) ^ (m - 1) :=
      calc ∏ i ∈ Finset.univ.erase (0 : Fin m), diagFn i
          = ∏ _i ∈ Finset.univ.erase (0 : Fin m), Real.sqrt (132 / 133) :=
            Finset.prod_congr rfl fun i hi ↦ by
              simp only [diagFn, (Finset.mem_erase.mp hi).1, ↓reduceIte]
        _ = Real.sqrt (132 / 133) ^ (m - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal,
      ← Finset.insert_erase (Finset.mem_univ (0 : Fin m)),
      Finset.prod_insert (Finset.notMem_erase _ _), hprod]
    simp only [diagFn, ↓reduceIte]
  rw [show LinearMap.det (capDilateMap x) = LinearMap.det (capDilateMap e₀) by
    rw [hconj]; exact (LinearMap.det_conj (capDilateMap x) U.symm.toLinearEquiv).symm,
    hdet_e₀, abs_of_nonneg (by positivity)]

private lemma exists_sphere_inner_le_tenth_packing (m : ℕ) [NeZero m] :
    ∃ P : Finset (Vec m), IsTenthInnerPacking P ∧
      (1 / 10 : ℝ) * (1001 / 1000 : ℝ) ^ m ≤ (P.card : ℝ) := by
  obtain ⟨P, hP, hmax⟩ := exists_maximal_tenthInnerPacking m; refine ⟨P, hP, ?_⟩
  have hPne : P.Nonempty := by
    obtain ⟨x, hxP, _⟩ := hmax (EuclideanSpace.single 0 1) (by simp [PiLp.norm_single])
    exact ⟨x, hxP⟩
  by_cases hm1000 : m ≤ 1000
  · have hPpos : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hPne
    have hp1000 : (1 / 10 : ℝ) * (1001 / 1000 : ℝ) ^ 1000 ≤ 1 := by
      rw [show (1001 / 1000 : ℝ) ^ 1000 = ((1001 / 1000 : ℝ) ^ 100) ^ 10 by rw [← pow_mul]]
      exact le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (1001 / 1000 : ℝ) ^ 100 ≤ 12 / 10) 10)
        (by norm_num)) (by norm_num)
    exact le_trans (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hm1000) (by norm_num)) hp1000) hPpos
  have hcover : Metric.closedBall (0 : Vec m) 1 ⊆ ⋃ x ∈ P, sphericalCapCone x := by
    intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
    by_cases hz0 : z = 0
    · obtain ⟨x, hxP⟩ := hPne; rw [mem_iUnion₂]
      refine ⟨x, hxP, 0, ⟨le_rfl, zero_le_one⟩, x, hP.1 x hxP, ?_, by simp [hz0]⟩
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hP.1 x hxP
      rw [real_inner_self_eq_norm_sq, hx1, one_pow]; norm_num
    · have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0; let y : Vec m := ‖z‖⁻¹ • z
      have hy : y ∈ Metric.sphere (0 : Vec m) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]; dsimp [y]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hznorm_pos.le),
          inv_mul_cancel₀ hznorm_pos.ne']
      obtain ⟨x, hxP, hxy⟩ := hmax y hy; rw [mem_iUnion₂]
      refine ⟨x, hxP, ‖z‖, ⟨hznorm_pos.le, hz⟩, y, hy, hxy, ?_⟩
      dsimp [y]; rw [smul_smul, mul_inv_cancel₀ hznorm_pos.ne', one_smul]
  have hfin_ell : ∀ x ∈ P, volume (capDilateMap x '' Metric.closedBall (0 : Vec m) 1) ≠ ∞ := by
    intro x _; rw [Measure.addHaar_image_linearMap]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (isCompact_closedBall (0 : Vec m) 1).measure_lt_top.ne
  have hvol_sum : volume.real (Metric.closedBall (0 : Vec m) 1) ≤
      ∑ x ∈ P, volume.real (capDilateMap x '' Metric.closedBall (0 : Vec m) 1) := by
    simp only [measureReal_def]; rw [← ENNReal.toReal_sum hfin_ell]
    exact le_trans (ENNReal.toReal_mono (ne_top_of_le_ne_top
        (ENNReal.sum_lt_top.mpr fun x hx ↦ (hfin_ell x hx).lt_top).ne
        (measure_biUnion_finset_le P _)) (measure_mono (hcover.trans
          (iUnion₂_mono fun x hx ↦ sphericalCapCone_subset_capDilateMap (hP.1 x hx)))))
      (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin_ell) (measure_biUnion_finset_le P _))
  have hterm : ∀ x ∈ P, volume.real (capDilateMap x '' Metric.closedBall (0 : Vec m) 1) =
      (2 * Real.sqrt (132 / 133) ^ (m - 1)) * volume.real (Metric.closedBall (0 : Vec m) 1) := by
    intro x hx; rw [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), det_capDilateMap (hP.1 x hx), measureReal_def]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hvol_sum
  have h1_le : 1 ≤ (P.card : ℝ) * (2 * Real.sqrt (132 / 133) ^ (m - 1)) :=
    le_of_mul_le_mul_right (by linarith)
      (Convex.isConvexBody_closedBall (0 : Vec m) zero_lt_one).volumeReal_pos
  have hfac_le : 2 * Real.sqrt (132 / 133) ^ (m - 1) ≤ 10 * (1000 / 1001 : ℝ) ^ m := by
    set r : ℝ := (133 / 132 : ℝ) * (1000 / 1001 : ℝ) ^ 2
    have hr400 : (4 : ℝ) ≤ r ^ (m - 1) := by
      calc (4 : ℝ) ≤ ((17 : ℝ) / 10) ^ 4 := by norm_num
        _ ≤ (r ^ 100) ^ 4 := pow_le_pow_left₀ (by norm_num) (by norm_num [r]) 4
        _ = r ^ 400 := by rw [← pow_mul]
        _ ≤ r ^ (m - 1) := pow_le_pow_right₀ (by norm_num [r]) (by omega)
    have hinv : (132 / 133 : ℝ) ^ (m - 1) * r ^ (m - 1) = ((1000 / 1001 : ℝ) ^ 2) ^ (m - 1) := by
      rw [← mul_pow]; congr 1; norm_num [r]
    have hsq : (2 * Real.sqrt (132 / 133) ^ (m - 1)) ^ 2 ≤ (10 * (1000 / 1001 : ℝ) ^ m) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (m - 1) 2, pow_mul, Real.sq_sqrt (by norm_num),
        mul_pow, ← pow_mul, mul_comm m 2, pow_mul, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      have hpow_ge : 4 * (132 / 133 : ℝ) ^ (m - 1) ≤
          100 * (1000 / 1001 : ℝ) ^ 2 * ((1000 / 1001 : ℝ) ^ 2) ^ (m - 1) := by
        rw [← hinv, mul_comm ((132 / 133 : ℝ) ^ (m - 1)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num)
          (mul_le_mul_of_nonneg_left hr400 (by positivity))) (pow_nonneg (by norm_num) (m - 1))
      calc 4 * (132 / 133 : ℝ) ^ (m - 1)
          ≤ 100 * (1000 / 1001 : ℝ) ^ 2 * ((1000 / 1001 : ℝ) ^ 2) ^ (m - 1) := hpow_ge
        _ = 10 ^ 2 * ((1000 / 1001 : ℝ) ^ 2) ^ m := by
            rw [show 100 = (10 : ℝ) ^ 2 by norm_num, mul_assoc, ← pow_succ',
              Nat.sub_add_cancel (by omega)]
    nlinarith [show 0 ≤ 2 * Real.sqrt (132 / 133) ^ (m - 1) by positivity,
      show 0 ≤ 10 * (1000 / 1001 : ℝ) ^ m by positivity]
  have h1_le' : 1 ≤ (P.card : ℝ) * (10 * (1000 / 1001 : ℝ) ^ m) :=
    le_trans h1_le (mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _))
  have hpos_pow : (0 : ℝ) < (1000 / 1001 : ℝ) ^ m := by positivity
  calc (1 / 10 : ℝ) * (1001 / 1000 : ℝ) ^ m
      = 1 / (10 * (1000 / 1001 : ℝ) ^ m) := by
        rw [show (1001 / 1000 : ℝ) = ((1000 / 1001 : ℝ))⁻¹ by norm_num, inv_pow]
        field_simp [hpos_pow.ne']
    _ ≤ ((P.card : ℝ) * (10 * (1000 / 1001 : ℝ) ^ m)) / (10 * (1000 / 1001 : ℝ) ^ m) :=
        div_le_div_of_nonneg_right h1_le' (by positivity)
    _ = (P.card : ℝ) := mul_div_cancel_right₀ _ (by positivity)

private noncomputable def embedTail {m : ℕ} : Vec m →ₗᵢ[ℝ] Vec (m + 1) where
  toFun y := WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i : Fin m ↦ y i))
  map_add' y₁ y₂ := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c y := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  norm_map' y := by
    have hsq : ‖(WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i : Fin m ↦ y i)) : Vec (m + 1))‖ ^ 2 =
        ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp
    change ‖(WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i : Fin m ↦ y i)) : Vec (m + 1))‖ = ‖y‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i : Fin m ↦ y i)) : Vec (m + 1)),
      norm_nonneg y]

private lemma exists_orthogonal_sphere_packing {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ S : Finset (Vec d),
      (∀ u ∈ S, u ∈ unitSphere d ∧ ⟪u, EuclideanSpace.single 0 1⟫_ℝ = 0) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 10) ∧
      (1 / 10 : ℝ) * (1001 / 1000 : ℝ) ^ (d - 1) ≤ (S.card : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : NeZero m := ⟨by omega⟩
  obtain ⟨P, hP, hcard⟩ := exists_sphere_inner_le_tenth_packing m
  let emb : Vec m ↪ Vec (m + 1) := ⟨embedTail, embedTail.injective⟩
  refine ⟨P.map emb, ?_, ?_, by simpa [Finset.card_map] using hcard⟩
  · intro u hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu; dsimp [emb]
    refine ⟨?_, ?_⟩
    · rw [mem_unitSphere_iff, embedTail.norm_map]
      simpa [Metric.mem_sphere, dist_zero_right] using hP.1 y hy
    · rw [EuclideanSpace.inner_single_right]; dsimp [embedTail]; simp
  · intro u hu v hv huv
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_map.mp hv
    dsimp [emb]; rw [embedTail.inner_map_map]
    exact hP.2 y₁ hy₁ y₂ hy₂ fun h ↦ huv (congr_arg emb h)

end SphericalPacking

/-! ### 2. Adversarial local contextual instance and Yao minimax lower bound -/

section LocalLowerBound

/-- Adversarial hidden weight vector `wStar u = (2 / 10) • e₀ + (8 / 10) • u` (`thm:locallb`). -/
noncomputable def localAdvWeight {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 / 10 : ℝ) • EuclideanSpace.single 0 1 + (8 / 10 : ℝ) • u

theorem localAdvWeight_def {d : ℕ} [NeZero d] (u : EuclideanSpace ℝ (Fin d)) :
    localAdvWeight u = (2 / 10 : ℝ) • EuclideanSpace.single 0 1 + (8 / 10 : ℝ) • u := by rfl

/-- Adversarial local feedback returning `u` if `u ∈ L` and the safe default action `e₀`
otherwise (`thm:locallb`). -/
noncomputable def localAdvFeedback {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d))
    (L : Finset (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := by
  classical exact if u ∈ L then u else EuclideanSpace.single 0 1

theorem localAdvFeedback_def {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d))
    (L : Finset (EuclideanSpace ℝ (Fin d))) :
    localAdvFeedback u L =
      if u ∈ (L : Set (EuclideanSpace ℝ (Fin d))) then u else EuclideanSpace.single 0 1 := by
  dsimp [localAdvFeedback]; classical simp

/-- Whenever `u ∈ unitSphere d` and `⟪u, e₀⟫_ℝ = 0`, `localAdvWeight u` lies in `unitBall d`. -/
theorem localAdvWeight_mem_unitBall {d : ℕ} [NeZero d]
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitSphere d)
    (horth : ⟪u, EuclideanSpace.single 0 1⟫_ℝ = 0) :
    localAdvWeight u ∈ unitBall d := by
  rw [mem_unitBall_iff]; rw [mem_unitSphere_iff] at hu
  have he₀ : ‖(EuclideanSpace.single 0 1 : Vec d)‖ = 1 := by simp [PiLp.norm_single]
  have horth' : ⟪(EuclideanSpace.single 0 1 : Vec d), u⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact horth
  have hsq : ‖localAdvWeight u‖ ^ 2 ≤ 1 := by
    rw [localAdvWeight_def, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, horth, horth', he₀, hu]; norm_num
  nlinarith [norm_nonneg (localAdvWeight u)]

/-- For any packing `S` of unit vectors orthogonal to `e₀` with pairwise inner products `≤ 1 / 10`,
every `u ∈ S` is optimal in `insert e₀ S` under `localAdvWeight u`, `localAdvFeedback u L` is valid
local feedback on every `L ⊆ insert e₀ S`, and any list `L ⊆ insert e₀ S` omitting `u` incurs
per-round loss at least `6 / 10`. -/
theorem localAdv_instance_properties {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ u ∈ S, u ∈ unitSphere d ∧ ⟪u, EuclideanSpace.single 0 1⟫_ℝ = 0)
    (hSpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 10)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ S) :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let X_all : Finset (EuclideanSpace ℝ (Fin d)) := by classical exact insert e₀ S
    u ∈ bestResponseSet (X_all : Set (EuclideanSpace ℝ (Fin d))) (localAdvWeight u) ∧
    (∀ L : Finset (EuclideanSpace ℝ (Fin d)), L ⊆ X_all →
      IsValidLocalFeedback (X_all : Set (EuclideanSpace ℝ (Fin d)))
        (L : Set (EuclideanSpace ℝ (Fin d))) (localAdvWeight u) (localAdvFeedback u L)) ∧
    (∀ L : Finset (EuclideanSpace ℝ (Fin d)), L ⊆ X_all → u ∉ L →
      (6 / 10 : ℝ) ≤ listRoundLoss (localAdvWeight u) u (L : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ L : Finset (EuclideanSpace ℝ (Fin d)), L ⊆ X_all →
      0 ≤ listRoundLoss (localAdvWeight u) u (L : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro e₀ X_all
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e₀, PiLp.norm_single]
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.mp (hS u hu).1, one_pow]
  have hu_e₀ : ⟪u, e₀⟫_ℝ = 0 := (hS u hu).2
  have he₀_u : ⟪e₀, u⟫_ℝ = 0 := by rw [real_inner_comm, hu_e₀]
  have hval_u : ⟪u, localAdvWeight u⟫_ℝ = 8 / 10 := by
    rw [localAdvWeight_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hu_e₀, hu_inner]; norm_num
  have hval_e₀ : ⟪e₀, localAdvWeight u⟫_ℝ = 2 / 10 := by
    rw [localAdvWeight_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      he₀_inner, he₀_u]; norm_num
  have hval_other : ∀ x ∈ X_all, x ≠ u → ⟪x, localAdvWeight u⟫_ℝ ≤ 2 / 10 := by
    intro x hx hxu; dsimp [X_all] at hx; classical
    rcases Finset.mem_insert.mp hx with rfl | hxS; · exact hval_e₀.le
    · rw [localAdvWeight_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        (hS x hxS).2]; linarith [hSpair x hxS u hu hxu]
  have hu_mem_X : u ∈ X_all := by dsimp [X_all]; classical exact Finset.mem_insert_of_mem hu
  have he₀_mem_X : e₀ ∈ X_all := by dsimp [X_all]; classical exact Finset.mem_insert_self _ _
  have hbr : u ∈ bestResponseSet (X_all : Set (Vec d)) (localAdvWeight u) := by
    rw [mem_bestResponseSet_iff]; refine ⟨hu_mem_X, fun x hx ↦ ?_⟩
    by_cases hxu : x = u; · subst hxu; exact le_rfl
    · linarith [hval_other x hx hxu, hval_u]
  refine ⟨hbr, ?_, ?_, ?_⟩
  · intro L hLX; rw [isValidLocalFeedback_iff, localAdvFeedback_def]; split_ifs with huL
    · exact ⟨hu_mem_X, fun x hxL ↦ (mem_bestResponseSet_iff.mp hbr).2 x (hLX hxL)⟩
    · exact ⟨he₀_mem_X, fun x hxL ↦ by
        linarith [hval_other x (hLX hxL) (fun h ↦ huL (h ▸ hxL)), hval_e₀]⟩
  · intro L hLX huL; rw [listRoundLoss_def, real_inner_comm]
    rcases L.eq_empty_or_nonempty with rfl | hLne; · simp [hval_u]; norm_num
    · have hsup : sSup ((fun x ↦ ⟪localAdvWeight u, x⟫_ℝ) '' (L : Set (Vec d))) ≤ 2 / 10 :=
        csSup_le ((Finset.coe_nonempty.mpr hLne).image _) (by
          rintro _ ⟨x, hxL, rfl⟩; dsimp only; rw [real_inner_comm]
          exact hval_other x (hLX hxL) (fun h ↦ huL (h ▸ hxL)))
      linarith
  · intro L hLX; rcases L.eq_empty_or_nonempty with rfl | hLne
    · rw [listRoundLoss_def, real_inner_comm]; simp [hval_u]; norm_num
    · exact listRoundLoss_nonneg (fun x hx ↦ hLX hx) hLne hbr

/-- Interaction history generated by a deterministic local recommendation algorithm `detAlg`
against the adversarial feedback `localAdvFeedback u`. -/
noncomputable def localAdvHistory {d : ℕ} [NeZero d]
    (detAlg : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    ℕ → List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d))
  | 0 => []
  | t + 1 =>
    let hist := localAdvHistory detAlg u t; let L := detAlg hist
    hist ++ [(L, localAdvFeedback u L)]

/-- Recommended list `L_t` produced by `detAlg` at round `t` against `localAdvFeedback u`. -/
noncomputable def localAdvList {d : ℕ} [NeZero d]
    (detAlg : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  detAlg (localAdvHistory detAlg u t)

private noncomputable def localAdvNullHistory {d : ℕ} [NeZero d]
    (detAlg : List (Finset (Vec d) × Vec d) → Finset (Vec d)) :
    ℕ → List (Finset (Vec d) × Vec d)
  | 0 => []
  | t + 1 =>
    let hist := localAdvNullHistory detAlg t; hist ++ [(detAlg hist, EuclideanSpace.single 0 1)]

private noncomputable def localAdvNullList {d : ℕ} [NeZero d]
    (detAlg : List (Finset (Vec d) × Vec d) → Finset (Vec d)) (t : ℕ) : Finset (Vec d) :=
  detAlg (localAdvNullHistory detAlg t)

private lemma localAdvHistory_eq_nullHistory_of_notMem {d : ℕ} [NeZero d]
    (detAlg : List (Finset (Vec d) × Vec d) → Finset (Vec d))
    {u : Vec d} {k : ℕ} (havoid : ∀ s < k, u ∉ localAdvNullList detAlg s) :
    localAdvHistory detAlg u k = localAdvNullHistory detAlg k ∧
      localAdvList detAlg u k = localAdvNullList detAlg k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hhist, hlist⟩ := ih fun s hs ↦ havoid s (Nat.lt_succ_of_lt hs)
    have hnot : u ∉ localAdvList detAlg u k := by rw [hlist]; exact havoid k (Nat.lt_succ_self k)
    have hfb : localAdvFeedback u (localAdvList detAlg u k) = EuclideanSpace.single 0 1 := by
      classical dsimp [localAdvFeedback]; split_ifs with h; exacts [absurd h hnot, rfl]
    have hhist' : localAdvHistory detAlg u (k + 1) = localAdvNullHistory detAlg (k + 1) := by
      change localAdvHistory detAlg u k ++
          [(localAdvList detAlg u k, localAdvFeedback u (localAdvList detAlg u k))] =
        localAdvNullHistory detAlg k ++ [(localAdvNullList detAlg k, EuclideanSpace.single 0 1)]
      rw [← hlist, hhist, hfb]
    exact ⟨hhist', congr_arg detAlg hhist'⟩

private lemma sum_localAdv_range_split {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.range b, f i =
      (∑ i ∈ Finset.range a, f i) + ∑ j ∈ Finset.range (b - a), f (a + j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [Nat.add_sub_cancel_left]
  induction m with | zero => simp | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (Nat.le_add_right a m), add_assoc]

private lemma deterministic_localAdv_lower_bound {d T : ℕ} [NeZero d]
    {S : Finset (Vec d)}
    (hS : ∀ u ∈ S, u ∈ unitSphere d ∧ ⟪u, EuclideanSpace.single 0 1⟫_ℝ = 0)
    (hSpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 10)
    (hSne : S.Nonempty)
    (detAlg : List (Finset (Vec d) × Vec d) → Finset (Vec d))
    (hLsub : ∀ u ∈ S, ∀ t < T,
      localAdvList detAlg u t ⊆ (by classical exact insert (EuclideanSpace.single 0 1) S))
    (hLcard : ∀ u ∈ S, ∀ t < T, (localAdvList detAlg u t).card ≤ Nat.sqrt S.card) :
    (54 / 100 : ℝ) * (min T (Nat.floor ((1 / 10 : ℝ) * Real.sqrt (S.card : ℝ))) : ℝ) ≤
      uniformExpectation (fun u : S ↦
        localRecRegret (localAdvWeight u.1) (fun _ ↦ u.1)
          (fun t ↦ (localAdvList detAlg u.1 t : Set (Vec d))) T) := by
  classical
  let m : ℕ := min T (Nat.floor ((1 / 10 : ℝ) * Real.sqrt (S.card : ℝ)))
  let reg (u : S) : ℝ := localRecRegret (localAdvWeight u.1) (fun _ ↦ u.1)
    (fun t ↦ (localAdvList detAlg u.1 t : Set (Vec d))) T
  have hmT : m ≤ T := Nat.min_le_left _ _
  have hm_real : (m : ℝ) ≤ (1 / 10 : ℝ) * Real.sqrt (S.card : ℝ) :=
    le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le (by positivity))
  have hsqrt_nat : (Nat.sqrt S.card : ℝ) ≤ Real.sqrt (S.card : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le S.card
  have hprod_le : (m : ℝ) * (Nat.sqrt S.card : ℝ) ≤ (1 / 10 : ℝ) * (S.card : ℝ) := by
    calc (m : ℝ) * (Nat.sqrt S.card : ℝ)
        ≤ ((1 / 10 : ℝ) * Real.sqrt (S.card : ℝ)) * Real.sqrt (S.card : ℝ) :=
          mul_le_mul hm_real hsqrt_nat (Nat.cast_nonneg _) (by positivity)
      _ = (1 / 10 : ℝ) * (S.card : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hScardR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hm_mul_lt : m * Nat.sqrt S.card < S.card := by
    have : ((m * Nat.sqrt S.card : ℕ) : ℝ) < (S.card : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hbiUnion_card : ∀ k : ℕ, (∀ s < k, (localAdvNullList detAlg s).card ≤ Nat.sqrt S.card) →
      ((Finset.range k).biUnion
        (fun s ↦ Finset.univ.filter fun u : S ↦ u.1 ∈ localAdvNullList detAlg s)).card ≤
      k * Nat.sqrt S.card := fun k hk ↦ by
    calc _ ≤ ∑ s ∈ Finset.range k,
          (Finset.univ.filter fun u : S ↦ u.1 ∈ localAdvNullList detAlg s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ Finset.range k, (localAdvNullList detAlg s).card :=
          Finset.sum_le_sum fun s _ ↦ Finset.card_le_card_of_injOn (fun u : S ↦ u.1)
            (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
      _ ≤ ∑ _s ∈ Finset.range k, Nat.sqrt S.card :=
          Finset.sum_le_sum fun s hs ↦ hk s (Finset.mem_range.mp hs)
      _ = k * Nat.sqrt S.card := by simp
  have hnull_card : ∀ t < m, (localAdvNullList detAlg t).card ≤ Nat.sqrt S.card := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro htm
      have hSeen_lt : ((Finset.range t).biUnion
          (fun s ↦ Finset.univ.filter fun u : S ↦ u.1 ∈ localAdvNullList detAlg s)).card <
          (Finset.univ : Finset S).card := by
        rw [Finset.card_univ, Fintype.card_coe]
        exact lt_of_le_of_lt (hbiUnion_card t fun s hs ↦ ih s hs (lt_trans hs htm))
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ htm.le) hm_mul_lt)
      obtain ⟨u, _, huSeen⟩ := Finset.exists_mem_notMem_of_card_lt_card hSeen_lt
      have havoid_t : ∀ s < t, u.1 ∉ localAdvNullList detAlg s := fun s hs hmem ↦
        huSeen (Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmem⟩⟩)
      rw [← (localAdvHistory_eq_nullHistory_of_notMem detAlg havoid_t).2]
      exact hLcard u.1 u.2 t (lt_of_lt_of_le htm hmT)
  let Bad : Finset S := Finset.univ.filter fun u : S ↦
    ∃ t ∈ Finset.range m, u.1 ∈ localAdvNullList detAlg t
  let Good : Finset S := Finset.univ \ Bad
  have hBad_card : Bad.card ≤ m * Nat.sqrt S.card := by
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (hbiUnion_card m hnull_card)
    obtain ⟨_, t, ht, hut⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hut⟩⟩
  have hGood_card : (9 / 10 : ℝ) * (S.card : ℝ) ≤ (Good.card : ℝ) := by
    have hpartR : (Good.card : ℝ) + (Bad.card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast (by simpa [Good, Finset.card_univ, Fintype.card_coe] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad))
    have hBadR : (Bad.card : ℝ) ≤ (m : ℝ) * (Nat.sqrt S.card : ℝ) := by exact_mod_cast hBad_card
    linarith
  have hGood_reg : ∀ u ∈ Good, (6 / 10 : ℝ) * (m : ℝ) ≤ reg u := by
    intro u hu
    have havoid : ∀ t < m, u.1 ∉ localAdvNullList detAlg t := fun t ht hmem ↦
      (Finset.mem_sdiff.mp hu).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, t, Finset.mem_range.mpr ht, hmem⟩)
    have hprop := localAdv_instance_properties hS hSpair u.2
    dsimp [reg]; rw [localRecRegret_def, sum_localAdv_range_split hmT]
    have htail : 0 ≤ ∑ j ∈ Finset.range (T - m),
        listRoundLoss (localAdvWeight u.1) u.1 (localAdvList detAlg u.1 (m + j) : Set (Vec d)) :=
      Finset.sum_nonneg fun j hj ↦ hprop.2.2.2 _
        (hLsub u.1 u.2 (m + j) (by have := Finset.mem_range.mp hj; omega))
    have hhead : (6 / 10 : ℝ) * (m : ℝ) ≤ ∑ t ∈ Finset.range m,
        listRoundLoss (localAdvWeight u.1) u.1 (localAdvList detAlg u.1 t : Set (Vec d)) := by
      calc (6 / 10 : ℝ) * (m : ℝ) = ∑ _t ∈ Finset.range m, (6 / 10 : ℝ) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun t ht ↦ by
          have ht_m := Finset.mem_range.mp ht
          have hnot_t : u.1 ∉ localAdvList detAlg u.1 t := by
            rw [(localAdvHistory_eq_nullHistory_of_notMem detAlg
              (fun s hs ↦ havoid s (lt_trans hs ht_m))).2]; exact havoid t ht_m
          exact hprop.2.2.1 _ (hLsub u.1 u.2 t (lt_of_lt_of_le ht_m hmT)) hnot_t
    linarith
  have hsum_ge : (54 / 100 : ℝ) * (m : ℝ) * (S.card : ℝ) ≤ ∑ u : S, reg u := by
    calc (54 / 100 : ℝ) * (m : ℝ) * (S.card : ℝ)
        = ((9 / 10 : ℝ) * (S.card : ℝ)) * ((6 / 10 : ℝ) * (m : ℝ)) := by ring
      _ ≤ (Good.card : ℝ) * ((6 / 10 : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hGood_card (by positivity)
      _ = ∑ _u ∈ Good, ((6 / 10 : ℝ) * (m : ℝ)) := by simp
      _ ≤ ∑ u ∈ Good, reg u := Finset.sum_le_sum hGood_reg
      _ ≤ ∑ u : S, reg u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good) fun u _ _ ↦ by
            dsimp [reg]; rw [localRecRegret_def]
            exact Finset.sum_nonneg fun t ht ↦
              (localAdv_instance_properties hS hSpair u.2).2.2.2 _
                (hLsub u.1 u.2 t (Finset.mem_range.mp ht))
  rw [← Nat.cast_min, uniformExpectation_def, Fintype.card_coe]
  calc (54 / 100 : ℝ) * (m : ℝ)
      = (S.card : ℝ)⁻¹ * ((54 / 100 : ℝ) * (m : ℝ) * (S.card : ℝ)) := by field_simp [hScardR.ne']
    _ ≤ (S.card : ℝ)⁻¹ * ∑ u : S, reg u :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hScardR.le)

/-- Exponential lower bound for local contextual recommendation
(`contextual-search-not-worse.tex:139-154`, `thm:locallb`, `intro.tex:31`): for every `d ≥ 2`,
there exists a finite action set `X_all = insert e₀ S` with
`S.card ≥ (1 / 10) * (1001 / 1000) ^ (d - 1)`, hidden weights `wStar u ∈ unitBall d`, and valid
local feedback `fb u L` such that any randomized local contextual recommendation algorithm over
any probability space `(Ω, volume)` outputting lists of size at most `Nat.sqrt S.card` incurs
expected regret at least `(54 / 100) * min T ⌊(1 / 10) * √(S.card)⌋` over uniform `u ∈ S`. -/
theorem local_contextual_lower_bound {d : ℕ} (hd : 2 ≤ d) :
    have : NeZero d := ⟨by omega⟩
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d)))
      (X_all : Finset (EuclideanSpace ℝ (Fin d))),
      (1 / 10 : ℝ) * (1001 / 1000 : ℝ) ^ (d - 1) ≤ (S.card : ℝ) ∧
      X_all.Nonempty ∧
      (X_all : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d ∧
      (∀ u ∈ S,
        localAdvWeight u ∈ unitBall d ∧
        u ∈ bestResponseSet (X_all : Set (EuclideanSpace ℝ (Fin d))) (localAdvWeight u) ∧
        ∀ L : Finset (EuclideanSpace ℝ (Fin d)), L ⊆ X_all →
          IsValidLocalFeedback (X_all : Set (EuclideanSpace ℝ (Fin d)))
            (L : Set (EuclideanSpace ℝ (Fin d))) (localAdvWeight u) (localAdvFeedback u L)) ∧
      (∀ (T : ℕ) {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
        (alg : Ω → List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
          Finset (EuclideanSpace ℝ (Fin d))),
        (∀ ω (u : S) t, t < T →
          localAdvList (alg ω) u.1 t ⊆ X_all ∧
          (localAdvList (alg ω) u.1 t).card ≤ Nat.sqrt S.card) →
        (∀ u : S, Integrable (fun ω ↦
          localRecRegret (localAdvWeight u.1) (fun _ ↦ u.1)
            (fun t ↦ (localAdvList (alg ω) u.1 t : Set (EuclideanSpace ℝ (Fin d)))) T)) →
        (54 / 100 : ℝ) * (min T (Nat.floor ((1 / 10 : ℝ) * Real.sqrt (S.card : ℝ))) : ℝ) ≤
          uniformExpectation (fun u : S ↦
            expectedLocalRecRegret (localAdvWeight u.1) (fun _ ↦ u.1)
              (fun ω t ↦ (localAdvList (alg ω) u.1 t : Set (EuclideanSpace ℝ (Fin d)))) T)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨S, hS, hSpair, hScard⟩ := exists_orthogonal_sphere_packing hd
  have hSne : S.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hScard))
  classical
  let X_all : Finset (Vec d) := insert (EuclideanSpace.single 0 1) S
  have hXsub : (X_all : Set (Vec d)) ⊆ unitBall d := by
    intro x hx; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS
    · rw [mem_unitBall_iff]; simp [PiLp.norm_single]
    · exact mem_unitBall_iff.mpr (mem_unitSphere_iff.mp (hS x hxS).1).le
  refine ⟨S, X_all, hScard, ⟨EuclideanSpace.single 0 1, Finset.mem_insert_self _ _⟩, hXsub,
    fun u hu ↦ ⟨localAdvWeight_mem_unitBall (hS u hu).1 (hS u hu).2,
      (localAdv_instance_properties hS hSpair hu).1,
      (localAdv_instance_properties hS hSpair hu).2.1⟩, ?_⟩
  intro T Ω _ _ alg halg hint
  let reg (ω : Ω) (u : S) : ℝ := localRecRegret (localAdvWeight u.1) (fun _ ↦ u.1)
    (fun t ↦ (localAdvList (alg ω) u.1 t : Set (Vec d))) T
  set lb : ℝ := (54 / 100 : ℝ) * (min T (Nat.floor ((1 / 10 : ℝ) * Real.sqrt (S.card : ℝ))) : ℝ)
  have hpointwise : ∀ ω : Ω, lb ≤ uniformExpectation (fun u : S ↦ reg ω u) := fun ω ↦
    deterministic_localAdv_lower_bound hS hSpair hSne (alg ω)
      (fun u hu t ht ↦ (halg ω ⟨u, hu⟩ t ht).1) (fun u hu t ht ↦ (halg ω ⟨u, hu⟩ t ht).2)
  have hint_avg : Integrable (fun ω : Ω ↦ uniformExpectation (fun u : S ↦ reg ω u)) := by
    simp_rw [uniformExpectation_def, Fintype.card_coe]
    exact (integrable_finsetSum Finset.univ fun u _ ↦ hint u).const_mul _
  have hmono : ∫ _ : Ω, lb ≤ ∫ ω : Ω, uniformExpectation (fun u : S ↦ reg ω u) :=
    integral_mono (integrable_const lb) hint_avg hpointwise
  have hlhs : ∫ _ : Ω, lb = lb := by
    rw [integral_const]; simp [Measure.real, measure_univ]
  have hrhs : ∫ ω : Ω, uniformExpectation (fun u : S ↦ reg ω u) =
      uniformExpectation (fun u : S ↦ expectedLocalRecRegret (localAdvWeight u.1) (fun _ ↦ u.1)
        (fun ω t ↦ (localAdvList (alg ω) u.1 t : Set (Vec d))) T) := by
    simp_rw [uniformExpectation_def, Fintype.card_coe, expectedLocalRecRegret_def]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun u _ ↦ hint u]
  linarith

/-- Specialization of `local_contextual_lower_bound` to randomized algorithms whose state at
round `t` is represented by the list of previously offered lists `L_0, ..., L_{t-1}`. -/
theorem local_contextual_lower_bound_list_only {d : ℕ} (hd : 2 ≤ d) :
    have : NeZero d := ⟨by omega⟩
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d)))
      (X_all : Finset (EuclideanSpace ℝ (Fin d))),
      (1 / 10 : ℝ) * (1001 / 1000 : ℝ) ^ (d - 1) ≤ (S.card : ℝ) ∧
      (∀ (T : ℕ) {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
        (alg : Ω → List (Finset (EuclideanSpace ℝ (Fin d))) →
          Finset (EuclideanSpace ℝ (Fin d))),
        (∀ ω (u : S) t, t < T →
          localAdvList (fun hist ↦ alg ω (hist.map Prod.fst)) u.1 t ⊆ X_all ∧
          (localAdvList (fun hist ↦ alg ω (hist.map Prod.fst)) u.1 t).card ≤ Nat.sqrt S.card) →
        (∀ u : S, Integrable (fun ω ↦
          localRecRegret (localAdvWeight u.1) (fun _ ↦ u.1)
            (fun t ↦ (localAdvList (fun hist ↦ alg ω (hist.map Prod.fst)) u.1 t :
              Set (EuclideanSpace ℝ (Fin d)))) T)) →
        (54 / 100 : ℝ) * (min T (Nat.floor ((1 / 10 : ℝ) * Real.sqrt (S.card : ℝ))) : ℝ) ≤
          uniformExpectation (fun u : S ↦
            expectedLocalRecRegret (localAdvWeight u.1) (fun _ ↦ u.1)
              (fun ω t ↦ (localAdvList (fun hist ↦ alg ω (hist.map Prod.fst)) u.1 t :
                Set (EuclideanSpace ℝ (Fin d)))) T)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨S, X_all, hScard, _, _, _, hmain⟩ := local_contextual_lower_bound hd
  exact ⟨S, X_all, hScard,
    fun T {Ω} _ _ alg halg hint ↦ hmain T (fun ω hist ↦ alg ω (hist.map Prod.fst)) halg hint⟩

end LocalLowerBound

end Papers.arxiv_2106_04819
