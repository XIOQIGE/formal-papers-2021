module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13050.DyadicCubes
public import Papers.arxiv_2102_13050.MinkowskiOuterContent

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.Filter.ENNReal

/-!
# Cube `s`-Dimensional Outer Content and Ball-vs-Cube Comparison

Formalizes supplementary results retained from `arXiv:2102.13050v1` Section 2 (which was removed
from compiled `arXiv:2102.13050v2` `main.tex`): cube `s`-dimensional outer content
`cubeOuterContent`, two-sided comparison with Minkowski ball outer content `minkowskiOuterContent`,
equality of zero loci and upper-Minkowski-dimension thresholds, and explicit planar counterexamples
to the unadjusted covering inequalities and outer-content equality.

## Main declarations

* `cubeOuterContentEps`, `cubeOuterContent`, `cubeOuterContent_mono`,
  `cubeOuterContent_union_le`, `cubeOuterContent_zero_ge_one`,
  `cubeOuterContent_eq_top_of_neg`, `cubeOuterContent_ne_zero_of_nonpos`
* `cubeOuterContent_le_minkowskiOuterContent`, `minkowskiOuterContent_le_mul_cubeOuterContent`,
  `minkowskiOuterContent_eq_zero_iff_cubeOuterContent_eq_zero`,
  `upperMinkowskiDim_eq_sInf_cubeOuterContent_eq_zero`,
  `upperMinkowskiDim_eq_sInf_pos_cubeOuterContent_eq_zero`
* `ballorsquare_cover_ineq_counterexample`, `cubeOuterContent_two_unitSquare`,
  `ballorsquare_outerContent_counterexample`

## Source correspondence

* Supplementary (`arXiv:2102.13050v1` Section 2 `\label{ballorsquare}`, removed from compiled
  `v2` `main.tex`): `cubeOuterContentEps`, `cubeOuterContent`,
  `cubeOuterContent_le_minkowskiOuterContent`, `minkowskiOuterContent_le_mul_cubeOuterContent`,
  `minkowskiOuterContent_eq_zero_iff_cubeOuterContent_eq_zero`,
  `upperMinkowskiDim_eq_sInf_cubeOuterContent_eq_zero`,
  `ballorsquare_cover_ineq_counterexample`, `ballorsquare_outerContent_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Cube `s`-Dimensional Outer Content -/

section CubeOuterContent

/-- The `ε`-scale `s`-dimensional cube outer content `(cubeCoverNumber A ε) * ε^s` in `ℝ≥0∞`. -/
noncomputable def cubeOuterContentEps (s : ℝ) {k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) : ℝ≥0∞ :=
  (cubeCoverNumber A ε : ℝ≥0∞) * ENNReal.ofReal ε ^ s

/-- Definitional unfolding of `cubeOuterContentEps`. -/
theorem cubeOuterContentEps_def (s : ℝ) {k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) :
    cubeOuterContentEps s A ε = (cubeCoverNumber A ε : ℝ≥0∞) * ENNReal.ofReal ε ^ s :=
  rfl

/-- For `0 < ε`, `cubeOuterContentEps s A ε` equals
`ENNReal.ofReal ((cubeCoverNumber A ε : ℝ) * ε ^ s)`. -/
theorem cubeOuterContentEps_eq_ofReal {s : ℝ} {k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin k))) {ε : ℝ} (hε : 0 < ε) :
    cubeOuterContentEps s A ε = ENNReal.ofReal ((cubeCoverNumber A ε : ℝ) * ε ^ s) := by
  rw [cubeOuterContentEps_def, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hε,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

@[simp] theorem cubeOuterContentEps_empty (s : ℝ) {k : ℕ} (ε : ℝ) :
    cubeOuterContentEps s (∅ : Set (EuclideanSpace ℝ (Fin k))) ε = 0 := by
  rw [cubeOuterContentEps_def, cubeCoverNumber_empty, Nat.cast_zero, zero_mul]

/-- The `s`-dimensional cube outer content `Filter.limsup (cubeOuterContentEps s A) (𝓝[>] 0)`
in `ℝ≥0∞`. -/
noncomputable def cubeOuterContent (s : ℝ) {k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin k))) : ℝ≥0∞ :=
  Filter.limsup (cubeOuterContentEps s A) (𝓝[>] 0)

/-- Definitional unfolding of `cubeOuterContent`. -/
theorem cubeOuterContent_def (s : ℝ) {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) :
    cubeOuterContent s A = Filter.limsup (cubeOuterContentEps s A) (𝓝[>] 0) :=
  rfl

@[simp] theorem cubeOuterContent_empty (s : ℝ) {k : ℕ} :
    cubeOuterContent s (∅ : Set (EuclideanSpace ℝ (Fin k))) = 0 := by
  have h : cubeOuterContentEps s (∅ : Set (EuclideanSpace ℝ (Fin k))) = fun _ ↦ 0 :=
    funext fun ε ↦ cubeOuterContentEps_empty s ε
  rw [cubeOuterContent_def, h, limsup_const]

/-- Monotonicity of `cubeOuterContent` with respect to set inclusion into a bounded set. -/
theorem cubeOuterContent_mono (s : ℝ) {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hB : Bornology.IsBounded B) (hAB : A ⊆ B) :
    cubeOuterContent s A ≤ cubeOuterContent s B := by
  rw [cubeOuterContent_def, cubeOuterContent_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [cubeOuterContentEps_def, cubeOuterContentEps_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cubeCoverNumber_mono hB hAB hε)) zero_le

private lemma ennreal_limsup_add_le_aux {ι : Type*} {f : Filter ι} (u v : ι → ℝ≥0∞) :
    Filter.limsup (fun i ↦ u i + v i) f ≤ Filter.limsup u f + Filter.limsup v f := by
  by_cases hu : Filter.limsup u f = ⊤; · simp [hu]
  by_cases hv : Filter.limsup v f = ⊤; · simp [hv]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (ε / 2 : ℝ≥0∞) ≠ 0 :=
    (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top).ne'
  have hev : ∀ᶠ i in f, u i + v i ≤ Filter.limsup u f + Filter.limsup v f + ε := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2)
      (by isBoundedDefault), Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2)
      (by isBoundedDefault)] with i hui hvi
    calc u i + v i
      _ ≤ (Filter.limsup u f + (ε / 2 : ℝ≥0∞)) + (Filter.limsup v f + (ε / 2 : ℝ≥0∞)) :=
          add_le_add hui.le hvi.le
      _ = Filter.limsup u f + Filter.limsup v f + ε := by rw [add_add_add_comm, ENNReal.add_halves]
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev

/-- Finite subadditivity of `cubeOuterContent` on bounded sets. -/
theorem cubeOuterContent_union_le (s : ℝ) {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    cubeOuterContent s (A ∪ B) ≤ cubeOuterContent s A + cubeOuterContent s B := by
  have hev : cubeOuterContentEps s (A ∪ B) ≤ᶠ[𝓝[>] 0]
      fun ε ↦ cubeOuterContentEps s A ε + cubeOuterContentEps s B ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [cubeOuterContentEps_def, cubeOuterContentEps_def, cubeOuterContentEps_def, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast cubeCoverNumber_union_le hA hB hε
  rw [cubeOuterContent_def, cubeOuterContent_def, cubeOuterContent_def]
  exact (Filter.limsup_le_limsup hev).trans
    (ennreal_limsup_add_le_aux (cubeOuterContentEps s A) (cubeOuterContentEps s B))

/-- For any bounded nonempty set `A`, the `0`-dimensional cube outer content is at least `1`. -/
theorem cubeOuterContent_zero_ge_one {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    1 ≤ cubeOuterContent 0 A := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 : ℝ≥0∞) ≤ cubeOuterContentEps 0 A ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [cubeOuterContentEps_def, ENNReal.rpow_zero, mul_one]
    exact_mod_cast cubeCoverNumber_pos_of_nonempty hA hne hε
  rw [cubeOuterContent_def]
  exact Filter.le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)

/-- For any bounded nonempty set `A` and negative exponent `s < 0`, `cubeOuterContent s A = ⊤`. -/
theorem cubeOuterContent_eq_top_of_neg {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) {s : ℝ} (hs : s < 0) :
    cubeOuterContent s A = ⊤ := by
  have hrpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ s) (𝓝[>] 0) Filter.atTop := by
    refine ((tendsto_rpow_atTop (neg_pos.mpr hs)).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, Real.inv_rpow hε.le, Real.rpow_neg hε.le, inv_inv]
  rw [cubeOuterContent_def]
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun K hK ↦ ?_)
  lift K to ℝ≥0 using hK.ne_top
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (K : ℝ≥0∞) ≤ cubeOuterContentEps s A ε := by
    filter_upwards [hrpow.eventually_ge_atTop (K : ℝ), self_mem_nhdsWithin] with ε hεK (hε : 0 < ε)
    have h1 : (1 : ℝ) ≤ (cubeCoverNumber A ε : ℝ) := by
      exact_mod_cast cubeCoverNumber_pos_of_nonempty hA hne hε
    rw [cubeOuterContentEps_eq_ofReal A hε, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (hεK.trans ?_)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hε.le s)
  exact Filter.le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)

/-- For any bounded nonempty set `A` and `s ≤ 0`, `cubeOuterContent s A ≠ 0`. -/
theorem cubeOuterContent_ne_zero_of_nonpos {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) {s : ℝ} (hs : s ≤ 0) :
    cubeOuterContent s A ≠ 0 := by
  rcases hs.eq_or_lt with rfl | hlt
  · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (cubeOuterContent_zero_ge_one hA hne))
  · rw [cubeOuterContent_eq_top_of_neg hA hne hlt]; exact ENNReal.top_ne_zero

end CubeOuterContent

/-! ### Two-Sided Comparison Between Cube and Ball Outer Content -/

section BallOrSquareEquivalence

private lemma tendsto_mul_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun ε : ℝ ↦ a * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Filter.Tendsto (fun ε : ℝ ↦ a * ε) (𝓝 0) (𝓝 (a * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  exact tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [mul_zero] using hc.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ mul_pos ha h⟩

private lemma map_mul_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Filter.map (fun ε : ℝ ↦ a * ε) (𝓝[>] 0) = 𝓝[>] 0 := by
  refine le_antisymm (tendsto_mul_nhdsGT_zero ha) ?_
  have hinv : Filter.map (fun ε : ℝ ↦ a⁻¹ * ε) (𝓝[>] 0) ≤ 𝓝[>] 0 :=
    tendsto_mul_nhdsGT_zero (inv_pos.mpr ha)
  have hcomp : ((fun ε : ℝ ↦ a * ε) ∘ fun ε : ℝ ↦ a⁻¹ * ε) = id := by
    ext ε; simp [← mul_assoc, mul_inv_cancel₀ ha.ne']
  calc 𝓝[>] (0 : ℝ)
    _ = Filter.map id (𝓝[>] 0) := Filter.map_id.symm
    _ = Filter.map ((fun ε : ℝ ↦ a * ε) ∘ fun ε : ℝ ↦ a⁻¹ * ε) (𝓝[>] 0) := by rw [hcomp]
    _ = Filter.map (fun ε : ℝ ↦ a * ε) (Filter.map (fun ε : ℝ ↦ a⁻¹ * ε) (𝓝[>] 0)) :=
        Filter.map_map.symm
    _ ≤ Filter.map (fun ε : ℝ ↦ a * ε) (𝓝[>] 0) := Filter.map_mono hinv

private lemma limsup_comp_mul_nhdsGT_zero {α : Type*} [CompleteLattice α] (f : ℝ → α)
    {a : ℝ} (ha : 0 < a) :
    Filter.limsup (fun ε : ℝ ↦ f (a * ε)) (𝓝[>] 0) = Filter.limsup f (𝓝[>] 0) := by
  change Filter.limsSup (Filter.map (f ∘ fun ε : ℝ ↦ a * ε) (𝓝[>] 0)) =
    Filter.limsSup (Filter.map f (𝓝[>] 0))
  rw [← Filter.map_map, map_mul_nhdsGT_zero ha]

/-- For any bounded subset `A ⊆ EuclideanSpace ℝ (Fin k)` and `s : ℝ`, the `s`-dimensional cube
outer content is bounded above by the `s`-dimensional Minkowski outer content. -/
theorem cubeOuterContent_le_minkowskiOuterContent (s : ℝ) {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    cubeOuterContent s A ≤ minkowskiOuterContent s A := by
  rw [cubeOuterContent_def, minkowskiOuterContent_def,
    ← limsup_comp_mul_nhdsGT_zero (minkowskiOuterContentEps s A) (by norm_num : (0 : ℝ) < 1 / 2)]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hhalf_eq : (1 / 2 : ℝ) * ε = ε / 2 := by ring
  have h2_eq : 2 * (ε / 2) = ε := by ring
  rw [hhalf_eq, cubeOuterContentEps_eq_ofReal A hε,
    minkowskiOuterContentEps_eq_ofReal
      (hasFiniteUpperBoxDim_of_isBounded_euclidean hA).totallyBounded (half_pos hε),
    h2_eq]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.le s))
  exact_mod_cast cubeCoverNumber_le_ballCoverNumber_half hA hε

/-- For `0 < k`, bounded `A ⊆ EuclideanSpace ℝ (Fin k)`, and `s : ℝ`, the `s`-dimensional
Minkowski outer content is bounded above by `(√k)^s` times the `s`-dimensional cube outer content.
-/
theorem minkowskiOuterContent_le_mul_cubeOuterContent (s : ℝ) {k : ℕ} (hk : 0 < k)
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    minkowskiOuterContent s A ≤ ENNReal.ofReal (Real.sqrt k ^ s) * cubeOuterContent s A := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ha : 0 < Real.sqrt k / 2 := div_pos (Real.sqrt_pos.mpr hk_pos) zero_lt_two
  rw [minkowskiOuterContent_def,
    ← limsup_comp_mul_nhdsGT_zero (minkowskiOuterContentEps s A) ha,
    cubeOuterContent_def,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hr_eq : Real.sqrt k / 2 * ε = Real.sqrt k * ε / 2 := by ring
  have h2r_eq : 2 * (Real.sqrt k * ε / 2) = Real.sqrt k * ε := by ring
  have hr_pos : 0 < Real.sqrt k * ε / 2 := by rw [← hr_eq]; exact mul_pos ha hε
  rw [hr_eq,
    minkowskiOuterContentEps_eq_ofReal
      (hasFiniteUpperBoxDim_of_isBounded_euclidean hA).totallyBounded hr_pos,
    h2r_eq, cubeOuterContentEps_eq_ofReal A hε,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg k) s)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (Real.sqrt_nonneg k) hε.le, ← mul_assoc,
    mul_comm (ballCoverNumber A (Real.sqrt k * ε / 2) : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.le s))
    (Real.rpow_nonneg (Real.sqrt_nonneg k) s)
  exact_mod_cast ballCoverNumber_sqrt_half_le_cubeCoverNumber hk hA hε

/-- For any bounded subset `A ⊆ EuclideanSpace ℝ (Fin k)` and `s : ℝ`, `minkowskiOuterContent s A`
vanishes if and only if `cubeOuterContent s A` vanishes. -/
theorem minkowskiOuterContent_eq_zero_iff_cubeOuterContent_eq_zero {s : ℝ} {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    minkowskiOuterContent s A = 0 ↔ cubeOuterContent s A = 0 := by
  refine ⟨fun h ↦ le_antisymm ((cubeOuterContent_le_minkowskiOuterContent s hA).trans_eq h) zero_le,
    ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · rcases le_or_gt s 0 with hs | hs
      · intro h
        exact False.elim (cubeOuterContent_ne_zero_of_nonpos hA hne hs h)
      · intro _
        have hup : upperMinkowskiDim A < s :=
          (upperMinkowskiDim_le_euclidean hA).trans_lt (by simpa using hs)
        exact minkowskiOuterContent_eq_zero_of_gt_upperMinkowskiDim
          (hasFiniteUpperBoxDim_of_isBounded_euclidean hA) hup
  · intro h
    refine le_antisymm ((minkowskiOuterContent_le_mul_cubeOuterContent s hk hA).trans_eq ?_) zero_le
    rw [h, mul_zero]

/-- For any bounded nonempty subset `A ⊆ EuclideanSpace ℝ (Fin k)`, the upper Minkowski dimension
equals the infimum of exponents `s` at which `cubeOuterContent s A = 0`. -/
theorem upperMinkowskiDim_eq_sInf_cubeOuterContent_eq_zero {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    upperMinkowskiDim A = sInf {s : ℝ | cubeOuterContent s A = 0} := by
  rw [upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero_euclidean hA hne]
  congr 1
  ext s
  exact minkowskiOuterContent_eq_zero_iff_cubeOuterContent_eq_zero hA

/-- Positive-exponent variant `upperMinkowskiDim A = sInf {s : ℝ | 0 < s ∧ cubeOuterContent s A =
0}` for bounded nonempty `A ⊆ EuclideanSpace ℝ (Fin k)`. -/
theorem upperMinkowskiDim_eq_sInf_pos_cubeOuterContent_eq_zero {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    upperMinkowskiDim A = sInf {s : ℝ | 0 < s ∧ cubeOuterContent s A = 0} := by
  have heq : {s : ℝ | 0 < s ∧ cubeOuterContent s A = 0} = {s : ℝ | cubeOuterContent s A = 0} := by
    ext s
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra! hs
    exact cubeOuterContent_ne_zero_of_nonpos hA hne hs h
  rw [heq]
  exact upperMinkowskiDim_eq_sInf_cubeOuterContent_eq_zero hA hne

end BallOrSquareEquivalence

/-! ### Planar Counterexamples to Reversed Cover Inequalities and Outer-Content Equality -/

section BallOrSquareCounterexamples

private lemma isBounded_unitSquare :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := Real.sqrt 2)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin 2, ‖x i‖ ^ 2
    _ ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨hx0, hx1⟩ := hx i
        rw [Real.norm_of_nonneg hx0]
        nlinarith
    _ = 2 := by norm_num

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- Planar counterexamples at scale `ε = 1` refuting both directions of the reversed cover-number
chain `ballCoverNumber A (ε / 2) ≤ cubeCoverNumber A ε ≤ ballCoverNumber A (Real.sqrt k * ε / 2)`:
on the unit square `A₁ = [0, 1]^2`, `cubeCoverNumber A₁ 1 = 1 < 2 ≤ ballCoverNumber A₁ (1 / 2)`,
while on the two-point set `A₂ = {(-√2 / 2, 0), (√2 / 2, 0)}`,
`ballCoverNumber A₂ (Real.sqrt 2 * 1 / 2) = 1 < 2 = cubeCoverNumber A₂ 1`. -/
theorem ballorsquare_cover_ineq_counterexample :
    let A₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    let q₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Matrix.vecCons (-(Real.sqrt 2 / 2)) (Matrix.vecCons 0 Matrix.vecEmpty))
    let q₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Matrix.vecCons (Real.sqrt 2 / 2) (Matrix.vecCons 0 Matrix.vecEmpty))
    let A₂ : Set (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁}
    Bornology.IsBounded A₁ ∧ A₁.Nonempty ∧
      cubeCoverNumber A₁ 1 = 1 ∧ 2 ≤ ballCoverNumber A₁ (1 / 2) ∧
      cubeCoverNumber A₁ 1 < ballCoverNumber A₁ (1 / 2) ∧
    Bornology.IsBounded A₂ ∧ A₂.Nonempty ∧
      ballCoverNumber A₂ (Real.sqrt 2 * 1 / 2) = 1 ∧ cubeCoverNumber A₂ 1 = 2 ∧
      ballCoverNumber A₂ (Real.sqrt 2 * 1 / 2) < cubeCoverNumber A₂ 1 := by
  intro A₁ q₀ q₁ A₂
  have hA₁_bdd : Bornology.IsBounded A₁ := isBounded_unitSquare
  have hA₁_ne : A₁.Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hcube_A₁ : cubeCoverNumber A₁ 1 = 1 := by
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    have hcov : A₁ ⊆ ⋃ z ∈ ({c} : Finset (EuclideanSpace ℝ (Fin 2))), centeredCube z 1 :=
      fun x hx ↦ mem_iUnion₂.mpr ⟨c, Finset.mem_singleton_self _, by
        rw [mem_centeredCube_iff]
        intro i
        obtain ⟨hx0, hx1⟩ := hx i
        change |x i - 1 / 2| ≤ (1 : ℝ) / 2
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩⟩
    exact le_antisymm ((cubeCoverNumber_le_of_cover hcov).trans_eq (Finset.card_singleton _))
      (cubeCoverNumber_pos_of_nonempty hA₁_bdd hA₁_ne zero_lt_one)
  have hball_A₁ : 2 ≤ ballCoverNumber A₁ (1 / 2) := by
    obtain ⟨C, hC_card, hC_cov, _⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
      (hasFiniteUpperBoxDim_of_isBounded_euclidean hA₁_bdd).totallyBounded
      (by norm_num : (0 : ℝ) < 1 / 2)
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hp₀ : p₀ ∈ A₁ := fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have hp₁ : p₁ ∈ A₁ := fun _ ↦ ⟨zero_le_one, le_rfl⟩
    obtain ⟨z₀, hz₀C, hp₀z⟩ := mem_iUnion₂.mp (hC_cov hp₀)
    obtain ⟨z₁, hz₁C, hp₁z⟩ := mem_iUnion₂.mp (hC_cov hp₁)
    have hne : z₀ ≠ z₁ := by
      intro heq
      subst heq
      rw [Metric.mem_closedBall] at hp₀z hp₁z
      have hdist_le : dist p₀ p₁ ≤ 1 := by
        have htri := dist_triangle p₀ z₀ p₁
        rw [dist_comm z₀ p₁] at htri
        linarith
      have hdist_eq : dist p₀ p₁ = Real.sqrt 2 := by
        rw [EuclideanSpace.dist_eq]
        have hsum : (∑ i : Fin 2, dist (p₀ i) (p₁ i) ^ 2) = 2 := by
          simp [p₀, p₁]
        rw [hsum]
      linarith [one_lt_sqrt_two]
    rw [← hC_card]
    exact Finset.one_lt_card.mpr ⟨z₀, hz₀C, z₁, hz₁C, hne⟩
  have hA₂_bdd : Bornology.IsBounded A₂ := (by simp [A₂] : A₂.Finite).isBounded
  have hA₂_ne : A₂.Nonempty := ⟨q₀, by simp [A₂]⟩
  have hr_pos : 0 < Real.sqrt 2 * 1 / 2 := by positivity
  have hball_A₂ : ballCoverNumber A₂ (Real.sqrt 2 * 1 / 2) = 1 := by
    obtain ⟨_, _, _, hmin⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
      (hasFiniteUpperBoxDim_of_isBounded_euclidean hA₂_bdd).totallyBounded hr_pos
    have hcov : A₂ ⊆ ⋃ z ∈ ({(0 : EuclideanSpace ℝ (Fin 2))} : Finset _),
        Metric.closedBall z (Real.sqrt 2 * 1 / 2) := by
      intro x hx
      refine mem_iUnion₂.mpr ⟨0, Finset.mem_singleton_self _, ?_⟩
      have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
        rcases hx with rfl | rfl <;>
          simp [q₀, q₁, Real.norm_eq_abs, sq_abs]
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, hsum,
        Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 / 2)]
      linarith
    exact le_antisymm ((hmin _ hcov).trans_eq (Finset.card_singleton _))
      (ballCoverNumber_pos_of_nonempty
        (hasFiniteUpperBoxDim_of_isBounded_euclidean hA₂_bdd).totallyBounded hA₂_ne hr_pos)
  have hcube_A₂ : cubeCoverNumber A₂ 1 = 2 := by
    have hle2 : cubeCoverNumber A₂ 1 ≤ 2 := by
      have hcov : A₂ ⊆ ⋃ z ∈ ({q₀, q₁} : Finset (EuclideanSpace ℝ (Fin 2))), centeredCube z 1 := by
        rintro x (rfl | rfl)
        · exact mem_iUnion₂.mpr ⟨q₀, Finset.mem_insert_self _ _,
            self_mem_centeredCube q₀ zero_le_one⟩
        · exact mem_iUnion₂.mpr ⟨q₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            self_mem_centeredCube q₁ zero_le_one⟩
      exact (cubeCoverNumber_le_of_cover hcov).trans Finset.card_le_two
    have hge2 : 2 ≤ cubeCoverNumber A₂ 1 := by
      obtain ⟨C, hC_card, hC_cov⟩ :=
        exists_finset_cube_cover_card_eq_cubeCoverNumber hA₂_bdd zero_lt_one
      obtain ⟨c₀, hc₀C, hq₀c⟩ := mem_iUnion₂.mp (hC_cov (by simp [A₂] : q₀ ∈ A₂))
      obtain ⟨c₁, hc₁C, hq₁c⟩ := mem_iUnion₂.mp (hC_cov (by simp [A₂] : q₁ ∈ A₂))
      have hne : c₀ ≠ c₁ := by
        intro heq
        subst heq
        have h0 := abs_le.mp (mem_centeredCube_iff.mp hq₀c 0)
        have h1 := abs_le.mp (mem_centeredCube_iff.mp hq₁c 0)
        have hq₀0 : q₀ 0 = -(Real.sqrt 2 / 2) := rfl
        have hq₁0 : q₁ 0 = Real.sqrt 2 / 2 := rfl
        rw [hq₀0] at h0
        rw [hq₁0] at h1
        linarith [one_lt_sqrt_two]
      rw [← hC_card]
      exact Finset.one_lt_card.mpr ⟨c₀, hc₀C, c₁, hc₁C, hne⟩
    exact le_antisymm hle2 hge2
  refine ⟨hA₁_bdd, hA₁_ne, hcube_A₁, hball_A₁, by omega, hA₂_bdd, hA₂_ne, hball_A₂, hcube_A₂,
    by omega⟩

private lemma cubeCoverNumber_unitSquare_le_ceil_sq {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} ε ≤
      ⌈1 / ε⌉₊ ^ 2 := by
  classical
  set m : ℕ := ⌈1 / ε⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (one_div_pos.mpr hε)
  have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hinv_le : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos_real, ← div_le_iff₀' hε]
    exact Nat.le_ceil (1 / ε)
  let sub : (Fin 2 → Fin m) → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ WithLp.toLp 2 fun i ↦ ((j i : ℝ) + 1 / 2) / (m : ℝ)
  have hcov : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} ⊆
      ⋃ c ∈ Finset.univ.image sub, centeredCube c ε := by
    intro x hx
    let idx : Fin 2 → ℕ := fun i ↦ min ⌊x i * (m : ℝ)⌋₊ (m - 1)
    have hidx_lt : ∀ i : Fin 2, idx i < m := fun i ↦
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos zero_lt_one)
    let j : Fin 2 → Fin m := fun i ↦ ⟨idx i, hidx_lt i⟩
    refine mem_iUnion₂.mpr ⟨sub j, Finset.mem_image_of_mem sub (Finset.mem_univ j), ?_⟩
    rw [mem_centeredCube_iff]
    intro i
    obtain ⟨hx0, hx1⟩ := hx i
    have hxm_nonneg : 0 ≤ x i * (m : ℝ) := mul_nonneg hx0 hm_pos_real.le
    have hxm_le : x i * (m : ℝ) ≤ m := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx1 hm_pos_real.le
    have hbounds : (idx i : ℝ) ≤ x i * (m : ℝ) ∧ x i * (m : ℝ) ≤ (idx i : ℝ) + 1 := by
      by_cases hfl : ⌊x i * (m : ℝ)⌋₊ ≤ m - 1
      · have heq : idx i = ⌊x i * (m : ℝ)⌋₊ := min_eq_left hfl
        rw [heq]
        exact ⟨Nat.floor_le hxm_nonneg, (Nat.lt_floor_add_one (x i * (m : ℝ))).le⟩
      · have hge : m ≤ ⌊x i * (m : ℝ)⌋₊ := by omega
        have heq : idx i = m - 1 := min_eq_right (by omega)
        have hfl_ge : (m : ℝ) ≤ ⌊x i * (m : ℝ)⌋₊ := by exact_mod_cast hge
        have hxm_ge : (m : ℝ) ≤ x i * (m : ℝ) := hfl_ge.trans (Nat.floor_le hxm_nonneg)
        have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = m := by
          rw [Nat.cast_sub hm_pos, Nat.cast_one]; ring
        rw [heq]
        exact ⟨by linarith [hm_sub], by linarith [hm_sub]⟩
    have hsub_eq : sub j i = ((idx i : ℝ) + 1 / 2) / (m : ℝ) := rfl
    have hdiff : |x i - sub j i| ≤ (1 / (m : ℝ)) / 2 := by
      have hdiff_eq : x i - sub j i = (x i * (m : ℝ) - ((idx i : ℝ) + 1 / 2)) / (m : ℝ) := by
        rw [hsub_eq]; field_simp [hm_pos_real.ne']
      have hrhs_eq : (1 / (m : ℝ)) / 2 = (1 / 2) / (m : ℝ) := by ring
      rw [hdiff_eq, hrhs_eq, abs_div, abs_of_pos hm_pos_real]
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩) hm_pos_real.le
    exact hdiff.trans (div_le_div_of_nonneg_right hinv_le zero_le_two)
  exact (cubeCoverNumber_le_of_cover hcov).trans (Finset.card_image_le.trans_eq (by simp))

private lemma volume_unitSquare :
    volume {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  let box_pi : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
  have hmeas : MeasurableSet box_pi := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' box_pi :=
    Set.ext fun _ ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Icc]

private lemma volume_centeredCube_fin_two (c : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (centeredCube c ε) = ENNReal.ofReal (ε ^ 2) := by
  let box_pi : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i : Fin 2 ↦ Set.Icc (c i - ε / 2) (c i + ε / 2)
  have hmeas : MeasurableSet box_pi := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have heq : centeredCube c ε = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' box_pi := by
    ext x
    simp only [mem_centeredCube_iff, Set.mem_preimage, box_pi, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc, abs_le]
    refine forall_congr' fun i ↦ ?_
    change -(ε / 2) ≤ x i - c i ∧ x i - c i ≤ ε / 2 ↔
      c i - ε / 2 ≤ x i ∧ x i ≤ c i + ε / 2
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]
  have hvol : ∀ i : Fin 2, volume (Set.Icc (c i - ε / 2) (c i + ε / 2)) = ENNReal.ofReal ε :=
    fun i ↦ by rw [Real.volume_Icc]; congr 1; ring
  simp [hvol, sq, ENNReal.ofReal_mul hε]

/-- The `2`-dimensional cube outer content of the unit square `[0, 1]^2 ⊆ ℝ²` equals `1`. -/
theorem cubeOuterContent_two_unitSquare :
    cubeOuterContent 2 {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  refine le_antisymm ?_ ?_
  · have hbound : cubeOuterContentEps 2 A ≤ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [cubeOuterContentEps_eq_ofReal A hε, Real.rpow_two]
      refine ENNReal.ofReal_le_ofReal ?_
      have hceil_lt : (⌈1 / ε⌉₊ : ℝ) ≤ 1 / ε + 1 :=
        (Nat.ceil_lt_add_one (one_div_pos.mpr hε).le).le
      have hmul_le : (⌈1 / ε⌉₊ : ℝ) * ε ≤ 1 + ε := by
        calc (⌈1 / ε⌉₊ : ℝ) * ε
          _ ≤ (1 / ε + 1) * ε := mul_le_mul_of_nonneg_right hceil_lt hε.le
          _ = 1 + ε := by field_simp [hε.ne']
      have hcov_le : (cubeCoverNumber A ε : ℝ) ≤ (⌈1 / ε⌉₊ : ℝ) ^ 2 := by
        exact_mod_cast cubeCoverNumber_unitSquare_le_ceil_sq hε
      calc (cubeCoverNumber A ε : ℝ) * ε ^ 2
        _ ≤ (⌈1 / ε⌉₊ : ℝ) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hcov_le (sq_nonneg ε)
        _ = ((⌈1 / ε⌉₊ : ℝ) * ε) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (1 + ε) ^ 2 := pow_le_pow_left₀ (by positivity) hmul_le 2
    have htend : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) ^ 2) :=
        ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).pow 2)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [cubeOuterContent_def]
    exact (Filter.limsup_le_limsup hbound).trans_eq htend.limsup_eq
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 : ℝ≥0∞) ≤ cubeOuterContentEps 2 A ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      obtain ⟨C, hC_card, hC_cov⟩ :=
        exists_finset_cube_cover_card_eq_cubeCoverNumber isBounded_unitSquare hε
      calc (1 : ℝ≥0∞)
        _ = volume A := volume_unitSquare.symm
        _ ≤ volume (⋃ c ∈ C, centeredCube c ε) := measure_mono hC_cov
        _ ≤ ∑ c ∈ C, volume (centeredCube c ε) := measure_biUnion_finset_le C _
        _ = (C.card : ℝ≥0∞) * ENNReal.ofReal (ε ^ 2) := by
            simp [volume_centeredCube_fin_two _ hε.le]
        _ = cubeOuterContentEps 2 A ε := by
            rw [hC_card, cubeOuterContentEps_eq_ofReal A hε, Real.rpow_two,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [cubeOuterContent_def]
    exact Filter.le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)

/-- Strict inequality between cube and ball `2`-dimensional outer contents on the unit square
`A = [0, 1]^2 ⊆ ℝ²`: `cubeOuterContent 2 A ≤ 1 < 4 / π ≤ minkowskiOuterContent 2 A`. -/
theorem ballorsquare_outerContent_counterexample :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    Bornology.IsBounded A ∧ A.Nonempty ∧
      cubeOuterContent 2 A ≤ 1 ∧
      ENNReal.ofReal (4 / Real.pi) ≤ minkowskiOuterContent 2 A ∧
      cubeOuterContent 2 A < minkowskiOuterContent 2 A := by
  intro A
  have hA_bdd : Bornology.IsBounded A := isBounded_unitSquare
  have hA_ne : A.Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hcube_le : cubeOuterContent 2 A ≤ 1 := cubeOuterContent_two_unitSquare.le
  have hmink_ge : ENNReal.ofReal (4 / Real.pi) ≤ minkowskiOuterContent 2 A := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (4 / Real.pi) ≤ minkowskiOuterContentEps 2 A ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      obtain ⟨C, hC_card, hC_cov, _⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
        (hasFiniteUpperBoxDim_of_isBounded_euclidean hA_bdd).totallyBounded hε
      have hvol : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal ((ballCoverNumber A ε : ℝ) * (ε ^ 2 * Real.pi)) := calc
        (1 : ℝ≥0∞) = volume A := volume_unitSquare.symm
        _ ≤ volume (⋃ x ∈ C, Metric.closedBall x ε) := measure_mono hC_cov
        _ ≤ ∑ x ∈ C, volume (Metric.closedBall x ε) := measure_biUnion_finset_le C _
        _ = (C.card : ℝ≥0∞) * (ENNReal.ofReal ε ^ 2 * ENNReal.ofReal Real.pi) := by
            simp [EuclideanSpace.volume_closedBall_fin_two]
        _ = ENNReal.ofReal ((ballCoverNumber A ε : ℝ) * (ε ^ 2 * Real.pi)) := by
            rw [hC_card, ← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul (sq_nonneg ε),
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hreal : 1 ≤ (ballCoverNumber A ε : ℝ) * (ε ^ 2 * Real.pi) := by
        rw [← ENNReal.ofReal_one] at hvol
        exact (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg ε) Real.pi_pos.le))).mp hvol
      have hdiv : 4 / Real.pi ≤ (ballCoverNumber A ε : ℝ) * (2 * ε) ^ (2 : ℝ) := by
        rw [Real.rpow_two, div_le_iff₀ Real.pi_pos]
        nlinarith [hreal]
      rw [minkowskiOuterContentEps_eq_ofReal
        (hasFiniteUpperBoxDim_of_isBounded_euclidean hA_bdd).totallyBounded hε]
      exact ENNReal.ofReal_le_ofReal hdiv
    rw [minkowskiOuterContent_def]
    exact Filter.le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal (4 / Real.pi) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num) Real.pi_pos)).mpr
      ((one_lt_div Real.pi_pos).mpr Real.pi_lt_four)
  exact ⟨hA_bdd, hA_ne, hcube_le, hmink_ge, (hcube_le.trans_lt h1_lt).trans_le hmink_ge⟩

end BallOrSquareCounterexamples

end Papers.arxiv_2102_13050

end
