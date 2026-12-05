module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Dyda, Juha Lehrbäck, Antti V.
   Vähäkangas, "Fractional Poincar\'e and localized Hardy inequalities on metric spaces",
   arXiv:2108.07209, https://arxiv.org/abs/2108.07209, DOI:
   https://doi.org/10.1515/acv-2021-0069. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07209.AssouadCodimension
public import Papers.arxiv_2108_07209.FractionalPoincare

import Papers.arxiv_2108_07209.FractionalHardy
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Converse Assouad Codimension Bound from Local Fractional Hardy Inequalities

This module formalizes the second part of Section 5 of Bartłomiej Dyda, Juha Lehrbäck, and
Antti V. Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`, Section 5 `\label{s.hardy}`, Theorem 5.3 `\label{t.converse}`, lines
1710–1878), under standard Lean axioms.

Given an open-ball doubling metric measure space $(X, d, \mu)$, exponents $0 < s < 1$ and
$1 < t < \infty$, dilation $\lambda \ge 1$, and a nonempty closed subset $E \subset X$ supporting
the localized fractional $(s, t)$-Hardy inequality on balls centered in $E$ for bounded continuous
functions vanishing on $E$, we prove the sharp upper Assouad codimension bound
$\overline{\mathrm{codim}}_{\mathrm{A}}(E) \le st$ in both repaired forms (covering singletons via
`ENNReal.ofReal r < Metric.ediam E ∨ E.Subsingleton` and nontrivial closed sets via `E.Nontrivial`),
together with formal counterexamples refuting the unguarded singleton case of the literal
`0 < r < diam(E)` statement in `main.tex` and a concrete non-vacuous witness on `(ℝ, volume)`.

## Main declarations

* `Papers.arxiv_2108_07209.upperAssouadCodim_le_of_local_fractionalHardy`: quantitative open-ball
  doubling form of Theorem 5.3 (`\label{t.converse}`), covering both nontrivial closed sets
  (`ENNReal.ofReal r < Metric.ediam E`) and closed singletons (`E.Subsingleton`).
* `Papers.arxiv_2108_07209.upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial`: direct
  specialization on a metric space for nontrivial closed sets (`E.Nontrivial`, so `0 < diam(E)`).
* `IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy` and
  `IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial`:
  typeclass forms for `[IsOpenBallDoubling μ]`.
* `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_real` and
  `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_euclideanSpace`:
  formal counterexamples refuting the literal `E.Nonempty` + `0 < r < diam(E)` wording of
  Theorem 5.3 on `(ℝ, volume)` and `(EuclideanSpace ℝ (Fin n), volume)` (`n ≥ 1`) via singletons.
* `exists_local_fractionalHardy_pair_zero_one_real_and_codim_le`:
  concrete non-vacuous witness for `upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial` on
  `(ℝ, volume)` with `E = {0, 1}` (`Metric.ediam E = 1`, `s = 3 / 4`, `t = 2`, `lam = 3`).

## Source correspondence

* `main.tex`, Section 5 (`\label{s.hardy}`):
  * Theorem 5.3 (`\label{t.converse}`, lines 1710–1878):
    `Papers.arxiv_2108_07209.upperAssouadCodim_le_of_local_fractionalHardy`,
    `Papers.arxiv_2108_07209.upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial`,
    `IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy`,
    `IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial`,
    `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_real`,
    `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_euclideanSpace`,
    `exists_local_fractionalHardy_pair_zero_one_real_and_codim_le`.

## Formalization Notes

* Singleton boundary discrepancy in Theorem 5.3 (`\label{t.converse}`, `main.tex:1710–1726`):
  Definition 4.4 (`\label{def.ucodima}`, `main.tex:1322–1323`) removes the restriction
  `R < diam(E)` when `E` is a singleton, giving `upperAssouadCodim volume {x₀} = n` on `ℝⁿ`
  (`n ≥ 1`). However, Theorem 5.3 (`main.tex:1712, 1721`) assumes only that `E` is a nonempty
  closed set satisfying the localized Hardy inequality for `0 < r < diam(E)` (and its proof at
  `main.tex:1726` chooses `0 < r < R_0 < diam(E)`). When `E` is a singleton (`diam(E) = 0`), the
  condition `0 < r < diam(E)` holds vacuously while `upperAssouadCodim μ E ≤ s * t` fails whenever
  `s * t < n` (refuted formally by
  `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_real` and
  `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_euclideanSpace`). Both sharp repairs
  — extending the Hardy radius range to `ENNReal.ofReal r < Metric.ediam E ∨ E.Subsingleton` in
  `upperAssouadCodim_le_of_local_fractionalHardy` and restricting `E` to `E.Nontrivial` in
  `upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial` — are proved below; see
  `README.md#formalization-notes`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

/-! ### 1. Dyadic Integer Decomposition and Geometric Series Helpers -/

section DyadicHelpers

private lemma one_sub_two_rpow_neg_inv_pos {α : ℝ} (hα : 0 < α) :
    0 < (1 - (2 : ℝ) ^ (-α))⁻¹ :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)))

private lemma inv_ofReal_zpow_rpow_eq (j : ℤ) (α : ℝ) :
    (ENNReal.ofReal (((2 : ℝ) ^ (-j - 1)) ^ α))⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * α)) := by
  have hj_pos : 0 < (2 : ℝ) ^ (-j - 1) := zpow_pos zero_lt_two _
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hj_pos _), ← Real.rpow_neg hj_pos.le,
    ← Real.rpow_intCast (2 : ℝ) (-j - 1), ← Real.rpow_mul zero_le_two]
  congr 2; push_cast; ring

private lemma ofReal_zpow_neg_rpow_le {r : ℝ} (hr : 0 < r) {k₂ : ℤ}
    (hk₂ : r < (2 : ℝ) ^ (-k₂ + 1)) {α : ℝ} (hα : 0 < α) :
    ENNReal.ofReal (((2 : ℝ) ^ (-k₂)) ^ (-α)) ≤ ENNReal.ofReal ((2 : ℝ) ^ α * r ^ (-α)) := by
  have h2k2 : 0 < (2 : ℝ) ^ (-k₂) := zpow_pos zero_lt_two _
  have hr2 : r / 2 ≤ (2 : ℝ) ^ (-k₂) := by
    have h2 : (2 : ℝ) ^ (-k₂ + 1) = 2 * (2 : ℝ) ^ (-k₂) := by
      rw [show (-k₂ + 1 : ℤ) = 1 + -k₂ by omega, zpow_add₀ two_ne_zero, zpow_one]
    linarith
  have hpow : (r / 2) ^ α ≤ ((2 : ℝ) ^ (-k₂)) ^ α :=
    Real.rpow_le_rpow (half_pos hr).le hr2 hα.le
  rw [Real.rpow_neg h2k2.le]
  refine ENNReal.ofReal_le_ofReal
    ((inv_anti₀ (Real.rpow_pos_of_pos (half_pos hr) α) hpow).trans_eq ?_)
  rw [div_eq_mul_inv, Real.mul_rpow hr.le (inv_nonneg.mpr zero_le_two), mul_inv,
    Real.inv_rpow zero_le_two, inv_inv, ← Real.rpow_neg hr.le, mul_comm]

private lemma exists_zpow_le_lt {a : ℝ} (ha : 0 < a) :
    ∃ k : ℤ, (2 : ℝ) ^ (-k) ≤ a ∧ a < (2 : ℝ) ^ (-k + 1) := by
  let m : ℤ := ⌊Real.log a / Real.log 2⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨-m, ?_, ?_⟩
  · rw [neg_neg, ← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
    exact (Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp (Int.floor_le _))).trans_eq (Real.exp_log ha)
  · rw [neg_neg, ← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, Int.cast_add,
      Int.cast_one, mul_comm]
    exact (Real.exp_log ha).symm.trans_lt
      (Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)))

private lemma ennreal_tsum_eq_sum_range_add (f : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑' n : ℕ, f n = (∑ n ∈ Finset.range N, f n) + ∑' m : ℕ, f (N + m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, tsum_eq_add_tsum_ite (0 : ℕ), add_zero, ← add_assoc]
    congr 1
    have htsum := Nat.succ_injective.tsum_eq (f := fun x : ℕ ↦ if x = 0 then 0 else f (N + x))
      fun m hm ↦ ⟨m - 1, Nat.succ_pred_eq_of_pos
        (Nat.pos_of_ne_zero fun (h0 : m = 0) ↦ hm (by simp [h0]))⟩
    convert htsum.symm.trans (tsum_congr fun m ↦ ?_)
    simp only [Nat.succ_eq_add_one, add_eq_zero, one_ne_zero, and_false, ↓reduceIte, Nat.add_assoc]
    congr 1; omega

private lemma finset_zpow_rpow_sum_le {α : ℝ} (hα : 0 < α) (k₂ : ℤ) (s : Finset ℤ)
    (hs : ∀ j ∈ s, j ≤ k₂) :
    ∑ j ∈ s, ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * α)) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) *
        ENNReal.ofReal (((2 : ℝ) ^ (-k₂)) ^ (-α)) := by
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq0 : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  let base : ℝ := ((2 : ℝ) ^ (-k₂)) ^ (-α) * (2 : ℝ) ^ α
  have hbase_pos : 0 < base := by positivity
  let idx : ℤ → ℕ := fun j ↦ (k₂ - j).toNat
  have hinj : Set.InjOn idx (s : Set ℤ) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have hsub : ((k₂ - j₁).toNat : ℤ) = ((k₂ - j₂).toNat : ℤ) := congrArg Nat.cast heq
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hs j₁ hj₁)),
      Int.toNat_of_nonneg (sub_nonneg.mpr (hs j₂ hj₂))] at hsub
    omega
  have hterm : ∀ j ∈ s, ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * α)) =
      ENNReal.ofReal base * ENNReal.ofReal q ^ idx j := fun j hj ↦ by
    have hj_eq : (j : ℝ) = (k₂ : ℝ) - (idx j : ℕ) := by
      have hz : (idx j : ℤ) = k₂ - j := Int.toNat_of_nonneg (sub_nonneg.mpr (hs j hj))
      have hr' : ((idx j : ℕ) : ℝ) = (k₂ : ℝ) - (j : ℝ) := by exact_mod_cast hz
      linarith
    rw [← ENNReal.ofReal_pow hq0.le, ← ENNReal.ofReal_mul hbase_pos.le]
    congr 1; dsimp [base, q]
    rw [← Real.rpow_intCast (2 : ℝ) (-k₂), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) (idx j), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 1; rw [hj_eq, Int.cast_neg]; ring
  calc ∑ j ∈ s, ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * α))
    _ = ENNReal.ofReal base * ∑ m ∈ s.image idx, ENNReal.ofReal q ^ m := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ ENNReal.ofReal base * ∑' m : ℕ, ENNReal.ofReal q ^ m := mul_le_mul_right (sum_le_tsum _) _
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) *
          ENNReal.ofReal (((2 : ℝ) ^ (-k₂)) ^ (-α)) := by
      rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0.le,
        ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1), ← ENNReal.ofReal_mul hbase_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [base, q]; ring

private lemma tsum_zpow_neg_rpow_le {α : ℝ} (hα : 0 < α) (k₂ : ℤ) :
    ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k₂ + (m : ℤ)) : ℝ) * α)) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-α))⁻¹) * ENNReal.ofReal (((2 : ℝ) ^ (-k₂)) ^ α) := by
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq0 : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  let base : ℝ := ((2 : ℝ) ^ (-k₂)) ^ α
  have hbase_pos : 0 < base := by positivity
  have hterm : ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k₂ + (m : ℤ)) : ℝ) * α)) =
      ENNReal.ofReal base * ENNReal.ofReal q ^ m := fun m ↦ by
    rw [← ENNReal.ofReal_pow hq0.le, ← ENNReal.ofReal_mul hbase_pos.le]
    congr 1; dsimp [base, q]
    rw [← Real.rpow_intCast (2 : ℝ) (-k₂), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) m, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0.le,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1), mul_comm]

end DyadicHelpers

/-! ### 2. Cutoff Test Function and Quasi-Symmetric Slobodeckij Kernel -/

section TestFunctionAndKernel

variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def hardyTestFun (E : Set X) (r : ℝ) (x : X) : ℝ :=
  min 1 (4 * r⁻¹ * Metric.infDist x E)

private lemma continuous_hardyTestFun (E : Set X) (r : ℝ) : Continuous (hardyTestFun E r) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt E))

private lemma abs_hardyTestFun_le_one (E : Set X) {r : ℝ} (hr : 0 < r) (x : X) :
    |hardyTestFun E r x| ≤ 1 := by
  have h0 : 0 ≤ hardyTestFun E r x :=
    le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
  exact abs_le.mpr ⟨by linarith, min_le_left _ _⟩

private lemma hardyTestFun_eq_zero_of_mem {E : Set X} (r : ℝ) {x : X} (hx : x ∈ E) :
    hardyTestFun E r x = 0 := by simp [hardyTestFun, Metric.infDist_zero_of_mem hx]

private lemma hardyTestFun_eq_one_of_notMem_thickening {E : Set X} (hE : E.Nonempty) {r : ℝ}
    (hr : 0 < r) {x : X} (hx : x ∉ Metric.thickening (r / 4) E) :
    hardyTestFun E r x = 1 := by
  have hge : r / 4 ≤ Metric.infDist x E :=
    not_lt.mp ((Metric.mem_thickening_iff_infDist_lt hE).not.mp hx)
  exact min_eq_left <| (by field_simp [hr.ne'] : (1 : ℝ) = 4 * r⁻¹ * (r / 4)).trans_le (by gcongr)

private lemma abs_hardyTestFun_sub_le (E : Set X) {r : ℝ} (hr : 0 < r) (x y : X) :
    |hardyTestFun E r x - hardyTestFun E r y| ≤ min 1 (4 * r⁻¹ * dist x y) := by
  refine le_min ?_ ?_
  · have hx0 : 0 ≤ hardyTestFun E r x :=
      le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
    have hy0 : 0 ≤ hardyTestFun E r y :=
      le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
    have hx1 : hardyTestFun E r x ≤ 1 := min_le_left _ _
    have hy1 : hardyTestFun E r y ≤ 1 := min_le_left _ _
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hmin_lip : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_right hb]
    have hd_abs : |Metric.infDist x E - Metric.infDist y E| ≤ dist x y :=
      abs_sub_le_iff.mpr
        ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := E)],
         by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := E), dist_comm x y]⟩
    exact (hmin_lip _ _).trans <|
      (by rw [← mul_sub, abs_mul, abs_of_pos (by positivity)] :
        |4 * r⁻¹ * Metric.infDist x E - 4 * r⁻¹ * Metric.infDist y E| =
          4 * r⁻¹ * |Metric.infDist x E - Metric.infDist y E|).trans_le (by gcongr)

private lemma enorm_hardyTestFun_sub_rpow_le_one (E : Set X) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (x y : X) :
    ‖hardyTestFun E r x - hardyTestFun E r y‖ₑ ^ t ≤ 1 := by
  have h1 : ‖hardyTestFun E r x - hardyTestFun E r y‖ₑ ≤ 1 := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((abs_hardyTestFun_sub_le E hr x y).trans (min_le_left _ _))
  exact (ENNReal.rpow_le_rpow h1 ht.le).trans_eq (ENNReal.one_rpow t)

variable [MeasurableSpace X]

private noncomputable def slobodeckijKernel (μ : Measure X) (s t : ℝ) (u : X → ℝ)
    (x y : X) : ℝ≥0∞ :=
  ‖u x - u y‖ₑ ^ t / (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y)))

private lemma measurable_slobodeckijKernel [OpensMeasurableSpace X] (μ : Measure X)
    [IsOpenBallDoubling μ] (s t : ℝ) {u : X → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry (slobodeckijKernel μ s t u)) := by
  have : SecondCountableTopology X := IsOpenBallDoubling.toSecondCountableTopology μ
  have : SigmaFinite μ := inferInstance
  have hball : Measurable fun p : X × X ↦ μ (Metric.ball p.1 (dist p.1 p.2)) := by
    have hopen : IsOpen {q : (X × X) × X | dist q.2 q.1.1 < dist q.1.1 q.1.2} :=
      isOpen_lt (continuous_snd.dist (continuous_fst.comp continuous_fst))
        ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst))
    simpa [Metric.ball, Set.preimage] using measurable_measure_prodMk_left hopen.measurableSet
  exact ((((hu.comp measurable_fst).sub (hu.comp measurable_snd)).eNorm).pow_const t).div
    (((ENNReal.measurable_ofReal.comp measurable_dist).pow_const (s * t)).mul hball)

private lemma slobodeckijKernel_symm_le {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (s t : ℝ) (u : X → ℝ) (x y : X) :
    slobodeckijKernel μ s t u x y ≤ (c_D : ℝ≥0∞) * slobodeckijKernel μ s t u y x := by
  rcases eq_or_lt_of_le (@dist_nonneg _ _ x y) with hd0 | hd_pos
  · have hd0' : dist y x = 0 := by rw [dist_comm, ← hd0]
    simp only [slobodeckijKernel, ← hd0, hd0', ENNReal.ofReal_zero]; rw [eNorm_sub_rev]
    by_cases h0 : ‖u y - u x‖ₑ ^ t = 0
    · simp [h0]
    · simp [ENNReal.div_zero h0, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hD.pos.ne')]
  · have hsub : Metric.ball y (dist x y) ⊆ Metric.ball x (2 * dist x y) := fun z hz ↦ by
      rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x, dist_comm y x]
    have hmeas : μ (Metric.ball y (dist x y)) ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x (dist x y)) :=
      (measure_mono hsub).trans (hD.measure_ball_two_mul_le x hd_pos)
    have hden : ENNReal.ofReal (dist y x) ^ (s * t) * μ (Metric.ball y (dist y x)) ≤
        (c_D : ℝ≥0∞) * (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) := by
      rw [dist_comm y x]; exact (mul_le_mul_right hmeas _).trans_eq (by ring)
    dsimp [slobodeckijKernel]; rw [eNorm_sub_rev (u x) (u y)]
    calc ‖u y - u x‖ₑ ^ t / (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y)))
      _ = ((c_D : ℝ≥0∞) * ‖u y - u x‖ₑ ^ t) /
            ((c_D : ℝ≥0∞) * (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y)))) :=
        (ENNReal.mul_div_mul_left _ _
          (ENNReal.coe_ne_zero.mpr hD.pos.ne') ENNReal.coe_ne_top).symm
      _ ≤ ((c_D : ℝ≥0∞) * ‖u y - u x‖ₑ ^ t) /
            (ENNReal.ofReal (dist y x) ^ (s * t) * μ (Metric.ball y (dist y x))) :=
        ENNReal.div_le_div_left hden _
      _ = (c_D : ℝ≥0∞) * (‖u y - u x‖ₑ ^ t /
            (ENNReal.ofReal (dist y x) ^ (s * t) * μ (Metric.ball y (dist y x)))) :=
        mul_div_assoc _ _ _

omit [PseudoMetricSpace X] in
private lemma setLIntegral_eq_inter_add_diff {μ : Measure X} (S : Set X) {T : Set X}
    (hT : MeasurableSet T) (g : X → ℝ≥0∞) :
    ∫⁻ x in S, g x ∂μ = (∫⁻ x in S ∩ T, g x ∂μ) + (∫⁻ x in S \ T, g x ∂μ) := by
  rw [← lintegral_add_compl g hT (μ := μ.restrict S), Measure.restrict_restrict hT,
    Measure.restrict_restrict hT.compl, Set.inter_comm T S, Set.sdiff_eq, Set.inter_comm Tᶜ S]

omit [PseudoMetricSpace X] in
private lemma setLIntegral_finset_sum_of_measurable {ι : Type*} (μ : Measure X) (S : Set X)
    (s : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x in S, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x in S, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)) _,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end TestFunctionAndKernel

/-! ### 3. Dyadic Annulus and Distance-Layer Estimates (`I₁` and `I₂`) -/

section DyadicDecomposition

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private def dyadicAnnulus (B₀ : Set X) (x : X) (j : ℤ) : Set X :=
  {y ∈ B₀ | (2 : ℝ) ^ (-j - 1) ≤ dist x y ∧ dist x y < (2 : ℝ) ^ (-j)}

private lemma measurableSet_dyadicAnnulus {B₀ : Set X} (hB₀ : MeasurableSet B₀) (x : X) (j : ℤ) :
    MeasurableSet (dyadicAnnulus B₀ x j) :=
  hB₀.inter
    ((isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet.inter
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma pairwiseDisjoint_dyadicAnnulus (B₀ : Set X) (x : X) :
    Pairwise fun i j ↦ Disjoint (dyadicAnnulus B₀ x i) (dyadicAnnulus B₀ x j) := by
  intro i j hij; rw [Set.disjoint_left]; intro y hyi hyj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : (2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (-i - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hyi.2.1, hyj.2.2]
  · have hpow : (2 : ℝ) ^ (-i) ≤ (2 : ℝ) ^ (-j - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hyj.2.1, hyi.2.2]

private lemma setLIntegral_eq_tsum_dyadicAnnulus (μ : Measure X) (s : ℝ) {t : ℝ} (ht : 0 < t)
    {E : Set X} {r R₀ : ℝ} (hr : 0 < r) {w x : X} (hx : x ∈ Metric.ball w R₀) {k₁ : ℤ}
    (hk₁ : R₀ < (2 : ℝ) ^ (-k₁)) (S : Set X) (hS : MeasurableSet S) :
    ∫⁻ y in Metric.ball w R₀ ∩ S, slobodeckijKernel μ s t (hardyTestFun E r) x y ∂μ =
      ∑' n : ℕ, ∫⁻ y in S ∩ dyadicAnnulus (Metric.ball w R₀) x (k₁ - 1 + (n : ℤ)),
        slobodeckijKernel μ s t (hardyTestFun E r) x y ∂μ := by
  let B₀ := Metric.ball w R₀
  let A : ℕ → Set X := fun n ↦ S ∩ dyadicAnnulus B₀ x (k₁ - 1 + (n : ℤ))
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    hS.inter (measurableSet_dyadicAnnulus measurableSet_ball x _)
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
    ((pairwiseDisjoint_dyadicAnnulus B₀ x) fun h ↦ hij (by omega)).mono
      inter_subset_right inter_subset_right
  have hind : (B₀ ∩ S).indicator (slobodeckijKernel μ s t (hardyTestFun E r) x) =
      (⋃ n : ℕ, A n).indicator (slobodeckijKernel μ s t (hardyTestFun E r) x) := by
    ext y; by_cases hy : y ∈ B₀ ∩ S
    · rw [Set.indicator_of_mem hy]
      rcases eq_or_lt_of_le (@dist_nonneg _ _ x y) with hd0 | hd_pos
      · have hy_not : y ∉ ⋃ n : ℕ, A n := by
          simp only [Set.mem_iUnion, A, dyadicAnnulus, Set.mem_inter_iff, Set.mem_ofPred_eq,
            not_exists, not_and, not_lt]
          intro n _ _ hle; rw [← hd0] at hle
          linarith [zpow_pos (zero_lt_two : (0 : ℝ) < 2) (-(k₁ - 1 + (n : ℤ)) - 1)]
        have hdiff0 : hardyTestFun E r x - hardyTestFun E r y = 0 := by
          have h0 := abs_hardyTestFun_sub_le E hr x y
          rw [← hd0, mul_zero, min_eq_right zero_le_one] at h0; exact abs_nonpos_iff.mp h0
        rw [Set.indicator_of_notMem hy_not]
        simp [slobodeckijKernel, hdiff0, ENNReal.zero_rpow_of_pos ht]
      · obtain ⟨j', hj1', hj2'⟩ := exists_zpow_le_lt hd_pos
        let j : ℤ := j' - 1
        have hj1 : (2 : ℝ) ^ (-j - 1) ≤ dist x y := by
          have : -j - 1 = -j' := by dsimp [j]; omega
          rw [this]; exact hj1'
        have hj2 : dist x y < (2 : ℝ) ^ (-j) := by
          have : -j = -j' + 1 := by dsimp [j]; omega
          rw [this]; exact hj2'
        have hd_lt_2R : dist x y < 2 * R₀ := by
          have hx' := Metric.mem_ball.mp hx; have hy' := Metric.mem_ball.mp hy.1
          linarith [dist_triangle_right x y w]
        have hj_ge : k₁ - 1 ≤ j := by
          have hpow : (2 : ℝ) ^ (-j - 1) < (2 : ℝ) ^ (-(k₁ - 1)) := by
            calc (2 : ℝ) ^ (-j - 1) ≤ dist x y := hj1
              _ < 2 * R₀ := hd_lt_2R
              _ < 2 * (2 : ℝ) ^ (-k₁) := by linarith
              _ = (2 : ℝ) ^ (-(k₁ - 1)) := by
                rw [show -(k₁ - 1) = 1 + -k₁ by ring, zpow_add₀ two_ne_zero, zpow_one]
          have hexp : -j - 1 < -(k₁ - 1) := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hpow
          omega
        let n : ℕ := (j - (k₁ - 1)).toNat
        have hn_eq : k₁ - 1 + (n : ℤ) = j := by
          have hz : (n : ℤ) = j - (k₁ - 1) := Int.toNat_of_nonneg (sub_nonneg.mpr hj_ge); omega
        have hmemA : y ∈ A n := ⟨hy.2, hy.1, hn_eq ▸ hj1, hn_eq ▸ hj2⟩
        rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨n, hmemA⟩)]
    · have hy_not : y ∉ ⋃ n : ℕ, A n := fun h ↦ by
        obtain ⟨n, hyS, hyB₀, -⟩ := Set.mem_iUnion.mp h; exact hy ⟨hyB₀, hyS⟩
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy_not]
  rw [← lintegral_indicator (measurableSet_ball.inter hS), hind,
    lintegral_indicator (MeasurableSet.iUnion hA_meas), lintegral_iUnion hA_meas hA_disj]

private def infDistLayer (B₀ E : Set X) (k : ℤ) : Set X :=
  {x ∈ B₀ | (2 : ℝ) ^ (-k) ≤ Metric.infDist x E ∧ Metric.infDist x E < (2 : ℝ) ^ (-k + 1)}

private lemma measurableSet_infDistLayer {B₀ : Set X} (hB₀ : MeasurableSet B₀) (E : Set X)
    (k : ℤ) : MeasurableSet (infDistLayer B₀ E k) :=
  hB₀.inter ((isClosed_le continuous_const (Metric.continuous_infDist_pt E)).measurableSet.inter
    (isOpen_lt (Metric.continuous_infDist_pt E) continuous_const).measurableSet)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma pairwiseDisjoint_infDistLayer (B₀ E : Set X) :
    Pairwise fun k₁ k₂ ↦ Disjoint (infDistLayer B₀ E k₁) (infDistLayer B₀ E k₂) := by
  intro k₁ k₂ hk; rw [Set.disjoint_left]; intro x hx1 hx2
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hpow : (2 : ℝ) ^ (-k₂ + 1) ≤ (2 : ℝ) ^ (-k₁) := zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hx1.2.1, hx2.2.2]
  · have hpow : (2 : ℝ) ^ (-k₁ + 1) ≤ (2 : ℝ) ^ (-k₂) := zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hx2.2.1, hx1.2.2]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma sdiff_thickening_subset_biUnion_infDistLayer {E : Set X} (hE : E.Nonempty)
    {r R₀ : ℝ} (hr : 0 < r) {w : X} (hw : w ∈ E) {k₁ k₂ : ℤ} (hk₁ : R₀ < (2 : ℝ) ^ (-k₁))
    (hk₂ : (2 : ℝ) ^ (-k₂) ≤ r) :
    Metric.ball w R₀ \ Metric.thickening r E ⊆
      ⋃ k ∈ Finset.Icc k₁ k₂, infDistLayer (Metric.ball w R₀) E k := by
  intro x ⟨hxB, hxT⟩
  have hge_r : r ≤ Metric.infDist x E :=
    not_lt.mp ((Metric.mem_thickening_iff_infDist_lt hE).not.mp hxT)
  obtain ⟨k, hk_low, hk_high⟩ := exists_zpow_le_lt (hr.trans_le hge_r)
  have hk_ge : k₁ ≤ k := by
    have hd_lt : Metric.infDist x E < (2 : ℝ) ^ (-k₁ + 1) := by
      calc Metric.infDist x E ≤ dist x w := Metric.infDist_le_dist_of_mem hw
        _ < R₀ := Metric.mem_ball.mp hxB
        _ < (2 : ℝ) ^ (-k₁) := hk₁
        _ < (2 : ℝ) ^ (-k₁ + 1) := zpow_lt_zpow_right₀ one_lt_two (by omega)
    have hexp : -k < -k₁ + 1 := (zpow_lt_zpow_iff_right₀ one_lt_two).mp (hk_low.trans_lt hd_lt)
    omega
  have hk_le : k ≤ k₂ := by
    have hexp : -k₂ < -k + 1 :=
      (zpow_lt_zpow_iff_right₀ one_lt_two).mp ((hk₂.trans hge_r).trans_lt hk_high)
    omega
  exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, ⟨hxB, hk_low, hk_high⟩⟩

private lemma setLIntegral_dyadicAnnulus_le {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (u : X → ℝ)
    {B₀ S : Set X} (hB₀ : MeasurableSet B₀) (hS : MeasurableSet S) (x : X) (j : ℤ) (M : ℝ≥0∞)
    (hnum : ∀ y ∈ S ∩ dyadicAnnulus B₀ x j, ‖u x - u y‖ₑ ^ t ≤ M) :
    ∫⁻ y in S ∩ dyadicAnnulus B₀ x j, slobodeckijKernel μ s t u x y ∂μ ≤
      (c_D : ℝ≥0∞) * M * ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) := by
  have hst0 : 0 < s * t := mul_pos hs0 ht0
  have hj_pos : 0 < (2 : ℝ) ^ (-j - 1) := zpow_pos zero_lt_two _
  have h2j_pos : 0 < (2 : ℝ) ^ (-j) := zpow_pos zero_lt_two _
  have hpt : ∀ y ∈ S ∩ dyadicAnnulus B₀ x j,
      slobodeckijKernel μ s t u x y ≤
        M * ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) *
          ((c_D : ℝ≥0∞) * (μ (Metric.ball x ((2 : ℝ) ^ (-j))))⁻¹) := by
    intro y hy
    have hd_pos : 0 < dist x y := hj_pos.trans_le hy.2.2.1
    have hden_low : ENNReal.ofReal (((2 : ℝ) ^ (-j - 1)) ^ (s * t)) ≤
        ENNReal.ofReal (dist x y) ^ (s * t) := by
      rw [ENNReal.ofReal_rpow_of_pos hd_pos]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hj_pos.le hy.2.2.1 hst0.le)
    have hball_le : μ (Metric.ball x ((2 : ℝ) ^ (-j))) ≤
        (c_D : ℝ≥0∞) * μ (Metric.ball x (dist x y)) := by
      have h2eq : (2 : ℝ) ^ (-j) = 2 * (2 : ℝ) ^ (-j - 1) := by
        conv_lhs => rw [show (-j : ℤ) = 1 + (-j - 1) by omega, zpow_add₀ two_ne_zero, zpow_one]
      rw [h2eq]
      exact (hD.measure_ball_two_mul_le x hj_pos).trans
        (mul_le_mul_right (measure_mono (Metric.ball_subset_ball hy.2.2.1)) _)
    have hinv_m : (μ (Metric.ball x (dist x y)))⁻¹ ≤
        (c_D : ℝ≥0∞) * (μ (Metric.ball x ((2 : ℝ) ^ (-j))))⁻¹ := by
      have hinv := ENNReal.inv_le_inv.mpr hball_le
      rw [ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr hD.pos.ne'))
        (Or.inr (hD.measure_ball_ne_zero x hd_pos))] at hinv
      exact (by rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hD.pos.ne')
        ENNReal.coe_ne_top, one_mul] :
        (μ (Metric.ball x (dist x y)))⁻¹ =
          (c_D : ℝ≥0∞) * ((c_D : ℝ≥0∞)⁻¹ * (μ (Metric.ball x (dist x y)))⁻¹)).trans_le
        (mul_le_mul_right hinv _)
    calc slobodeckijKernel μ s t u x y
      _ ≤ M / (ENNReal.ofReal (((2 : ℝ) ^ (-j - 1)) ^ (s * t)) * μ (Metric.ball x (dist x y))) :=
        ENNReal.div_le_div (hnum y hy) (by gcongr)
      _ = M * ((ENNReal.ofReal (((2 : ℝ) ^ (-j - 1)) ^ (s * t)))⁻¹ *
            (μ (Metric.ball x (dist x y)))⁻¹) := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos hj_pos _)).ne') (Or.inr (hD.measure_ball_ne_zero x hd_pos))]
      _ ≤ M * (ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) *
            ((c_D : ℝ≥0∞) * (μ (Metric.ball x ((2 : ℝ) ^ (-j))))⁻¹)) := by
        rw [inv_ofReal_zpow_rpow_eq]; gcongr
      _ = M * ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) *
            ((c_D : ℝ≥0∞) * (μ (Metric.ball x ((2 : ℝ) ^ (-j))))⁻¹) := by ring
  have hsub_ball : S ∩ dyadicAnnulus B₀ x j ⊆ Metric.ball x ((2 : ℝ) ^ (-j)) :=
    fun y hy ↦ Metric.mem_ball.mpr (dist_comm y x ▸ hy.2.2.2)
  refine (((lintegral_mono_ae ((ae_restrict_mem (hS.inter
    (measurableSet_dyadicAnnulus hB₀ x j))).mono hpt)).trans_eq
    (setLIntegral_const _ _)).trans (mul_le_mul_right (measure_mono hsub_ball) _)).trans_eq ?_
  rw [show (M * ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) *
        ((c_D : ℝ≥0∞) * (μ (Metric.ball x ((2 : ℝ) ^ (-j))))⁻¹)) *
        μ (Metric.ball x ((2 : ℝ) ^ (-j))) =
      (c_D : ℝ≥0∞) * M * ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) *
        ((μ (Metric.ball x ((2 : ℝ) ^ (-j))))⁻¹ * μ (Metric.ball x ((2 : ℝ) ^ (-j)))) by ring,
    ENNReal.inv_mul_cancel (hD.measure_ball_ne_zero x h2j_pos)
      (hD.measure_ball_ne_top x h2j_pos), mul_one]

private lemma bound_I2 {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ)
    {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) {E : Set X} (hE : E.Nonempty) {r R₀ : ℝ} (hr : 0 < r)
    {w : X} (hw : w ∈ E) {k₁ k₂ : ℤ} (hk₁ : R₀ < (2 : ℝ) ^ (-k₁))
    (hk₂_low : (2 : ℝ) ^ (-k₂) ≤ r) (hk₂_high : r < (2 : ℝ) ^ (-k₂ + 1)) :
    let B₀ := Metric.ball w R₀
    let u := hardyTestFun E r
    ∫⁻ x in B₀ \ Metric.thickening r E,
        ∫⁻ y in B₀ ∩ Metric.thickening (r / 4) E, slobodeckijKernel μ s t u x y ∂μ ∂μ ≤
      (c_D : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) *
        ENNReal.ofReal (r ^ (-(s * t))) * μ (Metric.thickening r E ∩ B₀) := by
  intro B₀ u
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have : SecondCountableTopology X := IsOpenBallDoubling.toSecondCountableTopology μ
  have : SigmaFinite μ := inferInstance
  have hst0 : 0 < s * t := mul_pos hs0 ht0
  let E_r := Metric.thickening r E
  let E_r4 := Metric.thickening (r / 4) E
  have hEr_meas : MeasurableSet E_r := Metric.isOpen_thickening.measurableSet
  have hEr4_meas : MeasurableSet E_r4 := Metric.isOpen_thickening.measurableSet
  have hB₀_meas : MeasurableSet B₀ := measurableSet_ball
  let F : ℤ → Set X := infDistLayer B₀ E
  have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦ measurableSet_infDistLayer hB₀_meas E k
  have hF_disj := pairwiseDisjoint_infDistLayer B₀ E
  let w_y : ℤ → X → ℝ≥0∞ := fun j y ↦ (μ (Metric.ball y ((2 : ℝ) ^ (-j))))⁻¹
  have hw_meas : ∀ j, Measurable (w_y j) := fun j ↦ by
    have hopen : IsOpen {q : X × X | dist q.2 q.1 < (2 : ℝ) ^ (-j)} :=
      isOpen_lt (continuous_snd.dist continuous_fst) continuous_const
    exact (by simpa [Metric.ball, Set.preimage] using
      measurable_measure_prodMk_left hopen.measurableSet :
        Measurable fun y : X ↦ μ (Metric.ball y ((2 : ℝ) ^ (-j)))).inv
  let term : ℤ → ℤ → ℝ≥0∞ := fun k j ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
      ∫⁻ x in F k, ∫⁻ y in (B₀ ∩ E_r4) ∩ dyadicAnnulus B₀ x j, w_y j y ∂μ ∂μ
  have hlayer_bound : ∀ k ∈ Finset.Icc k₁ k₂,
      ∫⁻ x in F k, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ ≤
        ∑ j ∈ Finset.Icc (k₁ - 1) k, term k j := by
    intro k hk
    obtain ⟨hk₁k, hkk₂⟩ := Finset.mem_Icc.mp hk
    let N : ℕ := (k - (k₁ - 1)).toNat
    have hN_eq : k₁ - 1 + (N : ℤ) = k := by
      have hz : (N : ℤ) = k - (k₁ - 1) := Int.toNat_of_nonneg (by omega); omega
    have hinner_x : ∀ x ∈ F k,
        ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ≤
          ∑ j ∈ Finset.Icc (k₁ - 1) k,
            ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
              ∫⁻ y in (B₀ ∩ E_r4) ∩ dyadicAnnulus B₀ x j, w_y j y ∂μ := by
      intro x hx
      rw [setLIntegral_eq_tsum_dyadicAnnulus μ s ht0 hr hx.1 hk₁ E_r4 hEr4_meas,
        ennreal_tsum_eq_sum_range_add _ (N + 1)]
      have htail0 : ∑' m : ℕ, ∫⁻ y in E_r4 ∩ dyadicAnnulus B₀ x (k₁ - 1 + ((N + 1 + m : ℕ) : ℤ)),
          slobodeckijKernel μ s t u x y ∂μ = 0 := by
        refine tsum_eq_zero_iff.mpr fun m ↦ ?_
        have hemp : E_r4 ∩ dyadicAnnulus B₀ x (k₁ - 1 + ((N + 1 + m : ℕ) : ℤ)) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro y ⟨hyE, hyA⟩
          have hy4 := (Metric.mem_thickening_iff_infDist_lt hE).mp hyE
          have hr4 : r / 4 < (2 : ℝ) ^ (-k₂ - 1) := by
            have h4 : (2 : ℝ) ^ (-k₂ + 1) / 4 = (2 : ℝ) ^ (-k₂ - 1) := by
              rw [show (-k₂ + 1 : ℤ) = 2 + (-k₂ - 1) by omega, zpow_add₀ two_ne_zero]; norm_num
            linarith
          have hj_ge : k + 1 ≤ k₁ - 1 + ((N + 1 + m : ℕ) : ℤ) := by push_cast; omega
          have hxy_lt : dist x y < (2 : ℝ) ^ (-k - 1) :=
            hyA.2.2.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))
          have hk_le_k2 : (2 : ℝ) ^ (-k₂ - 1) ≤ (2 : ℝ) ^ (-k - 1) :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          have h2k : (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-k - 1) := by
            conv_lhs => rw [show (-k : ℤ) = 1 + (-k - 1) by omega, zpow_add₀ two_ne_zero, zpow_one]
          linarith [hx.2.1, Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := E)]
        rw [hemp, setLIntegral_empty]
      rw [htail0, add_zero]
      let φ : ℕ → ℤ := fun n ↦ k₁ - 1 + (n : ℤ)
      have hφ_inj : Set.InjOn φ (Finset.range (N + 1) : Set ℕ) := fun a _ b _ h ↦ by
        dsimp [φ] at h; omega
      have hφ_img : (Finset.range (N + 1)).image φ = Finset.Icc (k₁ - 1) k := by
        ext j; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc, φ]
        refine ⟨by rintro ⟨n, hn, rfl⟩; omega, fun ⟨h1, h2⟩ ↦ ?_⟩
        have hz : ((j - (k₁ - 1)).toNat : ℤ) = j - (k₁ - 1) := Int.toNat_of_nonneg (by omega)
        exact ⟨(j - (k₁ - 1)).toNat, by omega, by omega⟩
      rw [← hφ_img, Finset.sum_image hφ_inj]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hset : E_r4 ∩ dyadicAnnulus B₀ x (φ n) = (B₀ ∩ E_r4) ∩ dyadicAnnulus B₀ x (φ n) := by
        ext y; exact ⟨fun h ↦ ⟨⟨h.2.1, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
      rw [hset]
      have hpt : ∀ y ∈ (B₀ ∩ E_r4) ∩ dyadicAnnulus B₀ x (φ n),
          slobodeckijKernel μ s t u x y ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((φ n + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
              w_y (φ n) y := by
        rintro y ⟨_, hyA⟩
        have hd_pos : 0 < dist x y :=
          (zpow_pos (zero_lt_two : (0 : ℝ) < 2) (-φ n - 1)).trans_le hyA.2.1
        have hpow_pos : 0 < (2 : ℝ) ^ (-φ n - 1) := zpow_pos zero_lt_two _
        have hden_low : ENNReal.ofReal (((2 : ℝ) ^ (-φ n - 1)) ^ (s * t)) ≤
            ENNReal.ofReal (dist x y) ^ (s * t) := by
          rw [ENNReal.ofReal_rpow_of_pos hd_pos]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hpow_pos.le hyA.2.1 hst0.le)
        have hsub1 : Metric.ball y ((2 : ℝ) ^ (-φ n)) ⊆ Metric.ball y (2 * dist x y) := by
          refine Metric.ball_subset_ball ?_
          have h2 : (2 : ℝ) ^ (-φ n) = 2 * (2 : ℝ) ^ (-φ n - 1) := by
            conv_lhs => rw [show (-φ n : ℤ) = 1 + (-φ n - 1) by omega, zpow_add₀ two_ne_zero,
              zpow_one]
          linarith [hyA.2.1]
        have hsub2 : Metric.ball y (dist x y) ⊆ Metric.ball x (2 * dist x y) := fun z hz ↦ by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle_right z x y]
        have hball_le : μ (Metric.ball y ((2 : ℝ) ^ (-φ n))) ≤
            (c_D : ℝ≥0∞) ^ 2 * μ (Metric.ball x (dist x y)) := by
          calc μ (Metric.ball y ((2 : ℝ) ^ (-φ n)))
            _ ≤ (c_D : ℝ≥0∞) * μ (Metric.ball y (dist x y)) :=
              (measure_mono hsub1).trans (hD.measure_ball_two_mul_le y hd_pos)
            _ ≤ (c_D : ℝ≥0∞) * ((c_D : ℝ≥0∞) * μ (Metric.ball x (dist x y))) :=
              mul_le_mul_right ((measure_mono hsub2).trans (hD.measure_ball_two_mul_le x hd_pos)) _
            _ = (c_D : ℝ≥0∞) ^ 2 * μ (Metric.ball x (dist x y)) := by rw [sq, mul_assoc]
        have hinv_m : (μ (Metric.ball x (dist x y)))⁻¹ ≤ (c_D : ℝ≥0∞) ^ 2 * w_y (φ n) y := by
          have hinv := ENNReal.inv_le_inv.mpr hball_le
          rw [ENNReal.mul_inv (Or.inl (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hD.pos.ne')))
            (Or.inr (hD.measure_ball_ne_zero x hd_pos))] at hinv
          exact (by rw [← mul_assoc, ENNReal.mul_inv_cancel
            (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hD.pos.ne'))
            (ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul] :
            (μ (Metric.ball x (dist x y)))⁻¹ =
              (c_D : ℝ≥0∞) ^ 2 * (((c_D : ℝ≥0∞) ^ 2)⁻¹ * (μ (Metric.ball x (dist x y)))⁻¹)).trans_le
            (mul_le_mul_right hinv _)
        calc slobodeckijKernel μ s t u x y
          _ ≤ 1 / (ENNReal.ofReal (((2 : ℝ) ^ (-φ n - 1)) ^ (s * t)) *
                μ (Metric.ball x (dist x y))) :=
            ENNReal.div_le_div (enorm_hardyTestFun_sub_rpow_le_one E hr ht0 x y) (by gcongr)
          _ = (ENNReal.ofReal (((2 : ℝ) ^ (-φ n - 1)) ^ (s * t)))⁻¹ *
                (μ (Metric.ball x (dist x y)))⁻¹ := by
            rw [one_div, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
              (Real.rpow_pos_of_pos hpow_pos _)).ne') (Or.inr (hD.measure_ball_ne_zero x hd_pos))]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((φ n + 1) * (s * t))) *
                ((c_D : ℝ≥0∞) ^ 2 * w_y (φ n) y) := by rw [inv_ofReal_zpow_rpow_eq]; gcongr
          _ = ENNReal.ofReal ((2 : ℝ) ^ ((φ n + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
                w_y (φ n) y := by ring
      exact (lintegral_mono_ae ((ae_restrict_mem ((hB₀_meas.inter hEr4_meas).inter
        (measurableSet_dyadicAnnulus hB₀_meas x (φ n)))).mono hpt)).trans_eq
        (lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.pow_ne_top ENNReal.coe_ne_top)))
    have hinner_meas : ∀ j ∈ Finset.Icc (k₁ - 1) k,
        Measurable fun x ↦ ∫⁻ y in (B₀ ∩ E_r4) ∩ dyadicAnnulus B₀ x j, w_y j y ∂μ := fun j _ ↦ by
      have hrel : MeasurableSet {z : X × X | z.2 ∈ B₀ ∩ E_r4 ∧ z.2 ∈ dyadicAnnulus B₀ z.1 j} :=
        (measurable_snd (hB₀_meas.inter hEr4_meas)).inter ((measurable_snd hB₀_meas).inter
          ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).measurableSet.inter
            (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet))
      exact TauCeti.measurable_setLIntegral_of_measurableSet hrel (hw_meas j).aemeasurable
    calc ∫⁻ x in F k, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ
      _ ≤ ∑ j ∈ Finset.Icc (k₁ - 1) k,
            ∫⁻ x in F k, ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
              ∫⁻ y in (B₀ ∩ E_r4) ∩ dyadicAnnulus B₀ x j, w_y j y ∂μ ∂μ :=
        (lintegral_mono_ae ((ae_restrict_mem (hF_meas k)).mono hinner_x)).trans_eq
          (setLIntegral_finset_sum_of_measurable μ (F k) _ _ fun j hj ↦
            (hinner_meas j hj).const_mul _)
      _ = ∑ j ∈ Finset.Icc (k₁ - 1) k, term k j :=
        Finset.sum_congr rfl fun j hj ↦ lintegral_const_mul _ (hinner_meas j hj)
  have hsum_swap : ∑ k ∈ Finset.Icc k₁ k₂, ∑ j ∈ Finset.Icc (k₁ - 1) k, term k j =
      ∑ j ∈ Finset.Icc (k₁ - 1) k₂, ∑ k ∈ Finset.Icc (max k₁ j) k₂, term k j := by
    have h1 : ∀ k ∈ Finset.Icc k₁ k₂, ∑ j ∈ Finset.Icc (k₁ - 1) k, term k j =
        ∑ j ∈ Finset.Icc (k₁ - 1) k₂, if j ≤ k then term k j else 0 := fun k hk ↦ by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hk).2)
        fun j hj1 hj2 ↦ by rw [Finset.mem_Icc] at hj1 hj2; simp [show ¬ j ≤ k by omega]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Icc.mp hj).2]
    have h2 : ∀ j ∈ Finset.Icc (k₁ - 1) k₂,
        ∑ k ∈ Finset.Icc k₁ k₂, (if j ≤ k then term k j else 0) =
          ∑ k ∈ Finset.Icc (max k₁ j) k₂, term k j := fun j _ ↦ by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (le_max_left k₁ j))
        fun k hk1 hk2 ↦ by rw [Finset.mem_Icc] at hk1 hk2; simp [show ¬ j ≤ k by omega]]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [(le_max_right k₁ j).trans (Finset.mem_Icc.mp hk).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  have hterm_j_bound : ∀ j ∈ Finset.Icc (k₁ - 1) k₂,
      ∑ k ∈ Finset.Icc (max k₁ j) k₂, term k j ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
          μ (E_r ∩ B₀) := by
    intro j _
    have hswap_k : ∀ k : ℤ,
        ∫⁻ x in F k, ∫⁻ y in (B₀ ∩ E_r4) ∩ dyadicAnnulus B₀ x j, w_y j y ∂μ ∂μ =
          ∫⁻ y in B₀ ∩ E_r4, w_y j y * μ {x ∈ F k | y ∈ dyadicAnnulus B₀ x j} ∂μ := fun k ↦ by
      have hR : MeasurableSet {z : X × X | z.2 ∈ dyadicAnnulus B₀ z.1 j} :=
        (measurable_snd hB₀_meas).inter
          ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).measurableSet.inter
            (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet)
      have h1 := TauCeti.lintegral_mul_setLIntegral_eq (μ := μ.restrict (B₀ ∩ E_r4))
        (κ := μ.restrict (F k)) (w := fun _ ↦ (1 : ℝ≥0∞)) (g := w_y j)
        (R := fun x y ↦ y ∈ dyadicAnnulus B₀ x j) hR (hw_meas j).aemeasurable aemeasurable_const
      simp only [one_mul] at h1
      have hlhs_eq : ∫⁻ x in F k, ∫⁻ y in (B₀ ∩ E_r4) ∩ dyadicAnnulus B₀ x j, w_y j y ∂μ ∂μ =
          ∫⁻ t in F k, ∫⁻ x in {x | x ∈ dyadicAnnulus B₀ t j},
            w_y j x ∂(μ.restrict (B₀ ∩ E_r4)) ∂μ :=
        setLIntegral_congr_fun (hF_meas k) fun x _ ↦ by
          change ∫⁻ y in B₀ ∩ E_r4 ∩ dyadicAnnulus B₀ x j, w_y j y ∂μ =
            ∫⁻ y in dyadicAnnulus B₀ x j, w_y j y ∂(μ.restrict (B₀ ∩ E_r4))
          rw [Measure.restrict_restrict (measurableSet_dyadicAnnulus hB₀_meas x j),
            Set.inter_comm (B₀ ∩ E_r4)]
      rw [hlhs_eq, h1]
      refine setLIntegral_congr_fun (hB₀_meas.inter hEr4_meas) fun y _ ↦ ?_
      have hRy : MeasurableSet {t | y ∈ dyadicAnnulus B₀ t j} :=
        (measurable_const hB₀_meas).inter
          ((isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
            (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet)
      rw [lintegral_indicator hRy, setLIntegral_const, one_mul, mul_comm,
        Measure.restrict_apply' (hF_meas k), Set.inter_comm]; rfl
    have hmeas_mu : ∀ k : ℤ, Measurable fun y : X ↦ μ {x ∈ F k | y ∈ dyadicAnnulus B₀ x j} :=
      fun k ↦ by
        have hset : MeasurableSet {z : X × X | z.1 ∈ F k ∧ z.2 ∈ dyadicAnnulus B₀ z.1 j} :=
          (measurable_fst (hF_meas k)).inter ((measurable_snd hB₀_meas).inter
            ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).measurableSet.inter
              (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet))
        simpa [Set.preimage] using measurable_measure_prodMk_right hset
    have h2j_pos : 0 < (2 : ℝ) ^ (-j) := zpow_pos zero_lt_two (-j)
    calc ∑ k ∈ Finset.Icc (max k₁ j) k₂, term k j
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
            ∫⁻ y in B₀ ∩ E_r4,
              w_y j y * ∑ k ∈ Finset.Icc (max k₁ j) k₂,
                μ {x ∈ F k | y ∈ dyadicAnnulus B₀ x j} ∂μ := by
        dsimp [term]
        rw [← Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hswap_k k,
          ← setLIntegral_finset_sum_of_measurable μ (B₀ ∩ E_r4) (Finset.Icc (max k₁ j) k₂)
            (fun k y ↦ w_y j y * μ {x ∈ F k | y ∈ dyadicAnnulus B₀ x j})
            (fun k _ ↦ (hw_meas j).mul (hmeas_mu k))]
        congr 1; exact setLIntegral_congr_fun (hB₀_meas.inter hEr4_meas) fun y _ ↦ by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
            ∫⁻ _y in B₀ ∩ E_r4, (1 : ℝ≥0∞) ∂μ := by
        gcongr with y
        have hdisj_y : Pairwise fun a b ↦
            Disjoint {x ∈ F a | y ∈ dyadicAnnulus B₀ x j} {x ∈ F b | y ∈ dyadicAnnulus B₀ x j} :=
          fun a b hab ↦ (hF_disj hab).mono (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)
        have hmeas_k : ∀ k ∈ Finset.Icc (max k₁ j) k₂,
            MeasurableSet {x ∈ F k | y ∈ dyadicAnnulus B₀ x j} := fun k _ ↦
          (hF_meas k).inter ((measurable_const hB₀_meas).inter
            ((isClosed_le continuous_const
              (continuous_id.dist continuous_const)).measurableSet.inter
              (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet))
        have hsub_ball_y : (⋃ k ∈ Finset.Icc (max k₁ j) k₂,
            {x ∈ F k | y ∈ dyadicAnnulus B₀ x j}) ⊆ Metric.ball y ((2 : ℝ) ^ (-j)) := by
          intro x hx; obtain ⟨k, _, _, hyA⟩ := Set.mem_iUnion₂.mp hx
          exact Metric.mem_ball.mpr hyA.2.2
        have hsum_le : ∑ k ∈ Finset.Icc (max k₁ j) k₂,
            μ {x ∈ F k | y ∈ dyadicAnnulus B₀ x j} ≤ μ (Metric.ball y ((2 : ℝ) ^ (-j))) :=
          (measure_biUnion_finset (hdisj_y.set_pairwise _) hmeas_k).symm.trans_le
            (measure_mono hsub_ball_y)
        exact (mul_le_mul_right hsum_le _).trans_eq
          (ENNReal.inv_mul_cancel (hD.measure_ball_ne_zero y h2j_pos)
            (hD.measure_ball_ne_top y h2j_pos))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) * (c_D : ℝ≥0∞) ^ 2 *
            μ (E_r ∩ B₀) := by
        rw [setLIntegral_const, one_mul]
        have hsub : B₀ ∩ E_r4 ⊆ E_r ∩ B₀ := fun y hy ↦
          ⟨Metric.thickening_mono (by linarith) E hy.2, hy.1⟩
        gcongr
  calc ∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ
    _ ≤ (∑ j ∈ Finset.Icc (k₁ - 1) k₂, ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t)))) *
          ((c_D : ℝ≥0∞) ^ 2 * μ (E_r ∩ B₀)) := by
      refine (((lintegral_mono_set
        (sdiff_thickening_subset_biUnion_infDistLayer hE hr hw hk₁ hk₂_low)).trans_eq
        (lintegral_biUnion_finset (hF_disj.set_pairwise _) (fun k _ ↦ hF_meas k) _)).trans
        ((Finset.sum_le_sum hlayer_bound).trans_eq hsum_swap)).trans
        ((Finset.sum_le_sum hterm_j_bound).trans_eq ?_)
      simp_rw [mul_assoc]; rw [← Finset.sum_mul]
    _ ≤ (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (s * t)) *
          ENNReal.ofReal ((2 : ℝ) ^ (s * t) * r ^ (-(s * t)))) *
          ((c_D : ℝ≥0∞) ^ 2 * μ (E_r ∩ B₀)) := by
      have hfin := (finset_zpow_rpow_sum_le hst0 k₂ (Finset.Icc (k₁ - 1) k₂)
        fun _ hj ↦ (Finset.mem_Icc.mp hj).2).trans
        (mul_le_mul_right (ofReal_zpow_neg_rpow_le hr hk₂_high hst0) _)
      gcongr
    _ = (c_D : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) *
          ENNReal.ofReal (r ^ (-(s * t))) * μ (E_r ∩ B₀) := by
      have hq1_pos := one_sub_two_rpow_neg_inv_pos hst0
      rw [← ENNReal.ofReal_mul (by positivity)]
      have halg : ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (s * t)) *
            ((2 : ℝ) ^ (s * t) * r ^ (-(s * t))) =
          ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) * r ^ (-(s * t)) := by
        calc ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (s * t)) *
              ((2 : ℝ) ^ (s * t) * r ^ (-(s * t)))
          _ = (1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * ((2 : ℝ) ^ (s * t) * (2 : ℝ) ^ (s * t)) *
                r ^ (-(s * t)) := by ring
          _ = ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) * r ^ (-(s * t)) := by
            rw [← Real.rpow_add zero_lt_two, two_mul]
      rw [halg, ENNReal.ofReal_mul (by positivity)]; ring

private lemma bound_I1 {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) {E : Set X} {r R₀ : ℝ} (hr : 0 < r)
    {w : X} {k₁ k₂ : ℤ} (hk₁ : R₀ < (2 : ℝ) ^ (-k₁)) (hk₁₂ : k₁ ≤ k₂)
    (hk₂_low : (2 : ℝ) ^ (-k₂) ≤ r) (hk₂_high : r < (2 : ℝ) ^ (-k₂ + 1)) :
    let B₀ := Metric.ball w R₀
    let u := hardyTestFun E r
    let C₁_real := (c_D : ℝ) *
      ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t)) +
        (1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t))
    ∫⁻ x in B₀ ∩ Metric.thickening r E,
        ∫⁻ y in B₀ ∩ Metric.thickening r E, slobodeckijKernel μ s t u x y ∂μ ∂μ ≤
      ENNReal.ofReal C₁_real * ENNReal.ofReal (r ^ (-(s * t))) *
        μ (Metric.thickening r E ∩ B₀) := by
  intro B₀ u C₁_real
  have hst0 : 0 < s * t := mul_pos hs0 ht0
  have hα : 0 < t * (1 - s) := mul_pos ht0 (sub_pos.mpr hs1)
  let E_r := Metric.thickening r E
  have hEr_meas : MeasurableSet E_r := Metric.isOpen_thickening.measurableSet
  have hB₀_meas : MeasurableSet B₀ := measurableSet_ball
  let N₀ : ℕ := (k₂ - (k₁ - 1)).toNat
  have hN₀_eq : k₁ - 1 + (N₀ : ℤ) = k₂ := by
    have hz : (N₀ : ℤ) = k₂ - (k₁ - 1) := Int.toNat_of_nonneg (by omega); omega
  have hk2_rpow_pos : ENNReal.ofReal (((2 : ℝ) ^ (-k₂)) ^ (t * (1 - s))) ≤
      ENNReal.ofReal (r ^ (t * (1 - s))) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (zpow_pos zero_lt_two _).le hk₂_low hα.le)
  have hinner_x : ∀ x ∈ B₀ ∩ E_r,
      ∫⁻ y in B₀ ∩ E_r, slobodeckijKernel μ s t u x y ∂μ ≤
        ENNReal.ofReal C₁_real * ENNReal.ofReal (r ^ (-(s * t))) := by
    intro x hx
    rw [setLIntegral_eq_tsum_dyadicAnnulus μ s ht0 hr hx.1 hk₁ E_r hEr_meas,
      ennreal_tsum_eq_sum_range_add _ N₀]
    let φ : ℕ → ℤ := fun n ↦ k₁ - 1 + (n : ℤ)
    have hlow_sum : ∑ n ∈ Finset.range N₀,
        ∫⁻ y in E_r ∩ dyadicAnnulus B₀ x (φ n), slobodeckijKernel μ s t u x y ∂μ ≤
        (c_D : ℝ≥0∞) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) *
          ENNReal.ofReal (r ^ (-(s * t))) := by
      have hφ_inj : Set.InjOn φ (Finset.range N₀ : Set ℕ) := fun a _ b _ h ↦ by
        dsimp [φ] at h; omega
      have hφ_le : ∀ j ∈ (Finset.range N₀).image φ, j ≤ k₂ := fun j hj ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_range] at hn; dsimp [φ]; omega
      have hterm_n : ∀ n ∈ Finset.range N₀,
          ∫⁻ y in E_r ∩ dyadicAnnulus B₀ x (φ n), slobodeckijKernel μ s t u x y ∂μ ≤
            (c_D : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((φ n + 1) * (s * t))) := fun n _ ↦
        (setLIntegral_dyadicAnnulus_le hD hs0 ht0 u hB₀_meas hEr_meas x (φ n) 1
          fun y _ ↦ enorm_hardyTestFun_sub_rpow_le_one E hr ht0 x y).trans_eq (by rw [mul_one])
      calc ∑ n ∈ Finset.range N₀,
            ∫⁻ y in E_r ∩ dyadicAnnulus B₀ x (φ n), slobodeckijKernel μ s t u x y ∂μ
        _ ≤ (c_D : ℝ≥0∞) * ∑ j ∈ (Finset.range N₀).image φ,
              ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (s * t))) :=
          (Finset.sum_le_sum hterm_n).trans_eq (by rw [← Finset.mul_sum, Finset.sum_image hφ_inj])
        _ ≤ (c_D : ℝ≥0∞) *
              (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (s * t)) *
                ENNReal.ofReal ((2 : ℝ) ^ (s * t) * r ^ (-(s * t)))) :=
          mul_le_mul_right ((finset_zpow_rpow_sum_le hst0 k₂ _ hφ_le).trans
            (mul_le_mul_right (ofReal_zpow_neg_rpow_le hr hk₂_high hst0) _)) _
        _ = (c_D : ℝ≥0∞) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) *
              ENNReal.ofReal (r ^ (-(s * t))) := by
          have hq1_pos := one_sub_two_rpow_neg_inv_pos hst0
          rw [mul_assoc (c_D : ℝ≥0∞), ← ENNReal.ofReal_mul (by positivity)]
          have halg : ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (s * t)) *
                ((2 : ℝ) ^ (s * t) * r ^ (-(s * t))) =
              ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) * r ^ (-(s * t)) := by
            calc ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (s * t)) *
                  ((2 : ℝ) ^ (s * t) * r ^ (-(s * t)))
              _ = (1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * ((2 : ℝ) ^ (s * t) * (2 : ℝ) ^ (s * t)) *
                    r ^ (-(s * t)) := by ring
              _ = ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) * r ^ (-(s * t)) := by
                rw [← Real.rpow_add zero_lt_two, two_mul]
          rw [halg, ENNReal.ofReal_mul (by positivity)]
    have hhigh_sum : ∑' m : ℕ,
        ∫⁻ y in E_r ∩ dyadicAnnulus B₀ x (k₁ - 1 + ((N₀ + m : ℕ) : ℤ)),
          slobodeckijKernel μ s t u x y ∂μ ≤
        (c_D : ℝ≥0∞) *
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t)) *
          ENNReal.ofReal (r ^ (-(s * t))) := by
      have hterm_m : ∀ m : ℕ,
          ∫⁻ y in E_r ∩ dyadicAnnulus B₀ x (k₁ - 1 + ((N₀ + m : ℕ) : ℤ)),
            slobodeckijKernel μ s t u x y ∂μ ≤
            (c_D : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (s * t) * (4 * r⁻¹) ^ t) *
              ENNReal.ofReal ((2 : ℝ) ^ (-((k₂ + (m : ℤ)) : ℝ) * (t * (1 - s)))) := by
        intro m
        have hidx_eq : k₁ - 1 + ((N₀ + m : ℕ) : ℤ) = k₂ + (m : ℤ) := by push_cast; omega
        rw [hidx_eq]
        let j : ℤ := k₂ + (m : ℤ)
        let M : ℝ≥0∞ := ENNReal.ofReal ((4 * r⁻¹) ^ t) * ENNReal.ofReal ((2 : ℝ) ^ (-j * t))
        have hM_bound : ∀ y ∈ E_r ∩ dyadicAnnulus B₀ x j, ‖u x - u y‖ₑ ^ t ≤ M := by
          rintro y ⟨_, hyA⟩
          have hd_pos : 0 < dist x y :=
            (zpow_pos (zero_lt_two : (0 : ℝ) < 2) (-j - 1)).trans_le hyA.2.1
          have h1 : ‖u x - u y‖ₑ ≤ ENNReal.ofReal (4 * r⁻¹ * dist x y) := by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal
              ((abs_hardyTestFun_sub_le E hr x y).trans (min_le_right _ _))
          refine (ENNReal.rpow_le_rpow h1 ht0.le).trans ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ ht0.le,
            ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hd_pos]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          calc dist x y ^ t ≤ ((2 : ℝ) ^ (-j)) ^ t :=
                Real.rpow_le_rpow hd_pos.le hyA.2.2.le ht0.le
            _ = (2 : ℝ) ^ (-j * t) := by
              rw [← Real.rpow_intCast (2 : ℝ) (-j), ← Real.rpow_mul zero_le_two, Int.cast_neg]
        refine (setLIntegral_dyadicAnnulus_le hD hs0 ht0 u hB₀_meas hEr_meas x j M
          hM_bound).trans_eq ?_
        dsimp [M, j]
        rw [mul_assoc (c_D : ℝ≥0∞), mul_assoc (c_D : ℝ≥0∞)]
        congr 1
        have h2st_pos : 0 < (2 : ℝ) ^ (s * t) := Real.rpow_pos_of_pos zero_lt_two _
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast
        calc ((4 * r⁻¹) ^ t * (2 : ℝ) ^ (-((k₂ : ℝ) + (m : ℝ)) * t)) *
              (2 : ℝ) ^ ((((k₂ : ℝ) + (m : ℝ)) + 1) * (s * t))
          _ = (2 : ℝ) ^ (s * t) * (4 * r⁻¹) ^ t *
                ((2 : ℝ) ^ (-((k₂ : ℝ) + (m : ℝ)) * t) *
                  (2 : ℝ) ^ (((k₂ : ℝ) + (m : ℝ)) * (s * t))) := by
            rw [add_mul, one_mul, Real.rpow_add zero_lt_two]; ring
          _ = ((2 : ℝ) ^ (s * t) * (4 * r⁻¹) ^ t) *
                (2 : ℝ) ^ (-((k₂ : ℝ) + (m : ℝ)) * (t * (1 - s))) := by
            rw [← Real.rpow_add zero_lt_two]; congr 2; ring
      calc ∑' m : ℕ, ∫⁻ y in E_r ∩ dyadicAnnulus B₀ x (k₁ - 1 + ((N₀ + m : ℕ) : ℤ)),
            slobodeckijKernel μ s t u x y ∂μ
        _ ≤ (c_D : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (s * t) * (4 * r⁻¹) ^ t) *
              ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k₂ + (m : ℤ)) : ℝ) * (t * (1 - s)))) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm_m
        _ ≤ (c_D : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (s * t) * (4 * r⁻¹) ^ t) *
              (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹) *
                ENNReal.ofReal (r ^ (t * (1 - s)))) :=
          mul_le_mul_right ((tsum_zpow_neg_rpow_le hα k₂).trans (mul_le_mul_right hk2_rpow_pos _)) _
        _ = (c_D : ℝ≥0∞) *
              ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t)) *
              ENNReal.ofReal (r ^ (-(s * t))) := by
          have hq2_pos := one_sub_two_rpow_neg_inv_pos hα
          rw [mul_assoc (c_D : ℝ≥0∞), mul_assoc (c_D : ℝ≥0∞)]
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow zero_le_four (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le,
            ← Real.rpow_neg hr.le]
          calc ((2 : ℝ) ^ (s * t) * (4 ^ t * r ^ (-t))) *
                ((1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * r ^ (t * (1 - s)))
            _ = (1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t) *
                  (r ^ (-t) * r ^ (t * (1 - s))) := by ring
            _ = ((1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t)) *
                  r ^ (-(s * t)) := by
              rw [← Real.rpow_add hr]; congr 2; ring
    refine (add_le_add hlow_sum hhigh_sum).trans_eq ?_
    have hq1_pos := one_sub_two_rpow_neg_inv_pos hst0
    have hq2_pos := one_sub_two_rpow_neg_inv_pos hα
    rw [← add_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c_D.coe_nonneg,
      ← ENNReal.ofReal_mul c_D.coe_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; dsimp [C₁_real]; ring
  exact ((lintegral_mono_ae ((ae_restrict_mem (hB₀_meas.inter hEr_meas)).mono hinner_x)).trans_eq
    (setLIntegral_const _ _)).trans_eq (by rw [Set.inter_comm])

private lemma rhs_double_lintegral_le {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t)
    {E : Set X} (hE : E.Nonempty) {r R₀ : ℝ} (hr : 0 < r) (hrR₀ : r < R₀) {w : X}
    (hw : w ∈ E) :
    let B₀ := Metric.ball w R₀
    let u := hardyTestFun E r
    let C_rhs_real :=
      (c_D : ℝ) * ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t)) +
        (1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t)) +
      (1 + (c_D : ℝ)) * (c_D : ℝ) ^ 2 *
        ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t)))
    ∫⁻ x in B₀, fractionalSlobodeckijGrad μ s t B₀ u x ^ t ∂μ ≤
      ENNReal.ofReal C_rhs_real * ENNReal.ofReal (r ^ (-(s * t))) *
        μ (Metric.thickening r E ∩ B₀) := by
  intro B₀ u C_rhs_real
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have : SigmaFinite μ := inferInstance
  have hst0 : 0 < s * t := mul_pos hs0 ht0
  have hα : 0 < t * (1 - s) := mul_pos ht0 (sub_pos.mpr hs1)
  have hr4_le : r / 4 ≤ r := by linarith
  let E_r := Metric.thickening r E
  let E_r4 := Metric.thickening (r / 4) E
  have hEr_meas : MeasurableSet E_r := Metric.isOpen_thickening.measurableSet
  have hEr4_meas : MeasurableSet E_r4 := Metric.isOpen_thickening.measurableSet
  have hB₀_meas : MeasurableSet B₀ := measurableSet_ball
  have hK_meas : Measurable (Function.uncurry (slobodeckijKernel μ s t u)) :=
    measurable_slobodeckijKernel μ s t (continuous_hardyTestFun E r).measurable
  have hK_zero : ∀ x y : X, x ∉ E_r4 → y ∉ E_r4 → slobodeckijKernel μ s t u x y = 0 := by
    intro x y hx hy
    simp [slobodeckijKernel, u, hardyTestFun_eq_one_of_notMem_thickening hE hr hx,
      hardyTestFun_eq_one_of_notMem_thickening hE hr hy, ENNReal.zero_rpow_of_pos ht0]
  simp_rw [fun x ↦ fractionalSlobodeckijGrad_rpow μ s ht0 B₀ u x]
  rw [setLIntegral_eq_inter_add_diff B₀ hEr_meas]
  have hpart1 : ∫⁻ x in B₀ ∩ E_r, ∫⁻ y in B₀, slobodeckijKernel μ s t u x y ∂μ ∂μ =
      (∫⁻ x in B₀ ∩ E_r, ∫⁻ y in B₀ ∩ E_r, slobodeckijKernel μ s t u x y ∂μ ∂μ) +
        (∫⁻ x in B₀ ∩ E_r4, ∫⁻ y in B₀ \ E_r, slobodeckijKernel μ s t u x y ∂μ ∂μ) := by
    have h1 : ∫⁻ x in B₀ ∩ E_r, ∫⁻ y in B₀, slobodeckijKernel μ s t u x y ∂μ ∂μ =
        (∫⁻ x in B₀ ∩ E_r, ∫⁻ y in B₀ ∩ E_r, slobodeckijKernel μ s t u x y ∂μ ∂μ) +
          (∫⁻ x in B₀ ∩ E_r, ∫⁻ y in B₀ \ E_r, slobodeckijKernel μ s t u x y ∂μ ∂μ) := by
      simp_rw [setLIntegral_eq_inter_add_diff B₀ hEr_meas]
      exact lintegral_add_left (hK_meas.lintegral_prod_right' (ν := μ.restrict (B₀ ∩ E_r))) _
    rw [h1]; congr 1
    have hsub4 : B₀ ∩ E_r4 ⊆ B₀ ∩ E_r := fun x ⟨hxB, hx4⟩ ↦
      ⟨hxB, Metric.thickening_mono hr4_le E hx4⟩
    rw [← lintegral_indicator (hB₀_meas.inter hEr_meas),
      ← lintegral_indicator (hB₀_meas.inter hEr4_meas)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx4 : x ∈ B₀ ∩ E_r4
    · rw [Set.indicator_of_mem hx4, Set.indicator_of_mem (hsub4 hx4)]
    · rw [Set.indicator_of_notMem hx4]
      by_cases hxr : x ∈ B₀ ∩ E_r
      · rw [Set.indicator_of_mem hxr]
        exact setLIntegral_eq_zero (μ := μ) (hB₀_meas.diff hEr_meas) fun y hy ↦
          hK_zero x y (fun h ↦ hx4 ⟨hxr.1, h⟩) fun hy4 ↦ hy.2 (Metric.thickening_mono hr4_le E hy4)
      · rw [Set.indicator_of_notMem hxr]
  have hswap : ∫⁻ x in B₀ ∩ E_r4, ∫⁻ y in B₀ \ E_r, slobodeckijKernel μ s t u x y ∂μ ∂μ ≤
      (c_D : ℝ≥0∞) *
        ∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ := by
    have hrhs_meas : Measurable fun x ↦
        ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ := hK_meas.lintegral_prod_right'
    rw [lintegral_lintegral_swap (μ := μ.restrict (B₀ ∩ E_r4)) (ν := μ.restrict (B₀ \ E_r))
      hK_meas.aemeasurable, ← lintegral_const_mul _ hrhs_meas]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul _ hK_meas.of_uncurry_left]
    exact lintegral_mono fun y ↦ slobodeckijKernel_symm_le hD s t u y x
  have hpart2 : ∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀, slobodeckijKernel μ s t u x y ∂μ ∂μ =
      ∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ :=
    setLIntegral_congr_fun (hB₀_meas.diff hEr_meas) fun x hx ↦ by
      rw [setLIntegral_eq_inter_add_diff B₀ hEr4_meas,
        setLIntegral_eq_zero (μ := μ) (hB₀_meas.diff hEr4_meas) fun y hy ↦
          hK_zero x y (fun h ↦ hx.2 (Metric.thickening_mono hr4_le E h)) hy.2, add_zero]
  obtain ⟨m₁, _, hm₁_high⟩ := exists_zpow_le_lt (hr.trans hrR₀)
  let k₁ : ℤ := m₁ - 1
  have hk₁_high : R₀ < (2 : ℝ) ^ (-k₁) := by
    have heq : (-k₁ : ℤ) = -m₁ + 1 := by omega
    rw [heq]; exact hm₁_high
  obtain ⟨k₂, hk₂_low, hk₂_high⟩ := exists_zpow_le_lt hr
  have hk₁₂ : k₁ ≤ k₂ := by
    have hexp : -k₂ < -k₁ :=
      (zpow_lt_zpow_iff_right₀ one_lt_two).mp (hk₂_low.trans_lt (hrR₀.trans hk₁_high))
    omega
  have hI1 := bound_I1 (E := E) (w := w) hD hs0 hs1 ht0 hr hk₁_high hk₁₂ hk₂_low hk₂_high
  have hI2 := bound_I2 hD hs0 ht0 hE hr hw hk₁_high hk₂_low hk₂_high
  calc (∫⁻ x in B₀ ∩ E_r, ∫⁻ y in B₀, slobodeckijKernel μ s t u x y ∂μ ∂μ) +
        (∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀, slobodeckijKernel μ s t u x y ∂μ ∂μ)
    _ ≤ (∫⁻ x in B₀ ∩ E_r, ∫⁻ y in B₀ ∩ E_r, slobodeckijKernel μ s t u x y ∂μ ∂μ) +
          (1 + (c_D : ℝ≥0∞)) *
            (∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ) := by
      rw [hpart1, hpart2, add_assoc]
      gcongr
      calc (∫⁻ x in B₀ ∩ E_r4, ∫⁻ y in B₀ \ E_r, slobodeckijKernel μ s t u x y ∂μ ∂μ) +
            (∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ)
        _ ≤ (c_D : ℝ≥0∞) *
              (∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ) +
            1 * (∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ) := by
          rw [one_mul]; exact add_le_add_left hswap _
        _ = (1 + (c_D : ℝ≥0∞)) *
              (∫⁻ x in B₀ \ E_r, ∫⁻ y in B₀ ∩ E_r4, slobodeckijKernel μ s t u x y ∂μ ∂μ) := by
          rw [← add_mul, add_comm]
    _ ≤ ENNReal.ofReal ((c_D : ℝ) * ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t)) +
          (1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t))) *
          ENNReal.ofReal (r ^ (-(s * t))) * μ (E_r ∩ B₀) +
        (1 + (c_D : ℝ≥0∞)) * ((c_D : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))) *
          ENNReal.ofReal (r ^ (-(s * t))) * μ (E_r ∩ B₀)) := by gcongr
    _ = ENNReal.ofReal C_rhs_real * ENNReal.ofReal (r ^ (-(s * t))) * μ (E_r ∩ B₀) := by
      have hq1_pos := one_sub_two_rpow_neg_inv_pos hst0
      have hq2_pos := one_sub_two_rpow_neg_inv_pos hα
      have h2st_pos : 0 < (2 : ℝ) ^ (s * t) := Real.rpow_pos_of_pos zero_lt_two _
      have h1c : (1 + (c_D : ℝ≥0∞)) * (c_D : ℝ≥0∞) ^ 2 =
          ENNReal.ofReal ((1 + (c_D : ℝ)) * (c_D : ℝ) ^ 2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add zero_le_one c_D.coe_nonneg,
          ← ENNReal.ofReal_pow c_D.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      rw [← mul_assoc (1 + (c_D : ℝ≥0∞)), ← mul_assoc (1 + (c_D : ℝ≥0∞)),
        ← mul_assoc (1 + (c_D : ℝ≥0∞)), h1c, ← add_mul, ← add_mul,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

end DyadicDecomposition

/-! ### 4. Converse Assouad Codimension Theorem (`\label{t.converse}`) -/

section ConverseTheorem

private lemma lhs_lower_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s t : ℝ} (hst0 : 0 < s * t) {E : Set X}
    (hE_ne : E.Nonempty) {r R R₀ : ℝ} (hr : 0 < r) (hR : 0 < R) (hR_le : R ≤ R₀) {w : X}
    (hw : w ∈ E) {C_lam : ℝ≥0}
    (hB₀_le : μ (Metric.ball w R₀) ≤ (C_lam : ℝ≥0∞) * μ (Metric.ball w R))
    (hB_compl : μ (Metric.ball w R) ≤ 2 * μ (Metric.ball w R \ Metric.thickening r E)) :
    ENNReal.ofReal (R₀ ^ (-(s * t))) * μ (Metric.ball w R₀) ≤
      ((2 * C_lam : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ x in Metric.ball w R \ E,
          ‖hardyTestFun E r x‖ₑ ^ t /
            ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ := by
  let B := Metric.ball w R
  let E_r := Metric.thickening r E
  have hR₀ : 0 < R₀ := hR.trans_le hR_le
  have hpt_low : ∀ x ∈ B \ E_r,
      ENNReal.ofReal (R ^ (-(s * t))) ≤
        ‖hardyTestFun E r x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) := by
    rintro x ⟨hxB, hxEr⟩
    have hx_not4 : x ∉ Metric.thickening (r / 4) E := fun h4 ↦
      hxEr (Metric.thickening_mono (by linarith) E h4)
    have hd_pos : 0 < Metric.infDist x E :=
      hr.trans_le (not_lt.mp ((Metric.mem_thickening_iff_infDist_lt hE_ne).not.mp hxEr))
    have hd_le_R : Metric.infDist x E ≤ R :=
      (Metric.infDist_le_dist_of_mem hw).trans (Metric.mem_ball.mp hxB).le
    have hden_le : ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ≤
        ENNReal.ofReal (R ^ (s * t)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd_pos.le hd_le_R hst0.le)
    have hinv_eq : (ENNReal.ofReal (R ^ (s * t)))⁻¹ = ENNReal.ofReal (R ^ (-(s * t))) := by
      rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_neg hR.le]
    rw [hardyTestFun_eq_one_of_notMem_thickening hE_ne hr hx_not4, eNorm_one, ENNReal.one_rpow,
      one_div, ← hinv_eq]
    exact ENNReal.inv_le_inv.mpr hden_le
  have hint_low : ENNReal.ofReal (R ^ (-(s * t))) * μ (B \ E_r) ≤
      ∫⁻ x in B \ E,
        ‖hardyTestFun E r x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ :=
    ((lintegral_mono_ae ((ae_restrict_mem (measurableSet_ball.diff
      Metric.isOpen_thickening.measurableSet)).mono hpt_low)).trans_eq'
      (setLIntegral_const _ _)).trans
      (lintegral_mono_set (Set.sdiff_subset_sdiff_right (Metric.self_subset_thickening hr E)))
  have hR_rpow : ENNReal.ofReal (R₀ ^ (-(s * t))) ≤ ENNReal.ofReal (R ^ (-(s * t))) := by
    have hpow : R ^ (s * t) ≤ R₀ ^ (s * t) := Real.rpow_le_rpow hR.le hR_le hst0.le
    have hpos : 0 < R ^ (s * t) := Real.rpow_pos_of_pos hR _
    rw [Real.rpow_neg hR₀.le, Real.rpow_neg hR.le]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hmeas_compl : μ (Metric.ball w R₀) ≤ ((2 * C_lam : ℝ≥0) : ℝ≥0∞) * μ (B \ E_r) :=
    (hB₀_le.trans (mul_le_mul_right hB_compl _)).trans_eq
      (by rw [ENNReal.coe_mul, ENNReal.coe_ofNat]; ring)
  calc ENNReal.ofReal (R₀ ^ (-(s * t))) * μ (Metric.ball w R₀)
    _ ≤ ENNReal.ofReal (R ^ (-(s * t))) * (((2 * C_lam : ℝ≥0) : ℝ≥0∞) * μ (B \ E_r)) := by gcongr
    _ = ((2 * C_lam : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (R ^ (-(s * t))) * μ (B \ E_r)) := by ring
    _ ≤ ((2 * C_lam : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ x in B \ E,
            ‖hardyTestFun E r x‖ₑ ^ t /
              ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ := by gcongr

/-- Converse Assouad codimension bound from a localized fractional `(s, t)`-Hardy inequality
(`main.tex`, Section 5, Theorem 5.3 `\label{t.converse}`, lines 1710–1878, repaired for singletons
by matching Definition 4.4's `ENNReal.ofReal r < Metric.ediam E ∨ E.Subsingleton` radius clause):
if `(X, d, μ)` is open-ball doubling with constant `c_D`, `0 < s < 1`, `1 < t`, `1 ≤ lam`, and
`E ⊆ X` is a nonempty closed set supporting the localized fractional `(s, t)`-Hardy inequality on
balls centered in `E` for bounded continuous functions vanishing on `E`, then
`upperAssouadCodim μ E ≤ ENNReal.ofReal (s * t)`. -/
theorem upperAssouadCodim_le_of_local_fractionalHardy
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ)
    {s t lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht1 : 1 < t) (hlam : 1 ≤ lam)
    {C : ℝ≥0} (hC : 0 < C) {E : Set X} (hE_ne : E.Nonempty) (_hE : IsClosed E)
    (hHardy : ∀ (u : X → ℝ), Continuous u → (∃ M : ℝ, ∀ x, |u x| ≤ M) → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → (ENNReal.ofReal r < Metric.ediam E ∨ E.Subsingleton) →
        ∫⁻ x in Metric.ball w r \ E,
            ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (lam * r),
            fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * r)) u x ^ t ∂μ) :
    upperAssouadCodim μ E ≤ ENNReal.ofReal (s * t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hst0 : 0 < s * t := mul_pos hs0 ht0
  have hα : 0 < t * (1 - s) := mul_pos ht0 (sub_pos.mpr hs1)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  let k_lam : ℕ := Nat.clog 2 (Nat.ceil lam)
  let C_lam : ℝ≥0 := c_D ^ k_lam
  have hC_lam_pos : 0 < C_lam := pow_pos hD.pos k_lam
  have hlam_le : lam ≤ (2 : ℝ) ^ k_lam :=
    (Nat.le_ceil lam).trans (by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two _)
  let C_rhs : ℝ≥0 := Real.toNNReal
    ((c_D : ℝ) * ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t)) +
      (1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t)) +
    (1 + (c_D : ℝ)) * (c_D : ℝ) ^ 2 *
      ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t))))
  have hC_rhs_pos : 0 < C_rhs := by
    have hq1_pos := one_sub_two_rpow_neg_inv_pos hst0
    have hq2_pos := one_sub_two_rpow_neg_inv_pos hα
    have h2st_pos : 0 < (2 : ℝ) ^ (s * t) := Real.rpow_pos_of_pos zero_lt_two _
    have hc_pos : (0 : ℝ) < c_D := hD.pos
    exact Real.toNNReal_pos.mpr (by positivity)
  let c : ℝ≥0 := min ((2 * C_lam)⁻¹) ((2 * C_lam * C * C_rhs)⁻¹)
  have hc_pos : 0 < c := lt_min (inv_pos.mpr (by positivity)) (inv_pos.mpr (by positivity))
  refine upperAssouadCodim_le_of_isAssouadCodimBoundWith ⟨hst0.le, hc_pos, ?_⟩
  intro w hw r R₀ hr hrR₀ hdiam₀
  have hR₀ : 0 < R₀ := hr.trans hrR₀
  let R : ℝ := R₀ / lam
  have hR : 0 < R := div_pos hR₀ hlam0
  have hlamR : lam * R = R₀ := mul_div_cancel₀ R₀ hlam0.ne'
  have hR_le_R₀ : R ≤ R₀ := div_le_self hR₀.le hlam
  let B := Metric.ball w R
  let B₀ := Metric.ball w R₀
  let E_r := Metric.thickening r E
  have hB₀_le_B : μ B₀ ≤ (C_lam : ℝ≥0∞) * μ B :=
    (measure_mono (Metric.ball_subset_ball (by rw [← hlamR]; gcongr))).trans
      (hD.measure_ball_two_pow_mul_le k_lam w hR)
  by_cases hcase : μ B ≤ 2 * μ (E_r ∩ B)
  · have hmeas_B₀ : μ B₀ ≤ ((2 * C_lam : ℝ≥0) : ℝ≥0∞) * μ (E_r ∩ B₀) := by
      have hsub_EB : E_r ∩ B ⊆ E_r ∩ B₀ :=
        inter_subset_inter_right _ (Metric.ball_subset_ball hR_le_R₀)
      exact (hB₀_le_B.trans (mul_le_mul_right (hcase.trans (mul_le_mul_right
        (measure_mono hsub_EB) _)) _)).trans_eq (by rw [ENNReal.coe_mul, ENNReal.coe_ofNat]; ring)
    have hpow_le1 : ENNReal.ofReal (r / R₀) ^ (s * t) ≤ 1 :=
      ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr ((div_le_one hR₀).mpr hrR₀.le)) hst0.le
    have hc_le1 : (c : ℝ≥0∞) ≤ ((2 * C_lam : ℝ≥0) : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.coe_inv (by positivity)]; exact ENNReal.coe_le_coe.mpr (min_le_left _ _)
    calc (c : ℝ≥0∞) * ENNReal.ofReal (r / R₀) ^ (s * t) * μ B₀
      _ ≤ ((2 * C_lam : ℝ≥0) : ℝ≥0∞)⁻¹ * 1 * (((2 * C_lam : ℝ≥0) : ℝ≥0∞) * μ (E_r ∩ B₀)) := by
        gcongr
      _ = (((2 * C_lam : ℝ≥0) : ℝ≥0∞)⁻¹ * ((2 * C_lam : ℝ≥0) : ℝ≥0∞)) * μ (E_r ∩ B₀) := by ring
      _ = μ (E_r ∩ B₀) := by
        rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_mul, inv_mul_cancel₀ (by positivity),
          ENNReal.coe_one, one_mul]
  · push Not at hcase
    have hB_top : μ B ≠ ∞ := hD.measure_ball_ne_top w hR
    have hB_compl : μ B ≤ 2 * μ (B \ E_r) := by
      by_contra hlt; push Not at hlt
      have hsplit : μ B ≤ μ (E_r ∩ B) + μ (B \ E_r) :=
        (measure_mono fun x hx ↦ by
          by_cases h : x ∈ E_r
          · exact Or.inl ⟨h, hx⟩
          · exact Or.inr ⟨hx, h⟩).trans (measure_union_le _ _)
      have h2B : 2 * μ B < 2 * μ B := calc
        2 * μ B ≤ 2 * (μ (E_r ∩ B) + μ (B \ E_r)) := mul_le_mul_right hsplit 2
        _ = 2 * μ (E_r ∩ B) + 2 * μ (B \ E_r) := mul_add 2 _ _
        _ < μ B + μ B := ENNReal.add_lt_add hcase hlt
        _ = 2 * μ B := (two_mul _).symm
      exact lt_irrefl _ h2B
    have hcompl_pos : 0 < μ (B \ E_r) :=
      (ENNReal.mul_pos_iff.mp ((hD.measure_ball_pos w hR).trans_le hB_compl)).2
    have hrR : r < R := by
      by_contra hle; push Not at hle
      have hemp : B \ E_r = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; intro x hx
        exact hx.2 (Metric.mem_thickening_iff.mpr ⟨w, hw, (Metric.mem_ball.mp hx.1).trans_le hle⟩)
      simp [hemp] at hcompl_pos
    have hdiam_R : ENNReal.ofReal R < Metric.ediam E ∨ E.Subsingleton :=
      hdiam₀.imp (fun h ↦ (ENNReal.ofReal_le_ofReal hR_le_R₀).trans_lt h) id
    have hhardy_inst := hHardy (hardyTestFun E r) (continuous_hardyTestFun E r)
      ⟨1, abs_hardyTestFun_le_one E hr⟩ (fun x hx ↦ hardyTestFun_eq_zero_of_mem r hx)
      w hw hR hdiam_R
    rw [hlamR] at hhardy_inst
    have hlhs_low := lhs_lower_bound hst0 hE_ne hr hR hR_le_R₀ hw hB₀_le_B hB_compl
    have hrhs_up := rhs_double_lintegral_le hD hs0 hs1 ht0 hE_ne hr (hrR.trans_le hR_le_R₀) hw
    dsimp only at hrhs_up
    have hCrhs_coe : ENNReal.ofReal ((c_D : ℝ) *
        ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t)) +
          (1 - (2 : ℝ) ^ (-(t * (1 - s))))⁻¹ * ((2 : ℝ) ^ (s * t) * 4 ^ t)) +
      (1 + (c_D : ℝ)) * (c_D : ℝ) ^ 2 *
        ((1 - (2 : ℝ) ^ (-(s * t)))⁻¹ * (2 : ℝ) ^ (2 * (s * t)))) = (C_rhs : ℝ≥0∞) := by
      dsimp [C_rhs]; rw [ENNReal.ofReal]
    rw [hCrhs_coe] at hrhs_up
    have hcomb : ENNReal.ofReal (R₀ ^ (-(s * t))) * μ B₀ ≤
        ((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(s * t))) *
          μ (E_r ∩ B₀) :=
      (hlhs_low.trans (mul_le_mul_right (hhardy_inst.trans (mul_le_mul_right hrhs_up _))
        _)).trans_eq (by simp only [ENNReal.coe_mul]; ring)
    have hmul_r := mul_le_mul_right hcomb (ENNReal.ofReal (r ^ (s * t)))
    have hlhs_id : ENNReal.ofReal (r ^ (s * t)) * (ENNReal.ofReal (R₀ ^ (-(s * t))) * μ B₀) =
        ENNReal.ofReal (r / R₀) ^ (s * t) * μ B₀ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), Real.rpow_neg hR₀.le,
        ← Real.inv_rpow hR₀.le, ← Real.mul_rpow hr.le (inv_nonneg.mpr hR₀.le), ← div_eq_mul_inv,
        ENNReal.ofReal_rpow_of_pos (div_pos hr hR₀)]
    have hrhs_id : ENNReal.ofReal (r ^ (s * t)) *
        (((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(s * t))) *
          μ (E_r ∩ B₀)) =
        ((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞) * μ (E_r ∩ B₀) := by
      have h1 : ENNReal.ofReal (r ^ (s * t)) * ENNReal.ofReal (r ^ (-(s * t))) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, add_neg_cancel,
          Real.rpow_zero, ENNReal.ofReal_one]
      calc ENNReal.ofReal (r ^ (s * t)) *
            (((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(s * t))) *
              μ (E_r ∩ B₀))
        _ = ((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞) *
              (ENNReal.ofReal (r ^ (s * t)) * ENNReal.ofReal (r ^ (-(s * t)))) *
              μ (E_r ∩ B₀) := by ring
        _ = ((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞) * μ (E_r ∩ B₀) := by rw [h1, mul_one]
    rw [hlhs_id, hrhs_id] at hmul_r
    have hc_le2 : (c : ℝ≥0∞) ≤ ((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.coe_inv (by positivity)]; exact ENNReal.coe_le_coe.mpr (min_le_right _ _)
    calc (c : ℝ≥0∞) * ENNReal.ofReal (r / R₀) ^ (s * t) * μ B₀
      _ = (c : ℝ≥0∞) * (ENNReal.ofReal (r / R₀) ^ (s * t) * μ B₀) := by ring
      _ ≤ ((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞)⁻¹ *
            (((2 * C_lam * C * C_rhs : ℝ≥0) : ℝ≥0∞) * μ (E_r ∩ B₀)) := by gcongr
      _ = μ (E_r ∩ B₀) := by
        rw [← mul_assoc, ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_mul,
          inv_mul_cancel₀ (by positivity), ENNReal.coe_one, one_mul]

/-- Direct metric-space specialization of `upperAssouadCodim_le_of_local_fractionalHardy` for
nontrivial closed sets (`E.Nontrivial`, so `0 < Metric.ediam E` and the localized fractional Hardy
inequality is required only for `ENNReal.ofReal r < Metric.ediam E`). -/
theorem upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ)
    {s t lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht1 : 1 < t) (hlam : 1 ≤ lam)
    {C : ℝ≥0} (hC : 0 < C) {E : Set X} (hE_nt : E.Nontrivial) (hE : IsClosed E)
    (hHardy : ∀ (u : X → ℝ), Continuous u → (∃ M : ℝ, ∀ x, |u x| ≤ M) → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
        ∫⁻ x in Metric.ball w r \ E,
            ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (lam * r),
            fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * r)) u x ^ t ∂μ) :
    upperAssouadCodim μ E ≤ ENNReal.ofReal (s * t) := by
  have hdiam_pos : 0 < Metric.ediam E := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hE_nt
    exact (pos_iff_ne_zero.mpr (mt edist_eq_zero.mp hxy)).trans_le
      (Metric.edist_le_ediam_of_mem hx hy)
  exact upperAssouadCodim_le_of_local_fractionalHardy hD hs0 hs1 ht1 hlam hC hE_nt.nonempty hE
    fun u hu hM huE w hw {r} hr hdiam ↦
      hHardy u hu hM huE w hw hr
        (hdiam.elim id fun hsub ↦ (lt_irrefl (0 : ℝ≥0∞) (hsub.ediam_eq ▸ hdiam_pos)).elim)

/-- Typeclass form of `upperAssouadCodim_le_of_local_fractionalHardy` for
`[IsOpenBallDoubling μ]`. -/
theorem IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsOpenBallDoubling μ]
    {s t lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht1 : 1 < t) (hlam : 1 ≤ lam)
    {C : ℝ≥0} (hC : 0 < C) {E : Set X} (hE_ne : E.Nonempty) (hE : IsClosed E)
    (hHardy : ∀ (u : X → ℝ), Continuous u → (∃ M : ℝ, ∀ x, |u x| ≤ M) → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → (ENNReal.ofReal r < Metric.ediam E ∨ E.Subsingleton) →
        ∫⁻ x in Metric.ball w r \ E,
            ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (lam * r),
            fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * r)) u x ^ t ∂μ) :
    upperAssouadCodim μ E ≤ ENNReal.ofReal (s * t) :=
  Papers.arxiv_2108_07209.upperAssouadCodim_le_of_local_fractionalHardy
    (hD := isOpenBallDoublingWith_openBallDoublingConstant μ)
    hs0 hs1 ht1 hlam hC hE_ne hE hHardy

/-- Typeclass form of `upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial` for
`[IsOpenBallDoubling μ]`. -/
theorem IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsOpenBallDoubling μ]
    {s t lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht1 : 1 < t) (hlam : 1 ≤ lam)
    {C : ℝ≥0} (hC : 0 < C) {E : Set X} (hE_nt : E.Nontrivial) (hE : IsClosed E)
    (hHardy : ∀ (u : X → ℝ), Continuous u → (∃ M : ℝ, ∀ x, |u x| ≤ M) → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
        ∫⁻ x in Metric.ball w r \ E,
            ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (lam * r),
            fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * r)) u x ^ t ∂μ) :
    upperAssouadCodim μ E ≤ ENNReal.ofReal (s * t) :=
  Papers.arxiv_2108_07209.upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial
    (hD := isOpenBallDoublingWith_openBallDoublingConstant μ) hs0 hs1 ht1 hlam hC hE_nt hE hHardy

end ConverseTheorem

/-! ### 6. Singleton Counterexample to Literal Theorem 5.3 and Concrete Non-Vacuity Witness -/

section SingletonErratumAndWitness

/-- Counterexample to the literal singleton-unguarded statement of Theorem 5.3
(`\label{t.converse}`, `main.tex:1710–1723`) on `(ℝ, volume)`: taking `E = {0}`, `s = 1 / 4`,
`t = 2`, `lam = 1`, and `C = 1`, `E` is nonempty and closed and `Metric.ediam E = 0`, so the
localized Hardy inequality holds vacuously for all `0 < r < diam(E)`, whereas Definition 4.4
(`\label{def.ucodima}`, `main.tex:1322–1323`) removes `R < diam(E)` for singletons and gives
`upperAssouadCodim volume {0} = 1 > 1 / 2 = s * t`. -/
theorem not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_real :
    ¬ (∀ (s t lam : ℝ), 0 < s → s < 1 → 1 < t → 1 ≤ lam →
      ∀ (C : ℝ≥0), 0 < C → ∀ (E : Set ℝ), E.Nonempty → IsClosed E →
        (∀ (u : ℝ → ℝ), Continuous u → (∃ M : ℝ, ∀ x, |u x| ≤ M) → (∀ x ∈ E, u x = 0) →
          ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
            ∫⁻ x in Metric.ball w r \ E,
                ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂volume ≤
              (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (lam * r),
                fractionalSlobodeckijGrad (volume : Measure ℝ) s t
                  (Metric.ball w (lam * r)) u x ^ t ∂volume) →
        upperAssouadCodim (volume : Measure ℝ) E ≤ ENNReal.ofReal (s * t)) := by
  intro h
  have hle := h (1 / 4) 2 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
    1 zero_lt_one ({0} : Set ℝ) (singleton_nonempty 0) isClosed_singleton
    fun _ _ _ _ _ _ {_} _ hrdiam ↦ by simp at hrdiam
  rw [upperAssouadCodim_volume_singleton_zero_real,
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  norm_num at hreal

/-- Counterexample to the literal singleton-unguarded statement of Theorem 5.3
(`\label{t.converse}`, `main.tex:1710–1723`) on `(EuclideanSpace ℝ (Fin n), volume)` for every
dimension `n ≥ 1`: for `E = {0}`, `s = 1 / 4`, `t = 2`, `lam = 1`, and `C = 1`, the localized Hardy
hypothesis over `0 < r < diam(E) = 0` holds vacuously while
`upperAssouadCodim volume {0} = n > 1 / 2 = s * t`. -/
theorem not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_euclideanSpace
    (n : ℕ) [NeZero n] :
    ¬ (∀ (s t lam : ℝ), 0 < s → s < 1 → 1 < t → 1 ≤ lam →
      ∀ (C : ℝ≥0), 0 < C → ∀ (E : Set (EuclideanSpace ℝ (Fin n))), E.Nonempty → IsClosed E →
        (∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u →
          (∃ M : ℝ, ∀ x, |u x| ≤ M) → (∀ x ∈ E, u x = 0) →
          ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
            ∫⁻ x in Metric.ball w r \ E,
                ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂volume ≤
              (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (lam * r),
                fractionalSlobodeckijGrad (volume : Measure (EuclideanSpace ℝ (Fin n))) s t
                  (Metric.ball w (lam * r)) u x ^ t ∂volume) →
        upperAssouadCodim (volume : Measure (EuclideanSpace ℝ (Fin n))) E ≤
          ENNReal.ofReal (s * t)) := by
  intro h
  have hle := h (1 / 4) 2 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
    1 zero_lt_one ({0} : Set (EuclideanSpace ℝ (Fin n))) (singleton_nonempty 0) isClosed_singleton
    fun _ _ _ _ _ _ {_} _ hrdiam ↦ by simp at hrdiam
  rw [upperAssouadCodim_volume_singleton_euclideanSpace, ← ENNReal.ofReal_natCast] at hle
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  linarith

/-- Concrete non-vacuity witness for `upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial`
on `(ℝ, volume)`: the nontrivial closed two-point set `E = {0, 1}` has `Metric.ediam E = 1`,
supports the localized fractional `(3 / 4, 2)`-Hardy inequality for `0 < r < ediam E` with
dilation `lam = 3`, and satisfies the converse codimension bound
`upperAssouadCodim volume {0, 1} ≤ ENNReal.ofReal ((3 / 4) * 2)`. -/
theorem exists_local_fractionalHardy_pair_zero_one_real_and_codim_le :
    let E : Set ℝ := {0, 1}
    E.Nontrivial ∧ Metric.ediam E = 1 ∧
      ∃ C : ℝ≥0, 0 < C ∧
        (∀ (u : ℝ → ℝ), Continuous u → (∃ M : ℝ, ∀ x, |u x| ≤ M) → (∀ x ∈ E, u x = 0) →
          ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
            ∫⁻ x in Metric.ball w r \ E,
                ‖u x‖ₑ ^ 2 / ENNReal.ofReal (Metric.infDist x E ^ ((3 / 4 : ℝ) * 2)) ∂volume ≤
              (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (3 * r),
                fractionalSlobodeckijGrad (volume : Measure ℝ) (3 / 4) 2
                  (Metric.ball w (3 * r)) u x ^ 2 ∂volume) ∧
        upperAssouadCodim (volume : Measure ℝ) E ≤ ENNReal.ofReal ((3 / 4 : ℝ) * 2) := by
  have hnt : ({0, 1} : Set ℝ).Nontrivial := ⟨0, by simp, 1, by simp, zero_ne_one⟩
  obtain ⟨C, hC, hhardy0⟩ := exists_integrated_fractionalHardy_pair_zero_one_real
    (s := 3 / 4) (t := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hhardy : ∀ (u : ℝ → ℝ), Continuous u → (∃ M : ℝ, ∀ x, |u x| ≤ M) →
      (∀ x ∈ ({0, 1} : Set ℝ), u x = 0) → ∀ w ∈ ({0, 1} : Set ℝ),
      ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam ({0, 1} : Set ℝ) →
        ∫⁻ x in Metric.ball w r \ ({0, 1} : Set ℝ),
            ‖u x‖ₑ ^ (2 : ℝ) /
              ENNReal.ofReal (Metric.infDist x ({0, 1} : Set ℝ) ^ ((3 / 4 : ℝ) * 2)) ∂volume ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (3 * r),
            fractionalSlobodeckijGrad (volume : Measure ℝ) (3 / 4) 2
              (Metric.ball w (3 * r)) u x ^ (2 : ℝ) ∂volume := by
    intro u hu _ huE w hw r hr hrdiam
    rw [ediam_pair_zero_one_real, ← ENNReal.ofReal_one] at hrdiam
    exact hhardy0 u hu (huE 0 (by simp)) (huE 1 (by simp)) w hw hr
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hrdiam)
  have hcodim := upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial
    isOpenBallDoublingWith_two_volume_real (s := 3 / 4) (t := 2) (lam := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC hnt isClosed_pair_zero_one_real
    hhardy
  refine ⟨hnt, ediam_pair_zero_one_real, C, hC, ?_, hcodim⟩
  simpa [ENNReal.rpow_two] using hhardy

end SingletonErratumAndWitness

end Papers.arxiv_2108_07209
