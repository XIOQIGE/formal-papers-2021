module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03040.IsolationCampbell

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Probability Generating Functionals of Street Intersection Counts

Probability generating functionals `P(u_0, u_1, ...)` and finite-level truncations
`P_V(u_0, ..., u_{V - 1})`, together with the sharp repaired lower bounds (`Section 3.1`,
lines 575–608, `Lemma 1`, `Lemma 2` `\label{lem1}`, and `Lemma 3` `\label{lem2}` of
`arXiv:2102.03040v1`):

1. **Generating functionals of street intersection counts**: full generating functional
   `pgfIntersections n u` and finite-level truncation `pgfIntersectionsTrunc n V u`, agreement
   `pgfIntersectionsTrunc n V u = pgfIntersections n (fun i ↦ if i < V then u i else 1)`, and
   representation of the street isolation integral via `pgfIntersections` at
   `u V = exp(-intersectionMean ρ p' H V)`.
2. **Sharp repaired generating-functional lower bounds**:
   - `pgfIntersectionsTrunc_ge_one_sub` and `pgfIntersectionsTrunc_ge_one_sub_two_pow_succ`:
     void-interval measure lower bound `1 - 2 * (2 ^ V - 1) / √n` (and `1 - 2 ^ (V + 1) / √n`).
   - `pgfIntersections_ge_tprod_mul_pgfIntersectionsTrunc`: dyadic threshold factorization bound
     `(∏' m, u (m + V_n) ^ (2 ^ (m + 2))) * pgfIntersectionsTrunc n V_n u ≤ pgfIntersections n u`.
   - `pgfIntersectionsTrunc_ge_sq_mul`, `pgfIntersectionsTrunc_ge_mul_of_lt`, and iterated
     `pgfIntersectionsTrunc_ge_prod_sq_mul`: single-step and multi-step peeling below `V_n`.

## Main declarations

- `Papers.«arxiv-2102.03040».pgfIntersections`,
  `Papers.«arxiv-2102.03040».pgfIntersectionsTrunc`,
  `Papers.«arxiv-2102.03040».pgfIntersectionsTrunc_eq_pgfIntersections`,
  `Papers.«arxiv-2102.03040».streetIsolationIntegral_eq_pgfIntersections`.
- `Papers.«arxiv-2102.03040».pgfIntersectionsTrunc_ge_one_sub`,
  `Papers.«arxiv-2102.03040».pgfIntersectionsTrunc_ge_one_sub_two_pow_succ`,
  `Papers.«arxiv-2102.03040».pgfIntersections_ge_tprod_mul_pgfIntersectionsTrunc`,
  `Papers.«arxiv-2102.03040».pgfIntersectionsTrunc_ge_sq_mul`,
  `Papers.«arxiv-2102.03040».pgfIntersectionsTrunc_ge_mul_of_lt`,
  `Papers.«arxiv-2102.03040».pgfIntersectionsTrunc_ge_prod_sq_mul`.

## Source correspondence

- `Section 3.1` (`lines 577–579, 607`): `pgfIntersections`, `pgfIntersectionsTrunc`,
  `pgfIntersectionsTrunc_eq_pgfIntersections`, `streetIsolationProb_eq_tprod_exp`,
  `streetIsolationIntegral_eq_pgfIntersections`.
- `Section 3.1` (`lines 580–585`, `Lemma 1`): `pgfIntersectionsTrunc_ge_one_sub`,
  `pgfIntersectionsTrunc_ge_one_sub_two_pow_succ`.
- `Section 3.1` (`lines 586–594`, `Lemma 2` `\label{lem1}`):
  `pgfIntersections_ge_tprod_mul_pgfIntersectionsTrunc`.
- `Section 3.1` (`lines 595–602, 618`, `Lemma 3` `\label{lem2}`):
  `pgfIntersectionsTrunc_ge_sq_mul`, `pgfIntersectionsTrunc_ge_mul_of_lt`,
  `pgfIntersectionsTrunc_ge_prod_sq_mul`.

## Formalization notes

- In `Section 3.1` (`lines 580–602`), `Lemma 1`, `Lemma 2` (`\label{lem1}`), and `Lemma 3`
  (`\label{lem2}`) omit a factor of `2` from the two-sided coverage interval `(x - R_n, x + R_n)`:
  for `i < V` there are `∑_{i < V} 2^i = 2^V - 1` intersections each excluding an interval of
  length `2 / √n` (giving `1 - 2 (2^V - 1) / √n ≥ 1 - 2^(V + 1) / √n`), for `V ≥ V_n` one has
  `N_V(x) ≤ 2^(V - V_n + 2)`, and at `V = V_n` the count `N_{V_n - 1}(x)` can reach `2` while
  `N_{V - 1}(x) ≤ 1` holds whenever `V < V_n`. Sharp repaired bounds are proved here; explicit
  counterexamples are in `Papers.«arxiv-2102.03040».Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Probability generating functionals of street intersection counts -/

/-- Probability generating functional `∫ x in Icc 0 1, ∏' V : ℕ, u V ^ N_V(x, R_n)` of the
perpendicular street intersection counts along a unit street segment. -/
noncomputable def pgfIntersections (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, ∏' V : ℕ, u V ^ coveredIntersectionsCount V x (radioRange n)

/-- Function-level unfolding equation for `pgfIntersections`. -/
theorem pgfIntersections_def :
    pgfIntersections = fun (n : ℕ) (u : ℕ → ℝ) ↦
      ∫ x in Icc (0 : ℝ) 1, ∏' V : ℕ, u V ^ coveredIntersectionsCount V x (radioRange n) := rfl

/-- Pointwise evaluation of `pgfIntersections`. -/
@[simp, grind =]
theorem pgfIntersections_apply (n : ℕ) (u : ℕ → ℝ) :
    pgfIntersections n u =
      ∫ x in Icc (0 : ℝ) 1, ∏' V : ℕ, u V ^ coveredIntersectionsCount V x (radioRange n) := rfl

/-- Level-`V` truncated probability generating functional
`∫ x in Icc 0 1, ∏ i ∈ Finset.range V, u i ^ N_i(x, R_n)` along a unit street segment. -/
noncomputable def pgfIntersectionsTrunc (n V : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, ∏ i ∈ Finset.range V, u i ^ coveredIntersectionsCount i x (radioRange n)

/-- Function-level unfolding equation for `pgfIntersectionsTrunc`. -/
theorem pgfIntersectionsTrunc_def :
    pgfIntersectionsTrunc = fun (n V : ℕ) (u : ℕ → ℝ) ↦
      ∫ x in Icc (0 : ℝ) 1,
        ∏ i ∈ Finset.range V, u i ^ coveredIntersectionsCount i x (radioRange n) := rfl

/-- Pointwise evaluation of `pgfIntersectionsTrunc`. -/
@[simp, grind =]
theorem pgfIntersectionsTrunc_apply (n V : ℕ) (u : ℕ → ℝ) :
    pgfIntersectionsTrunc n V u =
      ∫ x in Icc (0 : ℝ) 1,
        ∏ i ∈ Finset.range V, u i ^ coveredIntersectionsCount i x (radioRange n) := rfl

/-- At truncation level `0`, `pgfIntersectionsTrunc n 0 u = 1`. -/
theorem pgfIntersectionsTrunc_zero (n : ℕ) (u : ℕ → ℝ) :
    pgfIntersectionsTrunc n 0 u = 1 := by
  simp [pgfIntersectionsTrunc_apply]

/-- Truncated generating functional `pgfIntersectionsTrunc n V u` equals `pgfIntersections`
evaluated on `(u_0, ..., u_{V - 1}, 1, 1, ...)`. -/
theorem pgfIntersectionsTrunc_eq_pgfIntersections (n V : ℕ) (u : ℕ → ℝ) :
    pgfIntersectionsTrunc n V u = pgfIntersections n (fun i ↦ if i < V then u i else 1) := by
  rw [pgfIntersectionsTrunc_apply, pgfIntersections_apply]
  congr 1 with x
  symm
  rw [tprod_eq_prod (s := Finset.range V)]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp only [Finset.mem_range.mp hi, ↓reduceIte]
  · intro i hi
    have hnlt : ¬ i < V := fun h ↦ hi (Finset.mem_range.mpr h)
    simp only [hnlt, ↓reduceIte, one_pow]

/-- Pointwise infinite-product representation of `streetIsolationProb ρ p' H x R` for `0 ≤ ρ`
and `0 ≤ p' ≤ 1`. -/
theorem streetIsolationProb_eq_tprod_exp {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (H : ℕ) (x R : ℝ) :
    streetIsolationProb ρ p' H x R =
      ∏' V : ℕ, Real.exp (-intersectionMean ρ p' H V) ^ coveredIntersectionsCount V x R := by
  have hprod := (summable_coveredIntersectionsCount_mul_intersectionMean
    hρ hp'0 hp'1 H x R).hasSum.neg.rexp
  have hfun : (Real.exp ∘ fun V : ℕ ↦
      -((coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V)) =
      fun V : ℕ ↦ Real.exp (-intersectionMean ρ p' H V) ^ coveredIntersectionsCount V x R := by
    ext V
    simp only [comp_apply]
    rw [show -((coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V) =
      (coveredIntersectionsCount V x R : ℝ) * (-intersectionMean ρ p' H V) by ring,
      Real.exp_nat_mul]
  rw [hfun, ← streetIsolationProb_apply] at hprod
  exact hprod.tprod_eq.symm

/-- Street isolation integral along `[0, 1]` equals `pgfIntersections n` evaluated at the sequence
`V ↦ exp(-intersectionMean ρ p' H V)`. -/
theorem streetIsolationIntegral_eq_pgfIntersections (n : ℕ) {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (H : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x (radioRange n) =
      pgfIntersections n (fun V ↦ Real.exp (-intersectionMean ρ p' H V)) := by
  rw [pgfIntersections_apply]
  congr 1 with x
  exact streetIsolationProb_eq_tprod_exp hρ hp'0 hp'1 H x (radioRange n)

/-! ### 2. Measurability, integrability, and void-measure lower bound -/

private lemma coveredIntersectionsCount_eq_card (V : ℕ) (x R : ℝ) :
    coveredIntersectionsCount V x R =
      (Finset.univ.filter fun i : Fin (2 ^ V) ↦ |dyadicCoord V i - x| < R).card :=
  congr_fun (congr_fun (congr_fun coveredIntersectionsCount_def V) x) R

private lemma measurable_coveredIntersectionsCount_nat (V : ℕ) (R : ℝ) :
    Measurable fun x : ℝ ↦ coveredIntersectionsCount V x R := by
  classical
  intro s _
  have heq : (fun x : ℝ ↦ coveredIntersectionsCount V x R) ⁻¹' s =
      ⋃ k : ℕ,
        if k ∈ s then {x : ℝ | (coveredIntersectionsCount V x R : ℝ) = (k : ℝ)} else ∅ := by
    ext x
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ ?_
  by_cases hk : k ∈ s
  · rw [ite_eq_left hk]
    exact measurableSet_eq_fun (measurable_coveredIntersectionsCount V R) measurable_const
  · rw [ite_eq_right hk]
    exact MeasurableSet.empty

private lemma measurable_prod_coveredIntersectionsCount (V : ℕ) (u : ℕ → ℝ) (R : ℝ) :
    Measurable fun x : ℝ ↦ ∏ i ∈ Finset.range V, u i ^ coveredIntersectionsCount i x R :=
  Finset.measurable_prod (Finset.range V) fun i _ ↦
    (Measurable.of_discrete (f := fun m : ℕ ↦ u i ^ m)).comp
      (measurable_coveredIntersectionsCount_nat i R)

private lemma integrableOn_prod_coveredIntersectionsCount (V : ℕ) (u : ℕ → ℝ) (R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ∏ i ∈ Finset.range V, u i ^ coveredIntersectionsCount i x R)
      (Icc (0 : ℝ) 1) volume := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Icc])
    (measurable_prod_coveredIntersectionsCount V u R).aestronglyMeasurable
    (∏ i ∈ Finset.range V, (max |u i| 1) ^ (2 ^ i)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  gcongr with i
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) (coveredIntersectionsCount_le_two_pow i x R))

private lemma sum_two_pow_range (V : ℕ) : (∑ i ∈ Finset.range V, 2 ^ i) = 2 ^ V - 1 := by
  induction V with
  | zero => simp
  | succ V ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ V := Nat.one_le_pow V 2 (by norm_num)
    omega

private lemma volume_Icc_diff_biUnion_Ioo_ge {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) {R : ℝ} (hR : 0 < R) :
    1 - (S.card : ℝ) * (2 * R) ≤
      ((volume : Measure ℝ) (Icc (0 : ℝ) 1 \ ⋃ p ∈ S, Ioo (c p - R) (c p + R))).toReal := by
  let U : Set ℝ := ⋃ p ∈ S, Ioo (c p - R) (c p + R)
  have hvol_U : volume U ≤ ENNReal.ofReal ((S.card : ℝ) * (2 * R)) := by
    calc volume U ≤ ∑ p ∈ S, volume (Ioo (c p - R) (c p + R)) := measure_biUnion_finset_le S _
      _ = ∑ _p ∈ S, ENNReal.ofReal (2 * R) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [Real.volume_Ioo]; congr 1; ring
      _ = ENNReal.ofReal ((S.card : ℝ) * (2 * R)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hvol_Icc : (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hfinU : volume U ≠ ∞ := (hvol_U.trans_lt ENNReal.ofReal_lt_top).ne
  have hfinDiff : (volume : Measure ℝ) (Icc (0 : ℝ) 1 \ U) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt (by rw [hvol_Icc]; exact ENNReal.one_lt_top)).ne
  have hU_le : (volume U).toReal ≤ (S.card : ℝ) * (2 * R) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_U
  rcases le_total (volume U) ((volume : Measure ℝ) (Icc (0 : ℝ) 1)) with hle | hge
  · have hdiff_le : ((volume : Measure ℝ) (Icc (0 : ℝ) 1)).toReal - (volume U).toReal ≤
        ((volume : Measure ℝ) (Icc (0 : ℝ) 1 \ U)).toReal := by
      rw [← ENNReal.toReal_sub_of_le hle (by rw [hvol_Icc]; exact ENNReal.one_lt_top.ne)]
      exact ENNReal.toReal_mono hfinDiff le_measure_sdiff
    rw [hvol_Icc, ENNReal.toReal_one] at hdiff_le
    linarith
  · have h1_le : (1 : ℝ) ≤ (volume U).toReal := by
      rw [← ENNReal.toReal_one, ← hvol_Icc]
      exact ENNReal.toReal_mono hfinU hge
    linarith [ENNReal.toReal_nonneg (a := (volume : Measure ℝ) (Icc (0 : ℝ) 1 \ U))]

/-- Sharp void-interval lower bound on `pgfIntersectionsTrunc`: for `1 ≤ n`, `V : ℕ`, and
nonnegative `u i` (`i < V`), deleting the `2 ^ V - 1` open balls of radius `1 / √n` around all
intersections of levels `< V` leaves measure at least `1 - 2 * (2 ^ V - 1) / √n` on which every
count `N_i(x, R_n)` vanishes. -/
theorem pgfIntersectionsTrunc_ge_one_sub {n : ℕ} (hn : 1 ≤ n) (V : ℕ) {u : ℕ → ℝ}
    (hu : ∀ i < V, 0 ≤ u i) :
    1 - (2 * (2 ^ V - 1 : ℕ) : ℝ) / Real.sqrt n ≤ pgfIntersectionsTrunc n V u := by
  classical
  let ι := Σ i : Fin V, Fin (2 ^ (i : ℕ))
  let U : Set ℝ := ⋃ p ∈ (Finset.univ : Finset ι),
    Ioo (dyadicCoord (p.1 : ℕ) p.2 - radioRange n) (dyadicCoord (p.1 : ℕ) p.2 + radioRange n)
  let G : Set ℝ := Icc (0 : ℝ) 1 \ U
  have hGm : MeasurableSet G :=
    measurableSet_Icc.diff (Finset.measurableSet_biUnion Finset.univ fun _ _ ↦ measurableSet_Ioo)
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, G.indicator (fun _ ↦ (1 : ℝ)) x ≤
      ∏ i ∈ Finset.range V, u i ^ coveredIntersectionsCount i x (radioRange n) := by
    intro x _
    by_cases hxG : x ∈ G
    · rw [Set.indicator_of_mem hxG, Finset.prod_eq_one fun i hi ↦ ?_]
      have hiV : i < V := Finset.mem_range.mp hi
      have hcnt0 : coveredIntersectionsCount i x (radioRange n) = 0 := by
        rw [coveredIntersectionsCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hdist
        rw [abs_sub_lt_iff] at hdist
        exact hxG.2 (mem_biUnion (Finset.mem_univ (⟨⟨i, hiV⟩, k⟩ : ι))
          ⟨by linarith [hdist.1], by linarith [hdist.2]⟩)
      rw [hcnt0, pow_zero]
    · rw [Set.indicator_of_notMem hxG]
      exact Finset.prod_nonneg fun i hi ↦ pow_nonneg (hu i (Finset.mem_range.mp hi)) _
  have hmono := setIntegral_mono_on
    ((integrableOn_const (by simp [Real.volume_Icc])).indicator hGm)
    (integrableOn_prod_coveredIntersectionsCount V u (radioRange n)) measurableSet_Icc hpt
  rw [setIntegral_indicator hGm, inter_eq_right.mpr sdiff_subset,
    show ∫ _x in G, (1 : ℝ) = ((volume : Measure ℝ) G).toReal by simp [Measure.real_def],
    ← pgfIntersectionsTrunc_apply] at hmono
  have hvol := volume_Icc_diff_biUnion_Ioo_ge (Finset.univ : Finset ι)
    (fun p : ι ↦ dyadicCoord (p.1 : ℕ) p.2) (radioRange_pos hn)
  have hcard : (Finset.univ : Finset ι).card = 2 ^ V - 1 := by
    rw [Finset.card_univ, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) V, sum_two_pow_range]
  rw [hcard, radioRange_apply, show ((2 ^ V - 1 : ℕ) : ℝ) * (2 * (1 / Real.sqrt n)) =
    (2 * (2 ^ V - 1 : ℕ) : ℝ) / Real.sqrt n by ring] at hvol
  exact hvol.trans hmono

/-- Simplified void-interval lower bound `1 - 2 ^ (V + 1) / √n ≤ pgfIntersectionsTrunc n V u`
for `1 ≤ n` and nonnegative `u i` (`i < V`). -/
theorem pgfIntersectionsTrunc_ge_one_sub_two_pow_succ {n : ℕ} (hn : 1 ≤ n) (V : ℕ)
    {u : ℕ → ℝ} (hu : ∀ i < V, 0 ≤ u i) :
    1 - (2 ^ (V + 1) : ℝ) / Real.sqrt n ≤ pgfIntersectionsTrunc n V u := by
  have hbase := pgfIntersectionsTrunc_ge_one_sub hn V hu
  have hnat : 2 * (2 ^ V - 1) ≤ 2 ^ (V + 1) := by rw [pow_succ']; omega
  have hdiv : (2 * (2 ^ V - 1 : ℕ) : ℝ) / Real.sqrt n ≤ (2 ^ (V + 1) : ℝ) / Real.sqrt n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnat) (Real.sqrt_nonneg _)
  linarith

/-! ### 3. Dyadic threshold factorization and peeling bounds -/

private lemma summable_log_pow_le_two_pow {c : ℕ → ℕ} (hc : ∀ V, c V ≤ 2 ^ V) {u : ℕ → ℝ}
    (hu0 : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    (hsum : Summable (fun V : ℕ ↦ -Real.log (u V) * (2 ^ V : ℝ))) :
    Summable fun V : ℕ ↦ Real.log (u V ^ c V) := by
  have hdom : Summable fun V : ℕ ↦ -Real.log (u V) * (c V : ℝ) :=
    Summable.of_nonneg_of_le
      (fun V ↦ mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (hu0 V).le (hu1 V)))
        (Nat.cast_nonneg _))
      (fun V ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast hc V)
        (neg_nonneg.mpr (Real.log_nonpos (hu0 V).le (hu1 V)))) hsum
  exact hdom.neg.congr fun V ↦ by rw [Real.log_pow]; ring

private lemma summable_log_tail_two_pow_add_two (K : ℕ) {u : ℕ → ℝ}
    (hsum : Summable (fun V : ℕ ↦ -Real.log (u V) * (2 ^ V : ℝ))) :
    Summable fun m : ℕ ↦ Real.log (u (m + K) ^ (2 ^ (m + 2))) := by
  have hscaled : Summable fun m : ℕ ↦
      ((4 : ℝ) / (2 ^ K : ℝ)) * (-Real.log (u (m + K)) * (2 ^ (m + K) : ℝ)) :=
    ((summable_nat_add_iff K).mpr hsum).mul_left _
  refine hscaled.neg.congr fun m ↦ ?_
  rw [Real.log_pow, pow_add, pow_add]
  have h2K : (2 ^ K : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma tprod_pow_ge_tprod_mul_prod (K : ℕ) {c : ℕ → ℕ} (hc : ∀ V, c V ≤ 2 ^ V)
    (hcK : ∀ m, c (m + K) ≤ 2 ^ (m + 2)) {u : ℕ → ℝ}
    (hu0 : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    (hsum : Summable (fun V : ℕ ↦ -Real.log (u V) * (2 ^ V : ℝ))) :
    (∏' m : ℕ, u (m + K) ^ (2 ^ (m + 2))) * (∏ i ∈ Finset.range K, u i ^ c i) ≤
      ∏' V : ℕ, u V ^ c V := by
  have hf_pos : ∀ V, 0 < u V ^ c V := fun V ↦ pow_pos (hu0 V) _
  have hf_log : Summable fun V : ℕ ↦ Real.log (u V ^ c V) :=
    summable_log_pow_le_two_pow hc hu0 hu1 hsum
  have hf_tail_log : Summable fun m : ℕ ↦ Real.log (u (m + K) ^ c (m + K)) :=
    (summable_nat_add_iff (f := fun V ↦ Real.log (u V ^ c V)) K).mpr hf_log
  have hbound_log : Summable fun m : ℕ ↦ Real.log (u (m + K) ^ (2 ^ (m + 2))) :=
    summable_log_tail_two_pow_add_two K hsum
  have hsplit : (∏' V : ℕ, u V ^ c V) =
      (∏' m : ℕ, u (m + K) ^ c (m + K)) * (∏ i ∈ Finset.range K, u i ^ c i) := by
    rw [← Real.rexp_tsum_eq_tprod hf_pos hf_log, ← hf_log.sum_add_tsum_nat_add K,
      Real.exp_add, mul_comm]
    congr 1
    · exact Real.rexp_tsum_eq_tprod (fun m ↦ hf_pos (m + K)) hf_tail_log
    · rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hf_pos i)
  have htail_le : (∏' m : ℕ, u (m + K) ^ (2 ^ (m + 2))) ≤ ∏' m : ℕ, u (m + K) ^ c (m + K) := by
    rw [← Real.rexp_tsum_eq_tprod (fun m ↦ pow_pos (hu0 (m + K)) _) hbound_log,
      ← Real.rexp_tsum_eq_tprod (fun m ↦ hf_pos (m + K)) hf_tail_log, Real.exp_le_exp]
    exact hbound_log.tsum_le_tsum (fun m ↦ Real.log_le_log (pow_pos (hu0 (m + K)) _)
      (pow_le_pow_of_le_one (hu0 (m + K)).le (hu1 (m + K)) (hcK m))) hf_tail_log
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right htail_le (Finset.prod_nonneg fun i _ ↦ (hf_pos i).le)

private lemma integrableOn_tprod_coveredIntersectionsCount {u : ℕ → ℝ}
    (hu0 : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    (hsum : Summable (fun V : ℕ ↦ -Real.log (u V) * (2 ^ V : ℝ))) (R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ∏' V : ℕ, u V ^ coveredIntersectionsCount V x R)
      (Icc (0 : ℝ) 1) volume := by
  have hmeas : Measurable fun x : ℝ ↦ ∏' V : ℕ, u V ^ coveredIntersectionsCount V x R := by
    refine measurable_of_tendsto_metrizable
      (f := fun (N : ℕ) (x : ℝ) ↦ ∏ V ∈ Finset.range N, u V ^ coveredIntersectionsCount V x R)
      (fun N ↦ measurable_prod_coveredIntersectionsCount N u R)
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    exact (Real.multipliable_of_summable_log (fun V ↦ pow_pos (hu0 V) _)
      (summable_log_pow_le_two_pow (fun V ↦ coveredIntersectionsCount_le_two_pow V x R)
        hu0 hu1 hsum)).hasProd.tendsto_prod_nat
  refine IntegrableOn.of_bound (by simp [Real.volume_Icc]) hmeas.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  have hlog := summable_log_pow_le_two_pow
    (fun V ↦ coveredIntersectionsCount_le_two_pow V x R) hu0 hu1 hsum
  rw [← Real.rexp_tsum_eq_tprod (fun V ↦ pow_pos (hu0 V) _) hlog,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact tsum_nonpos fun V ↦
    Real.log_nonpos (pow_nonneg (hu0 V).le _) (pow_le_one₀ (hu0 V).le (hu1 V))

/-- Sharp dyadic-threshold factorization lower bound on `pgfIntersections`: for `1 ≤ n` and
`u : ℕ → (0, 1]` with `Summable (fun V ↦ -log(u V) * 2 ^ V)`, splitting the infinite product at
`dyadicThreshold n` and bounding `N_V(x, R_n) ≤ 2 ^ (V - V_n + 2)` yields
`(∏' m, u (m + V_n) ^ (2 ^ (m + 2))) * pgfIntersectionsTrunc n V_n u ≤ pgfIntersections n u`. -/
theorem pgfIntersections_ge_tprod_mul_pgfIntersectionsTrunc {n : ℕ} (hn : 1 ≤ n) {u : ℕ → ℝ}
    (hu0 : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    (hsum : Summable (fun V : ℕ ↦ -Real.log (u V) * (2 ^ V : ℝ))) :
    (∏' m : ℕ, u (m + dyadicThreshold n) ^ (2 ^ (m + 2))) *
        pgfIntersectionsTrunc n (dyadicThreshold n) u ≤ pgfIntersections n u := by
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
      (∏' m : ℕ, u (m + dyadicThreshold n) ^ (2 ^ (m + 2))) *
          (∏ i ∈ Finset.range (dyadicThreshold n),
            u i ^ coveredIntersectionsCount i x (radioRange n)) ≤
        ∏' V : ℕ, u V ^ coveredIntersectionsCount V x (radioRange n) := fun x _ ↦
    tprod_pow_ge_tprod_mul_prod (dyadicThreshold n)
      (fun V ↦ coveredIntersectionsCount_le_two_pow V x (radioRange n))
      (fun m ↦ by
        simpa using coveredIntersectionsCount_le_two_pow_add_two hn
          (Nat.le_add_left (dyadicThreshold n) m) x)
      hu0 hu1 hsum
  have hmono := setIntegral_mono_on
    ((integrableOn_prod_coveredIntersectionsCount (dyadicThreshold n) u (radioRange n)).const_mul _)
    (integrableOn_tprod_coveredIntersectionsCount hu0 hu1 hsum (radioRange n))
    measurableSet_Icc hpt
  rw [integral_const_mul, ← pgfIntersectionsTrunc_apply, ← pgfIntersections_apply] at hmono
  exact hmono

private lemma pgfIntersectionsTrunc_ge_pow_mul_aux {n V M : ℕ}
    (hV1 : 1 ≤ V) {u : ℕ → ℝ} (hu : ∀ i < V, 0 ≤ u i ∧ u i ≤ 1)
    (hcnt : ∀ x : ℝ, coveredIntersectionsCount (V - 1) x (radioRange n) ≤ M) :
    u (V - 1) ^ M * pgfIntersectionsTrunc n (V - 1) u ≤ pgfIntersectionsTrunc n V u := by
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
      u (V - 1) ^ M *
          (∏ i ∈ Finset.range (V - 1), u i ^ coveredIntersectionsCount i x (radioRange n)) ≤
        ∏ i ∈ Finset.range V, u i ^ coveredIntersectionsCount i x (radioRange n) := by
    intro x _
    have hV_eq : V = (V - 1) + 1 := by omega
    conv_rhs => rw [hV_eq, Finset.prod_range_succ, mul_comm]
    have huV := hu (V - 1) (by omega)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one huV.1 huV.2 (hcnt x))
      (Finset.prod_nonneg fun i hi ↦ pow_nonneg
        (hu i (by have := Finset.mem_range.mp hi; omega)).1 _)
  have hmono := setIntegral_mono_on
    ((integrableOn_prod_coveredIntersectionsCount (V - 1) u (radioRange n)).const_mul _)
    (integrableOn_prod_coveredIntersectionsCount V u (radioRange n)) measurableSet_Icc hpt
  rw [integral_const_mul, ← pgfIntersectionsTrunc_apply, ← pgfIntersectionsTrunc_apply] at hmono
  exact hmono

/-- Sharp single-step peeling lower bound for all `1 ≤ V ≤ dyadicThreshold n`: since
`N_{V - 1}(x, R_n) ≤ 2` whenever `V - 1 < dyadicThreshold n`,
`(u (V - 1)) ^ 2 * pgfIntersectionsTrunc n (V - 1) u ≤ pgfIntersectionsTrunc n V u`. -/
theorem pgfIntersectionsTrunc_ge_sq_mul {n V : ℕ} (hn : 1 ≤ n) (hV1 : 1 ≤ V)
    (hV : V ≤ dyadicThreshold n) {u : ℕ → ℝ} (hu : ∀ i < V, 0 ≤ u i ∧ u i ≤ 1) :
    (u (V - 1)) ^ 2 * pgfIntersectionsTrunc n (V - 1) u ≤ pgfIntersectionsTrunc n V u :=
  pgfIntersectionsTrunc_ge_pow_mul_aux hV1 hu fun x ↦
    coveredIntersectionsCount_le_two_of_lt hn (by omega) x

/-- Single-step linear peeling lower bound for strict inequality `V < dyadicThreshold n`: since
`(V - 1) + 1 = V < dyadicThreshold n` implies `N_{V - 1}(x, R_n) ≤ 1`,
`u (V - 1) * pgfIntersectionsTrunc n (V - 1) u ≤ pgfIntersectionsTrunc n V u`. -/
theorem pgfIntersectionsTrunc_ge_mul_of_lt {n V : ℕ} (hn : 1 ≤ n) (hV1 : 1 ≤ V)
    (hV : V < dyadicThreshold n) {u : ℕ → ℝ} (hu : ∀ i < V, 0 ≤ u i ∧ u i ≤ 1) :
    u (V - 1) * pgfIntersectionsTrunc n (V - 1) u ≤ pgfIntersectionsTrunc n V u := by
  simpa only [pow_one] using pgfIntersectionsTrunc_ge_pow_mul_aux (M := 1) hV1 hu fun x ↦
    coveredIntersectionsCount_le_one_of_add_one_lt hn (by omega) x

/-- Iterated `k`-step peeling lower bound below `dyadicThreshold n`: for `1 ≤ n`, `k ≤ V`, and
`V ≤ dyadicThreshold n` with `0 ≤ u i ≤ 1` for `i < V`,
`(∏ j ∈ Finset.range k, (u (V - 1 - j)) ^ 2) * pgfIntersectionsTrunc n (V - k) u`
is at most `pgfIntersectionsTrunc n V u`. -/
theorem pgfIntersectionsTrunc_ge_prod_sq_mul {n V k : ℕ} (hn : 1 ≤ n) (hk : k ≤ V)
    (hV : V ≤ dyadicThreshold n) {u : ℕ → ℝ} (hu : ∀ i < V, 0 ≤ u i ∧ u i ≤ 1) :
    (∏ j ∈ Finset.range k, (u (V - 1 - j)) ^ 2) * pgfIntersectionsTrunc n (V - k) u ≤
      pgfIntersectionsTrunc n V u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := pgfIntersectionsTrunc_ge_sq_mul hn (by omega : 1 ≤ V - k)
      ((Nat.sub_le V k).trans hV) (fun i hi ↦ hu i (lt_of_lt_of_le hi (Nat.sub_le V k)))
    rw [Finset.prod_range_succ, mul_assoc, show V - (k + 1) = V - k - 1 by omega,
      ← show V - k - 1 = V - 1 - k by omega]
    exact (mul_le_mul_of_nonneg_left hstep
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)).trans (ih (Nat.le_of_succ_le hk))

end Papers.arxiv_2102_03040
