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

public import Papers.arxiv_2102_03040.MellinAsymptotics
public import Papers.arxiv_2102_03040.SupercriticalRegime
public import Papers.arxiv_2102_03040.IntersectionPgf
public import Papers.arxiv_2102_03040.TwoLegVoidBounds
public import Papers.arxiv_2102_03040.CanyonDroneChains

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Formal Counterexamples to Printed Statements in `arXiv:2102.03040v1`

Explicit counterexamples showing printed claims repaired in companion modules fail literally under
all standing/local hypotheses: intermediate scaling in the Theorem 3.1 proof (`Section 3.1`),
Lemmas 1–3 (`Section 3.1`), Eq. `(\ref{bound1})` & Appendix, Lemma 5 (`Section 3.2`, `R > 1` and
`R ≤ 1`), and Theorem 3.3 (`Section 3.2`).

## Main declarations

- `Papers.«arxiv-2102.03040».counterexample_theorem31_intermediate_step`,
  `Papers.«arxiv-2102.03040».counterexample_lemma1_voidMeasure`,
  `Papers.«arxiv-2102.03040».counterexample_lemma2_tailExponent`,
  `Papers.«arxiv-2102.03040».counterexample_lemma3_boundaryPeeling`,
  `Papers.«arxiv-2102.03040».periodicMellinProfile_31_15_log_four_lt_zero`,
  `Papers.«arxiv-2102.03040».counterexample_appendix_no_limit`,
  `Papers.«arxiv-2102.03040».counterexample_appendix_not_tendsto_printed_constant`,
  `Papers.«arxiv-2102.03040».counterexample_lemma5_large_radius`,
  `Papers.«arxiv-2102.03040».counterexample_lemma5_small_radius_near_one`,
  `Papers.«arxiv-2102.03040».counterexample_theorem33_exact_equality`.

## Source correspondence

- `Section 3.1` (`line 556`): `counterexample_theorem31_intermediate_step`.
- `Section 3.1` (`lines 566`, `580–602`, `Appendix` `lines 1186–1190`):
  `counterexample_lemma1_voidMeasure`, `counterexample_lemma2_tailExponent`,
  `counterexample_lemma3_boundaryPeeling`, `periodicMellinProfile_31_15_log_four_lt_zero`,
  `counterexample_appendix_no_limit`, `counterexample_appendix_not_tendsto_printed_constant`.
- `Section 3.2` (`lines 630`, `650–681`): `counterexample_lemma5_large_radius`,
  `counterexample_lemma5_small_radius_near_one`, `counterexample_theorem33_exact_equality`.

## Formalization notes

- Every declaration here formalizes a concrete counterexample to a printed intermediate step,
  constant, or equality in `arXiv:2102.03040v1`; see `README.md ## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2102_03040

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 0. Dyadic threshold scaling counterexample (`Section 3.1`, intermediate step) -/

section Theorem31Counterexample

/-- Concrete failure of the inequalities `(dyadicThreshold n : ℝ) ≥ Real.log n / Real.log 2` and
`streetIsolationUpperBound n (n ^ θ) p' H ≤`
`Real.exp (-n ^ (θ - d_r / 4) * p' * ((1 - p') / 2) ^ H)`:
at `n = 4`, `(dyadicThreshold 4 : ℝ) < Real.log 4 / Real.log 2`, and at `n = 3`, `θ = 2 > d_r / 4`,
`p' = 1 / 2`, `H = 0`, `Real.exp (-3 ^ (2 - d_r / 4) * (1 / 2) * ((1 - 1 / 2) / 2) ^ 0)` is
strictly smaller than `streetIsolationUpperBound 3 ((3 : ℝ) ^ (2 : ℝ)) (1 / 2) 0`. -/
theorem counterexample_theorem31_intermediate_step :
    (dyadicThreshold 4 : ℝ) < Real.log 4 / Real.log 2 ∧
      (1 ≤ (3 : ℕ) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
        gnbFractalDim (1 / 2) / 4 < (2 : ℝ) ∧
        Real.exp (-((3 : ℝ) ^ ((2 : ℝ) - gnbFractalDim (1 / 2) / 4)) * (1 / 2) *
          ((1 - 1 / 2 : ℝ) / 2) ^ 0) <
          streetIsolationUpperBound 3 ((3 : ℝ) ^ (2 : ℝ)) (1 / 2) 0) := by
  have hV4 : dyadicThreshold 4 = 1 := by
    have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      norm_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [dyadicThreshold_def]; dsimp only; rw [hsqrt4, Nat.ceil_ofNat]; decide
  have hlog4 : Real.log 4 / Real.log 2 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  have hV3 : dyadicThreshold 3 = 1 := by
    have hceil3 : Nat.ceil (Real.sqrt ((3 : ℕ) : ℝ)) = 2 := by
      norm_cast; exact (Nat.ceil_eq_iff (by norm_num)).mpr
        ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)).le⟩
    rw [dyadicThreshold_def]; dsimp only; rw [hceil3]; decide
  have hdim : gnbFractalDim (1 / 2) = 4 := by
    rw [gnbFractalDim_apply, show (2 : ℝ) / (1 - 1 / 2) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    norm_num
  refine ⟨by rw [hV4, hlog4]; norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hdim]; norm_num, ?_⟩
  rw [hdim, streetIsolationUpperBound_apply, hV3, Real.exp_lt_exp]
  norm_num

end Theorem31Counterexample

/-! ### 1. Generating-functional counterexamples (`Section 3.1`, Lemmas 1–3) -/

section PgfCounterexamples

private lemma measurable_pow_coveredCount (c : ℝ) (V : ℕ) (R : ℝ) :
    Measurable fun x : ℝ ↦ c ^ coveredIntersectionsCount V x R := by
  classical
  intro s _
  rw [show (fun x : ℝ ↦ c ^ coveredIntersectionsCount V x R) ⁻¹' s = ⋃ k : ℕ,
      if c ^ k ∈ s then {x : ℝ | (coveredIntersectionsCount V x R : ℝ) = (k : ℝ)} else ∅ by
    ext x; simp]
  refine MeasurableSet.iUnion fun k ↦ ?_; split_ifs
  · exact measurableSet_eq_fun (measurable_coveredIntersectionsCount V R) measurable_const
  · exact MeasurableSet.empty

private lemma integrableOn_pow_coveredCount {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (V : ℕ) (R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ c ^ coveredIntersectionsCount V x R) (Icc (0 : ℝ) 1) volume := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Icc])
    (measurable_pow_coveredCount c V R).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hc0 _)]; exact pow_le_one₀ hc0 hc1

private lemma integral_Icc_lt_of_sub_ind {f : ℝ → ℝ} {a b c₀ d bound : ℝ}
    (hf : IntegrableOn f (Icc (0 : ℝ) 1) volume) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hle : f ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ c₀ - d * (Ioo a b).indicator (fun _ ↦ 1) x) (hlt : c₀ - d * (b - a) < bound) :
    ∫ x in Icc (0 : ℝ) 1, f x < bound := by
  have hvol : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by simp
  have h1 := integrableOn_const (C := c₀) (hs := hvol) (hC := by simp)
  have h2 := ((integrableOn_const (C := (1 : ℝ)) (hs := hvol) (hC := by simp)).indicator
    (t := Ioo a b) measurableSet_Ioo).const_mul d
  have hsub : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  have heval : ∫ x in Icc (0 : ℝ) 1, (c₀ - d * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      c₀ - d * (b - a) := by
    rw [integral_sub h1 h2, integral_const_mul, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hsub]
    simp [Measure.real_def, Real.volume_Icc, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  exact (integral_mono_ae hf (h1.sub h2) hle).trans_lt (heval ▸ hlt)

private lemma pow_covered_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {V k : ℕ} {x R : ℝ}
    (S : Finset (Fin (2 ^ V))) (hk : k ≤ S.card)
    (hS : ∀ i ∈ S, dyadicCoord V i - R < x ∧ x < dyadicCoord V i + R) :
    c ^ coveredIntersectionsCount V x R ≤ c ^ k := by
  refine pow_le_pow_of_le_one hc0 hc1 (hk.trans ?_)
  rw [coveredIntersectionsCount_def]; dsimp only
  refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact abs_sub_lt_iff.mpr ⟨by linarith [(hS i hi).1], by linarith [(hS i hi).2]⟩

private lemma pow_covered_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {V : ℕ} {x R : ℝ}
    (i : Fin (2 ^ V)) (h1 : dyadicCoord V i - R < x) (h2 : x < dyadicCoord V i + R) :
    c ^ coveredIntersectionsCount V x R ≤ c :=
  (pow_covered_le hc0 hc1 {i} (by simp) fun j hj ↦ by
    rw [Finset.mem_singleton.mp hj]; exact ⟨h1, h2⟩).trans_eq (pow_one c)

/-- Concrete failure of the naive truncated PGF bound `1 - (2 ^ V : ℝ) / √n`:
at `n = 64`, `V = 2`, and `u _ = 1 / 10` (`0 < u i ≤ 1`),
`pgfIntersectionsTrunc 64 2 u < 1 - (2 ^ 2 : ℝ) / Real.sqrt 64`. -/
theorem counterexample_lemma1_voidMeasure :
    let u : ℕ → ℝ := fun _ ↦ (1 / 10 : ℝ)
    1 ≤ (64 : ℕ) ∧ (∀ i, 0 < u i) ∧ (∀ i, u i ≤ 1) ∧
      pgfIntersectionsTrunc 64 2 u < 1 - (2 ^ 2 : ℝ) / Real.sqrt 64 := by
  intro u; refine ⟨by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  have hsqrt64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR64 : radioRange 64 = 1 / 8 := by rw [radioRange_apply]; norm_cast; rw [hsqrt64]
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ ∏ i ∈ Finset.range 2, u i ^ coveredIntersectionsCount i x (radioRange 64))
      (Icc (0 : ℝ) 1) volume := by
    rw [show (fun x : ℝ ↦
        ∏ i ∈ Finset.range 2, u i ^ coveredIntersectionsCount i x (radioRange 64)) =
        fun x : ℝ ↦ (1 / 10 : ℝ) ^ coveredIntersectionsCount 0 x (1 / 8) *
          (1 / 10 : ℝ) ^ coveredIntersectionsCount 1 x (1 / 8) by
      ext x; rw [hR64, Finset.prod_range_succ, Finset.prod_range_one]]
    refine IntegrableOn.of_bound (by simp [Real.volume_Icc])
      ((measurable_pow_coveredCount (1 / 10) 0 (1 / 8)).mul
        (measurable_pow_coveredCount (1 / 10) 1 (1 / 8))).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (by positivity), ← pow_add]
        exact pow_le_one₀ (by norm_num) (by norm_num))
  have hae_E : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ∉ ({3 / 8, 5 / 8} : Set ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.toFinite _).countable.measure_zero volume))
  have hae_le : (fun x : ℝ ↦
      ∏ i ∈ Finset.range 2, u i ^ coveredIntersectionsCount i x (radioRange 64)) ≤ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)]
      fun x : ℝ ↦ 1 - (9 / 10 : ℝ) * (Ioo (1 / 8 : ℝ) (7 / 8)).indicator (fun _ ↦ 1) x := by
    filter_upwards [hae_E] with x hxE
    rw [hR64, Finset.prod_range_succ, Finset.prod_range_one]
    have h0le : (1 / 10 : ℝ) ^ coveredIntersectionsCount 0 x (1 / 8) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have h1le : (1 / 10 : ℝ) ^ coveredIntersectionsCount 1 x (1 / 8) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    by_cases hx : x ∈ Ioo (1 / 8 : ℝ) (7 / 8)
    · rw [Set.indicator_of_mem hx, mul_one]
      have h01 : (1 / 10 : ℝ) ^ coveredIntersectionsCount 0 x (1 / 8) ≤ 1 / 10 ∨
          (1 / 10 : ℝ) ^ coveredIntersectionsCount 1 x (1 / 8) ≤ 1 / 10 := by
        rcases lt_or_gt_of_ne (fun h ↦ hxE (by simp [h]) : x ≠ 3 / 8) with hlt3 | hgt3
        · exact Or.inr (pow_covered_one (by norm_num) (by norm_num) (0 : Fin (2 ^ 1))
            (by rw [dyadicCoord_apply]; norm_num; linarith [hx.1])
            (by rw [dyadicCoord_apply]; norm_num; linarith))
        · rcases lt_or_gt_of_ne (fun h ↦ hxE (by simp [h]) : x ≠ 5 / 8) with hlt5 | hgt5
          · exact Or.inl (pow_covered_one (by norm_num) (by norm_num) (0 : Fin (2 ^ 0))
              (by rw [dyadicCoord_apply]; norm_num; linarith)
              (by rw [dyadicCoord_apply]; norm_num; linarith))
          · exact Or.inr (pow_covered_one (by norm_num) (by norm_num) (1 : Fin (2 ^ 1))
              (by rw [dyadicCoord_apply]; norm_num; linarith)
              (by rw [dyadicCoord_apply]; norm_num; linarith [hx.2]))
      rcases h01 with h0 | h1 <;> nlinarith [h0le, h1le,
        show 0 ≤ (1 / 10 : ℝ) ^ coveredIntersectionsCount 0 x (1 / 8) by positivity,
        show 0 ≤ (1 / 10 : ℝ) ^ coveredIntersectionsCount 1 x (1 / 8) by positivity]
    · rw [Set.indicator_of_notMem hx, mul_zero, sub_zero]
      exact (mul_le_mul h0le h1le (by positivity) zero_le_one).trans_eq (mul_one 1)
  rw [pgfIntersectionsTrunc_apply, hsqrt64]
  exact integral_Icc_lt_of_sub_ind hint_lhs (by norm_num) (by norm_num) (by norm_num) hae_le
    (by norm_num)

/-- Concrete failure of the naive threshold tail exponent `2 ^ (m + 1)`:
at `n = 5` (`dyadicThreshold 5 = 2`) and `u V = if V = 2 then 1 / 2 else 1` (`0 < u i ≤ 1`),
`pgfIntersections 5 u < (∏' m, u (m + 2) ^ (2 ^ (m + 1))) * pgfIntersectionsTrunc 5 2 u`. -/
theorem counterexample_lemma2_tailExponent :
    let u : ℕ → ℝ := fun V ↦ if V = 2 then (1 / 2 : ℝ) else 1
    1 ≤ (5 : ℕ) ∧ (∀ i, 0 < u i) ∧ (∀ i, u i ≤ 1) ∧ dyadicThreshold 5 = 2 ∧
      pgfIntersections 5 u <
        (∏' m : ℕ, u (m + dyadicThreshold 5) ^ (2 ^ (m + 1))) *
          pgfIntersectionsTrunc 5 (dyadicThreshold 5) u := by
  intro u
  have hV5 : dyadicThreshold 5 = 2 := by
    have hceil : Nat.ceil (Real.sqrt ((5 : ℕ) : ℝ)) = 3 := by
      norm_cast; exact (Nat.ceil_eq_iff (by norm_num)).mpr
        ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)).le⟩
    rw [dyadicThreshold_def]; dsimp only; rw [hceil]; decide
  refine ⟨by norm_num, fun i ↦ by dsimp [u]; split_ifs <;> norm_num,
    fun i ↦ by dsimp [u]; split_ifs <;> norm_num, hV5, ?_⟩
  have hrhs_tail : (∏' m : ℕ, u (m + 2) ^ (2 ^ (m + 1))) = 1 / 4 := by
    rw [tprod_eq_prod (s := {0}) (fun m hm ↦ by
      have hm0 : m ≠ 0 := by simpa using hm
      dsimp [u]; rw [ite_eq_right_iff.mpr (by omega), one_pow]), Finset.prod_singleton]
    norm_num [u]
  have hrhs_trunc : pgfIntersectionsTrunc 5 2 u = 1 := by
    rw [pgfIntersectionsTrunc_apply]
    have hp : ∀ x, ∏ i ∈ Finset.range 2, u i ^ coveredIntersectionsCount i x (radioRange 5) = 1 :=
      fun _ ↦ Finset.prod_eq_one fun i hi ↦ by
        have hi2 : i < 2 := Finset.mem_range.mp hi
        dsimp [u]; rw [ite_eq_right_iff.mpr (by omega), one_pow]
    simp_rw [hp]; simp
  have hlhs_eq : pgfIntersections 5 u =
      ∫ x in Icc (0 : ℝ) 1, (1 / 2 : ℝ) ^ coveredIntersectionsCount 2 x (Real.sqrt 5)⁻¹ := by
    rw [pgfIntersections_apply, radioRange_apply]; congr 1 with x
    rw [tprod_eq_prod (s := {2}) (fun V hV ↦ by
      dsimp [u]; rw [ite_eq_right_iff.mpr (by simpa using hV), one_pow]), Finset.prod_singleton]
    simp [u]
  have h38_lt : (3 / 8 : ℝ) < (Real.sqrt 5)⁻¹ := by
    rw [← one_div, lt_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt 5 < 8 / 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hae_le : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ coveredIntersectionsCount 2 x (Real.sqrt 5)⁻¹) ≤ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)]
      fun x : ℝ ↦ 1 / 4 - (1 / 8 : ℝ) * (Ioo (1 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ 1) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rcases hx with ⟨hx0, hx1⟩
    by_cases hx_mid : x ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    · have hxm1 := hx_mid.1; have hxm2 := hx_mid.2; rw [Set.indicator_of_mem hx_mid]
      have hp : (1 / 2 : ℝ) ^ coveredIntersectionsCount 2 x (Real.sqrt 5)⁻¹ ≤ (1 / 2 : ℝ) ^ 3 := by
        rcases le_total x (1 / 2) with hxh | hxh
        · refine pow_covered_le (by norm_num) (by norm_num) ({0, 1, 2} : Finset (Fin (2 ^ 2)))
            (by decide) fun i hi ↦ ?_
          fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi <;>
            norm_num at hi
          all_goals (rw [dyadicCoord_apply]; norm_num; exact ⟨by linarith, by linarith⟩)
        · refine pow_covered_le (by norm_num) (by norm_num) ({1, 2, 3} : Finset (Fin (2 ^ 2)))
            (by decide) fun i hi ↦ ?_
          fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi <;>
            norm_num at hi
          all_goals (rw [dyadicCoord_apply]; norm_num; exact ⟨by linarith, by linarith⟩)
      linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    · rw [Set.indicator_of_notMem hx_mid]
      have hp : (1 / 2 : ℝ) ^ coveredIntersectionsCount 2 x (Real.sqrt 5)⁻¹ ≤ (1 / 2 : ℝ) ^ 2 := by
        rcases le_total x (1 / 2) with hxh | hxh
        · refine pow_covered_le (by norm_num) (by norm_num) ({0, 1} : Finset (Fin (2 ^ 2)))
            (by decide) fun i hi ↦ ?_
          fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi <;>
            norm_num at hi
          all_goals (rw [dyadicCoord_apply]; norm_num; exact ⟨by linarith, by linarith⟩)
        · refine pow_covered_le (by norm_num) (by norm_num) ({2, 3} : Finset (Fin (2 ^ 2)))
            (by decide) fun i hi ↦ ?_
          fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi <;>
            norm_num at hi
          all_goals (rw [dyadicCoord_apply]; norm_num; exact ⟨by linarith, by linarith⟩)
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  rw [hV5, hrhs_tail, hrhs_trunc, hlhs_eq, mul_one]
  exact integral_Icc_lt_of_sub_ind (integrableOn_pow_coveredCount (by norm_num) (by norm_num) 2 _)
    (by norm_num) (by norm_num) (by norm_num) hae_le (by norm_num)

/-- Concrete failure of the naive boundary-peeling step at the threshold `V = dyadicThreshold n`:
at `n = 9` (`dyadicThreshold 9 = 2`), `V = 2 ≤ dyadicThreshold 9`, and
`u V' = if V' = 1 then 1 / 2 else 1` (`0 < u i ≤ 1`),
`pgfIntersectionsTrunc 9 2 u < u 1 * pgfIntersectionsTrunc 9 1 u`. -/
theorem counterexample_lemma3_boundaryPeeling :
    let u : ℕ → ℝ := fun V' ↦ if V' = 1 then (1 / 2 : ℝ) else 1
    1 ≤ (9 : ℕ) ∧ (2 : ℕ) ≤ dyadicThreshold 9 ∧ (∀ i, 0 < u i ∧ u i ≤ 1) ∧
      pgfIntersectionsTrunc 9 2 u < u 1 * pgfIntersectionsTrunc 9 1 u := by
  intro u
  have hsqrt9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    norm_cast; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hV9 : dyadicThreshold 9 = 2 := by
    rw [dyadicThreshold_def]; dsimp only; rw [hsqrt9, Nat.ceil_ofNat]; decide
  refine ⟨by norm_num, hV9.ge, fun i ↦ by dsimp [u]; split_ifs <;> norm_num, ?_⟩
  have hR9 : radioRange 9 = 1 / 3 := by rw [radioRange_apply, hsqrt9]
  have hrhs : u 1 * pgfIntersectionsTrunc 9 1 u = 1 / 2 := by
    have h1 : pgfIntersectionsTrunc 9 1 u = 1 := by
      rw [pgfIntersectionsTrunc_apply]; simp_rw [Finset.prod_range_one]; simp [u]
    rw [h1]; simp [u]
  have hlhs : pgfIntersectionsTrunc 9 2 u =
      ∫ x in Icc (0 : ℝ) 1, (1 / 2 : ℝ) ^ coveredIntersectionsCount 1 x (1 / 3) := by
    rw [pgfIntersectionsTrunc_apply, hR9]; congr 1 with x
    rw [Finset.prod_range_succ, Finset.prod_range_one]; simp [u]
  have hae_le : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ coveredIntersectionsCount 1 x (1 / 3)) ≤ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)]
      fun x : ℝ ↦ 1 / 2 - (1 / 4 : ℝ) * (Ioo (5 / 12 : ℝ) (7 / 12)).indicator (fun _ ↦ 1) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    by_cases hx_mid : x ∈ Ioo (5 / 12 : ℝ) (7 / 12)
    · rw [Set.indicator_of_mem hx_mid]
      have hp : (1 / 2 : ℝ) ^ coveredIntersectionsCount 1 x (1 / 3) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_covered_le (by norm_num) (by norm_num) ({0, 1} : Finset (Fin (2 ^ 1))) (by decide)
          fun i _ ↦ by fin_cases i <;> rw [dyadicCoord_apply] <;> norm_num <;>
            exact ⟨by linarith [hx_mid.1], by linarith [hx_mid.2]⟩
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    · rw [Set.indicator_of_notMem hx_mid]
      have hp : (1 / 2 : ℝ) ^ coveredIntersectionsCount 1 x (1 / 3) ≤ 1 / 2 := by
        rcases le_total x (1 / 2) with hx_half | hx_half
        · exact pow_covered_one (by norm_num) (by norm_num) (0 : Fin (2 ^ 1))
            (by rw [dyadicCoord_apply]; norm_num; linarith [hx.1])
            (by rw [dyadicCoord_apply]; norm_num; linarith)
        · exact pow_covered_one (by norm_num) (by norm_num) (1 : Fin (2 ^ 1))
            (by rw [dyadicCoord_apply]; norm_num; linarith)
            (by rw [dyadicCoord_apply]; norm_num; linarith [hx.2])
      linarith
  rw [hrhs, hlhs]
  exact integral_Icc_lt_of_sub_ind (integrableOn_pow_coveredCount (by norm_num) (by norm_num) 1 _)
    (by norm_num) (by norm_num) (by norm_num) hae_le (by norm_num)

end PgfCounterexamples

/-! ### 2. Non-vanishing log-periodic Mellin oscillation (`Section 3.1` & `Appendix`) -/

section MellinOscillationCounterexample

private def intSumEquiv : ℕ ⊕ ℕ ≃ ℤ :=
  { toFun := Sum.elim Int.ofNat Int.negSucc
    invFun := fun | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun j ↦ by cases j <;> rfl }

private noncomputable def pTerm31 (c : ℝ) (j : ℤ) : ℝ :=
  (31 / 32 : ℝ) * (c * (32 : ℝ) ^ (-j)) * Real.exp (-(15 / 16 : ℝ) * (c * (32 : ℝ) ^ (-j)))

private lemma isolationExponent_31_15 : isolationExponent (31 / 32) (15 / 16) = 1 := by
  rw [isolationExponent_apply, show 1 / (1 - (31 / 32 : ℝ)) = 32 by norm_num,
    show 2 / (1 - (15 / 16 : ℝ)) = 32 by norm_num, div_self (Real.log_pos (by norm_num)).ne']

private lemma periodicTerm_31_15_eq {c : ℝ} (hc : 0 < c) (j : ℤ) :
    (31 / 32 : ℝ) * Real.exp (isolationExponent (31 / 32) (15 / 16) *
        (Real.log c + (j : ℝ) * Real.log ((1 - (15 / 16 : ℝ)) / 2))) *
      Real.exp (-(15 / 16 : ℝ) *
        Real.exp (Real.log c + (j : ℝ) * Real.log ((1 - (15 / 16 : ℝ)) / 2))) = pTerm31 c j := by
  have hlog : Real.log ((1 - (15 / 16 : ℝ)) / 2) = -Real.log 32 := by
    rw [show (1 - (15 / 16 : ℝ)) / 2 = (32 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hexp : Real.exp (Real.log c + (j : ℝ) * Real.log ((1 - (15 / 16 : ℝ)) / 2)) =
      c * (32 : ℝ) ^ (-j) := by
    rw [hlog, Real.exp_add, Real.exp_log hc, mul_neg, ← neg_mul,
      mul_comm (-(j : ℝ)) (Real.log 32), ← Real.rpow_def_of_pos (by norm_num),
      ← Int.cast_neg, Real.rpow_intCast]
  rw [isolationExponent_31_15, one_mul, hexp, pTerm31]

private lemma pTerm31_pos_le (c : ℝ) (hc : 0 < c) (m : ℕ) :
    pTerm31 c (m : ℤ) ≤ (31 / 32 : ℝ) * c * (1 / 32 : ℝ) ^ m := by
  rw [pTerm31, show (32 : ℝ) ^ (-(m : ℤ)) = (1 / 32 : ℝ) ^ m by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]]
  have hexp : Real.exp (-(15 / 16 : ℝ) * (c * (1 / 32 : ℝ) ^ m)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  nlinarith [show 0 ≤ (31 / 32 : ℝ) * (c * (1 / 32 : ℝ) ^ m) by positivity]

private lemma pTerm31_neg_le (c : ℝ) (hc : 0 < c) (m : ℕ) :
    pTerm31 c (Int.negSucc m) ≤
      ((31 / 32 : ℝ) * 2 / ((15 / 16 : ℝ) ^ 2 * c) / 32) * (1 / 32 : ℝ) ^ m := by
  rw [pTerm31, show (32 : ℝ) ^ (-Int.negSucc m) = (32 : ℝ) ^ (m + 1) by
    rw [show (-Int.negSucc m : ℤ) = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast]]
  let x : ℝ := c * (32 : ℝ) ^ (m + 1)
  have hx : 0 < x := by dsimp [x]; positivity
  have hexp2 : Real.exp (-((15 / 16 : ℝ) * x)) ≤ 2 / ((15 / 16 : ℝ) * x) ^ 2 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℕ).factorial)).mp
      (Real.pow_div_factorial_le_exp ((15 / 16 : ℝ) * x) (by positivity) 2)
    norm_num at hdiv; linarith
  calc (31 / 32 : ℝ) * x * Real.exp (-(15 / 16 : ℝ) * x)
      = (31 / 32 : ℝ) * x * Real.exp (-((15 / 16 : ℝ) * x)) := by ring_nf
    _ ≤ (31 / 32 : ℝ) * x * (2 / ((15 / 16 : ℝ) * x) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp2 (by positivity)
    _ = ((31 / 32 : ℝ) * 2 / ((15 / 16 : ℝ) ^ 2 * c) / 32) * (1 / 32 : ℝ) ^ m := by
        dsimp [x]; rw [mul_pow, pow_succ', one_div, inv_pow]; field_simp

private lemma summable_pTerm31 {c : ℝ} (hc : 0 < c) : Summable (pTerm31 c) := by
  have hg : Summable fun m : ℕ ↦ (1 / 32 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpos := Summable.of_nonneg_of_le (fun _ ↦ by dsimp [pTerm31]; positivity)
    (pTerm31_pos_le c hc) (hg.mul_left _)
  have hneg := Summable.of_nonneg_of_le (fun _ ↦ by dsimp [pTerm31]; positivity)
    (pTerm31_neg_le c hc) (hg.mul_left _)
  have h_elim : Summable (pTerm31 c ∘ intSumEquiv) := by
    rw [show (pTerm31 c ∘ intSumEquiv) = Sum.elim (fun m : ℕ ↦ pTerm31 c (m : ℤ))
        (fun m : ℕ ↦ pTerm31 c (Int.negSucc m)) by ext x; rcases x with m | m <;> rfl]
    exact (hpos.hasSum.sum hneg.hasSum).summable
  exact (Equiv.summable_iff (f := pTerm31 c) intSumEquiv).mp h_elim

/-- At `p = 31 / 32` and `p' = 15 / 16`, the Mellin oscillation profile satisfies
`periodicMellinProfile (31 / 32) (15 / 16) (Real.log 4) <`
`periodicMellinProfile (31 / 32) (15 / 16) 0`. -/
theorem periodicMellinProfile_31_15_log_four_lt_zero :
    periodicMellinProfile (31 / 32) (15 / 16) (Real.log 4) <
      periodicMellinProfile (31 / 32) (15 / 16) 0 := by
  have hexp_lt : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_gt : 27 / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hphi0_ge : (775 / 2176 : ℝ) < periodicMellinProfile (31 / 32) (15 / 16) 0 := by
    rw [periodicMellinProfile_def, ← Real.log_one]
    simp_rw [periodicTerm_31_15_eq (by norm_num : (0 : ℝ) < 1)]
    have hterm0 := (summable_pTerm31 (by norm_num : (0 : ℝ) < 1)).le_tsum (0 : ℤ)
      fun _ _ ↦ by dsimp [pTerm31]; positivity
    have hinv : (25 / 68 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]; linarith
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(15 / 16 : ℝ) * (1 * (32 : ℝ) ^ (-(0 : ℤ)))) := by
      rw [Real.exp_le_exp]; norm_num
    have h2 : (31 / 32 : ℝ) * Real.exp (-1) ≤ pTerm31 1 0 := by
      simpa [pTerm31] using mul_le_mul_of_nonneg_left hexp_ge (by norm_num : (0 : ℝ) ≤ 31 / 32)
    linarith [h2.trans hterm0]
  have hphi4_lt : periodicMellinProfile (31 / 32) (15 / 16) (Real.log 4) <
      (4000 / 19683 + 1 / 8 + 4 / 225 : ℝ) := by
    rw [periodicMellinProfile_def]; simp_rw [periodicTerm_31_15_eq (by norm_num : (0 : ℝ) < 4)]
    have hsum := summable_pTerm31 (by norm_num : (0 : ℝ) < 4)
    have hsum_nat := hsum.comp_injective Int.ofNat_injective
    have hsum_neg := hsum.comp_injective (fun _ _ h ↦ Int.negSucc.inj h)
    have hsplit : ∑' j : ℤ, pTerm31 4 j = pTerm31 4 0 +
        (∑' k : ℕ, pTerm31 4 ((k + 1 : ℕ) : ℤ)) + ∑' m : ℕ, pTerm31 4 (Int.negSucc m) := by
      rw [← Equiv.tsum_eq intSumEquiv, (hsum_nat.hasSum.sum hsum_neg.hasSum).tsum_eq,
        ← hsum_nat.sum_add_tsum_nat_add 1, Finset.sum_range_one]; simp [add_comm]
    have hf0 : pTerm31 4 0 < 4000 / 19683 := by
      dsimp [pTerm31]; norm_num
      have hexp3 : Real.exp (-15 / 4) ≤ Real.exp (-3) := by rw [Real.exp_le_exp]; norm_num
      have hinv3 : Real.exp (-3) < (10 / 27 : ℝ) ^ 3 := by
        rw [show (-3 : ℝ) = (3 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_neg]
        refine pow_lt_pow_left₀ ?_ (by positivity) (by norm_num)
        rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; linarith
      linarith [mul_lt_mul_of_pos_left (hexp3.trans_lt hinv3) (by norm_num : (0 : ℝ) < 31 / 8)]
    have hg : Summable fun m : ℕ ↦ (1 / 32 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hpos_sum : ∑' k : ℕ, pTerm31 4 ((k + 1 : ℕ) : ℤ) ≤ 1 / 8 := by
      have hk_sum := hsum_nat.comp_injective (fun _ _ h ↦ by dsimp only at h; omega :
        Function.Injective (fun k : ℕ ↦ k + 1))
      refine (hk_sum.tsum_le_tsum (fun k ↦ (pTerm31_pos_le 4 (by norm_num) (k + 1)).trans_eq
        (by rw [pow_succ']; ring)) (hg.mul_left (31 / 256 : ℝ))).trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hneg_sum : ∑' m : ℕ, pTerm31 4 (Int.negSucc m) ≤ 4 / 225 := by
      refine (hsum_neg.tsum_le_tsum (pTerm31_neg_le 4 (by norm_num)) (hg.mul_left _)).trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [hsplit]; linarith
  linarith [hphi0_ge, hphi4_lt]

private lemma periodicMellinProfile_add_nat_mul_period {p p' : ℝ} (hp'1 : p' < 1) (u : ℝ) :
    ∀ m : ℕ, periodicMellinProfile p p' (u + (m : ℝ) * Real.log (2 / (1 - p'))) =
      periodicMellinProfile p p' u
  | 0 => by simp
  | m + 1 => by
      push_cast; rw [show u + ((m : ℝ) + 1) * Real.log (2 / (1 - p')) =
          (u + (m : ℝ) * Real.log (2 / (1 - p'))) + Real.log (2 / (1 - p')) by ring,
        periodicMellinProfile_add_period hp'1, periodicMellinProfile_add_nat_mul_period hp'1 u m]

private lemma cluster_point_31_15 {c : ℝ} (hc : 0 < c) :
    Tendsto ((fun y : ℝ ↦ y ^ isolationExponent (31 / 32) (15 / 16) *
        harmonicIsolationSum (31 / 32) (15 / 16) y) ∘ fun m : ℕ ↦ c * (32 : ℝ) ^ m)
      atTop (𝓝 (periodicMellinProfile (31 / 32) (15 / 16) (Real.log c))) := by
  have herr : Tendsto (fun y : ℝ ↦
      y ^ isolationExponent (31 / 32) (15 / 16) * harmonicIsolationSum (31 / 32) (15 / 16) y -
        periodicMellinProfile (31 / 32) (15 / 16) (Real.log y)) atTop (𝓝 0) :=
    (isBigO_rpow_mul_harmonicIsolationSum_sub_periodicMellinProfile
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_tendsto
      (tendsto_rpow_neg_atTop zero_lt_one)
  have hcomp := (herr.comp (Tendsto.const_mul_atTop hc
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 32)))).add_const
    (periodicMellinProfile (31 / 32) (15 / 16) (Real.log c))
  rw [zero_add] at hcomp; refine hcomp.congr fun m ↦ ?_
  have hlog32 : Real.log (2 / (1 - (15 / 16 : ℝ))) = Real.log 32 := by norm_num
  have hphi : periodicMellinProfile (31 / 32) (15 / 16) (Real.log (c * (32 : ℝ) ^ m)) =
      periodicMellinProfile (31 / 32) (15 / 16) (Real.log c) := by
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, ← hlog32]
    exact periodicMellinProfile_add_nat_mul_period (by norm_num) (Real.log c) m
  dsimp [Function.comp_def]; rw [hphi, sub_add_cancel]

/-- Non-existence of a limit for `y ^ isolationExponent p p' * harmonicIsolationSum p p' y` as
`y → ∞` at `p = 31 / 32` and `p' = 15 / 16`, refuting `1 + o(1)` asymptotic equivalence. -/
theorem counterexample_appendix_no_limit :
    (0 : ℝ) < 31 / 32 ∧ (31 / 32 : ℝ) < 1 ∧ (0 : ℝ) < 15 / 16 ∧ (15 / 16 : ℝ) < 1 ∧
      ¬ ∃ L : ℝ, Tendsto (fun y : ℝ ↦
        y ^ isolationExponent (31 / 32) (15 / 16) * harmonicIsolationSum (31 / 32) (15 / 16) y)
        atTop (𝓝 L) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; rintro ⟨L, hL⟩
  have heq1 := tendsto_nhds_unique (hL.comp (Tendsto.const_mul_atTop zero_lt_one
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 32))))
    (by simpa [Real.log_one] using cluster_point_31_15 (c := 1) zero_lt_one)
  have heq2 := tendsto_nhds_unique (hL.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 32))))
    (cluster_point_31_15 (c := 4) (by norm_num))
  linarith [periodicMellinProfile_31_15_log_four_lt_zero, heq1, heq2]

/-- At `p = 31 / 32` and `p' = 15 / 16`, `harmonicIsolationSum p p' y` is not asymptotic to
`C * y ^ (-δ) * (1 + o(1))` with the Mellin residue constant
`C = p * p' ^ (-δ) / log(2 / (1 - p')) * Γ(δ)`. -/
theorem counterexample_appendix_not_tendsto_printed_constant :
    let p : ℝ := 31 / 32
    let p' : ℝ := 15 / 16
    let δ : ℝ := isolationExponent p p'
    let C : ℝ := p * p' ^ (-δ) / Real.log (2 / (1 - p')) * Real.Gamma δ
    ¬ Tendsto (fun y : ℝ ↦ harmonicIsolationSum p p' y / (C * y ^ (-δ))) atTop (𝓝 1) := by
  intro p p' δ C hlim
  have hC_ne : C ≠ 0 := by
    dsimp [C]; rw [show δ = 1 from isolationExponent_31_15, Real.Gamma_one, mul_one]
    have : Real.log (2 / (1 - p')) ≠ 0 := (Real.log_pos (by dsimp [p']; norm_num)).ne'
    positivity
  have hL : Tendsto (fun y : ℝ ↦ y ^ δ * harmonicIsolationSum p p' y) atTop (𝓝 C) := by
    have hmul := hlim.const_mul C; rw [mul_one] at hmul
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hyr : y ^ (-δ) ≠ 0 := (Real.rpow_pos_of_pos hy (-δ)).ne'
    calc C * (harmonicIsolationSum p p' y / (C * y ^ (-δ)))
        = harmonicIsolationSum p p' y * (y ^ (-δ))⁻¹ := by field_simp
      _ = y ^ δ * harmonicIsolationSum p p' y := by rw [Real.rpow_neg hy.le δ, inv_inv, mul_comm]
  exact counterexample_appendix_no_limit.2.2.2.2 ⟨C, hL⟩

end MellinOscillationCounterexample

/-! ### 3. Two-leg void probability counterexamples (`Section 3.2`, Lemma 5) -/

section TwoLegCounterexamples

private lemma gnbIntensityMeasure_horizStreetBall_zero {p' : ℝ} (hp'0 : 0 < p') (hp'1 : p' < 1) :
    (gnbIntensityMeasure 1 p' (horizStreetBall 0 ⟨0, by norm_num⟩ 0 2)).toReal = p' := by
  rw [gnbIntensityMeasure_horizStreetBall zero_le_one hp'0.le hp'1.le 0 ⟨0, by norm_num⟩ 0 2]
  have hcnt : ∀ V : ℕ, coveredIntersectionsCount V 0 2 = 2 ^ V := fun V ↦ by
    rw [coveredIntersectionsCount_def]; dsimp only
    rw [Finset.filter_true_of_mem fun i _ ↦ ?_, Finset.card_fin]
    have hi := dyadicCoord_mem_Ioo V i
    rw [sub_zero, abs_of_pos hi.1]; exact hi.2.trans (by norm_num)
  have hterm : (fun V : ℕ ↦ (coveredIntersectionsCount V 0 2 : ℝ) *
      intersectionMean 1 p' 0 V) = fun V : ℕ ↦ (p') ^ 2 * (1 - p') ^ V := funext fun V ↦ by
    rw [hcnt V, intersectionMean_apply, intersectionProb_apply, zero_add, one_mul, div_pow]
    push_cast; field_simp
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (sub_nonneg.mpr hp'1.le) (sub_lt_self 1 hp'0),
    show (1 - (1 - p')) = p' by ring]
  field_simp [hp'0.ne']

private lemma gnbIntensityMeasure_ne_top_one {p' : ℝ} (hp'0 : 0 < p') (hp'1 : p' ≤ 1)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : gnbIntensityMeasure 1 p' S ≠ ⊤ :=
  ((measure_mono (Set.subset_univ S)).trans_lt (by
    rw [gnbIntensityMeasure_univ zero_le_one hp'0 hp'1]; exact ENNReal.ofReal_lt_top)).ne

/-- Failure of the un-truncated two-leg void bound for `R > 1`:
at `ρ = 1, p' = 1 / 2, H = 0, j = 0, x = 0, R = 2`,
`Real.exp (-ρ * p' * (1 - p') * R ^ gnbFractalDim p' / (1 + gnbFractalDim p' / 2))` is strictly
smaller than `twoLegIsolationProb ρ p' H j x R`. -/
theorem counterexample_lemma5_large_radius :
    let j0 : Fin (2 ^ 0) := ⟨0, by norm_num⟩
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ≤ 2 ∧
      Real.exp (-1 * (1 / 2 : ℝ) * (1 - 1 / 2) * (2 : ℝ) ^ gnbFractalDim (1 / 2) /
        (1 + gnbFractalDim (1 / 2) / 2)) < twoLegIsolationProb 1 (1 / 2) 0 j0 0 2 := by
  intro j0
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  have hdim : gnbFractalDim (1 / 2) = 4 := by
    rw [gnbFractalDim_apply, show (2 : ℝ) / (1 - 1 / 2) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    norm_num
  have hm_t : MeasurableSet (horizTwoLegBall 0 j0 0 2) :=
    ((Set.countable_range intersectionOfIdx).mono
      (horizTwoLegBall_subset_intersections 0 j0 0 2)).measurableSet
  have hle_univ : gnbIntensityMeasure 1 (1 / 2) (horizStreetBall 0 j0 0 2) +
      gnbIntensityMeasure 1 (1 / 2) (horizTwoLegBall 0 j0 0 2) ≤ ENNReal.ofReal 1 := by
    rw [← measure_union (disjoint_horizStreetBall_horizTwoLegBall 0 j0 0 2 2) hm_t,
      ← gnbIntensityMeasure_univ zero_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact measure_mono (Set.subset_univ _)
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_univ
  have hnt := fun S ↦ gnbIntensityMeasure_ne_top_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) S
  rw [ENNReal.toReal_add (hnt _) (hnt _), ENNReal.ofReal_one, ENNReal.toReal_one,
    gnbIntensityMeasure_horizStreetBall_zero (by norm_num) (by norm_num)] at hreal_le
  rw [hdim, twoLegIsolationProb_def]; dsimp only; rw [Real.exp_lt_exp]; norm_num; linarith

/-- Failure of the single-factor `(1 - p')` two-leg void bound on `R ≤ 1` as `p' → 1`:
at `ρ = 1, p' = 1 - (1 / 2) ^ 48, H = 0, j = 0, x = 0, R = 3 / 4 ≤ 1`,
`Real.exp (-ρ * p' * (1 - p') * R ^ gnbFractalDim p' / (1 + gnbFractalDim p' / 2))` is strictly
smaller than `twoLegIsolationProb ρ p' H j x R`. -/
theorem counterexample_lemma5_small_radius_near_one :
    let p' : ℝ := 1 - (1 / 2 : ℝ) ^ 48
    let j0 : Fin (2 ^ 0) := ⟨0, by norm_num⟩
    (0 : ℝ) < 1 ∧ 0 < p' ∧ p' < 1 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ≤ 3 / 4 ∧
      (3 / 4 : ℝ) ≤ 1 ∧ Real.exp (-1 * p' * (1 - p') * (3 / 4 : ℝ) ^ gnbFractalDim p' /
        (1 + gnbFractalDim p' / 2)) < twoLegIsolationProb 1 p' 0 j0 0 (3 / 4) := by
  intro p' j0
  have hp'0 : 0 < p' := by dsimp [p']; norm_num
  have hp'1 : p' < 1 := by dsimp [p']; norm_num
  refine ⟨by norm_num, hp'0, hp'1, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  have hdim : gnbFractalDim p' = 98 := by
    rw [gnbFractalDim_apply, show 2 / (1 - p') = (2 : ℝ) ^ (49 : ℕ) by dsimp [p']; norm_num,
      Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    norm_num
  let A₀ : Set (EuclideanSpace ℝ (Fin 2)) := horizStreetBall 0 j0 0 2
  let q₀ : EuclideanSpace ℝ (Fin 2) := intersectionPoint 1 0 ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  let q₁ : EuclideanSpace ℝ (Fin 2) := intersectionPoint 1 0 ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  let A₁ : Set (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := horizTwoLegBall 0 j0 0 (3 / 4)
  have hq_ne : q₀ ≠ q₁ := fun h ↦ by
    have h1 := congr_arg (· 1) h
    simp only [q₀, q₁, intersectionPoint_apply, planePoint_one, dyadicCoord_apply] at h1
    norm_num at h1
  have hdisj_01 : Disjoint A₀ A₁ := by
    rw [Set.disjoint_left]; rintro z ⟨V, i, rfl, _⟩ hz1
    simp only [A₁, mem_insert_iff, mem_singleton_iff] at hz1
    rcases hz1 with h | h
    · have hinj := @intersectionPoint_injective ⟨0, V, i, j0⟩
        ⟨1, 0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩ h; simp at hinj
    · have hinj := @intersectionPoint_injective ⟨0, V, i, j0⟩
        ⟨1, 0, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩ h; simp at hinj
  have hdisj_1B : Disjoint A₁ B := by
    rw [Set.disjoint_left]; rintro z (rfl | rfl) ⟨h, v, i, j', hq, _, hd⟩
    · cases @intersectionPoint_injective ⟨1, 0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
        ⟨h, v, i, j'⟩ hq; norm_num [j0] at hd
    · cases @intersectionPoint_injective ⟨1, 0, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
        ⟨h, v, i, j'⟩ hq; norm_num [j0] at hd
  have hmB : MeasurableSet B :=
    ((Set.countable_range intersectionOfIdx).mono
      (horizTwoLegBall_subset_intersections 0 j0 0 (3 / 4))).measurableSet
  have hle_univ : gnbIntensityMeasure 1 p' A₀ + gnbIntensityMeasure 1 p' A₁ +
      gnbIntensityMeasure 1 p' B ≤ ENNReal.ofReal 1 := by
    rw [← measure_union hdisj_01 ((MeasurableSet.singleton _).insert _),
      ← measure_union (Disjoint.union_left
        (disjoint_horizStreetBall_horizTwoLegBall 0 j0 0 2 (3 / 4)) hdisj_1B) hmB,
      ← gnbIntensityMeasure_univ zero_le_one hp'0 hp'1.le]
    exact measure_mono (Set.subset_univ _)
  have hmass1 : (gnbIntensityMeasure 1 p' A₁).toReal = p' ^ 2 * (1 - p') := by
    have hs0 : gnbIntensityMeasure 1 p' {q₀} = ENNReal.ofReal (intersectionMean 1 p' 1 0) := by
      simpa [q₀] using gnbIntensityMeasure_singleton 1 p' ⟨1, 0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
    have hs1 : gnbIntensityMeasure 1 p' {q₁} = ENNReal.ofReal (intersectionMean 1 p' 1 0) := by
      simpa [q₁] using gnbIntensityMeasure_singleton 1 p' ⟨1, 0, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
    rw [show A₁ = {q₀} ∪ {q₁} by ext z; simp [A₁, or_comm],
      measure_union (disjoint_singleton.mpr hq_ne) (MeasurableSet.singleton _), hs0, hs1,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (intersectionMean_nonneg zero_le_one hp'1.le 1 0),
      intersectionMean_apply, intersectionProb_apply]; ring
  have hnt := fun S ↦ gnbIntensityMeasure_ne_top_one hp'0 hp'1.le S
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_univ
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hnt _, hnt _⟩) (hnt _),
    ENNReal.toReal_add (hnt _) (hnt _), ENNReal.ofReal_one, ENNReal.toReal_one,
    gnbIntensityMeasure_horizStreetBall_zero hp'0 hp'1, hmass1] at hreal_le
  have hB_le : (gnbIntensityMeasure 1 p' B).toReal ≤ (1 / 2 : ℝ) ^ 95 := by
    calc (gnbIntensityMeasure 1 p' B).toReal ≤ 1 - p' - p' ^ 2 * (1 - p') := by linarith
      _ = (1 - p') ^ 2 * (1 + p') := by ring
      _ ≤ 2 * (1 - p') ^ 2 := by nlinarith [sq_nonneg (1 - p')]
      _ = (1 / 2 : ℝ) ^ 95 := by dsimp [p']; norm_num
  have hexp_cmp : (1 / 2 : ℝ) ^ 95 < p' * (1 - p') * (3 / 4 : ℝ) ^ 98 / (1 + 98 / 2) := by
    have hp'_ge : (3 / 4 : ℝ) ≤ p' := by dsimp [p']; norm_num
    have h1mp : 1 - p' = (1 / 2 : ℝ) ^ 48 := by dsimp [p']; ring
    have hsub : (1 / 2 : ℝ) ^ 47 < (3 / 4 : ℝ) ^ 99 / 50 := by norm_num
    have hnum : (1 / 2 : ℝ) ^ 95 < (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ 48 * (3 / 4 : ℝ) ^ 98 /
        (1 + 98 / 2) := by
      calc (1 / 2 : ℝ) ^ 95 = (1 / 2 : ℝ) ^ 48 * (1 / 2 : ℝ) ^ 47 := by norm_num
        _ < (1 / 2 : ℝ) ^ 48 * ((3 / 4 : ℝ) ^ 99 / 50) := mul_lt_mul_of_pos_left hsub (by norm_num)
        _ = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ 48 * (3 / 4 : ℝ) ^ 98 / (1 + 98 / 2) := by
          rw [pow_succ']; ring
    exact hnum.trans_le (by rw [h1mp]; gcongr)
  rw [hdim, twoLegIsolationProb_def]; dsimp only [B] at hB_le ⊢; rw [Real.exp_lt_exp]; linarith

end TwoLegCounterexamples

/-! ### 4. Counterexample to exact equality in `Theorem 3.3` (`Section 3.2`, line 630) -/

section Theorem33Counterexample

private lemma expectedIsolatedNodes_one_half_pos :
    0 < expectedIsolatedNodes 1 (1 / 2) 1 (1 / 2) := by
  rw [expectedIsolatedNodes_def]; dsimp only; rw [Nat.cast_one, one_mul, expectedIsolationProb_def]
  have hsum : Summable fun H : ℕ ↦ (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ H *
      ∫ x in Icc (0 : ℝ) 1, streetIsolationProb 1 (1 / 2) H x (radioRange 1) := by
    refine Summable.of_nonneg_of_le (fun H ↦ mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Icc fun x _ ↦ (streetIsolationProb_pos _ _ _ _ _).le))
      (fun H ↦ ?_) ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 - 1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ))
    have hint_le : ∫ x in Icc (0 : ℝ) 1, streetIsolationProb 1 (1 / 2) H x (radioRange 1) ≤ 1 := by
      simpa [Real.volume_Icc] using setIntegral_mono_on
        (integrableOn_streetIsolationProb (p' := 1 / 2) zero_le_one (by norm_num) (by norm_num) H _)
        (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
        (fun x _ ↦ streetIsolationProb_le_one (p' := 1 / 2) zero_le_one (by norm_num) H x _)
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (mul_one _)
  have hterm0 := hsum.le_tsum 0 (fun H _ ↦ mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Icc fun x _ ↦ (streetIsolationProb_pos _ _ _ _ _).le))
  have hpt : ∀ x : ℝ, Real.exp (-1 / 2) ≤ streetIsolationProb 1 (1 / 2) 0 x (radioRange 1) := by
    intro x; rw [streetIsolationProb_apply, Real.exp_le_exp]
    have hs := summable_coveredIntersectionsCount_mul_intersectionMean (p' := 1 / 2) zero_le_one
      (by norm_num) (by norm_num) 0 x (radioRange 1)
    have hle := hs.tsum_le_tsum (fun V ↦ by
      have hcard : (coveredIntersectionsCount V x (radioRange 1) : ℝ) ≤ (2 ^ V : ℝ) := by
        exact_mod_cast coveredIntersectionsCount_le_two_pow V x (radioRange 1)
      rw [intersectionMean_apply, intersectionProb_apply, zero_add]
      calc (coveredIntersectionsCount V x (radioRange 1) : ℝ) *
            (1 * ((1 / 2 : ℝ) ^ 2 * ((1 - 1 / 2 : ℝ) / 2) ^ V))
          ≤ (2 ^ V : ℝ) * (1 * ((1 / 2 : ℝ) ^ 2 * ((1 - 1 / 2 : ℝ) / 2) ^ V)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (1 / 4 : ℝ) * (2 ^ V * (1 / 4 : ℝ) ^ V) := by ring
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ V := by rw [← mul_pow]; norm_num)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle; linarith
  have hint_ge : Real.exp (-1 / 2) ≤
      ∫ x in Icc (0 : ℝ) 1, streetIsolationProb 1 (1 / 2) 0 x (radioRange 1) := by
    simpa [Real.volume_Icc] using setIntegral_mono_on
      (integrableOn_const (by simp [Real.volume_Icc]))
      (integrableOn_streetIsolationProb (p' := 1 / 2) zero_le_one (by norm_num) (by norm_num) 0 _)
      measurableSet_Icc (fun x _ ↦ hpt x)
  have hexp : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  exact (by rw [pow_zero, mul_one]; linarith : 0 < (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ 0 *
    ∫ x in Icc (0 : ℝ) 1, streetIsolationProb 1 (1 / 2) 0 x (radioRange 1)).trans_le hterm0

/-- Strict inequality refuting exact finite-`n` equality for expected canyon drones:
at `n = 1`, `p = 1 / 2`, `p' = 1 / 2`, and `θ = 2 > gnbFractalDim (1 / 2) / 4`, the correction
series converges and `expectedIsolatedNodes 1 p (1 ^ θ) p' * (1 + ∑' k, tail k)` is strictly
greater than `expectedDrones 1 p ((1 : ℝ) ^ θ) p'`. -/
theorem counterexample_theorem33_exact_equality :
    let p : ℝ := 1 / 2
    let p' : ℝ := 1 / 2
    let θ : ℝ := 2
    let dF : ℝ := mobileFractalDim p
    let dr : ℝ := gnbFractalDim p'
    let tail : ℕ → ℝ := fun k ↦ ((k + 2 : ℝ) ^ (2 - dF)) *
      Real.exp (-p' * (1 - p') * (1 : ℝ) ^ (θ - dr / 2) * (k + 1 : ℝ) ^ dr)
    0 < p ∧ p < 1 ∧ 0 < p' ∧ p' < 1 ∧ dr / 4 < θ ∧ Summable tail ∧
      expectedDrones 1 p ((1 : ℝ) ^ θ) p' <
        expectedIsolatedNodes 1 p ((1 : ℝ) ^ θ) p' * (1 + ∑' k : ℕ, tail k) := by
  intro p p' θ dF dr tail
  have hdF : dF = 3 := by
    dsimp [dF, p]
    rw [show (4 : ℝ) / (1 - 1 / 2) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow,
      Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  have hdr : dr = 4 := by
    dsimp [dr, p']
    rw [show (2 : ℝ) / (1 - 1 / 2) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
      Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    norm_num
  have htail_eq : ∀ k : ℕ, tail k =
      ((k + 2 : ℝ) ^ (-1 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * (k + 1 : ℝ) ^ (4 : ℕ)) := fun k ↦ by
    dsimp [tail, p']; rw [hdF, hdr, Real.one_rpow]
    norm_num [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.rpow_natCast]
  have hsum_tail : Summable tail := by
    have hg : Summable fun k : ℕ ↦ (Real.exp (-1 / 4)) ^ (k + 1) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun k ↦ by rw [htail_eq k]; positivity) (fun k ↦ ?_) hg
    rw [htail_eq k]
    have hpow1 : (k + 2 : ℝ) ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ k + 2)) (by norm_num)
    have hpow4 : (k + 1 : ℝ) ≤ (k + 1 : ℝ) ^ (4 : ℕ) :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ k + 1)) (by norm_num)
    have hexp : Real.exp (-(1 / 4 : ℝ) * (k + 1 : ℝ) ^ (4 : ℕ)) ≤
        (Real.exp (-1 / 4)) ^ (k + 1) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith
    exact (mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le).trans (by simpa using hexp)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by rw [hdr]; norm_num, hsum_tail, ?_⟩
  rw [Real.one_rpow, expectedDrones_one (by norm_num) (by norm_num) zero_le_one (by norm_num)
    (by norm_num)]
  have hI_pos := expectedIsolatedNodes_one_half_pos
  have htail_pos : 0 < ∑' k : ℕ, tail k :=
    (show 0 < tail 0 by rw [htail_eq 0]; positivity).trans_le
      (hsum_tail.le_tsum 0 fun k _ ↦ by rw [htail_eq k]; positivity)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

end Theorem33Counterexample

end Papers.arxiv_2102_03040
