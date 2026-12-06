module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180, https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12180.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Pakes Relation and Karamata Generating-Function Expansion (Lemma 1)

Formalizes Pakes's invariant-measure integral transform $V(x)$, its inverse $U(y)$, the Pakes
relation `(1.6)`, and Lemma 1 (`\label{MyLem:1}`, `(1.7)`–`(1.8)`) of Imomov and Meyliyev
(`arXiv:2108.12180`), using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_12180.pakesV`, `pakesU`, `HasSlowlyVaryingPGF.pakesV_eq_integral`,
  `HasSlowlyVaryingPGF.strictMonoOn_pakesV`, `HasSlowlyVaryingPGF.pakesU_pakesV`,
  `HasSlowlyVaryingPGF.pakesV_tendsto_atTop`,
  `HasSlowlyVaryingPGF.pakesV_apply_one_div_mbpSurvivalPGF`,
  `HasSlowlyVaryingPGF.one_div_mbpSurvivalPGF_eq_pakesU`,
  `HasSlowlyVaryingPGF.one_div_mbpSurvivalProb_eq_pakesU`: transform $V(x)$ and relation `(1.6)`.
- `Papers.arxiv_2108_12180.mbpKaramataRemainder`,
  `HasSlowlyVaryingPGF.mbpKaramataRemainder_zero`,
  `HasSlowlyVaryingPGF.mbpSurvivalPGF_eq_mul_one_sub_div`,
  `HasSlowlyVaryingPGF.tendsto_nu_mul_mul_lambdaFn_mbpSurvivalProb`,
  `HasSlowlyVaryingPGF.tendsto_mbpSurvivalProb_div_karamataNormFn`,
  `HasSlowlyVaryingPGF.tendsto_karamataNormFn_rpow_mul_L`,
  `HasSlowlyVaryingPGF.mbpSurvivalPGF_eq_karamata_sub`,
  `HasSlowlyVaryingPGF.tsum_mbpInvariantCoeff_eq_integral`,
  `HasSlowlyVaryingPGF.tendsto_mbpKaramataRemainder`: Lemma 1 (`\label{MyLem:1}`, `(1.7)`–`(1.8)`).

## Source correspondence

- `main.tex`: `(1.6)` and Lemma 1
  (`\label{MyLem:1}`, `(1.7)`, `(1.8)`).

## Formalization notes

None in this module; see `Papers/arxiv_2108_12180/README.md` (`## Formalization Notes`) for
Theorems 1, 2, and 4.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2108_12180

/-! ### 1. Shared regularity, slow-variation, and Potter-bound helpers -/

section Helpers

variable {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}

private lemma inv_rpow_one_sub_mul {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    (1 / x) ^ (1 - ν) * x = x ^ ν := by
  rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_sub]
  calc x ^ (ν - 1) * x = x ^ (ν - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ ν := by rw [← Real.rpow_add hx, sub_add_cancel]

private lemma HasSlowlyVaryingPGF.continuous_L_max_one (h : HasSlowlyVaryingPGF a ν L) :
    Continuous (fun u : ℝ ↦ L (max u 1)) :=
  h.continuousOn_L.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 1

private lemma HasSlowlyVaryingPGF.isSlowlyVarying_L_max_one (h : HasSlowlyVaryingPGF a ν L) :
    IsSlowlyVarying (fun u : ℝ ↦ L (max u 1)) :=
  h.isSlowlyVarying_L.congr (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu; rw [max_eq_left hu])

private lemma HasSlowlyVaryingPGF.continuousOn_inv_rpow_mul_L (h : HasSlowlyVaryingPGF a ν L) :
    ContinuousOn (fun u : ℝ ↦ (u ^ (1 - ν) * L u)⁻¹) (Ici (1 : ℝ)) :=
  ((ContinuousOn.rpow_const continuousOn_id fun _ hu ↦
    Or.inl (zero_lt_one.trans_le (mem_Ici.mp hu)).ne').mul h.continuousOn_L).inv₀ fun u hu ↦
    mul_ne_zero (Real.rpow_pos_of_pos (zero_lt_one.trans_le (mem_Ici.mp hu)) _).ne'
      (h.L_pos u (mem_Ici.mp hu)).ne'

private lemma HasSlowlyVaryingPGF.integrable_inv_rpow_mul_L (h : HasSlowlyVaryingPGF a ν L)
    {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun u : ℝ ↦ (u ^ (1 - ν) * L u)⁻¹) volume x y :=
  (h.continuousOn_inv_rpow_mul_L.mono
    (uIcc_of_le hxy ▸ fun _ hu ↦ hx1.trans hu.1)).intervalIntegrable

private lemma HasSlowlyVaryingPGF.rpow_div_nu_L_ne_zero (h : HasSlowlyVaryingPGF a ν L) :
    ∀ᶠ x : ℝ in atTop, x ^ ν / (ν * L x) ≠ 0 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact div_ne_zero (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _).ne'
    (mul_ne_zero h.nu_pos.ne' (h.L_pos x hx).ne')

private lemma HasSlowlyVaryingPGF.exists_potter_mul_rpow (h : HasSlowlyVaryingPGF a ν L) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x ≥ T, ∀ u ≥ x, L u ≤ 2 * L x * (u / x) ^ (ν / 2) := by
  obtain ⟨T₀, _, _, hpot⟩ := h.isSlowlyVarying_L_max_one.exists_potter_bound
    h.continuous_L_max_one.measurable one_lt_two (half_pos h.nu_pos)
  refine ⟨max 1 T₀, le_max_left 1 T₀, fun x hx u hxu ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left 1 T₀).trans hx
  have hp := hpot x ((le_max_right 1 T₀).trans hx) u (((le_max_right 1 T₀).trans hx).trans hxu)
  rw [max_eq_left hx1, max_eq_left (hx1.trans hxu), max_eq_left
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div (zero_lt_one.trans_le hx1)).mpr hxu)
      (by linarith [h.nu_pos]))] at hp
  linarith [(div_le_iff₀ (h.L_pos x hx1)).mp hp,
    show 2 * (u / x) ^ (ν / 2) * L x = 2 * L x * (u / x) ^ (ν / 2) by ring]

private lemma HasSlowlyVaryingPGF.exists_potter_le_four (h : HasSlowlyVaryingPGF a ν L) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x ≥ T, ∀ u ∈ Icc x (2 * x), L u ≤ 4 * L x := by
  obtain ⟨T, hT1, hpot⟩ := h.exists_potter_mul_rpow
  refine ⟨T, hT1, fun x hx u hu ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le (hT1.trans hx)
  have hpow : (u / x) ^ (ν / 2) ≤ 2 :=
    (Real.rpow_le_rpow (div_nonneg (hx0.le.trans hu.1) hx0.le)
      ((div_le_iff₀ hx0).mpr hu.2) (by linarith [h.nu_pos])).trans
      ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [h.nu_lt_one])).trans_eq
        (Real.rpow_one 2))
  have := hpot x hx u hu.1; have hLx0 : 0 ≤ L x := (h.L_pos x (hT1.trans hx)).le; nlinarith

private lemma HasSlowlyVaryingPGF.exists_uniform_L_ratio (h : HasSlowlyVaryingPGF a ν L)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ x ≥ U, ∀ u ∈ Icc x (2 * x),
      (1 - η) * L x ≤ L u ∧ L u ≤ (1 + η) * L x := by
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    (h.isSlowlyVarying_L_max_one.tendstoUniformlyOn_div h.continuous_L_max_one.measurable
      zero_lt_one (b := 2))) η hη)
  refine ⟨max 1 U₀, le_max_left 1 U₀, fun x hx u hu ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left 1 U₀).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hLx0 : 0 < L x := h.L_pos x hx1
  have hd := hU₀ x ((le_max_right 1 U₀).trans hx) (u / x)
    ⟨(one_le_div hx0).mpr hu.1, (div_le_iff₀ hx0).mpr hu.2⟩
  rw [div_mul_cancel₀ u hx0.ne', max_eq_left (hx1.trans hu.1), max_eq_left hx1,
    Real.dist_eq, abs_lt] at hd
  exact ⟨(le_div_iff₀ hLx0).mp (by linarith [hd.1]), (div_le_iff₀ hLx0).mp (by linarith [hd.2])⟩

private lemma HasSlowlyVaryingPGF.le_integral_inv_rpow_mul_L_on (h : HasSlowlyVaryingPGF a ν L)
    {x y z c : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hup : ∀ u ∈ Icc x y, L u ≤ c * L x) :
    (y - x) * (z ^ (1 - ν) * (c * L x))⁻¹ ≤ ∫ u in x..y, (u ^ (1 - ν) * L u)⁻¹ := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hxy intervalIntegrable_const
      (h.integrable_inv_rpow_mul_L hx1 hxy) fun u hu ↦ by
        have hu0 : 0 < u := zero_lt_one.trans_le (hx1.trans hu.1)
        exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hu0 _) (h.L_pos u (hx1.trans hu.1)))
          (mul_le_mul (Real.rpow_le_rpow hu0.le (hu.2.trans hyz) (by linarith [h.nu_lt_one]))
            (hup u hu) (h.L_pos u (hx1.trans hu.1)).le
            (Real.rpow_pos_of_pos (hu0.trans_le (hu.2.trans hyz)) (1 - ν)).le)

private lemma HasSlowlyVaryingPGF.le_integral_inv_rpow_mul_L (h : HasSlowlyVaryingPGF a ν L)
    {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y)
    (hpot : ∀ u ∈ Icc x (2 * x), L u ≤ 4 * L x) :
    (min y (2 * x) - x) * ((2 * x) ^ (1 - ν) * (4 * L x))⁻¹ ≤
      ∫ u in x..y, (u ^ (1 - ν) * L u)⁻¹ := by
  let z : ℝ := min y (2 * x)
  have hxz : x ≤ z := le_min hxy (by linarith)
  have hzy : z ≤ y := min_le_left _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.integrable_inv_rpow_mul_L hx1 hxz) (h.integrable_inv_rpow_mul_L (hx1.trans hxz) hzy)]
  have hnonneg : 0 ≤ ∫ u in z..y, (u ^ (1 - ν) * L u)⁻¹ :=
    intervalIntegral.integral_nonneg hzy fun u hu ↦ inv_nonneg.mpr
      (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) (1 - ν))
        (h.L_pos u (hx1.trans (hxz.trans hu.1))).le)
  have hm := h.le_integral_inv_rpow_mul_L_on hx1 hxz (min_le_right _ _)
    fun u hu ↦ hpot u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  linarith

private lemma HasSlowlyVaryingPGF.integral_inv_rpow_mul_L_bounds (h : HasSlowlyVaryingPGF a ν L)
    {x y η : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) (hη : η < 1)
    (hrat : ∀ u ∈ Icc x y, (1 - η) * L x ≤ L u ∧ L u ≤ (1 + η) * L x) :
    (y - x) * (y ^ (1 - ν) * ((1 + η) * L x))⁻¹ ≤ ∫ u in x..y, (u ^ (1 - ν) * L u)⁻¹ ∧
      ∫ u in x..y, (u ^ (1 - ν) * L u)⁻¹ ≤ (y - x) * (x ^ (1 - ν) * ((1 - η) * L x))⁻¹ := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  refine ⟨h.le_integral_inv_rpow_mul_L_on hx1 hxy le_rfl fun u hu ↦ (hrat u hu).2, ?_⟩
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hxy (h.integrable_inv_rpow_mul_L hx1 hxy)
      intervalIntegrable_const fun u hu ↦
        inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hx0 _) (mul_pos (by linarith) (h.L_pos x hx1)))
          (mul_le_mul (Real.rpow_le_rpow hx0.le hu.1 (by linarith [h.nu_lt_one]))
            (hrat u hu).1 (mul_nonneg (by linarith) (h.L_pos x hx1).le)
            (Real.rpow_pos_of_pos (hx0.trans_le hu.1) (1 - ν)).le)

end Helpers

/-! ### 2. Invariant Measure Integral Formula and Pakes Relation `(1.6)` -/

section PakesRelation

variable {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}

/-- Pakes's integral transform $V(x) = \mathcal{M}(1 - 1/x)$ for $x \ge 1$ (`(1.6)`). -/
@[expose] def pakesV (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, mbpInvariantCoeff a j * (1 - 1 / x) ^ j

/-- Definitional unfolding of `pakesV`. -/
theorem pakesV_def (a : ℕ → ℝ) (x : ℝ) :
    pakesV a x = ∑' j : ℕ, mbpInvariantCoeff a j * (1 - 1 / x) ^ j := rfl

/-- Pakes's inverse function $U(y) = V^{-1}(y)$ on $[1, \infty)$ (`(1.6)`). -/
@[expose] def pakesU (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (pakesV a) (Ici (1 : ℝ)) y

/-- Definitional unfolding of `pakesU`. -/
theorem pakesU_def (a : ℕ → ℝ) (y : ℝ) :
    pakesU a y = Function.invFunOn (pakesV a) (Ici (1 : ℝ)) y := rfl

private lemma pakesV_one_div_one_sub (a : ℕ → ℝ) (s : ℝ) :
    pakesV a (1 / (1 - s)) = ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j := by
  rw [pakesV_def, one_div_one_div, sub_sub_cancel]

/-- Integral representation of Pakes's function $V(x)$ (`(1.6)`, Lemma 1):
$V(x) = \int_1^x \frac{du}{u^{1 - \nu} \mathcal{L}(u)}$ for all $x \ge 1$. -/
theorem HasSlowlyVaryingPGF.pakesV_eq_integral (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L)
    {x : ℝ} (hx : 1 ≤ x) :
    pakesV a x = ∫ u in (1 : ℝ)..x, (u ^ (1 - ν) * L u)⁻¹ := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have habs : |1 - 1 / x| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hx0).mpr hx))]; linarith [one_div_pos.mpr hx0]
  rw [pakesV_def, hP.tsum_mbpInvariantCoeff_mul_pow hcrit habs]
  have hg_cont : ContinuousOn (fun w : ℝ ↦ (infinitesimalPGF a w)⁻¹)
      ((fun z : ℝ ↦ 1 - z⁻¹) '' uIcc (1 : ℝ) x) := by
    have hcont_rhs :
        ContinuousOn (fun z : ℝ ↦ ((1 - z) ^ (1 + ν) * L (1 / (1 - z)))⁻¹) (Ico (0 : ℝ) 1) := by
      refine (((continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
        Or.inl (sub_pos.mpr (mem_Ico.mp hz).2).ne').mul
        (h.continuousOn_L.comp (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun z hz ↦ (sub_pos.mpr (mem_Ico.mp hz).2).ne') fun z hz ↦
          one_le_one_div (sub_pos.mpr (mem_Ico.mp hz).2)
            (by dsimp only [Pi.sub_apply, id_eq]; linarith [(mem_Ico.mp hz).1]))).inv₀
        fun z hz ↦ ?_
      have hz1 : 0 < 1 - z := sub_pos.mpr (mem_Ico.mp hz).2
      exact mul_ne_zero (Real.rpow_pos_of_pos hz1 _).ne'
        (h.L_pos (1 / (1 - z)) (one_le_one_div hz1 (by linarith [(mem_Ico.mp hz).1]))).ne'
    refine (hcont_rhs.congr fun z hz ↦ by rw [h.infinitesimalPGF_eq z hz]).mono ?_
    rintro _ ⟨u, hu, rfl⟩; rw [uIcc_of_le hx] at hu
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hu.1),
      by linarith [inv_pos.mpr (zero_lt_one.trans_le hu.1)]⟩
  have hcov := intervalIntegral.integral_deriv_smul_comp'
    (fun u hu ↦ by
      rw [uIcc_of_le hx] at hu
      simpa using (hasDerivAt_inv (zero_lt_one.trans_le hu.1).ne').const_sub (1 : ℝ))
    (uIcc_of_le hx ▸ (continuousOn_id.pow 2).inv₀ fun u hu ↦
      pow_ne_zero 2 (zero_lt_one.trans_le (mem_Icc.mp hu).1).ne') hg_cont
  simp only [smul_eq_mul, Function.comp_apply, inv_one, sub_self] at hcov
  rw [one_div, ← hcov]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hx] at hu; have hu0 : 0 < u := zero_lt_one.trans_le hu.1
  rw [h.infinitesimalPGF_eq (1 - u⁻¹)
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hu.1), by linarith [inv_pos.mpr hu0]⟩,
    sub_sub_cancel, one_div, inv_inv, Real.inv_rpow hu0.le (1 + ν),
    mul_inv ((u ^ (1 + ν))⁻¹) (L u), inv_inv]
  have hpow4 : (u ^ (1 + ν))⁻¹ * u ^ 2 = u ^ (1 - ν) := by
    rw [← Real.rpow_neg hu0.le, ← Real.rpow_natCast, ← Real.rpow_add hu0]; congr 1; ring
  calc (u ^ 2)⁻¹ * (u ^ (1 + ν) * (L u)⁻¹)
      = ((u ^ (1 + ν))⁻¹ * u ^ 2)⁻¹ * (L u)⁻¹ := by
          rw [mul_inv ((u ^ (1 + ν))⁻¹) (u ^ 2), inv_inv]; ring
    _ = (u ^ (1 - ν) * L u)⁻¹ := by rw [hpow4, mul_inv]

/-- Strict monotonicity of `pakesV a` on `[1, ∞)`. -/
theorem HasSlowlyVaryingPGF.strictMonoOn_pakesV (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L) :
    StrictMonoOn (pakesV a) (Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := mem_Ici.mp hx
  rw [h.pakesV_eq_integral hP hcrit hx1, h.pakesV_eq_integral hP hcrit (mem_Ici.mp hy),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h.integrable_inv_rpow_mul_L le_rfl hx1) (h.integrable_inv_rpow_mul_L hx1 hxy.le)]
  have hpos_int := intervalIntegral.integral_pos hxy
    (h.continuousOn_inv_rpow_mul_L.mono fun _ hu ↦ hx1.trans hu.1)
    (fun u hu ↦ inv_nonneg.mpr (mul_nonneg
      (Real.rpow_nonneg (zero_lt_one.trans_le (hx1.trans hu.1.le)).le _)
      (h.L_pos u (hx1.trans hu.1.le)).le))
    ⟨x, left_mem_Icc.mpr hxy.le, inv_pos.mpr (mul_pos
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) _) (h.L_pos x hx1))⟩
  linarith

/-- Left inverse identity $U(V(x)) = x$ for $x \ge 1$. -/
theorem HasSlowlyVaryingPGF.pakesU_pakesV (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L)
    {x : ℝ} (hx : 1 ≤ x) :
    pakesU a (pakesV a x) = x := by
  rw [pakesU_def]; exact (h.strictMonoOn_pakesV hP hcrit).injOn.leftInvOn_invFunOn hx

private lemma HasSlowlyVaryingPGF.pakesV_isEquivalent (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L) :
    pakesV a ~[atTop] fun x : ℝ ↦ x ^ ν / (ν * L x) := by
  let L₁ : ℝ → ℝ := fun u ↦ (L (max u 1))⁻¹
  have hL₁_cont : Continuous L₁ :=
    h.continuous_L_max_one.inv₀ fun u ↦ (h.L_pos (max u 1) (le_max_right u 1)).ne'
  have heq := h.isSlowlyVarying_L_max_one.inv.isEquivalent_integral_rpow_mul hL₁_cont.measurable
    (by linarith [h.nu_pos] : -1 < ν - 1) zero_lt_one
    (((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
      Or.inl (zero_lt_one.trans_le (mem_Ici.mp hu)).ne').mul
      hL₁_cont.continuousOn).locallyIntegrableOn measurableSet_Ici)
  have h1 : pakesV a ~[atTop] fun x : ℝ ↦ x ^ (ν - 1 + 1) * L₁ x / (ν - 1 + 1) := by
    refine heq.congr' (E := ℝ) (F := ℝ) ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [Pi.sub_apply]; congr 2; rw [h.pakesV_eq_integral hP hcrit hx]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hx] at hu
    rw [max_eq_left hu.1, mul_inv, ← Real.rpow_neg (zero_lt_one.trans_le hu.1).le, neg_sub]
  refine h1.trans ((isEquivalent_iff_tendsto_one h.rpow_div_nu_L_ne_zero).mpr
    (tendsto_const_nhds.congr' ?_))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  dsimp only [Pi.div_apply, L₁]; rw [max_eq_left hx, show ν - 1 + 1 = ν by ring]
  field_simp [(Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) ν).ne',
    (h.L_pos x hx).ne', h.nu_pos.ne']

/-- Divergence $V(x) \to +\infty$ as $x \to +\infty$. -/
theorem HasSlowlyVaryingPGF.pakesV_tendsto_atTop (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L) :
    Tendsto (pakesV a) atTop atTop := by
  have hnu : 0 < ν := h.nu_pos
  have hratio := (isEquivalent_iff_tendsto_one h.rpow_div_nu_L_ne_zero).mp
    (h.pakesV_isEquivalent hP hcrit)
  obtain ⟨X, hX1, hpot⟩ := h.exists_potter_mul_rpow
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hLX : 0 < L X := h.L_pos X hX1
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (half_pos hnu)).const_mul_atTop
      (r := X ^ (ν / 2) / (4 * L X * ν)) (by positivity))
  filter_upwards [eventually_ge_atTop X,
    hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx hrat
  have hx0 : 0 < x := hX0.trans_le hx
  have hLx_pos : 0 < L x := h.L_pos x (hX1.trans hx)
  have hV_ge : (1 / 2) * (x ^ ν / (ν * L x)) ≤ pakesV a x := by
    have := (lt_div_iff₀ (div_pos (Real.rpow_pos_of_pos hx0 ν) (mul_pos hnu hLx_pos))).mp hrat
    linarith
  rw [show x ^ ν = x ^ (ν / 2) * x ^ (ν / 2) by rw [← Real.rpow_add hx0]; congr 1; ring] at hV_ge
  calc (X ^ (ν / 2) / (4 * L X * ν)) * x ^ (ν / 2)
      = (1 / 2) * ((x ^ (ν / 2) * x ^ (ν / 2)) / (ν * (2 * L X * (x / X) ^ (ν / 2)))) := by
        rw [Real.div_rpow hx0.le hX0.le (ν / 2)]
        field_simp [(Real.rpow_pos_of_pos hx0 (ν / 2)).ne',
          (Real.rpow_pos_of_pos hX0 (ν / 2)).ne', hLX.ne', hnu.ne']; ring
    _ ≤ (1 / 2) * ((x ^ (ν / 2) * x ^ (ν / 2)) / (ν * L x)) := by
        have := hpot X le_rfl x hx; gcongr
    _ ≤ pakesV a x := hV_ge

private lemma mbpSurvivalPGF_lt_one_of_pos (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L)
    {u s : ℝ} (hu : 0 < u) (hs : s ∈ Ico (0 : ℝ) 1) :
    mbpSurvivalPGF P u s < 1 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · by_contra hge; push Not at hge
    have hconst : ∀ v ∈ Icc (0 : ℝ) u, mbpSurvivalPGF P v 0 = 1 := fun v hv ↦ le_antisymm
      (by simpa using hP.mbpSurvivalPGF_le_one_sub hcrit hv.1 ⟨le_rfl, zero_le_one⟩)
      (hge.trans (hP.antitoneOn_mbpSurvivalPGF_time hcrit ⟨le_rfl, zero_le_one⟩ hv.1 hu.le hv.2))
    have heq := ((hasDerivAt_const (u / 2) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds (by linarith : 0 < u / 2) (by linarith : u / 2 < u))
        hconst)).unique ((hP.hasDerivWithinAt_mbpSurvivalPGF_Ici (t := u / 2) (by linarith)
          (s := 0) (by norm_num)).hasDerivAt (Ici_mem_nhds (by linarith)))
    rw [hconst (u / 2) ⟨by linarith, by linarith⟩, sub_self, infinitesimalPGF_zero] at heq
    linarith [h.a_zero_pos]
  · exact (hP.mbpSurvivalPGF_le_one_sub hcrit hu.le ⟨hs.1, hs.2.le⟩).trans_lt (by linarith)

/-- Additive shift identity $V(1 / R(t; s)) = t + V(1 / (1 - s))$ (`(1.6)`). -/
theorem HasSlowlyVaryingPGF.pakesV_apply_one_div_mbpSurvivalPGF
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    pakesV a (1 / mbpSurvivalPGF P t s) = t + pakesV a (1 / (1 - s)) := by
  let g : ℝ → ℝ := fun u ↦ pakesV a (1 / mbpSurvivalPGF P u s) - u
  have hR_mem : ∀ u ≥ 0, mbpSurvivalPGF P u s ∈ Ioc (0 : ℝ) 1 := fun u hu ↦
    ⟨hP.mbpSurvivalPGF_pos hu hs,
      (hP.mbpSurvivalPGF_le_one_sub hcrit hu ⟨hs.1, hs.2.le⟩).trans (by linarith [hs.1])⟩
  have hinv_ge : ∀ u ≥ 0, 1 ≤ 1 / mbpSurvivalPGF P u s := fun u hu ↦
    one_le_one_div (hR_mem u hu).1 (hR_mem u hu).2
  have hR_deriv_Ici : ∀ u ≥ 0, HasDerivWithinAt (fun v : ℝ ↦ mbpSurvivalPGF P v s)
      (-infinitesimalPGF a (1 - mbpSurvivalPGF P u s)) (Ici 0) u := fun u hu ↦
    hP.hasDerivWithinAt_mbpSurvivalPGF_Ici hu (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
  have hV_cont : ContinuousOn (pakesV a) (uIcc (1 : ℝ) (1 / mbpSurvivalPGF P t s)) :=
    (intervalIntegral.continuousOn_primitive_interval'
      (h.integrable_inv_rpow_mul_L le_rfl (hinv_ge t ht)) left_mem_uIcc).congr fun x hx ↦
      h.pakesV_eq_integral hP hcrit ((uIcc_of_le (hinv_ge t ht) ▸ hx).1)
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine (hV_cont.comp (continuousOn_const.div
      (ContinuousOn.mono (fun u hu ↦ (hR_deriv_Ici u hu).continuousWithinAt) Icc_subset_Ici_self)
      fun u hu ↦ (hR_mem u hu.1).1.ne') fun u hu ↦ ?_).sub continuousOn_id
    rw [uIcc_of_le (hinv_ge t ht)]
    exact ⟨hinv_ge u hu.1, one_div_le_one_div_of_le (hR_mem t ht).1
      (hP.antitoneOn_mbpSurvivalPGF_time hcrit ⟨hs.1, hs.2.le⟩ hu.1 ht hu.2)⟩
  have hg_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt g 0 u := by
    intro u hu; have hu0 : 0 < u := hu.1
    have hRu_pos := (hR_mem u hu0.le).1
    have hRu_lt1 := mbpSurvivalPGF_lt_one_of_pos hP hcrit h hu0 hs
    have hxu_gt1 := one_lt_one_div hRu_pos hRu_lt1
    have hV_deriv_at := (intervalIntegral.integral_hasDerivAt_right
      (h.integrable_inv_rpow_mul_L le_rfl hxu_gt1.le)
      (nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hxu_gt1) ▸
        h.continuousOn_inv_rpow_mul_L.stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ici (1 / mbpSurvivalPGF P u s))
      ((h.continuousOn_inv_rpow_mul_L (1 / mbpSurvivalPGF P u s) hxu_gt1.le).continuousAt
        (Ici_mem_nhds hxu_gt1))).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hxu_gt1] with x hx; exact h.pakesV_eq_integral hP hcrit hx.le)
    have hinv_deriv := (((hR_deriv_Ici u hu0.le).hasDerivAt (Ici_mem_nhds hu0)).inv
      hRu_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun v ↦ one_div _)
    refine ((hV_deriv_at.comp u hinv_deriv).sub (hasDerivAt_id u)).congr_deriv ?_
    have hL_ne := (h.L_pos (1 / mbpSurvivalPGF P u s) hxu_gt1.le).ne'; rw [one_div] at hL_ne
    rw [h.infinitesimalPGF_one_sub hRu_pos hRu_lt1.le, lambdaFn_def,
      ← inv_rpow_one_sub_mul hRu_pos ν, one_div]
    field_simp [hRu_pos.ne', hL_ne, (Real.rpow_pos_of_pos (inv_pos.mpr hRu_pos) (1 - ν)).ne']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero, g, hP.mbpSurvivalPGF_zero_time s, sub_zero] at hftc
  linarith

private lemma HasSlowlyVaryingPGF.pakesV_apply_one_div_mbpSurvivalProb
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {t : ℝ} (ht : 0 ≤ t) :
    pakesV a (1 / mbpSurvivalProb P t) = t := by
  have h1 := h.pakesV_apply_one_div_mbpSurvivalPGF hP hcrit ht ⟨le_rfl, zero_lt_one⟩
  rwa [← mbpSurvivalProb_def, sub_zero, div_one, h.pakesV_eq_integral hP hcrit le_rfl,
    intervalIntegral.integral_same, add_zero] at h1

private lemma HasSlowlyVaryingPGF.tendsto_one_div_mbpSurvivalProb
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) :
    Tendsto (fun t : ℝ ↦ 1 / mbpSurvivalProb P t) atTop atTop := by
  rw [tendsto_atTop]; intro M
  refine eventually_atTop.mpr ⟨max 0 (pakesV a (max 1 M) + 1), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  exact (le_max_right 1 M).trans (((h.strictMonoOn_pakesV hP hcrit).lt_iff_lt (le_max_left 1 M)
    (one_le_one_div (hP.mbpSurvivalProb_pos ht0) (hP.mbpSurvivalProb_le_one t))).mp
    (by rw [h.pakesV_apply_one_div_mbpSurvivalProb hP hcrit ht0]
        linarith [(le_max_right (0 : ℝ) (pakesV a (max 1 M) + 1)).trans ht])).le

/-- Pakes's inverse relation `(1.6)`:
$1 / R(t; s) = U(t + V(1 / (1 - s)))$ for all $t \ge 0$ and $s \in [0, 1)$. -/
theorem HasSlowlyVaryingPGF.one_div_mbpSurvivalPGF_eq_pakesU (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    1 / mbpSurvivalPGF P t s = pakesU a (t + pakesV a (1 / (1 - s))) := by
  rw [← h.pakesV_apply_one_div_mbpSurvivalPGF hP hcrit ht hs]
  exact (h.pakesU_pakesV hP hcrit (one_le_one_div (hP.mbpSurvivalPGF_pos ht hs)
    ((hP.mbpSurvivalPGF_le_one_sub hcrit ht ⟨hs.1, hs.2.le⟩).trans (by linarith [hs.1])))).symm

/-- Pakes's survival probability relation:
$1 / q(t) = U(t)$ for all $t \ge 0$. -/
theorem HasSlowlyVaryingPGF.one_div_mbpSurvivalProb_eq_pakesU (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L)
    {t : ℝ} (ht : 0 ≤ t) :
    1 / mbpSurvivalProb P t = pakesU a t := by
  rw [mbpSurvivalProb_def, h.one_div_mbpSurvivalPGF_eq_pakesU hP hcrit ht ⟨le_rfl, zero_lt_one⟩,
    sub_zero, div_one, h.pakesV_eq_integral hP hcrit le_rfl, intervalIntegral.integral_same,
    add_zero]

end PakesRelation

/-! ### 3. Lemma 1: Karamata Normalization and Generating-Function Expansion `(1.7)`–`(1.8)` -/

section LemmaOne

variable {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}

/-- Remainder term $M(t; s) = \nu t (1 - R(t; s) / q(t))$ in the Karamata expansion `(1.7)` of
$R(t; s)$. -/
@[expose] def mbpKaramataRemainder (P : ℝ → ℕ → Measure ℕ) (ν t s : ℝ) : ℝ :=
  ν * t * (1 - mbpSurvivalPGF P t s / mbpSurvivalProb P t)

/-- Definitional unfolding of `mbpKaramataRemainder`. -/
theorem mbpKaramataRemainder_def (P : ℝ → ℕ → Measure ℕ) (ν t s : ℝ) :
    mbpKaramataRemainder P ν t s = ν * t * (1 - mbpSurvivalPGF P t s / mbpSurvivalProb P t) := rfl

/-- Boundary value $M(t; 0) = 0$ for all $t > 0$. -/
theorem HasSlowlyVaryingPGF.mbpKaramataRemainder_zero (hP : IsMarkovBranchingSemigroup P a)
    (_h : HasSlowlyVaryingPGF a ν L) {t : ℝ} (ht : 0 < t) :
    mbpKaramataRemainder P ν t 0 = 0 := by
  rw [mbpKaramataRemainder_def, ← mbpSurvivalProb_def,
    div_self (hP.mbpSurvivalProb_pos ht.le).ne', sub_self, mul_zero]

/-- Exact factorization $R(t; s) = q(t)(1 - M(t; s) / (\nu t))$ for all $t > 0$. -/
theorem HasSlowlyVaryingPGF.mbpSurvivalPGF_eq_mul_one_sub_div (hP : IsMarkovBranchingSemigroup P a)
    (h : HasSlowlyVaryingPGF a ν L) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    mbpSurvivalPGF P t s =
      mbpSurvivalProb P t * (1 - mbpKaramataRemainder P ν t s / (ν * t)) := by
  rw [mbpKaramataRemainder_def, mul_div_cancel_left₀ _ (mul_pos h.nu_pos ht).ne', sub_sub_cancel,
    mul_div_cancel₀ _ (hP.mbpSurvivalProb_pos ht.le).ne']

/-- Zolotarev-type asymptotic $\nu t \Lambda(q(t)) \to 1$ as $t \to \infty$ under `(1.5)`. -/
theorem HasSlowlyVaryingPGF.tendsto_nu_mul_mul_lambdaFn_mbpSurvivalProb
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) :
    Tendsto (fun t : ℝ ↦ ν * t * lambdaFn ν L (mbpSurvivalProb P t)) atTop (𝓝 1) := by
  refine (((isEquivalent_iff_tendsto_one h.rpow_div_nu_L_ne_zero).mp
    (h.pakesV_isEquivalent hP hcrit)).comp (h.tendsto_one_div_mbpSurvivalProb hP hcrit)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hqt_pos := hP.mbpSurvivalProb_pos ht.le
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [h.pakesV_apply_one_div_mbpSurvivalProb hP hcrit ht.le, lambdaFn_def, one_div,
    Real.inv_rpow hqt_pos.le ν]
  field_simp [(Real.rpow_pos_of_pos hqt_pos ν).ne',
    (h.L_pos _ (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))).ne', h.nu_pos.ne']

/-- Ratio asymptotic $q(t) / (\mathcal{N}(t) / (\nu t)^{1/\nu}) \to 1$ as $t \to \infty$. -/
theorem HasSlowlyVaryingPGF.tendsto_mbpSurvivalProb_div_karamataNormFn
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) :
    Tendsto (fun t : ℝ ↦
      mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν))) atTop (𝓝 1) := by
  have hν0 : 0 < ν := h.nu_pos
  have hpow := (h.tendsto_nu_mul_mul_lambdaFn_mbpSurvivalProb hP hcrit).rpow_const
    (p := 1 / ν) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hqt_pos := hP.mbpSurvivalProb_pos ht.le
  have hLt_pos := h.L_pos _ (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))
  have hνt_pos := mul_pos hν0 ht
  rw [lambdaFn_def, karamataNormFn_def, ← mul_assoc,
    Real.mul_rpow (mul_nonneg hνt_pos.le (Real.rpow_nonneg hqt_pos.le ν)) hLt_pos.le,
    Real.mul_rpow hνt_pos.le (Real.rpow_nonneg hqt_pos.le ν),
    ← Real.rpow_mul hqt_pos.le, mul_one_div_cancel hν0.ne', Real.rpow_one,
    Real.rpow_neg hLt_pos.le]
  field_simp [(Real.rpow_pos_of_pos hLt_pos (1 / ν)).ne',
    (Real.rpow_pos_of_pos hνt_pos (1 / ν)).ne']

/-- Lemma 1, characterization `(1.8)`:
$\mathcal{N}^\nu(t) \cdot \mathcal{L}\!\left(\frac{(\nu t)^{1/\nu}}{\mathcal{N}(t)}\right) \to 1$
as $t \to \infty$. -/
theorem HasSlowlyVaryingPGF.tendsto_karamataNormFn_rpow_mul_L
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) :
    Tendsto (fun t : ℝ ↦
      (karamataNormFn P ν L t) ^ ν * L ((ν * t) ^ (1 / ν) / karamataNormFn P ν L t))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    (h.isSlowlyVarying_L_max_one.tendstoUniformlyOn_div h.continuous_L_max_one.measurable
      (by norm_num : (0 : ℝ) < 1 / 2) (b := 2))) ε hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (h.tendsto_mbpSurvivalProb_div_karamataNormFn hP hcrit).eventually
      (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
    (h.tendsto_one_div_mbpSurvivalProb hP hcrit).eventually_ge_atTop (max U 2)]
    with t ht0 hc_mem hx_ge
  have hqt_pos := hP.mbpSurvivalProb_pos ht0.le
  have hLt_pos := h.L_pos _ (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))
  have hNt_pos : 0 < karamataNormFn P ν L t := by
    rw [karamataNormFn_def]; exact Real.rpow_pos_of_pos hLt_pos _
  let c : ℝ := mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν))
  have hc_eq : c * (1 / mbpSurvivalProb P t) = (ν * t) ^ (1 / ν) / karamataNormFn P ν L t := by
    dsimp only [c]; field_simp [hqt_pos.ne', hNt_pos.ne']
  have hprod_ge1 : 1 ≤ (ν * t) ^ (1 / ν) / karamataNormFn P ν L t := by
    rw [← hc_eq]; have : 1 / 2 ≤ c := hc_mem.1; nlinarith [(le_max_right U 2).trans hx_ge]
  have hd := hU (1 / mbpSurvivalProb P t) ((le_max_left U 2).trans hx_ge) c hc_mem
  rw [hc_eq, max_eq_left hprod_ge1,
    max_eq_left (by linarith [(le_max_right U 2).trans hx_ge] : 1 ≤ 1 / mbpSurvivalProb P t)] at hd
  have hN_pow : (karamataNormFn P ν L t) ^ ν = (L (1 / mbpSurvivalProb P t))⁻¹ := by
    rw [karamataNormFn_def, ← Real.rpow_mul hLt_pos.le,
      show -(1 / ν) * ν = -1 by field_simp [h.nu_pos.ne'], Real.rpow_neg_one]
  rw [hN_pow, inv_mul_eq_div, Real.dist_eq, abs_sub_comm]; rwa [Real.dist_eq] at hd

/-- Lemma 1, generating-function expansion `(1.7)`:
$R(t; s) = \frac{\mathcal{N}(t)}{(\nu t)^{1/\nu}} \cdot
\frac{(\nu t)^{1/\nu} q(t)}{\mathcal{N}(t)} \cdot
\left(1 - \frac{M(t; s)}{\nu t}\right)$
for all $t > 0$. -/
theorem HasSlowlyVaryingPGF.mbpSurvivalPGF_eq_karamata_sub (hP : IsMarkovBranchingSemigroup P a)
    (h : HasSlowlyVaryingPGF a ν L) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    mbpSurvivalPGF P t s =
      (karamataNormFn P ν L t / (ν * t) ^ (1 / ν)) *
        ((ν * t) ^ (1 / ν) * mbpSurvivalProb P t / karamataNormFn P ν L t) *
        (1 - mbpKaramataRemainder P ν t s / (ν * t)) := by
  have hNt_ne : karamataNormFn P ν L t ≠ 0 := by
    rw [karamataNormFn_def]; exact (Real.rpow_pos_of_pos (h.L_pos _
      (one_le_one_div (hP.mbpSurvivalProb_pos ht.le) (hP.mbpSurvivalProb_le_one t))) _).ne'
  rw [h.mbpSurvivalPGF_eq_mul_one_sub_div hP ht s]; congr 1
  field_simp [(Real.rpow_pos_of_pos (mul_pos h.nu_pos ht) (1 / ν)).ne', hNt_ne]
  exact (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (mul_pos h.nu_pos ht) _).ne').symm

/-- Integral representation of the invariant generating function:
$\mathcal{M}(s) = \sum_{j=0}^\infty \mu_j s^j =
\int_1^{1 / (1 - s)} \frac{dx}{x^{1 - \nu}\mathcal{L}(x)}$
for all $s \in [0, 1)$. -/
theorem HasSlowlyVaryingPGF.tsum_mbpInvariantCoeff_eq_integral
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j =
      ∫ x in (1 : ℝ)..(1 / (1 - s)), (x ^ (1 - ν) * L x)⁻¹ := by
  rw [← pakesV_one_div_one_sub]
  exact h.pakesV_eq_integral hP hcrit (one_le_one_div (sub_pos.mpr hs.2) (by linarith [hs.1]))

private lemma HasSlowlyVaryingPGF.tsum_mbpInvariantCoeff_pos (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs_pos : 0 < s) :
    0 < ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j := by
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have h0 := h.pakesV_eq_integral hP hcrit le_rfl; rw [intervalIntegral.integral_same] at h0
  rw [← pakesV_one_div_one_sub, ← h0]
  exact h.strictMonoOn_pakesV hP hcrit le_rfl (one_le_one_div hs1 (by linarith))
    (one_lt_one_div hs1 (by linarith))

private lemma mbpSurvivalPGF_le_mbpSurvivalProb (hP : IsMarkovBranchingSemigroup P a)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    mbpSurvivalPGF P t s ≤ mbpSurvivalProb P t := by
  rw [mbpSurvivalProb_def, mbpSurvivalPGF_def, mbpSurvivalPGF_def]
  refine sub_le_sub_left ?_ 1
  have hP1 := hP.isProbabilityMeasure t ht 1
  have h0 := TauCeti.Probability.hasSum_pgf (P t 1) (t := 0) (by norm_num)
  have hs' := TauCeti.Probability.hasSum_pgf (P t 1) (t := s)
    (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
  rw [← h0.tsum_eq, ← hs'.tsum_eq]
  exact Summable.tsum_le_tsum (fun n ↦ by
    rcases n with _ | n
    · simp
    · simp only [zero_pow (Nat.succ_ne_zero n), mul_zero]
      exact mul_nonneg measureReal_nonneg (pow_nonneg hs.1 _)) h0.summable hs'.summable

private lemma HasSlowlyVaryingPGF.integral_inv_rpow_mul_L_eq_tsum
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    ∫ u in (1 / mbpSurvivalProb P t)..(1 / mbpSurvivalPGF P t s), (u ^ (1 - ν) * L u)⁻¹ =
      ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j := by
  have hqt_pos := hP.mbpSurvivalProb_pos ht
  have hRt_pos := hP.mbpSurvivalPGF_pos ht hs
  have hxq1 := one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t)
  have hxR1 := one_le_one_div hRt_pos
    ((hP.mbpSurvivalPGF_le_one_sub hcrit ht ⟨hs.1, hs.2.le⟩).trans (by linarith [hs.1]))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (h.integrable_inv_rpow_mul_L le_rfl hxq1) (h.integrable_inv_rpow_mul_L hxq1
      (one_div_le_one_div_of_le hRt_pos (mbpSurvivalPGF_le_mbpSurvivalProb hP ht hs)))
  rw [← h.pakesV_eq_integral hP hcrit hxq1, ← h.pakesV_eq_integral hP hcrit hxR1,
    h.pakesV_apply_one_div_mbpSurvivalPGF hP hcrit ht hs,
    h.pakesV_apply_one_div_mbpSurvivalProb hP hcrit ht, pakesV_one_div_one_sub] at hadj
  linarith

private lemma HasSlowlyVaryingPGF.tendsto_mbpSurvivalProb_div_mbpSurvivalPGF
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ mbpSurvivalProb P t / mbpSurvivalPGF P t s) atTop (𝓝 1) := by
  let M_s : ℝ := ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j
  let err : ℝ → ℝ := fun t ↦
    M_s * (2 ^ (1 - ν) * (4 * L (1 / mbpSurvivalProb P t)) * (mbpSurvivalProb P t) ^ ν)
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have hlam0 : Tendsto (fun t : ℝ ↦ lambdaFn ν L (mbpSurvivalProb P t)) atTop (𝓝 0) :=
      ((h.tendsto_nu_mul_mul_lambdaFn_mbpSurvivalProb hP hcrit).div_atTop
        (tendsto_id.const_mul_atTop h.nu_pos)).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp only [id_eq]; field_simp [h.nu_pos.ne', ht.ne'])
    simpa [err, lambdaFn_def, mul_comm, mul_left_comm, mul_assoc] using
      hlam0.const_mul (M_s * (2 ^ (1 - ν) * 4))
  obtain ⟨T, _, hpot⟩ := h.exists_potter_le_four
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add herr0)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact (one_le_div (hP.mbpSurvivalPGF_pos ht.le hs)).mpr
          (mbpSurvivalPGF_le_mbpSurvivalProb hP ht.le hs)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (h.tendsto_one_div_mbpSurvivalProb hP hcrit).eventually_ge_atTop T,
    herr0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht hxqT herr_lt
  have hqt_pos := hP.mbpSurvivalProb_pos ht.le
  have hRt_pos := hP.mbpSurvivalPGF_pos ht.le hs
  have hR_le := mbpSurvivalPGF_le_mbpSurvivalProb hP ht.le hs
  have hxq1 := one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t)
  have hint_ge := h.le_integral_inv_rpow_mul_L hxq1
    (one_div_le_one_div_of_le hRt_pos hR_le) (hpot _ hxqT)
  rw [h.integral_inv_rpow_mul_L_eq_tsum hP hcrit ht.le hs] at hint_ge
  have hmul_q := mul_le_mul_of_nonneg_left ((mul_inv_le_iff₀
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (mul_pos (by norm_num) (h.L_pos _ hxq1)))).mp hint_ge) hqt_pos.le
  rw [show mbpSurvivalProb P t *
      (min (1 / mbpSurvivalPGF P t s) (2 * (1 / mbpSurvivalProb P t)) -
        1 / mbpSurvivalProb P t) = min (mbpSurvivalProb P t / mbpSurvivalPGF P t s - 1) 1 by
      rw [mul_sub, mul_min_of_nonneg _ _ hqt_pos.le, ← mul_div_assoc, mul_one,
        show mbpSurvivalProb P t * (2 * (1 / mbpSurvivalProb P t)) = 2 by field_simp [hqt_pos.ne'],
        mul_one_div_cancel hqt_pos.ne', ← min_sub_sub_right]; norm_num,
    show mbpSurvivalProb P t *
      (M_s * ((2 * (1 / mbpSurvivalProb P t)) ^ (1 - ν) *
        (4 * L (1 / mbpSurvivalProb P t)))) = err t by
      dsimp only [err]
      rw [Real.mul_rpow two_pos.le (by positivity), ← inv_rpow_one_sub_mul hqt_pos ν]; ring]
    at hmul_q
  rcases le_total (mbpSurvivalProb P t / mbpSurvivalPGF P t s - 1) 1 with hle | hge
  · rw [min_eq_left hle] at hmul_q; linarith
  · rw [min_eq_right hge] at hmul_q; linarith

private lemma HasSlowlyVaryingPGF.mbpKaramataRemainder_bounds
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {t s η : ℝ} (ht0 : 0 < t) (hs : s ∈ Ico (0 : ℝ) 1)
    (hs_pos : 0 < s) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hqR_le : mbpSurvivalProb P t / mbpSurvivalPGF P t s ≤ 1 + η)
    (hrat : ∀ u ∈ Icc (1 / mbpSurvivalProb P t) (1 / mbpSurvivalPGF P t s),
      (1 - η) * L (1 / mbpSurvivalProb P t) ≤ L u ∧
        L u ≤ (1 + η) * L (1 / mbpSurvivalProb P t)) :
    let M_s : ℝ := ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j
    M_s * (1 - η) * (1 - η) * (ν * t * lambdaFn ν L (mbpSurvivalProb P t)) ≤
      mbpKaramataRemainder P ν t s ∧
    mbpKaramataRemainder P ν t s ≤
      M_s * (1 + η) * (ν * t * lambdaFn ν L (mbpSurvivalProb P t)) := by
  intro M_s
  have hν0 : 0 < ν := h.nu_pos
  have hqt_pos := hP.mbpSurvivalProb_pos ht0.le
  have hRt_pos := hP.mbpSurvivalPGF_pos ht0.le hs
  have hR_le := mbpSurvivalPGF_le_mbpSurvivalProb hP ht0.le hs
  have hLx_pos := h.L_pos _ (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))
  have hMs_pos := h.tsum_mbpInvariantCoeff_pos hP hcrit hs hs_pos
  obtain ⟨hb_low, hb_high⟩ := h.integral_inv_rpow_mul_L_bounds
    (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))
    (one_div_le_one_div_of_le hRt_pos hR_le) (by linarith) hrat
  have hdiff_id : 1 / mbpSurvivalPGF P t s - 1 / mbpSurvivalProb P t =
      mbpKaramataRemainder P ν t s / (ν * t * mbpSurvivalPGF P t s) := by
    rw [mbpKaramataRemainder_def]; field_simp [hqt_pos.ne', hRt_pos.ne', hν0.ne', ht0.ne']
  rw [h.integral_inv_rpow_mul_L_eq_tsum hP hcrit ht0.le hs, ← div_eq_mul_inv, div_le_iff₀
      (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hRt_pos) _) (mul_pos (by linarith) hLx_pos)),
    hdiff_id, div_le_iff₀ (mul_pos (mul_pos hν0 ht0) hRt_pos)] at hb_low
  rw [h.integral_inv_rpow_mul_L_eq_tsum hP hcrit ht0.le hs, ← div_eq_mul_inv, le_div_iff₀
      (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hqt_pos) _) (mul_pos (by linarith) hLx_pos)),
    hdiff_id, le_div_iff₀ (mul_pos (mul_pos hν0 ht0) hRt_pos)] at hb_high
  have hratio_ge : 1 - η ≤ mbpSurvivalPGF P t s / mbpSurvivalProb P t := by
    rw [le_div_iff₀ hqt_pos]; have hqR := (div_le_iff₀ hRt_pos).mp hqR_le; nlinarith [sq_nonneg η]
  refine ⟨?_, ?_⟩
  · calc M_s * (1 - η) * (1 - η) * (ν * t * lambdaFn ν L (mbpSurvivalProb P t))
        = (1 - η) * (M_s * (1 - η) * (ν * t * lambdaFn ν L (mbpSurvivalProb P t))) := by ring
      _ ≤ (mbpSurvivalPGF P t s / mbpSurvivalProb P t) *
            (M_s * (1 - η) * (ν * t * lambdaFn ν L (mbpSurvivalProb P t))) :=
          mul_le_mul_of_nonneg_right hratio_ge (mul_nonneg (mul_nonneg hMs_pos.le (by linarith))
            (mul_nonneg (by positivity) (h.lambdaFn_pos hqt_pos (hP.mbpSurvivalProb_le_one t)).le))
      _ = M_s * ((1 / mbpSurvivalProb P t) ^ (1 - ν) * ((1 - η) * L (1 / mbpSurvivalProb P t))) *
            (ν * t * mbpSurvivalPGF P t s) := by
          rw [lambdaFn_def, ← inv_rpow_one_sub_mul hqt_pos ν]; field_simp [hqt_pos.ne']
      _ ≤ mbpKaramataRemainder P ν t s := hb_high
  · have hR_rpow := Real.rpow_le_rpow hRt_pos.le hR_le hν0.le
    have : 0 ≤ M_s * (1 + η) * (ν * t * L (1 / mbpSurvivalProb P t)) :=
      mul_nonneg (mul_nonneg hMs_pos.le (by linarith)) (mul_nonneg (mul_pos hν0 ht0).le hLx_pos.le)
    rw [lambdaFn_def]
    calc mbpKaramataRemainder P ν t s
        ≤ M_s * ((1 / mbpSurvivalPGF P t s) ^ (1 - ν) * ((1 + η) * L (1 / mbpSurvivalProb P t))) *
            (ν * t * mbpSurvivalPGF P t s) := hb_low
      _ = M_s * (1 + η) * (ν * t * ((mbpSurvivalPGF P t s) ^ ν * L (1 / mbpSurvivalProb P t))) := by
          rw [← inv_rpow_one_sub_mul hRt_pos ν]; ring
      _ ≤ M_s * (1 + η) * (ν * t * ((mbpSurvivalProb P t) ^ ν * L (1 / mbpSurvivalProb P t))) := by
          gcongr

/-- Convergence $M(t; s) \to \mathcal{M}(s)$ as $t \to \infty$ for $s \in [0, 1)$. -/
theorem HasSlowlyVaryingPGF.tendsto_mbpKaramataRemainder (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasSlowlyVaryingPGF a ν L)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ mbpKaramataRemainder P ν t s) atTop
      (𝓝 (∑' j : ℕ, mbpInvariantCoeff a j * s ^ j)) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [show ∑' j : ℕ, mbpInvariantCoeff a j * (0 : ℝ) ^ j = 0 by
      rw [show (fun j : ℕ ↦ mbpInvariantCoeff a j * (0 : ℝ) ^ j) = fun _ ↦ 0 by
        ext j; rcases j with _ | j <;> simp [mbpInvariantCoeff_zero], tsum_zero]]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (h.mbpKaramataRemainder_zero hP ht).symm)
  · let M_s : ℝ := ∑' j : ℕ, mbpInvariantCoeff a j * s ^ j
    have hMs_pos := h.tsum_mbpInvariantCoeff_pos hP hcrit hs hs_pos
    rw [Metric.tendsto_nhds]; intro ε hε
    let η : ℝ := min (1 / 2) (ε / (4 * M_s + 4))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    obtain ⟨U, _, hU⟩ := h.exists_uniform_L_ratio hη_pos
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (h.tendsto_mbpSurvivalProb_div_mbpSurvivalPGF hP hcrit hs).eventually
        (Icc_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η)),
      (h.tendsto_nu_mul_mul_lambdaFn_mbpSurvivalProb hP hcrit).eventually
        (Icc_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η)),
      (h.tendsto_one_div_mbpSurvivalProb hP hcrit).eventually_ge_atTop U]
      with t ht0 hqR_mem hlam_mem hxqU
    obtain ⟨h_lower_M, h_upper_M⟩ := h.mbpKaramataRemainder_bounds hP hcrit ht0 hs hs_pos
      hη_pos hη_le hqR_mem.2 fun u hu ↦ by
        refine hU (1 / mbpSurvivalProb P t) hxqU u ⟨hu.1, ?_⟩
        rw [show 1 / mbpSurvivalPGF P t s =
            (mbpSurvivalProb P t / mbpSurvivalPGF P t s) * (1 / mbpSurvivalProb P t) by
          field_simp [(hP.mbpSurvivalProb_pos ht0.le).ne', (hP.mbpSurvivalPGF_pos ht0.le hs).ne']]
          at hu
        exact hu.2.trans (by
          have := mul_le_mul_of_nonneg_right hqR_mem.2
            (one_div_nonneg.mpr (hP.mbpSurvivalProb_pos ht0.le).le)
          nlinarith)
    have hη_bound : M_s * η < ε / 4 := by
      have h2 : M_s * η ≤ M_s * ε / (4 * M_s + 4) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hMs_pos.le
      have h3 : M_s * ε / (4 * M_s + 4) < ε / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (four_pos : (0 : ℝ) < 4)]; nlinarith
      linarith
    have hη_sq : η ^ 2 ≤ η := by nlinarith
    have hη_cube : η ^ 3 ≤ η := by nlinarith
    have hlo_M : M_s - 4 * (M_s * η) ≤ mbpKaramataRemainder P ν t s := by
      have hp := mul_nonneg hMs_pos.le (by linarith [sq_nonneg η] : 0 ≤ η + 3 * η ^ 2 - η ^ 3)
      have hm : M_s * ((1 - η) * (1 - η) * (1 - η)) ≤ mbpKaramataRemainder P ν t s :=
        (show M_s * ((1 - η) * (1 - η) * (1 - η)) = (M_s * (1 - η) * (1 - η)) * (1 - η) by ring) ▸
          (mul_le_mul_of_nonneg_left hlam_mem.1
            (mul_nonneg (mul_nonneg hMs_pos.le (by linarith)) (by linarith))).trans h_lower_M
      linarith [show M_s * ((1 - η) * (1 - η) * (1 - η)) - (M_s - 4 * (M_s * η)) =
        M_s * (η + 3 * η ^ 2 - η ^ 3) by ring]
    have hhi_M : mbpKaramataRemainder P ν t s ≤ M_s + 4 * (M_s * η) := by
      have hp := mul_nonneg hMs_pos.le (by linarith : 0 ≤ 2 * η - η ^ 2)
      have hm : mbpKaramataRemainder P ν t s ≤ M_s * ((1 + η) * (1 + η)) :=
        h_upper_M.trans ((mul_le_mul_of_nonneg_left hlam_mem.2
          (mul_nonneg hMs_pos.le (by linarith))).trans_eq (by ring))
      linarith [show (M_s + 4 * (M_s * η)) - M_s * ((1 + η) * (1 + η)) =
        M_s * (2 * η - η ^ 2) by ring]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

end LemmaOne

end Papers.arxiv_2108_12180

end
