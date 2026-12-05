module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.DirichletInterpolation
public import Papers.arxiv_2111_01433.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gagliardo--Nirenberg Embedding and Power Nonlinearity on `H¹(ℝⁿ)`

Sobolev embedding `H¹(ℝⁿ) ↪ L^{2p}(ℝⁿ)` and local Lipschitz / growth analysis for the scalar power
nonlinearity `u ↦ |u|^p : H¹(ℝⁿ) → L²(ℝⁿ)` under the standing exponent condition
`IsAdmissibleExponent n p` (`p > 1` for `n = 1, 2`, and `1 < p ≤ n / (n - 2)`
for `n ≥ 3`).

## Main declarations

* `isDirichletGNExponent_two_mul_of_isAdmissibleExponent`: admissibility of `2p`
  for the whole-space Gagliardo--Nirenberg inequality whenever `1 ≤ n` and
  `IsAdmissibleExponent n p`.
* `gnTwoMulConst`, `gnTwoMulConst_pos`: the positive
  Gagliardo--Nirenberg constant for `H¹(ℝⁿ) ↪ L^{2p}(ℝⁿ)`.
* `memLp_two_mul_h1ValueL`, `toReal_eLpNorm_h1ValueL_two_mul_le`,
  `toReal_eLpNorm_h1ValueL_two_mul_le_norm`: `L^{2p}` regularity and multiplicative
  / `H¹`-norm Gagliardo--Nirenberg estimates for `u ∈ H¹(ℝⁿ)`.
* `Papers.«arxiv-2111.01433».powerNonlin`, `Papers.«arxiv-2111.01433».powerNonlin_def`,
  `Papers.«arxiv-2111.01433».powerNonlin_nonneg`, `Papers.«arxiv-2111.01433».powerNonlin_zero`,
  `abs_rpow_sub_abs_rpow_le`: scalar power nonlinearity `x ↦ |x| ^ p` and its
  mean-value difference estimate for `1 < p`.
* `Papers.«arxiv-2111.01433».memLp_powerNonlin_two`, `Papers.«arxiv-2111.01433».powerNonlinL2`,
  `Papers.«arxiv-2111.01433».powerNonlinL2_ae_eq`, `Papers.«arxiv-2111.01433».powerNonlinL2_zero`,
  `norm_powerNonlinL2_le`, `norm_powerNonlinL2_sub_le`,
  `Papers.«arxiv-2111.01433».continuous_powerNonlinL2`: the continuous locally Lipschitz map
  `H¹(ℝⁿ) → L²(ℝⁿ)` given by `u ↦ |u|^p`.
* `Papers.«arxiv-2111.01433».integrableOn_powerNonlin_of_isCompact`,
  `Papers.«arxiv-2111.01433».setIntegral_abs_rpow_le`,
  `Papers.«arxiv-2111.01433».integrableOn_h1ValueL_of_isCompact`,
  `setIntegral_abs_h1ValueL_le`: compact-set `L¹` integrability and integral
  bounds bridging mild and weak formulations.

## Source correspondence

Corresponds to Section 1 (`\eqref{Existence}`) and Section 3.3 of `arXiv:2111.01433v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Module TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2111_01433

/-! ### Gagliardo--Nirenberg embedding `H¹(ℝⁿ) ↪ L^{2p}(ℝⁿ)` -/

/-- Under `1 ≤ n` and `IsAdmissibleExponent n p`, the exponent `2p` is admissible for the
homogeneous Dirichlet Gagliardo--Nirenberg inequality in dimension `n`. -/
theorem isDirichletGNExponent_two_mul_of_isAdmissibleExponent {n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp : IsAdmissibleExponent n p) :
    TauCeti.IsDirichletGNExponent n (ENNReal.ofReal (2 * p)) := by
  rw [TauCeti.isDirichletGNExponent_iff]
  rw [isAdmissibleExponent_iff] at hp
  refine ⟨hn, ?_, fun _ ↦ ENNReal.ofReal_ne_top, fun hn3 ↦ ?_⟩
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [hp.1])
  · have hle : p ≤ (n : ℝ) / ((n : ℝ) - 2) := hp.2 hn3
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 * p ≤ 2 * ((n : ℝ) / ((n : ℝ) - 2)) := by gcongr
      _ = 2 * (n : ℝ) / ((n : ℝ) - 2) := mul_div_assoc' 2 (n : ℝ) ((n : ℝ) - 2)

/-- Canonical Gagliardo--Nirenberg constant for `H¹(ℝⁿ) ↪ L^{2p}(ℝⁿ)` when `1 ≤ n` and
`IsAdmissibleExponent n p`. -/
@[expose] def gnTwoMulConst (n : ℕ) (p : ℝ) (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p) : ℝ :=
  TauCeti.dirichletGNConst (volume : Measure (Space n)) (ENNReal.ofReal (2 * p))
    (by simpa only [finrank_euclideanSpace_fin] using
      isDirichletGNExponent_two_mul_of_isAdmissibleExponent hn hp)

theorem gnTwoMulConst_def (n : ℕ) (p : ℝ) (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p) :
    gnTwoMulConst n p hn hp =
      TauCeti.dirichletGNConst (volume : Measure (Space n)) (ENNReal.ofReal (2 * p))
        (by simpa only [finrank_euclideanSpace_fin] using
          isDirichletGNExponent_two_mul_of_isAdmissibleExponent hn hp) :=
  rfl

/-- Strict positivity of the Gagliardo--Nirenberg constant `gnTwoMulConst`. -/
theorem gnTwoMulConst_pos {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p) :
    0 < gnTwoMulConst n p hn hp :=
  TauCeti.dirichletGNConst_pos _

/-- Every `u ∈ H¹(ℝⁿ)` belongs to `L^{2p}(ℝⁿ)` under `1 ≤ n` and `IsAdmissibleExponent n p`. -/
theorem memLp_two_mul_h1ValueL {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (u : H1Space n) :
    MemLp (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume := by
  have hu0 : u ∈ TauCeti.w1p0Submodule (volume : Measure (Space n)) ⊤ 2 :=
    TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u
  have hmem := TauCeti.memLp_value_of_isDirichletGNExponent
    (by simpa only [finrank_euclideanSpace_fin] using
      isDirichletGNExponent_two_mul_of_isAdmissibleExponent hn hp) hu0
  have hmem' : MemLp (TauCeti.W1p.value u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume :=
    hmem.mono_measure (le_of_eq (topRestrict_eq n).symm)
  exact hmem'.ae_eq (h1ValueL_ae_eq u).symm

/-- Multiplicative Gagliardo--Nirenberg inequality for `u ∈ H¹(ℝⁿ)` in `L^{2p}(ℝⁿ)`. -/
theorem toReal_eLpNorm_h1ValueL_two_mul_le {n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp : IsAdmissibleExponent n p) (u : H1Space n) :
    (eLpNorm (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal ≤
      gnTwoMulConst n p hn hp *
        ‖h1ValueL n u‖ ^ (1 - TauCeti.dirichletGNAlpha n (ENNReal.ofReal (2 * p))) *
        ‖h1GradL n u‖ ^ TauCeti.dirichletGNAlpha n (ENNReal.ofReal (2 * p)) := by
  have hu0 : u ∈ TauCeti.w1p0Submodule (volume : Measure (Space n)) ⊤ 2 :=
    TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u
  have hmeas_eq :
      eLpNorm (TauCeti.W1p.value u : Space n → ℝ) (ENNReal.ofReal (2 * p))
          (volume.restrict ((⊤ : Opens (Space n)) : Set (Space n))) =
        eLpNorm (TauCeti.W1p.value u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume :=
    le_antisymm
      (eLpNorm_mono_measure _ (le_of_eq (topRestrict_eq n)))
      (eLpNorm_mono_measure _ (le_of_eq (topRestrict_eq n).symm))
  calc (eLpNorm (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal
      = (eLpNorm (TauCeti.W1p.value u : Space n → ℝ) (ENNReal.ofReal (2 * p))
          (volume.restrict ((⊤ : Opens (Space n)) : Set (Space n)))).toReal := by
        rw [eLpNorm_congr_ae (h1ValueL_ae_eq u), hmeas_eq]
    _ ≤ gnTwoMulConst n p hn hp *
          ‖TauCeti.W1p.value u‖ ^
            (1 - TauCeti.dirichletGNAlpha (finrank ℝ (Space n)) (ENNReal.ofReal (2 * p))) *
          ‖TauCeti.W1p.gradient u‖ ^
            TauCeti.dirichletGNAlpha (finrank ℝ (Space n)) (ENNReal.ofReal (2 * p)) := by
        rw [gnTwoMulConst_def]
        exact TauCeti.toReal_eLpNorm_value_le_dirichletGNConst _ hu0
    _ = gnTwoMulConst n p hn hp *
          ‖h1ValueL n u‖ ^ (1 - TauCeti.dirichletGNAlpha n (ENNReal.ofReal (2 * p))) *
          ‖h1GradL n u‖ ^ TauCeti.dirichletGNAlpha n (ENNReal.ofReal (2 * p)) := by
        rw [← h1ValueL_norm u, ← h1GradL_norm u, finrank_euclideanSpace_fin]

/-- `H¹(ℝⁿ)`-norm Sobolev embedding `‖u‖_{L^{2p}} ≤ C ‖u‖_{H¹}`. -/
theorem toReal_eLpNorm_h1ValueL_two_mul_le_norm {n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp : IsAdmissibleExponent n p) (u : H1Space n) :
    (eLpNorm (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal ≤
      gnTwoMulConst n p hn hp * ‖u‖ := by
  have hα := (isDirichletGNExponent_two_mul_of_isAdmissibleExponent hn hp).dirichletGNAlpha_mem_Icc
  set α : ℝ := TauCeti.dirichletGNAlpha n (ENNReal.ofReal (2 * p))
  have hC : 0 ≤ gnTwoMulConst n p hn hp := (gnTwoMulConst_pos hn hp).le
  have h1 : ‖h1ValueL n u‖ ^ (1 - α) ≤ ‖u‖ ^ (1 - α) :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_h1ValueL_le u) (sub_nonneg.mpr hα.2)
  have h2 : ‖h1GradL n u‖ ^ α ≤ ‖u‖ ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_h1GradL_le u) hα.1
  calc (eLpNorm (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal
      ≤ gnTwoMulConst n p hn hp * ‖h1ValueL n u‖ ^ (1 - α) * ‖h1GradL n u‖ ^ α :=
        toReal_eLpNorm_h1ValueL_two_mul_le hn hp u
    _ ≤ gnTwoMulConst n p hn hp * ‖u‖ ^ (1 - α) * ‖u‖ ^ α := by
        gcongr
    _ = gnTwoMulConst n p hn hp * (‖u‖ ^ (1 - α) * ‖u‖ ^ α) := mul_assoc _ _ _
    _ = gnTwoMulConst n p hn hp * ‖u‖ := by
        rw [← Real.rpow_add' (norm_nonneg u) (by linarith), show 1 - α + α = 1 by ring,
          Real.rpow_one]

/-! ### Scalar power nonlinearity and `H¹ → L²` mapping -/

/-- Scalar power nonlinearity `x ↦ |x| ^ p`. -/
@[expose] def powerNonlin (p x : ℝ) : ℝ :=
  |x| ^ p

theorem powerNonlin_def (p x : ℝ) : powerNonlin p x = |x| ^ p :=
  rfl

/-- Nonnegativity of `powerNonlin p x`. -/
theorem powerNonlin_nonneg (p x : ℝ) : 0 ≤ powerNonlin p x :=
  Real.rpow_nonneg (abs_nonneg x) p

/-- Vanishing of `powerNonlin p 0` for nonzero exponent `p`. -/
theorem powerNonlin_zero {p : ℝ} (hp : p ≠ 0) : powerNonlin p 0 = 0 := by
  rw [powerNonlin_def, abs_zero, Real.zero_rpow hp]

/-- Mean-value difference estimate for `x ↦ |x| ^ p` when `1 < p`. -/
theorem abs_rpow_sub_abs_rpow_le {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    |(|a| ^ p - |b| ^ p)| ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| := by
  set x : ℝ := min |a| |b|
  set y : ℝ := max |a| |b|
  have hx0 : 0 ≤ x := le_min (abs_nonneg a) (abs_nonneg b)
  have hxy_le : x ≤ y := min_le_max
  have hlhs : |(|a| ^ p - |b| ^ p)| = y ^ p - x ^ p := by
    rcases le_total |a| |b| with hab | hba
    · have hmin : x = |a| := min_eq_left hab
      have hmax : y = |b| := max_eq_right hab
      have hpow : |a| ^ p ≤ |b| ^ p := Real.rpow_le_rpow (abs_nonneg a) hab (by linarith)
      rw [hmin, hmax, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpow)]
    · have hmin : x = |b| := min_eq_right hba
      have hmax : y = |a| := max_eq_left hba
      have hpow : |b| ^ p ≤ |a| ^ p := Real.rpow_le_rpow (abs_nonneg b) hba (by linarith)
      rw [hmin, hmax, abs_of_nonneg (sub_nonneg.mpr hpow)]
  have hdiff_abs : y - x = |(|a| - |b|)| := by
    rcases le_total |a| |b| with hab | hba
    · rw [show x = |a| from min_eq_left hab, show y = |b| from max_eq_right hab,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    · rw [show x = |b| from min_eq_right hba, show y = |a| from max_eq_left hba,
        abs_of_nonneg (sub_nonneg.mpr hba)]
  rcases eq_or_lt_of_le hxy_le with heq | hxy
  · rw [hlhs, heq, sub_self]
    positivity
  · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) hxy
      (Real.continuous_rpow_const (by linarith)).continuousOn fun t _ ↦
        (Real.hasDerivAt_rpow_const (Or.inr hp.le)).differentiableAt.differentiableWithinAt
    rw [Real.deriv_rpow_const, eq_div_iff (sub_pos.mpr hxy).ne'] at hderiv
    have hc_le_y : c ^ (p - 1) ≤ y ^ (p - 1) :=
      Real.rpow_le_rpow (hx0.trans hc.1.le) hc.2.le (by linarith)
    have hy_le : y ^ (p - 1) ≤ |a| ^ (p - 1) + |b| ^ (p - 1) := by
      rcases max_choice |a| |b| with hy_a | hy_b
      · change y = |a| at hy_a
        rw [hy_a]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) _)
      · change y = |b| at hy_b
        rw [hy_b]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) _)
    calc |(|a| ^ p - |b| ^ p)| = y ^ p - x ^ p := hlhs
      _ = p * c ^ (p - 1) * (y - x) := hderiv.symm
      _ ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * (y - x) := by
          have hp0 : 0 ≤ p := by linarith
          have hsub0 : 0 ≤ y - x := sub_nonneg.mpr hxy.le
          gcongr
          exact hc_le_y.trans hy_le
      _ = p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |(|a| - |b|)| := by rw [hdiff_abs]
      _ ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| :=
          mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by positivity)

private lemma eLpNorm_abs_rpow_two {n : ℕ} {p : ℝ} (hp : 1 < p) (f : Space n → ℝ)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x ↦ |f x| ^ p) 2 volume = eLpNorm f (ENNReal.ofReal (2 * p)) volume ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : (2 : ℝ≥0∞) * ENNReal.ofReal p = ENNReal.ofReal (2 * p) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_mul (by norm_num)]
  simpa only [Real.norm_eq_abs, hq] using eLpNorm_norm_rpow (p := 2) f hf hp0

/-- For `1 ≤ n`, `IsAdmissibleExponent n p`, and `u ∈ H¹(ℝⁿ)`, `|u| ^ p` lies in `L²(ℝⁿ)`. -/
theorem memLp_powerNonlin_two {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (u : H1Space n) :
    MemLp (fun x ↦ |h1ValueL n u x| ^ p) 2 volume := by
  have hmem := memLp_two_mul_h1ValueL hn hp u
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp.one_lt).le
  rw [memLp_iff, eLpNorm_abs_rpow_two hp.one_lt _ hmem.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg hp0 hmem.eLpNorm_ne_top

/-- The power nonlinearity map `u ↦ |u| ^ p` from `H¹(ℝⁿ)` to `L²(ℝⁿ)`. -/
def powerNonlinL2 (n : ℕ) (p : ℝ) (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (u : H1Space n) : L2Space n :=
  (memLp_powerNonlin_two hn hp u).toLp _

/-- Almost-everywhere representative of `powerNonlinL2`. -/
theorem powerNonlinL2_ae_eq {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (u : H1Space n) :
    (powerNonlinL2 n p hn hp u : Space n → ℝ) =ᵐ[volume] fun x ↦ |h1ValueL n u x| ^ p :=
  (memLp_powerNonlin_two hn hp u).coeFn_toLp

/-- `powerNonlinL2` vanishes at `0`. -/
@[simp]
theorem powerNonlinL2_zero {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p) :
    powerNonlinL2 n p hn hp 0 = 0 := by
  apply Lp.ext
  have h0 : (h1ValueL n (0 : H1Space n) : Space n → ℝ) =ᵐ[volume] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 volume
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.one_lt).ne'
  filter_upwards [powerNonlinL2_ae_eq hn hp 0, h0, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.zero_apply, abs_zero, Real.zero_rpow hp0, hx3, Pi.zero_apply]

/-- Growth bound `‖|u|^p‖_{L²} ≤ C^p ‖u‖_{H¹}^p`. -/
theorem norm_powerNonlinL2_le {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (u : H1Space n) :
    ‖powerNonlinL2 n p hn hp u‖ ≤ (gnTwoMulConst n p hn hp) ^ p * ‖u‖ ^ p := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp.one_lt).le
  have hmem := memLp_two_mul_h1ValueL hn hp u
  have hnorm : ‖powerNonlinL2 n p hn hp u‖ =
      (eLpNorm (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal ^ p := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq (powerNonlinL2_ae_eq hn hp u), ← toReal_eLpNorm,
      eLpNorm_abs_rpow_two hp.one_lt _ hmem.aestronglyMeasurable, ENNReal.toReal_rpow]
  rw [hnorm]
  calc (eLpNorm (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal ^ p
      ≤ (gnTwoMulConst n p hn hp * ‖u‖) ^ p :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg
          (toReal_eLpNorm_h1ValueL_two_mul_le_norm hn hp u) hp0
    _ = (gnTwoMulConst n p hn hp) ^ p * ‖u‖ ^ p :=
        Real.mul_rpow (gnTwoMulConst_pos hn hp).le (norm_nonneg u)

private lemma eLpNorm_abs_rpow_sub_one {n : ℕ} {p : ℝ} (hp : 1 < p) (U : Space n → ℝ)
    (hU : AEStronglyMeasurable U volume) :
    eLpNorm (fun x ↦ |U x| ^ (p - 1)) (ENNReal.ofReal (2 * p / (p - 1))) volume =
      eLpNorm U (ENNReal.ofReal (2 * p)) volume ^ (p - 1) := by
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp
  have hmul : ENNReal.ofReal (2 * p / (p - 1)) * ENNReal.ofReal (p - 1) =
      ENNReal.ofReal (2 * p) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hpm1.ne']
  simpa only [Real.norm_eq_abs, hmul] using
    eLpNorm_norm_rpow (p := ENNReal.ofReal (2 * p / (p - 1))) U hU hpm1

private lemma holderTriple_two_mul {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (2 * p / (p - 1))) (ENNReal.ofReal (2 * p)) 2 := by
  refine ⟨?_⟩
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : 0 < 2 * p / (p - 1) := by positivity
  have h2 : 0 < 2 * p := by positivity
  rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_inv_of_pos h2,
    ← ENNReal.ofReal_add (by positivity) (by positivity), inv_div]
  have hsum : (p - 1) / (2 * p) + (2 * p)⁻¹ = 2⁻¹ := by field_simp; ring
  rw [hsum, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma eLpNorm_abs_rpow_sub_abs_rpow_le {n : ℕ} {p : ℝ} (hp : 1 < p)
    {U V : Space n → ℝ} (hU : AEStronglyMeasurable U volume) (hV : AEStronglyMeasurable V volume) :
    eLpNorm (fun x ↦ |U x| ^ p - |V x| ^ p) 2 volume ≤
      ENNReal.ofReal p *
        (eLpNorm U (ENNReal.ofReal (2 * p)) volume ^ (p - 1) +
          eLpNorm V (ENNReal.ofReal (2 * p)) volume ^ (p - 1)) *
        eLpNorm (fun x ↦ U x - V x) (ENNReal.ofReal (2 * p)) volume := by
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 1 ≤ ENNReal.ofReal (2 * p / (p - 1)) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hpm1]; nlinarith)
  have htr : ENNReal.HolderTriple (ENNReal.ofReal (2 * p / (p - 1))) (ENNReal.ofReal (2 * p)) 2 :=
    holderTriple_two_mul hp
  let g : Space n → ℝ := fun x ↦ p * (|U x| ^ (p - 1) + |V x| ^ (p - 1))
  let h : Space n → ℝ := fun x ↦ |U x - V x|
  have hUp : AEStronglyMeasurable (fun x ↦ |U x| ^ (p - 1)) volume :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hpm1.le)).comp_aestronglyMeasurable hU
  have hVp : AEStronglyMeasurable (fun x ↦ |V x| ^ (p - 1)) volume :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hpm1.le)).comp_aestronglyMeasurable hV
  have hg : AEStronglyMeasurable g volume := (hUp.add hVp).const_mul p
  have hh : AEStronglyMeasurable h volume :=
    continuous_abs.comp_aestronglyMeasurable (hU.sub hV)
  have hmono : eLpNorm (fun x ↦ |U x| ^ p - |V x| ^ p) 2 volume ≤ eLpNorm (g • h) 2 volume := by
    have hU_p : AEStronglyMeasurable (fun x ↦ |U x| ^ p) volume :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).comp_aestronglyMeasurable hU
    have hV_p : AEStronglyMeasurable (fun x ↦ |V x| ^ p) volume :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).comp_aestronglyMeasurable hV
    refine eLpNorm_mono_ae (hU_p.sub hV_p) (.of_forall fun x ↦ ?_)
    change |(|U x| ^ p - |V x| ^ p)| ≤ ‖g x * h x‖
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    exact abs_rpow_sub_abs_rpow_le hp (U x) (V x)
  have hg_bound : eLpNorm g (ENNReal.ofReal (2 * p / (p - 1))) volume ≤
      ENNReal.ofReal p *
        (eLpNorm U (ENNReal.ofReal (2 * p)) volume ^ (p - 1) +
          eLpNorm V (ENNReal.ofReal (2 * p)) volume ^ (p - 1)) := by
    have hsmul : g = p • (fun x ↦ |U x| ^ (p - 1) + |V x| ^ (p - 1)) := by
      ext x; simp [g]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hp0.le]
    refine mul_le_mul_right ?_ _
    calc eLpNorm (fun x ↦ |U x| ^ (p - 1) + |V x| ^ (p - 1))
          (ENNReal.ofReal (2 * p / (p - 1))) volume
        ≤ eLpNorm (fun x ↦ |U x| ^ (p - 1)) (ENNReal.ofReal (2 * p / (p - 1))) volume +
            eLpNorm (fun x ↦ |V x| ^ (p - 1)) (ENNReal.ofReal (2 * p / (p - 1))) volume :=
          eLpNorm_add_le hq0
      _ = eLpNorm U (ENNReal.ofReal (2 * p)) volume ^ (p - 1) +
            eLpNorm V (ENNReal.ofReal (2 * p)) volume ^ (p - 1) := by
          rw [eLpNorm_abs_rpow_sub_one hp U hU, eLpNorm_abs_rpow_sub_one hp V hV]
  have hh_eq : eLpNorm h (ENNReal.ofReal (2 * p)) volume =
      eLpNorm (fun x ↦ U x - V x) (ENNReal.ofReal (2 * p)) volume := by
    simpa only [h, Real.norm_eq_abs] using eLpNorm_norm (fun x ↦ U x - V x) (hU.sub hV)
  calc eLpNorm (fun x ↦ |U x| ^ p - |V x| ^ p) 2 volume
      ≤ eLpNorm (g • h) 2 volume := hmono
    _ ≤ eLpNorm g (ENNReal.ofReal (2 * p / (p - 1))) volume *
          eLpNorm h (ENNReal.ofReal (2 * p)) volume := eLpNorm_smul_le_mul_eLpNorm hg hh
    _ ≤ ENNReal.ofReal p *
          (eLpNorm U (ENNReal.ofReal (2 * p)) volume ^ (p - 1) +
            eLpNorm V (ENNReal.ofReal (2 * p)) volume ^ (p - 1)) *
          eLpNorm (fun x ↦ U x - V x) (ENNReal.ofReal (2 * p)) volume := by
        rw [hh_eq]
        gcongr

private lemma toReal_eLpNorm_abs_rpow_sub_abs_rpow_le {n : ℕ} {p : ℝ} (hp : 1 < p)
    {U V : Space n → ℝ} (hU : MemLp U (ENNReal.ofReal (2 * p)) volume)
    (hV : MemLp V (ENNReal.ofReal (2 * p)) volume) :
    (eLpNorm (fun x ↦ |U x| ^ p - |V x| ^ p) 2 volume).toReal ≤
      p * ((eLpNorm U (ENNReal.ofReal (2 * p)) volume).toReal ^ (p - 1) +
            (eLpNorm V (ENNReal.ofReal (2 * p)) volume).toReal ^ (p - 1)) *
        (eLpNorm (fun x ↦ U x - V x) (ENNReal.ofReal (2 * p)) volume).toReal := by
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hU_nt : eLpNorm U (ENNReal.ofReal (2 * p)) volume ≠ ∞ := hU.eLpNorm_ne_top
  have hV_nt : eLpNorm V (ENNReal.ofReal (2 * p)) volume ≠ ∞ := hV.eLpNorm_ne_top
  have hUV_nt : eLpNorm (fun x ↦ U x - V x) (ENNReal.ofReal (2 * p)) volume ≠ ∞ :=
    (hU.sub hV).eLpNorm_ne_top
  have hrhs_nt : ENNReal.ofReal p *
        (eLpNorm U (ENNReal.ofReal (2 * p)) volume ^ (p - 1) +
          eLpNorm V (ENNReal.ofReal (2 * p)) volume ^ (p - 1)) *
        eLpNorm (fun x ↦ U x - V x) (ENNReal.ofReal (2 * p)) volume ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hUV_nt
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.rpow_ne_top_of_nonneg hpm1.le hU_nt, ENNReal.rpow_ne_top_of_nonneg hpm1.le hV_nt⟩
  have hto := ENNReal.toReal_mono hrhs_nt
    (eLpNorm_abs_rpow_sub_abs_rpow_le hp hU.aestronglyMeasurable hV.aestronglyMeasurable)
  refine hto.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le,
    ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hpm1.le hU_nt)
      (ENNReal.rpow_ne_top_of_nonneg hpm1.le hV_nt),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]

private lemma mul_rpow_add_rpow_mul_le {p C a b d x y z : ℝ} (hp : 1 < p) (hC : 0 < C)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : a ≤ C * x) (hb : b ≤ C * y) (hd : d ≤ C * z) :
    p * (a ^ (p - 1) + b ^ (p - 1)) * d ≤ p * C ^ p * (x ^ (p - 1) + y ^ (p - 1)) * z := by
  have hpm1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have ha' : a ^ (p - 1) ≤ C ^ (p - 1) * x ^ (p - 1) :=
    (Real.rpow_le_rpow ha0 ha hpm1).trans_eq (Real.mul_rpow hC.le hx0)
  have hb' : b ^ (p - 1) ≤ C ^ (p - 1) * y ^ (p - 1) :=
    (Real.rpow_le_rpow hb0 hb hpm1).trans_eq (Real.mul_rpow hC.le hy0)
  have hsum : a ^ (p - 1) + b ^ (p - 1) ≤ C ^ (p - 1) * (x ^ (p - 1) + y ^ (p - 1)) := by
    rw [mul_add]
    exact add_le_add ha' hb'
  have hmul1 : p * (a ^ (p - 1) + b ^ (p - 1)) ≤ p * (C ^ (p - 1) * (x ^ (p - 1) + y ^ (p - 1))) :=
    mul_le_mul_of_nonneg_left hsum hp0
  have hmul2 := mul_le_mul hmul1 hd hd0 (by positivity)
  refine hmul2.trans_eq ?_
  have hCp : C ^ (p - 1) * C = C ^ p := by
    calc C ^ (p - 1) * C = C ^ (p - 1) * C ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = C ^ (p - 1 + 1) := (Real.rpow_add hC _ _).symm
      _ = C ^ p := by rw [sub_add_cancel]
  calc p * (C ^ (p - 1) * (x ^ (p - 1) + y ^ (p - 1))) * (C * z)
      = p * (C ^ (p - 1) * C) * (x ^ (p - 1) + y ^ (p - 1)) * z := by ring
    _ = p * C ^ p * (x ^ (p - 1) + y ^ (p - 1)) * z := by rw [hCp]

/-- Local Lipschitz bound for `powerNonlinL2 : H¹(ℝⁿ) → L²(ℝⁿ)`. -/
theorem norm_powerNonlinL2_sub_le {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (u v : H1Space n) :
    ‖powerNonlinL2 n p hn hp u - powerNonlinL2 n p hn hp v‖ ≤
      p * (gnTwoMulConst n p hn hp) ^ p * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ := by
  have hp1 : 1 < p := hp.one_lt
  have hdiff_ae : ((powerNonlinL2 n p hn hp u - powerNonlinL2 n p hn hp v : L2Space n) :
        Space n → ℝ) =ᵐ[volume]
      fun x ↦ |h1ValueL n u x| ^ p - |h1ValueL n v x| ^ p := by
    filter_upwards [Lp.coeFn_sub (powerNonlinL2 n p hn hp u) (powerNonlinL2 n p hn hp v),
      powerNonlinL2_ae_eq hn hp u, powerNonlinL2_ae_eq hn hp v] with x hsub hu hv
    rw [hsub, Pi.sub_apply, hu, hv]
  have huv_ae : (fun x ↦ h1ValueL n u x - h1ValueL n v x) =ᵐ[volume]
      (h1ValueL n (u - v) : Space n → ℝ) := by
    rw [map_sub]
    exact (Lp.coeFn_sub (h1ValueL n u) (h1ValueL n v)).symm
  calc ‖powerNonlinL2 n p hn hp u - powerNonlinL2 n p hn hp v‖
      = (eLpNorm (fun x ↦ |h1ValueL n u x| ^ p - |h1ValueL n v x| ^ p) 2 volume).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
    _ ≤ p * ((eLpNorm (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal ^
              (p - 1) +
            (eLpNorm (h1ValueL n v : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal ^
              (p - 1)) *
          (eLpNorm (fun x ↦ h1ValueL n u x - h1ValueL n v x)
            (ENNReal.ofReal (2 * p)) volume).toReal :=
        toReal_eLpNorm_abs_rpow_sub_abs_rpow_le hp1
          (memLp_two_mul_h1ValueL hn hp u) (memLp_two_mul_h1ValueL hn hp v)
    _ = p * ((eLpNorm (h1ValueL n u : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal ^
              (p - 1) +
            (eLpNorm (h1ValueL n v : Space n → ℝ) (ENNReal.ofReal (2 * p)) volume).toReal ^
              (p - 1)) *
          (eLpNorm (h1ValueL n (u - v) : Space n → ℝ)
            (ENNReal.ofReal (2 * p)) volume).toReal := by
        rw [eLpNorm_congr_ae huv_ae]
    _ ≤ p * (gnTwoMulConst n p hn hp) ^ p * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ :=
        mul_rpow_add_rpow_mul_le hp1 (gnTwoMulConst_pos hn hp)
          ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          (norm_nonneg u) (norm_nonneg v)
          (toReal_eLpNorm_h1ValueL_two_mul_le_norm hn hp u)
          (toReal_eLpNorm_h1ValueL_two_mul_le_norm hn hp v)
          (toReal_eLpNorm_h1ValueL_two_mul_le_norm hn hp (u - v))

/-- Continuity of `powerNonlinL2 : H¹(ℝⁿ) → L²(ℝⁿ)`. -/
@[fun_prop]
theorem continuous_powerNonlinL2 {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p) :
    Continuous (powerNonlinL2 n p hn hp) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  have hpm1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.one_lt.le
  set L : ℝ := p * (gnTwoMulConst n p hn hp) ^ p *
    ((‖v‖ + 1) ^ (p - 1) + ‖v‖ ^ (p - 1))
  have hL_pos : 0 < L := by
    have hp0 : 0 < p := zero_lt_one.trans hp.one_lt
    have hC0 : 0 < gnTwoMulConst n p hn hp := gnTwoMulConst_pos hn hp
    have hv1 : 0 < (‖v‖ + 1) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith [norm_nonneg v]) _
    have hv0 : 0 ≤ ‖v‖ ^ (p - 1) := Real.rpow_nonneg (norm_nonneg v) _
    positivity
  refine ⟨min 1 (ε / (2 * L)), lt_min one_pos (by positivity), fun u hu ↦ ?_⟩
  have hu1 : dist u v < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have huε : dist u v < ε / (2 * L) := lt_of_lt_of_le hu (min_le_right _ _)
  have hu_norm : ‖u‖ ≤ ‖v‖ + 1 := by
    rw [dist_eq_norm] at hu1
    linarith [norm_le_norm_sub_add u v]
  have hLip : ‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1) ≤ (‖v‖ + 1) ^ (p - 1) + ‖v‖ ^ (p - 1) := by
    gcongr
  rw [dist_eq_norm]
  calc ‖powerNonlinL2 n p hn hp u - powerNonlinL2 n p hn hp v‖
      ≤ p * (gnTwoMulConst n p hn hp) ^ p * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ :=
        norm_powerNonlinL2_sub_le hn hp u v
    _ ≤ L * ‖u - v‖ := by
        have hC0 : 0 ≤ p * (gnTwoMulConst n p hn hp) ^ p :=
          mul_nonneg (zero_lt_one.trans hp.one_lt).le
            (Real.rpow_nonneg (gnTwoMulConst_pos hn hp).le p)
        dsimp only [L]
        gcongr
    _ < L * (ε / (2 * L)) := by
        rw [← dist_eq_norm]
        exact mul_lt_mul_of_pos_left huε hL_pos
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-! ### Local `L¹` integrability and integral bounds on compact sets -/

private lemma setIntegral_norm_le_sqrt_measure_mul_eLpNorm {n : ℕ} {f : Space n → ℝ}
    (hf : MemLp f 2 volume) {K : Set (Space n)} (hK : IsCompact K) :
    ∫ x in K, ‖f x‖ ≤ √(volume.real K) * (eLpNorm f 2 volume).toReal := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
  have hfin := (hf.restrict K).integral_norm_le_mul_eLpNorm (one_le_two)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div] at hfin
  have hsqrt : (volume K ^ (1 - (2 : ℝ)⁻¹)).toReal = √(volume.real K) := by
    rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.sqrt_eq_rpow,
      ← ENNReal.toReal_rpow, measureReal_def]
  have heLp : (eLpNorm f 2 (volume.restrict K)).toReal ≤ (eLpNorm f 2 volume).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_restrict_le f 2 volume K)
  calc ∫ x in K, ‖f x‖ ≤ √(volume.real K) * (eLpNorm f 2 (volume.restrict K)).toReal := by
        simpa only [hsqrt] using hfin
    _ ≤ √(volume.real K) * (eLpNorm f 2 volume).toReal := by gcongr

/-- Compact-set integrability of `|u|^p` for `u ∈ H¹(ℝⁿ)`. -/
theorem integrableOn_powerNonlin_of_isCompact {n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp : IsAdmissibleExponent n p) (u : H1Space n) {K : Set (Space n)} (hK : IsCompact K) :
    IntegrableOn (fun x ↦ |h1ValueL n u x| ^ p) K volume := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
  exact ((memLp_powerNonlin_two hn hp u).restrict K).integrable one_le_two

/-- Compact-set integral bound `∫_K |u|^p ≤ √(vol K) ‖|u|^p‖_{L²}` for `u ∈ H¹(ℝⁿ)`. -/
theorem setIntegral_abs_rpow_le {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    (u : H1Space n) {K : Set (Space n)} (hK : IsCompact K) :
    ∫ x in K, |h1ValueL n u x| ^ p ≤ √(volume.real K) * ‖powerNonlinL2 n p hn hp u‖ := by
  have hbound := setIntegral_norm_le_sqrt_measure_mul_eLpNorm (memLp_powerNonlin_two hn hp u) hK
  have hL2 : (eLpNorm (fun x ↦ |h1ValueL n u x| ^ p) 2 volume).toReal =
      ‖powerNonlinL2 n p hn hp u‖ := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq (powerNonlinL2_ae_eq hn hp u), toReal_eLpNorm]
  rw [hL2] at hbound
  refine hbound.trans_eq' ?_
  refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
  exact Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)

/-- Compact-set integrability of `u ∈ H¹(ℝⁿ)`. -/
theorem integrableOn_h1ValueL_of_isCompact {n : ℕ} (u : H1Space n) {K : Set (Space n)}
    (hK : IsCompact K) :
    IntegrableOn (h1ValueL n u : Space n → ℝ) K volume := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
  exact ((Lp.memLp (h1ValueL n u)).restrict K).integrable one_le_two

/-- Compact-set integral bound `∫_K |u| ≤ √(vol K) ‖u‖_{L²}` for `u ∈ H¹(ℝⁿ)`. -/
theorem setIntegral_abs_h1ValueL_le {n : ℕ} (u : H1Space n) {K : Set (Space n)}
    (hK : IsCompact K) :
    ∫ x in K, |h1ValueL n u x| ≤ √(volume.real K) * ‖h1ValueL n u‖ := by
  have hbound := setIntegral_norm_le_sqrt_measure_mul_eLpNorm (Lp.memLp (h1ValueL n u)) hK
  rw [← Lp.norm_def] at hbound
  simpa only [Real.norm_eq_abs] using hbound

end Papers.arxiv_2111_01433
