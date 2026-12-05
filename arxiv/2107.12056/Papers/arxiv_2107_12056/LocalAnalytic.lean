module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.SourceBounds

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Local Real-Analytic LPH Solutions Around Sonic Points

This module formalizes Section 2.5 (`\label{thm:Taylor}`, lines 1276–1309, and
`\label{prop:far-field}`, lines 1313–1326) of `Arxiv_v1.tex`,
summing the Larson-Penston-Hunter (LPH) formal Taylor series around every sonic parameter
$y_* \in [y_f(\gamma), y_F(\gamma)]$ for $\gamma \in (1, \frac{4}{3})$ into genuine real-analytic
local solutions of the self-similar Euler-Poisson system with a uniform half-radius
$\nu(\gamma) > 0$.

## Main declarations

- `lphLocalRho`, `lphLocalOmega`: local power-series density and relative-velocity profiles
  $\sum_{N=0}^\infty \rho_N (y - y_*)^N$ and $\sum_{N=0}^\infty \omega_N (y - y_*)^N$.
- `lphNu`, `lphNu_pos`, `two_mul_lphNu_lt_farFieldSonicPoint`: uniform half-radius
  $\nu(\gamma) > 0$ on $[y_f(\gamma), y_F(\gamma)]$ with $2 \nu(\gamma) < y_f(\gamma)$.
- `summable_abs_lphLocalRho`, `summable_abs_lphLocalOmega`, `hasFPowerSeriesOnBall_lphLocalRho`,
  `hasFPowerSeriesOnBall_lphLocalOmega`, `analyticOnNhd_lphLocalRho`,
  `analyticOnNhd_lphLocalOmega`, `lphLocalRho_pos`, `isClearedEulerPoissonSolOn_lphLocal`,
  `isSubsonicOn_lphLocal`, `isSupersonicOn_lphLocal`, `isSonicPoint_lphLocal_iff`,
  `isEulerPoissonSolOn_lphLocal_left`, `isEulerPoissonSolOn_lphLocal_right`: double-radius
  convergence, analyticity, sonic uniqueness, subsonic/supersonic sign regimes, and Euler-Poisson
  ODE satisfaction on $(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$.
- `continuousOn_lphLocalRho_uncurried`, `continuousOn_lphLocalOmega_uncurried`,
  `continuousOn_deriv_lphLocalRho_uncurried`, `continuousOn_deriv_lphLocalOmega_uncurried`,
  `exists_lphLocal_subsonic_lower_bound`: joint continuity in $(y_*, y)$ for the profiles and
  their $y$-derivatives via the Weierstrass M-test, and uniform subsonicity away from $y_*$.
- `lph_taylor_convergence`, `eqOn_lphLocal_of_hasFPowerSeriesAt_isLPHSeq`,
  `eqOn_lphLocal_of_analytic_clearedSol`: headline local convergence theorem
  (`\label{thm:Taylor}`) and local real-analytic uniqueness of LPH cleared solutions.
- `eqOn_lphLocal_farField`, `not_eqOn_lphLocalOmega_friedman`, `prop_lph_farField_and_friedman`,
  `witness_lphLocal`: far-field coincidence at $y_* = y_f(\gamma)$, non-coincidence with the
  Friedman solution at $y_* = y_F(\gamma)$ (`\label{prop:far-field}`), and concrete witness at
  $\gamma = 7/6$.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2107_12056

/-! ### 1. Local LPH Power-Series Profiles -/

section LocalProfiles

/-- Local LPH density power series
$\rho(y; y_*) = \sum_{N=0}^\infty \rho_N(\gamma, y_*)(y - y_*)^N$ around a sonic parameter
$y_*$. -/
def lphLocalRho (γ y_star y : ℝ) : ℝ :=
  ∑' N : ℕ, lphRhoCoeff γ y_star N * (y - y_star) ^ N

theorem lphLocalRho_def (γ y_star y : ℝ) :
    lphLocalRho γ y_star y = ∑' N : ℕ, lphRhoCoeff γ y_star N * (y - y_star) ^ N := rfl

@[simp, grind =]
theorem lphLocalRho_self (γ y_star : ℝ) :
    lphLocalRho γ y_star y_star = sonicRho0 γ y_star := by
  rw [lphLocalRho_def, tsum_eq_single 0 (fun N hN ↦ by simp [sub_self, zero_pow hN])]
  simp [lphRhoCoeff_zero]

/-- Local LPH relative-velocity power series
$\omega(y; y_*) = \sum_{N=0}^\infty \omega_N(\gamma, y_*)(y - y_*)^N$ around a sonic parameter
$y_*$. -/
def lphLocalOmega (γ y_star y : ℝ) : ℝ :=
  ∑' N : ℕ, lphOmegaCoeff γ y_star N * (y - y_star) ^ N

theorem lphLocalOmega_def (γ y_star y : ℝ) :
    lphLocalOmega γ y_star y = ∑' N : ℕ, lphOmegaCoeff γ y_star N * (y - y_star) ^ N := rfl

@[simp, grind =]
theorem lphLocalOmega_self (γ y_star : ℝ) :
    lphLocalOmega γ y_star y_star = sonicOmega0 γ y_star := by
  rw [lphLocalOmega_def, tsum_eq_single 0 (fun N hN ↦ by simp [sub_self, zero_pow hN])]
  simp [lphOmegaCoeff_zero]

end LocalProfiles

/-! ### 2. Scalar Power-Series Convergence, Termwise Derivative, and Joint Continuity Helpers -/

section PowerSeriesHelpers

private lemma abs_coeff_le_pow_of_three_halves {a : ℕ → ℝ} {C : ℝ} (hC : 1 < C)
    (ha : ∀ N : ℕ, 2 ≤ N → |a N| ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / (N : ℝ) ^ 3) :
    (∀ N : ℕ, 2 ≤ N → |a N| ≤ C ^ N) ∧
    (∀ N : ℕ, 2 ≤ N → |((N : ℝ) + 1) * a (N + 1)| ≤ C ^ N) := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      exact one_le_pow₀ h1
    calc
      |a N| ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / (N : ℝ) ^ 3 := ha N hN
      _ ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hN_ge1
      _ = C ^ ((N : ℝ) - (3 / 2 : ℝ)) := div_one _
      _ ≤ C ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hC.le (by linarith)
      _ = C ^ N := Real.rpow_natCast C N
  · have hN1 : 2 ≤ N + 1 := by omega
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsq_ge1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [abs_mul, abs_of_pos hpos]
    calc
      ((N : ℝ) + 1) * |a (N + 1)|
        ≤ ((N : ℝ) + 1) * (C ^ (((N + 1 : ℕ) : ℝ) - (3 / 2 : ℝ)) / ((N + 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (ha (N + 1) hN1) hpos.le
      _ = C ^ ((N : ℝ) - (1 / 2 : ℝ)) / ((N : ℝ) + 1) ^ 2 := by
          rw [hcast, show (N : ℝ) + 1 - (3 / 2 : ℝ) = (N : ℝ) - (1 / 2 : ℝ) by ring]
          field_simp [hpos.ne']
      _ ≤ C ^ ((N : ℝ) - (1 / 2 : ℝ)) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq_ge1
      _ = C ^ ((N : ℝ) - (1 / 2 : ℝ)) := div_one _
      _ ≤ C ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hC.le (by linarith)
      _ = C ^ N := Real.rpow_natCast C N

private lemma summable_abs_of_pow_bound {b : ℕ → ℝ} {C y_star y : ℝ} (hC : 0 < C)
    (hb : ∀ N : ℕ, 2 ≤ N → |b N| ≤ C ^ N) (hy : |y - y_star| < 1 / C) :
    Summable fun N : ℕ ↦ |b N * (y - y_star) ^ N| := by
  set q : ℝ := C * |y - y_star|
  have hq_nn : 0 ≤ q := mul_nonneg hC.le (abs_nonneg _)
  have hq_lt : q < 1 := by
    calc
      q = C * |y - y_star| := rfl
      _ < C * (1 / C) := mul_lt_mul_of_pos_left hy hC
      _ = 1 := mul_one_div_cancel hC.ne'
  have hgeom : Summable fun k : ℕ ↦ q ^ (k + 2) :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hq_nn hq_lt)
  refine (summable_nat_add_iff 2).mp (.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hgeom)
  rw [abs_mul, abs_pow]
  calc
    |b (k + 2)| * |y - y_star| ^ (k + 2)
      ≤ C ^ (k + 2) * |y - y_star| ^ (k + 2) :=
        mul_le_mul_of_nonneg_right (hb (k + 2) (by omega)) (pow_nonneg (abs_nonneg _) _)
    _ = q ^ (k + 2) := (mul_pow C |y - y_star| (k + 2)).symm

private lemma ofReal_inv_le_ofScalars_radius {b : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hb : ∀ N : ℕ, 2 ≤ N → |b N| ≤ C ^ N) :
    ENNReal.ofReal (1 / C) ≤ (FormalMultilinearSeries.ofScalars ℝ b).radius := by
  let r_nn : ℝ≥0 := ⟨1 / C, by positivity⟩
  have hrad : (r_nn : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ b).radius := by
    refine FormalMultilinearSeries.le_radius_of_eventually_le _ 1 ?_
    refine Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    calc
      |b N| * (r_nn : ℝ) ^ N = |b N| * (1 / C) ^ N := rfl
      _ ≤ C ^ N * (1 / C) ^ N := mul_le_mul_of_nonneg_right (hb N hN) (by positivity)
      _ = (C * (1 / C)) ^ N := (mul_pow C (1 / C) N).symm
      _ = 1 := by rw [mul_one_div_cancel hC.ne', one_pow]
  rwa [ENNReal.ofReal_eq_coe_nnreal (by positivity)]

private lemma hasFPowerSeriesOnBall_tsum_of_pow_bound {b : ℕ → ℝ} {C y_star R : ℝ}
    (hC : 0 < C) (hb : ∀ N : ℕ, 2 ≤ N → |b N| ≤ C ^ N) (hR_pos : 0 < R) (hR_le : R ≤ 1 / C) :
    HasFPowerSeriesOnBall (fun y ↦ ∑' N : ℕ, b N * (y - y_star) ^ N)
      (FormalMultilinearSeries.ofScalars ℝ b) y_star (ENNReal.ofReal R) := by
  set p := FormalMultilinearSeries.ofScalars ℝ b
  have hR_en_pos : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR_pos
  have hR_le_rad : ENNReal.ofReal R ≤ p.radius :=
    (ENNReal.ofReal_le_ofReal hR_le).trans (ofReal_inv_le_ofScalars_radius hC hb)
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 (ENNReal.ofReal R) :=
    (p.hasFPowerSeriesOnBall (hR_en_pos.trans_le hR_le_rad)).mono hR_en_pos hR_le_rad
  have hsub := hp_ball.comp_sub y_star
  rw [zero_add] at hsub
  have hfun : (fun y : ℝ ↦ p.sum (y - y_star)) = fun y ↦ ∑' N : ℕ, b N * (y - y_star) ^ N := by
    ext y
    exact tsum_congr fun N ↦ by
      simpa [p, smul_eq_mul] using FormalMultilinearSeries.ofScalars_apply_eq b (y - y_star) N
  rwa [hfun] at hsub

private lemma mem_eball_of_mem_Ioo {y_star R y : ℝ} (hR : 0 < R)
    (hy : y ∈ Set.Ioo (y_star - R) (y_star + R)) :
    y ∈ Metric.eball y_star (ENNReal.ofReal R) := by
  rw [Metric.mem_eball, edist_dist, Real.dist_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr
    (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)

private lemma analyticOnNhd_tsum_of_pow_bound {b : ℕ → ℝ} {C y_star R : ℝ}
    (hC : 0 < C) (hb : ∀ N : ℕ, 2 ≤ N → |b N| ≤ C ^ N) (hR_pos : 0 < R) (hR_le : R ≤ 1 / C) :
    AnalyticOnNhd ℝ (fun y ↦ ∑' N : ℕ, b N * (y - y_star) ^ N)
      (Set.Ioo (y_star - R) (y_star + R)) := by
  have hball := hasFPowerSeriesOnBall_tsum_of_pow_bound (y_star := y_star) hC hb hR_pos hR_le
  exact fun y hy ↦ hball.analyticAt_of_mem (mem_eball_of_mem_Ioo hR_pos hy)

private lemma deriv_tsum_of_pow_bound {b : ℕ → ℝ} {C y_star R : ℝ}
    (hC : 0 < C) (hb : ∀ N : ℕ, 2 ≤ N → |b N| ≤ C ^ N)
    (hb' : ∀ N : ℕ, 2 ≤ N → |((N : ℝ) + 1) * b (N + 1)| ≤ C ^ N)
    (hR_pos : 0 < R) (hR_le : R ≤ 1 / C) :
    ∀ y ∈ Set.Ioo (y_star - R) (y_star + R),
      deriv (fun z ↦ ∑' N : ℕ, b N * (z - y_star) ^ N) y =
        ∑' N : ℕ, ((N : ℝ) + 1) * b (N + 1) * (y - y_star) ^ N := by
  set I := Set.Ioo (y_star - R) (y_star + R)
  set f : ℝ → ℝ := fun z ↦ ∑' N : ℕ, b N * (z - y_star) ^ N
  set df : ℝ → ℝ := fun z ↦ ∑' N : ℕ, ((N : ℝ) + 1) * b (N + 1) * (z - y_star) ^ N
  have hf_an : AnalyticOnNhd ℝ f I := analyticOnNhd_tsum_of_pow_bound hC hb hR_pos hR_le
  have hdf_an : AnalyticOnNhd ℝ df I := analyticOnNhd_tsum_of_pow_bound hC hb' hR_pos hR_le
  have hderiv_an : AnalyticOnNhd ℝ (deriv f) I := fun z hz ↦ (hf_an z hz).deriv
  have hs1 : HasFPowerSeriesAt (deriv f)
      (FormalMultilinearSeries.ofScalars ℝ fun N ↦ ((N : ℝ) + 1) * b (N + 1)) y_star :=
    hasFPowerSeriesAt_deriv_ofScalars
      (hasFPowerSeriesOnBall_tsum_of_pow_bound hC hb hR_pos hR_le).hasFPowerSeriesAt
  have hs2 : HasFPowerSeriesAt df
      (FormalMultilinearSeries.ofScalars ℝ fun N ↦ ((N : ℝ) + 1) * b (N + 1)) y_star :=
    (hasFPowerSeriesOnBall_tsum_of_pow_bound hC hb' hR_pos hR_le).hasFPowerSeriesAt
  have hev : deriv f =ᶠ[𝓝 y_star] df :=
    (hasFPowerSeriesAt_iff'.mp hs1).mp
      ((hasFPowerSeriesAt_iff'.mp hs2).mono fun _ h2 h1 ↦ h1.unique h2)
  have hy_mem : y_star ∈ I := ⟨by linarith, by linarith⟩
  exact fun y hy ↦ hderiv_an.eqOn_of_preconnected_of_eventuallyEq hdf_an isPreconnected_Ioo
    hy_mem hev hy

private lemma continuousOn_tsum_uncurried_of_pow_bound {B : ℝ → ℕ → ℝ} {a₀ b₀ C r : ℝ}
    (hab : a₀ ≤ b₀) (hC : 0 < C) (hr_le : r ≤ 1 / (2 * C))
    (hcont : ∀ N : ℕ, ContinuousOn (fun y_star ↦ B y_star N) (Set.Icc a₀ b₀))
    (hb : ∀ y_star ∈ Set.Icc a₀ b₀, ∀ N : ℕ, 2 ≤ N → |B y_star N| ≤ C ^ N) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∑' N : ℕ, B p.1 N * (p.2 - p.1) ^ N)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a₀ b₀ ∧ |p.2 - p.1| ≤ r} := by
  set J := Set.Icc a₀ b₀
  set K := {p : ℝ × ℝ | p.1 ∈ J ∧ |p.2 - p.1| ≤ r}
  obtain ⟨y₀, _, hmax0⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) (hcont 0).abs
  obtain ⟨y₁, _, hmax1⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) (hcont 1).abs
  let u : ℕ → ℝ := fun N ↦
    if N = 0 then |B y₀ 0| else if N = 1 then |B y₁ 1| * r else (1 / 2 : ℝ) ^ N
  have hu_sum : Summable u := by
    refine (summable_nat_add_iff 2).mp ?_
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) :=
      (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    exact hgeom.congr fun k ↦ by simp [u]
  refine continuousOn_tsum (s := K) (fun N ↦ ?_) hu_sum (fun N p hp ↦ ?_)
  · exact ((hcont N).comp continuousOn_fst (fun p (hp : p ∈ K) ↦ hp.1)).mul
      ((continuousOn_snd.sub continuousOn_fst).pow N)
  · rcases hp with ⟨hp1, hp2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    rcases N with _ | _ | k
    · simpa [u] using isMaxOn_iff.mp hmax0 p.1 hp1
    · simpa [u] using mul_le_mul (isMaxOn_iff.mp hmax1 p.1 hp1) hp2 (abs_nonneg _) (abs_nonneg _)
    · simp only [u, Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
      have hr_le' : |p.2 - p.1| ≤ 1 / (2 * C) := hp2.trans hr_le
      calc
        |B p.1 (k + 2)| * |p.2 - p.1| ^ (k + 2)
          ≤ C ^ (k + 2) * (1 / (2 * C)) ^ (k + 2) :=
            mul_le_mul (hb p.1 hp1 (k + 2) (by omega))
              (pow_le_pow_left₀ (abs_nonneg _) hr_le' (k + 2)) (by positivity) (by positivity)
        _ = (C * (1 / (2 * C))) ^ (k + 2) := (mul_pow C (1 / (2 * C)) (k + 2)).symm
        _ = (1 / 2 : ℝ) ^ (k + 2) := by congr 1; field_simp [hC.ne']

end PowerSeriesHelpers

/-! ### 3. Uniform Half-Radius `lphNu` and Double-Radius Analytic & Sonic Properties -/

section UniformHalfRadius

/-- Explicit derivative formula for $y \mapsto G(y, \rho(y; y_*), \omega(y; y_*))$ along the
local LPH power-series solution. -/
def lphSonicGDerivExpr (γ y_star y : ℝ) : ℝ :=
  γ * (γ - 1) * (lphLocalRho γ y_star y) ^ (γ - 2) * deriv (lphLocalRho γ y_star) y -
    2 * y * (lphLocalOmega γ y_star y) ^ 2 -
    2 * y ^ 2 * lphLocalOmega γ y_star y * deriv (lphLocalOmega γ y_star) y

theorem lphSonicGDerivExpr_def (γ y_star y : ℝ) :
    lphSonicGDerivExpr γ y_star y =
      γ * (γ - 1) * (lphLocalRho γ y_star y) ^ (γ - 2) * deriv (lphLocalRho γ y_star) y -
        2 * y * (lphLocalOmega γ y_star y) ^ 2 -
        2 * y ^ 2 * lphLocalOmega γ y_star y * deriv (lphLocalOmega γ y_star) y := rfl

private lemma hasDerivAt_epG_lphLocal {γ y_star y C R : ℝ}
    (hC : 0 < C)
    (hb_ρ : ∀ N : ℕ, 2 ≤ N → |lphRhoCoeff γ y_star N| ≤ C ^ N)
    (hb_ω : ∀ N : ℕ, 2 ≤ N → |lphOmegaCoeff γ y_star N| ≤ C ^ N)
    (hR_pos : 0 < R) (hR_le : R ≤ 1 / C)
    (hy : y ∈ Set.Ioo (y_star - R) (y_star + R))
    (hρ_pos : 0 < lphLocalRho γ y_star y) :
    HasDerivAt (fun z ↦ epG γ z (lphLocalRho γ y_star z) (lphLocalOmega γ y_star z))
      (lphSonicGDerivExpr γ y_star y) y := by
  have hρ_an : AnalyticAt ℝ (lphLocalRho γ y_star) y :=
    analyticOnNhd_tsum_of_pow_bound hC hb_ρ hR_pos hR_le y hy
  have hω_an : AnalyticAt ℝ (lphLocalOmega γ y_star) y :=
    analyticOnNhd_tsum_of_pow_bound hC hb_ω hR_pos hR_le y hy
  have hdρ : HasDerivAt (lphLocalRho γ y_star) (deriv (lphLocalRho γ y_star) y) y :=
    hρ_an.differentiableAt.hasDerivAt
  have hdω : HasDerivAt (lphLocalOmega γ y_star) (deriv (lphLocalOmega γ y_star) y) y :=
    hω_an.differentiableAt.hasDerivAt
  have hdrpow : HasDerivAt (fun z ↦ (lphLocalRho γ y_star z) ^ (γ - 1))
      ((γ - 1) * (lphLocalRho γ y_star y) ^ (γ - 2) * deriv (lphLocalRho γ y_star) y) y := by
    simpa [show γ - 1 - 1 = γ - 2 by ring, mul_comm, mul_left_comm, mul_assoc] using
      hdρ.rpow_const (p := γ - 1) (Or.inl hρ_pos.ne')
  have hdy2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have hdω2 : HasDerivAt (fun z ↦ (lphLocalOmega γ y_star z) ^ 2)
      (2 * lphLocalOmega γ y_star y * deriv (lphLocalOmega γ y_star) y) y :=
    ((hdω.mul hdω).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ sq (lphLocalOmega γ y_star z))).congr_deriv
      (by ring)
  have hcomb := (hdrpow.const_mul γ).sub (hdy2.mul hdω2)
  refine (hcomb.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (epG_def _ _ _ _).symm)).congr_deriv ?_
  rw [lphSonicGDerivExpr_def]
  ring

/-- Existence of a uniform convergence and sonic-sign half-radius $\nu > 0$ for the LPH Taylor
series across $y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem exists_lphNu_spec {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ ν : ℝ, 0 < ν ∧ 2 * ν < farFieldSonicPoint γ ∧
      ∃ C : ℝ, 1 < C ∧ 3 * ν ≤ 1 / (2 * C) ∧
        (∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
          ∀ N : ℕ, 2 ≤ N →
            |lphRhoCoeff γ y_star N| ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / (N : ℝ) ^ 3 ∧
            |lphOmegaCoeff γ y_star N| ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / (N : ℝ) ^ 3) ∧
        (∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
          ∀ y ∈ Set.Icc (y_star - 2 * ν) (y_star + 2 * ν),
            0 < lphLocalRho γ y_star y ∧
            HasDerivAt (fun z ↦ epG γ z (lphLocalRho γ y_star z) (lphLocalOmega γ y_star z))
              (lphSonicGDerivExpr γ y_star y) y ∧
            lphSonicGDerivExpr γ y_star y ≤
              -farFieldSonicPoint γ * (friedmanOmega γ) ^ 2) := by
  set J := Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)
  have hab : farFieldSonicPoint γ ≤ friedmanSonicPoint γ :=
    (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le
  have hyf_pos : 0 < farFieldSonicPoint γ := farFieldSonicPoint_pos hγ1 hγ2
  obtain ⟨C, hC1, hC_ind⟩ :=
    exists_lphCoeff_induction_bound hγ1 hγ2 (α := 3 / 2) (by norm_num) (by norm_num)
  have hC0 : 0 < C := zero_lt_one.trans hC1
  have hpow_ρ : ∀ y_star ∈ J,
      (∀ N : ℕ, 2 ≤ N → |lphRhoCoeff γ y_star N| ≤ C ^ N) ∧
      (∀ N : ℕ, 2 ≤ N → |((N : ℝ) + 1) * lphRhoCoeff γ y_star (N + 1)| ≤ C ^ N) :=
    fun y_star hy ↦ abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy N hN).1
  have hpow_ω : ∀ y_star ∈ J,
      (∀ N : ℕ, 2 ≤ N → |lphOmegaCoeff γ y_star N| ≤ C ^ N) ∧
      (∀ N : ℕ, 2 ≤ N → |((N : ℝ) + 1) * lphOmegaCoeff γ y_star (N + 1)| ≤ C ^ N) :=
    fun y_star hy ↦ abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy N hN).2
  obtain ⟨M, hM_pos, hinit⟩ := exists_lphCoeff_initial_bound hγ1 hγ2
  set r₀ : ℝ := min (1 / (2 * C)) (farFieldSonicPoint γ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_le_2C : r₀ ≤ 1 / (2 * C) := min_le_left _ _
  have hr₀_le_yf : r₀ ≤ farFieldSonicPoint γ / 2 := min_le_right _ _
  have h1_2C_lt : 1 / (2 * C) < 1 / C :=
    one_div_lt_one_div_of_lt hC0 (by linarith)
  -- Step 1: Uniform continuity of `lphLocalRho` on `J ×ˢ [-r₀, r₀]` gives `r₁ > 0` with `ρ > 0`
  have hρ_cont_r0 : ContinuousOn (fun p : ℝ × ℝ ↦ lphLocalRho γ p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ J ∧ |p.2 - p.1| ≤ r₀} :=
    continuousOn_tsum_uncurried_of_pow_bound hab hC0 hr₀_le_2C
      (fun N ↦ continuousOn_lphRhoCoeff hγ1 hγ2 N) (fun y_star hy ↦ (hpow_ρ y_star hy).1)
  set sh : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.1 + q.2)
  have hsh_cont : Continuous sh := continuous_fst.prodMk (continuous_fst.add continuous_snd)
  have hsh_maps0 : Set.MapsTo sh (J ×ˢ Set.Icc (-r₀) r₀)
      {p : ℝ × ℝ | p.1 ∈ J ∧ |p.2 - p.1| ≤ r₀} :=
    fun q hq ↦ ⟨hq.1, by simpa [sh] using abs_le.mpr hq.2⟩
  have hu_ρ := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hρ_cont_r0.comp hsh_cont.continuousOn hsh_maps0)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.mp hu_ρ (1 / (2 * M)) (by positivity)
  set r₁ : ℝ := min r₀ (δ₁ / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by positivity)
  have hr₁_le_r0 : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_lt_δ1 : r₁ < δ₁ := (min_le_right _ _).trans_lt (by linarith)
  have hρ_lb : ∀ y_star ∈ J, ∀ y : ℝ, |y - y_star| ≤ r₁ →
      1 / (2 * M) ≤ lphLocalRho γ y_star y := by
    intro y_star hy y hy_dist
    have hh_r0 : y - y_star ∈ Set.Icc (-r₀) r₀ := abs_le.mp (hy_dist.trans hr₁_le_r0)
    have h0_r0 : (0 : ℝ) ∈ Set.Icc (-r₀) r₀ := ⟨by linarith, by linarith⟩
    have hd : dist (y_star, y - y_star) (y_star, (0 : ℝ)) < δ₁ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_lt hδ₁_pos (hy_dist.trans_lt hr₁_lt_δ1)
    have hclose := hδ₁ (y_star, y - y_star) ⟨hy, hh_r0⟩ (y_star, 0) ⟨hy, h0_r0⟩ hd
    simp only [Function.comp_apply, sh, add_sub_cancel, add_zero, Real.dist_eq,
      lphLocalRho_self] at hclose
    have hρ0_pos : 0 < sonicRho0 γ y_star := (hinit y_star hy).1
    have hρ0_inv : (sonicRho0 γ y_star)⁻¹ ≤ M := (hinit y_star hy).2.1
    have hρ0_ge : 1 / M ≤ sonicRho0 γ y_star := by
      rw [one_div, ← inv_inv (sonicRho0 γ y_star)]
      exact inv_anti₀ (inv_pos.mpr hρ0_pos) hρ0_inv
    have hhalf : 1 / (2 * M) + 1 / (2 * M) = 1 / M := by field_simp [hM_pos.ne']; ring
    linarith [(abs_lt.mp hclose).1]
  -- Step 2: Uniform continuity of `lphSonicGDerivExpr` on `J ×ˢ [-r₁, r₁]`
  set K₁ := {p : ℝ × ℝ | p.1 ∈ J ∧ |p.2 - p.1| ≤ r₁}
  have hr₁_le_2C : r₁ ≤ 1 / (2 * C) := hr₁_le_r0.trans hr₀_le_2C
  have hK1_sub_Ioo : ∀ p ∈ K₁, p.2 ∈ Set.Ioo (p.1 - 1 / C) (p.1 + 1 / C) := by
    rintro p ⟨_, hp2⟩
    have hlt : |p.2 - p.1| < 1 / C := (hp2.trans hr₁_le_2C).trans_lt h1_2C_lt
    exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hρ_cont1 : ContinuousOn (fun p : ℝ × ℝ ↦ lphLocalRho γ p.1 p.2) K₁ :=
    hρ_cont_r0.mono fun p hp ↦ ⟨hp.1, hp.2.trans hr₁_le_r0⟩
  have hω_cont1 : ContinuousOn (fun p : ℝ × ℝ ↦ lphLocalOmega γ p.1 p.2) K₁ :=
    continuousOn_tsum_uncurried_of_pow_bound hab hC0 hr₁_le_2C
      (fun N ↦ continuousOn_lphOmegaCoeff hγ1 hγ2 N) (fun y_star hy ↦ (hpow_ω y_star hy).1)
  have hdρ_cont1 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (lphLocalRho γ p.1) p.2) K₁ := by
    refine (continuousOn_tsum_uncurried_of_pow_bound hab hC0 hr₁_le_2C
      (fun N ↦ continuousOn_const.mul (continuousOn_lphRhoCoeff hγ1 hγ2 (N + 1)))
      (fun y_star hy ↦ (hpow_ρ y_star hy).2)).congr fun p hp ↦ ?_
    exact deriv_tsum_of_pow_bound hC0 (hpow_ρ p.1 hp.1).1 (hpow_ρ p.1 hp.1).2
      (by positivity) le_rfl p.2 (hK1_sub_Ioo p hp)
  have hdω_cont1 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (lphLocalOmega γ p.1) p.2) K₁ := by
    refine (continuousOn_tsum_uncurried_of_pow_bound hab hC0 hr₁_le_2C
      (fun N ↦ continuousOn_const.mul (continuousOn_lphOmegaCoeff hγ1 hγ2 (N + 1)))
      (fun y_star hy ↦ (hpow_ω y_star hy).2)).congr fun p hp ↦ ?_
    exact deriv_tsum_of_pow_bound hC0 (hpow_ω p.1 hp.1).1 (hpow_ω p.1 hp.1).2
      (by positivity) le_rfl p.2 (hK1_sub_Ioo p hp)
  have hρ_pos1 : ∀ p ∈ K₁, 0 < lphLocalRho γ p.1 p.2 := fun p hp ↦
    lt_of_lt_of_le (by positivity) (hρ_lb p.1 hp.1 p.2 hp.2)
  have hrpow_cont1 : ContinuousOn (fun p : ℝ × ℝ ↦ (lphLocalRho γ p.1 p.2) ^ (γ - 2)) K₁ :=
    hρ_cont1.rpow_const fun p hp ↦ Or.inl (hρ_pos1 p hp).ne'
  have hdG_cont1 : ContinuousOn (fun p : ℝ × ℝ ↦ lphSonicGDerivExpr γ p.1 p.2) K₁ := by
    simp only [lphSonicGDerivExpr]
    exact ((((continuousOn_const.mul hrpow_cont1).mul hdρ_cont1).sub
      ((continuousOn_const.mul continuousOn_snd).mul (hω_cont1.pow 2))).sub
      (((continuousOn_const.mul (continuousOn_snd.pow 2)).mul hω_cont1).mul hdω_cont1))
  have hsh_maps1 : Set.MapsTo sh (J ×ˢ Set.Icc (-r₁) r₁) K₁ :=
    fun q hq ↦ ⟨hq.1, by simpa [sh] using abs_le.mpr hq.2⟩
  have hu_dG := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hdG_cont1.comp hsh_cont.continuousOn hsh_maps1)
  set κ : ℝ := farFieldSonicPoint γ * (friedmanOmega γ) ^ 2
  have hωF_pos : 0 < friedmanOmega γ := friedmanOmega_pos hγ2
  have hκ_pos : 0 < κ := mul_pos hyf_pos (sq_pos_of_pos hωF_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hu_dG κ hκ_pos
  -- Step 3: Evaluate `lphSonicGDerivExpr γ y_star y_star ≤ -2 * κ`
  have hdG_center : ∀ y_star ∈ J, lphSonicGDerivExpr γ y_star y_star ≤ -2 * κ := by
    intro y_star hy
    have hy_pos : 0 < y_star := lt_of_lt_of_le hyf_pos hy.1
    have hρ0_pos : 0 < sonicRho0 γ y_star := sonicRho0_pos hγ1 hγ2 hy
    have hy_mem_C : y_star ∈ Set.Ioo (y_star - 1 / C) (y_star + 1 / C) :=
      ⟨by linarith [one_div_pos.mpr hC0], by linarith [one_div_pos.mpr hC0]⟩
    have hdρ0 : deriv (lphLocalRho γ y_star) y_star = lphRho1 γ y_star := by
      have hts := deriv_tsum_of_pow_bound hC0 (hpow_ρ y_star hy).1 (hpow_ρ y_star hy).2
        (one_div_pos.mpr hC0) le_rfl y_star hy_mem_C
      rw [show lphLocalRho γ y_star = fun z ↦ ∑' N : ℕ, lphRhoCoeff γ y_star N * (z - y_star) ^ N
          from funext (lphLocalRho_def γ y_star), hts,
        tsum_eq_single 0 (fun N hN ↦ by simp [sub_self, zero_pow hN])]
      simp [lphRhoCoeff_one]
    have hdω0 : deriv (lphLocalOmega γ y_star) y_star = lphOmega1 γ y_star := by
      have hts := deriv_tsum_of_pow_bound hC0 (hpow_ω y_star hy).1 (hpow_ω y_star hy).2
        (one_div_pos.mpr hC0) le_rfl y_star hy_mem_C
      rw [show lphLocalOmega γ y_star =
          fun z ↦ ∑' N : ℕ, lphOmegaCoeff γ y_star N * (z - y_star) ^ N
          from funext (lphLocalOmega_def γ y_star), hts,
        tsum_eq_single 0 (fun N hN ↦ by simp [sub_self, zero_pow hN])]
      simp [lphOmegaCoeff_one]
    have heq_G1 : lphSonicGDerivExpr γ y_star y_star =
        sonicGCoeff γ y_star (lphRhoCoeff γ y_star) (lphOmegaCoeff γ y_star) 1 := by
      rw [lphSonicGDerivExpr, lphLocalRho_self, lphLocalOmega_self, hdρ0, hdω0,
        sonicGCoeff_one γ y_star (lphOmegaCoeff γ y_star)
          (by simpa [lphRhoCoeff_zero] using hρ0_pos)]
      simp only [lphRhoCoeff_zero, lphOmegaCoeff_zero, lphRhoCoeff_one, lphOmegaCoeff_one]
      ring
    have hG0 : epG γ y_star (lphRhoCoeff γ y_star 0) (lphOmegaCoeff γ y_star 0) = 0 := by
      simpa [lphRhoCoeff_zero, lphOmegaCoeff_zero] using epG_sonicPair hγ1 hγ2 hy
    rw [heq_G1, sonicGCoeff_one_eq_sonicDetCN
      (by simpa [lphRhoCoeff_zero] using hρ0_pos) hG0]
    simp only [lphRhoCoeff_zero, lphOmegaCoeff_zero, lphRhoCoeff_one, lphOmegaCoeff_one]
    have hR : y_star * lphRho1 γ y_star / sonicRho0 γ y_star =
        sonicBranchR1 γ (sonicOmega0 γ y_star) := by
      rw [lphRho1_def, lphR1_def]
      field_simp [hy_pos.ne', hρ0_pos.ne']
    have hW : y_star * lphOmega1 γ y_star = sonicBranchW1 γ (sonicOmega0 γ y_star) := by
      rw [lphOmega1_def, lphW1_def, mul_div_cancel₀ _ hy_pos.ne']
    rw [hR, hW]
    have hω_mem := sonicOmega0_mem_Icc hγ1 hγ2 hy
    have hω_mem' : sonicOmega0 γ y_star ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := by
      rwa [friedmanOmega_def, farFieldOmega_def] at hω_mem
    have hdet_lt := sonicDetCN_branch1_lt hγ1 hγ2 hω_mem'
    have hω_sq_ge : (friedmanOmega γ) ^ 2 ≤ (sonicOmega0 γ y_star) ^ 2 :=
      pow_le_pow_left₀ hωF_pos.le hω_mem.1 2
    have hdet_le :
        sonicDetCN γ (sonicOmega0 γ y_star) (sonicBranchR1 γ (sonicOmega0 γ y_star))
          (sonicBranchW1 γ (sonicOmega0 γ y_star)) ≤ -2 * (friedmanOmega γ) ^ 2 := by
      linarith
    calc
      y_star * sonicDetCN γ (sonicOmega0 γ y_star) (sonicBranchR1 γ (sonicOmega0 γ y_star))
          (sonicBranchW1 γ (sonicOmega0 γ y_star))
        ≤ y_star * (-2 * (friedmanOmega γ) ^ 2) := mul_le_mul_of_nonneg_left hdet_le hy_pos.le
      _ ≤ farFieldSonicPoint γ * (-2 * (friedmanOmega γ) ^ 2) :=
          mul_le_mul_of_nonpos_right hy.1 (by nlinarith)
      _ = -2 * κ := by dsimp [κ]; ring
  -- Step 4: Set `ν := min (r₁ / 4) (δ₂ / 4)`
  set ν : ℝ := min (r₁ / 4) (δ₂ / 4)
  have hν_pos : 0 < ν := lt_min (by positivity) (by positivity)
  have h3ν_lt_r1 : 3 * ν < r₁ := by linarith [min_le_left (r₁ / 4) (δ₂ / 4)]
  have h3ν_lt_δ2 : 3 * ν < δ₂ := by linarith [min_le_right (r₁ / 4) (δ₂ / 4)]
  have h2ν_lt_yf : 2 * ν < farFieldSonicPoint γ := by
    linarith [h3ν_lt_r1, hr₁_le_r0, hr₀_le_yf]
  have h3ν_le_2C : 3 * ν ≤ 1 / (2 * C) := h3ν_lt_r1.le.trans hr₁_le_2C
  refine ⟨ν, hν_pos, h2ν_lt_yf, C, hC1, h3ν_le_2C, hC_ind, fun y_star hy y hy_Icc ↦ ?_⟩
  have habs_2ν : |y - y_star| ≤ 2 * ν :=
    abs_le.mpr ⟨by linarith [hy_Icc.1], by linarith [hy_Icc.2]⟩
  have habs_r1 : |y - y_star| ≤ r₁ := habs_2ν.trans (by linarith)
  have hρ_pos_y : 0 < lphLocalRho γ y_star y :=
    lt_of_lt_of_le (by positivity) (hρ_lb y_star hy y habs_r1)
  have hy_mem_C : y ∈ Set.Ioo (y_star - 1 / C) (y_star + 1 / C) :=
    hK1_sub_Ioo (y_star, y) ⟨hy, habs_r1⟩
  have hderiv_G := hasDerivAt_epG_lphLocal hC0 (hpow_ρ y_star hy).1 (hpow_ω y_star hy).1
    (one_div_pos.mpr hC0) le_rfl hy_mem_C hρ_pos_y
  have hh_r1 : y - y_star ∈ Set.Icc (-r₁) r₁ := abs_le.mp habs_r1
  have h0_r1 : (0 : ℝ) ∈ Set.Icc (-r₁) r₁ := ⟨by linarith, by linarith⟩
  have hd : dist (y_star, y - y_star) (y_star, (0 : ℝ)) < δ₂ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt hδ₂_pos (habs_2ν.trans_lt (by linarith))
  have hclose := hδ₂ (y_star, y - y_star) ⟨hy, hh_r1⟩ (y_star, 0) ⟨hy, h0_r1⟩ hd
  simp only [Function.comp_apply, sh, add_sub_cancel, add_zero, Real.dist_eq] at hclose
  have hdG_le : lphSonicGDerivExpr γ y_star y ≤ -κ := by
    linarith [(abs_lt.mp hclose).2, hdG_center y_star hy]
  exact ⟨hρ_pos_y, hderiv_G, by simpa [κ, neg_mul] using hdG_le⟩

/-- Uniform local convergence and sonic-sign half-radius $\nu(\gamma) > 0$ for the LPH Taylor
series across $y_* \in [y_f(\gamma), y_F(\gamma)]$ when $\gamma \in (1, \frac{4}{3})$ (and $0$
outside $(1, \frac{4}{3})$). -/
def lphNu (γ : ℝ) : ℝ :=
  if h : 1 < γ ∧ γ < 4 / 3 then Classical.choose (exists_lphNu_spec h.1 h.2) else 0

theorem lphNu_def (γ : ℝ) :
    lphNu γ =
      if h : 1 < γ ∧ γ < 4 / 3 then Classical.choose (exists_lphNu_spec h.1 h.2) else 0 := rfl

private lemma lphNu_spec {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < lphNu γ ∧ 2 * lphNu γ < farFieldSonicPoint γ ∧
      ∃ C : ℝ, 1 < C ∧ 3 * lphNu γ ≤ 1 / (2 * C) ∧
        (∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
          ∀ N : ℕ, 2 ≤ N →
            |lphRhoCoeff γ y_star N| ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / (N : ℝ) ^ 3 ∧
            |lphOmegaCoeff γ y_star N| ≤ C ^ ((N : ℝ) - (3 / 2 : ℝ)) / (N : ℝ) ^ 3) ∧
        (∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
          ∀ y ∈ Set.Icc (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ),
            0 < lphLocalRho γ y_star y ∧
            HasDerivAt (fun z ↦ epG γ z (lphLocalRho γ y_star z) (lphLocalOmega γ y_star z))
              (lphSonicGDerivExpr γ y_star y) y ∧
            lphSonicGDerivExpr γ y_star y ≤
              -farFieldSonicPoint γ * (friedmanOmega γ) ^ 2) := by
  have hnu : lphNu γ = Classical.choose (exists_lphNu_spec hγ1 hγ2) := by
    rw [lphNu_def]
    split_ifs with h
    · rfl
    · exact absurd ⟨hγ1, hγ2⟩ h
  rw [hnu]
  exact Classical.choose_spec (exists_lphNu_spec hγ1 hγ2)

/-- Strict positivity $0 < \nu(\gamma)$ for $\gamma \in (1, \frac{4}{3})$. -/
theorem lphNu_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) : 0 < lphNu γ :=
  (lphNu_spec hγ1 hγ2).1

/-- Double-radius origin separation $2 \nu(\gamma) < y_f(\gamma)$ for
$\gamma \in (1, \frac{4}{3})$. -/
theorem two_mul_lphNu_lt_farFieldSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    2 * lphNu γ < farFieldSonicPoint γ :=
  (lphNu_spec hγ1 hγ2).2.1

/-- Single-radius origin separation $\nu(\gamma) < y_f(\gamma)$ for
$\gamma \in (1, \frac{4}{3})$. -/
theorem lphNu_lt_farFieldSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    lphNu γ < farFieldSonicPoint γ := by
  linarith [lphNu_pos hγ1 hγ2, two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2]

/-- Absolute convergence of the LPH density series on
$(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem summable_abs_lphLocalRho {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :
    Summable fun N : ℕ ↦ |lphRhoCoeff γ y_star N * (y - y_star) ^ N| := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  have hb := (abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy_star N hN).1).1
  have hlt : |y - y_star| < 1 / C := by
    have habs : |y - y_star| < 2 * lphNu γ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1_2C : 1 / (2 * C) < 1 / C := one_div_lt_one_div_of_lt hC0 (by linarith)
    linarith
  exact summable_abs_of_pow_bound hC0 hb hlt

/-- Absolute convergence of the LPH velocity series on
$(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem summable_abs_lphLocalOmega {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :
    Summable fun N : ℕ ↦ |lphOmegaCoeff γ y_star N * (y - y_star) ^ N| := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  have hb := (abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy_star N hN).2).1
  have hlt : |y - y_star| < 1 / C := by
    have habs : |y - y_star| < 2 * lphNu γ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1_2C : 1 / (2 * C) < 1 / C := one_div_lt_one_div_of_lt hC0 (by linarith)
    linarith
  exact summable_abs_of_pow_bound hC0 hb hlt

/-- Power-series representation of `lphLocalRho γ y_star` on the open ball of radius
$2\nu(\gamma)$ around $y_*$. -/
theorem hasFPowerSeriesOnBall_lphLocalRho {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    HasFPowerSeriesOnBall (lphLocalRho γ y_star)
      (FormalMultilinearSeries.ofScalars ℝ (lphRhoCoeff γ y_star))
      y_star (ENNReal.ofReal (2 * lphNu γ)) := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  have hb := (abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy_star N hN).1).1
  have h2ν_le : 2 * lphNu γ ≤ 1 / C := by
    have h1_2C : 1 / (2 * C) ≤ 1 / C := (one_div_lt_one_div_of_lt hC0 (by linarith)).le
    linarith
  exact hasFPowerSeriesOnBall_tsum_of_pow_bound hC0 hb (by positivity) h2ν_le

/-- Power-series representation of `lphLocalOmega γ y_star` on the open ball of radius
$2\nu(\gamma)$ around $y_*$. -/
theorem hasFPowerSeriesOnBall_lphLocalOmega {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    HasFPowerSeriesOnBall (lphLocalOmega γ y_star)
      (FormalMultilinearSeries.ofScalars ℝ (lphOmegaCoeff γ y_star))
      y_star (ENNReal.ofReal (2 * lphNu γ)) := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  have hb := (abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy_star N hN).2).1
  have h2ν_le : 2 * lphNu γ ≤ 1 / C := by
    have h1_2C : 1 / (2 * C) ≤ 1 / C := (one_div_lt_one_div_of_lt hC0 (by linarith)).le
    linarith
  exact hasFPowerSeriesOnBall_tsum_of_pow_bound hC0 hb (by positivity) h2ν_le

/-- Germ power-series representation of `lphLocalRho γ y_star` at $y_*$. -/
theorem hasFPowerSeriesAt_lphLocalRho {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    HasFPowerSeriesAt (lphLocalRho γ y_star)
      (FormalMultilinearSeries.ofScalars ℝ (lphRhoCoeff γ y_star)) y_star :=
  (hasFPowerSeriesOnBall_lphLocalRho hγ1 hγ2 hy_star).hasFPowerSeriesAt

/-- Germ power-series representation of `lphLocalOmega γ y_star` at $y_*$. -/
theorem hasFPowerSeriesAt_lphLocalOmega {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    HasFPowerSeriesAt (lphLocalOmega γ y_star)
      (FormalMultilinearSeries.ofScalars ℝ (lphOmegaCoeff γ y_star)) y_star :=
  (hasFPowerSeriesOnBall_lphLocalOmega hγ1 hγ2 hy_star).hasFPowerSeriesAt

/-- Real analyticity of `lphLocalRho γ y_star` on $(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem analyticOnNhd_lphLocalRho {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    AnalyticOnNhd ℝ (lphLocalRho γ y_star)
      (Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :=
  fun _ hy ↦ (hasFPowerSeriesOnBall_lphLocalRho hγ1 hγ2 hy_star).analyticAt_of_mem
    (mem_eball_of_mem_Ioo (mul_pos zero_lt_two (lphNu_pos hγ1 hγ2)) hy)

/-- Real analyticity of `lphLocalOmega γ y_star` on $(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem analyticOnNhd_lphLocalOmega {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    AnalyticOnNhd ℝ (lphLocalOmega γ y_star)
      (Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :=
  fun _ hy ↦ (hasFPowerSeriesOnBall_lphLocalOmega hγ1 hγ2 hy_star).analyticAt_of_mem
    (mem_eball_of_mem_Ioo (mul_pos zero_lt_two (lphNu_pos hγ1 hγ2)) hy)

/-- Termwise derivative series for `lphLocalRho γ y_star` on
$(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem deriv_lphLocalRho_eq_tsum {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :
    deriv (lphLocalRho γ y_star) y =
      ∑' N : ℕ, ((N : ℝ) + 1) * lphRhoCoeff γ y_star (N + 1) * (y - y_star) ^ N := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  obtain ⟨hb, hb'⟩ :=
    abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy_star N hN).1
  have h2ν_le : 2 * lphNu γ ≤ 1 / C := by
    have h1_2C : 1 / (2 * C) ≤ 1 / C := (one_div_lt_one_div_of_lt hC0 (by linarith)).le
    linarith
  exact deriv_tsum_of_pow_bound hC0 hb hb' (by positivity) h2ν_le y hy

/-- Termwise derivative series for `lphLocalOmega γ y_star` on
$(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem deriv_lphLocalOmega_eq_tsum {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :
    deriv (lphLocalOmega γ y_star) y =
      ∑' N : ℕ, ((N : ℝ) + 1) * lphOmegaCoeff γ y_star (N + 1) * (y - y_star) ^ N := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  obtain ⟨hb, hb'⟩ :=
    abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy_star N hN).2
  have h2ν_le : 2 * lphNu γ ≤ 1 / C := by
    have h1_2C : 1 / (2 * C) ≤ 1 / C := (one_div_lt_one_div_of_lt hC0 (by linarith)).le
    linarith
  exact deriv_tsum_of_pow_bound hC0 hb hb' (by positivity) h2ν_le y hy

/-- First derivative of `lphLocalRho γ y_star` at the sonic point $y_*$. -/
@[simp, grind =]
theorem deriv_lphLocalRho_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    deriv (lphLocalRho γ y_star) y_star = lphRho1 γ y_star := by
  have hν := lphNu_pos hγ1 hγ2
  rw [deriv_lphLocalRho_eq_tsum hγ1 hγ2 hy_star ⟨by linarith, by linarith⟩,
    tsum_eq_single 0 (fun N hN ↦ by simp [sub_self, zero_pow hN])]
  simp [lphRhoCoeff_one]

/-- First derivative of `lphLocalOmega γ y_star` at the sonic point $y_*$. -/
@[simp, grind =]
theorem deriv_lphLocalOmega_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    deriv (lphLocalOmega γ y_star) y_star = lphOmega1 γ y_star := by
  have hν := lphNu_pos hγ1 hγ2
  rw [deriv_lphLocalOmega_eq_tsum hγ1 hγ2 hy_star ⟨by linarith, by linarith⟩,
    tsum_eq_single 0 (fun N hN ↦ by simp [sub_self, zero_pow hN])]
  simp [lphOmegaCoeff_one]

/-- Strict positivity $0 < \rho(y; y_*)$ on $[y_* - 2\nu(\gamma), y_* + 2\nu(\gamma)]$. -/
theorem lphLocalRho_pos_of_mem_Icc {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Icc (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :
    0 < lphLocalRho γ y_star y := by
  obtain ⟨_, _, _, _, _, _, hpt⟩ := lphNu_spec hγ1 hγ2
  exact (hpt y_star hy_star y hy).1

/-- Strict positivity $0 < \rho(y; y_*)$ on $(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem lphLocalRho_pos {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :
    0 < lphLocalRho γ y_star y :=
  lphLocalRho_pos_of_mem_Icc hγ1 hγ2 hy_star ⟨hy.1.le, hy.2.le⟩

/-- `(lphLocalRho γ y_star, lphLocalOmega γ y_star)` solves the cleared-denominator self-similar
Euler-Poisson system on $(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem isClearedEulerPoissonSolOn_lphLocal {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsClearedEulerPoissonSolOn γ (Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ))
      (lphLocalRho γ y_star) (lphLocalOmega γ y_star) := by
  have hν := lphNu_pos hγ1 hγ2
  have hy_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1
  exact isClearedEulerPoissonSolOn_of_epCoeffEq isPreconnected_Ioo ⟨by linarith, by linarith⟩
    (analyticOnNhd_lphLocalRho hγ1 hγ2 hy_star)
    (analyticOnNhd_lphLocalOmega hγ1 hγ2 hy_star)
    (fun y hy ↦ lphLocalRho_pos hγ1 hγ2 hy_star hy)
    (hasFPowerSeriesAt_lphLocalRho hγ1 hγ2 hy_star)
    (hasFPowerSeriesAt_lphLocalOmega hγ1 hγ2 hy_star)
    hy_pos.ne' (epCoeffEq_lphCoeff hγ1 hγ2 hy_star)

/-- Quantitative linear subsonic lower bound on $[y_* - 2\nu(\gamma), y_*]$:
$y_f(\gamma) \omega_F(\gamma)^2 (y_* - y) \le G(y, \rho(y; y_*), \omega(y; y_*))$. -/
theorem epG_lphLocal_lower_bound_left {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Icc (y_star - 2 * lphNu γ) y_star) :
    farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * (y_star - y) ≤
      epG γ y (lphLocalRho γ y_star y) (lphLocalOmega γ y_star y) := by
  obtain ⟨hν, _, _, _, _, _, hpt⟩ := lphNu_spec hγ1 hγ2
  set G_fn : ℝ → ℝ := fun z ↦ epG γ z (lphLocalRho γ y_star z) (lphLocalOmega γ y_star z)
  have hG0 : G_fn y_star = 0 := by
    simpa [G_fn, lphLocalRho_self, lphLocalOmega_self] using epG_sonicPair hγ1 hγ2 hy_star
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · simp [epG_sonicPair hγ1 hγ2 hy_star]
  · have hsub : Set.Icc y y_star ⊆ Set.Icc (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
      fun z hz ↦ ⟨hy.1.trans hz.1, hz.2.trans (by linarith)⟩
    have hcont : ContinuousOn G_fn (Set.Icc y y_star) := fun z hz ↦
      (hpt y_star hy_star z (hsub hz)).2.1.continuousAt.continuousWithinAt
    have hder : ∀ z ∈ Set.Ioo y y_star, HasDerivAt G_fn (lphSonicGDerivExpr γ y_star z) z :=
      fun z hz ↦ (hpt y_star hy_star z (hsub ⟨hz.1.le, hz.2.le⟩)).2.1
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G_fn (lphSonicGDerivExpr γ y_star)
      hlt hcont hder
    have hc_le := (hpt y_star hy_star c (hsub ⟨hc_mem.1.le, hc_mem.2.le⟩)).2.2
    have hpos : 0 < y_star - y := sub_pos.mpr hlt
    have hslope : G_fn y_star - G_fn y = lphSonicGDerivExpr γ y_star c * (y_star - y) :=
      ((eq_div_iff hpos.ne').mp hc_eq).symm
    rw [hG0, zero_sub] at hslope
    have hmul := mul_le_mul_of_nonneg_right hc_le hpos.le
    linarith

/-- Quantitative linear supersonic upper bound on $[y_*, y_* + 2\nu(\gamma)]$:
$G(y, \rho(y; y_*), \omega(y; y_*)) \le -y_f(\gamma) \omega_F(\gamma)^2 (y - y_*)$. -/
theorem epG_lphLocal_upper_bound_right {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Icc y_star (y_star + 2 * lphNu γ)) :
    epG γ y (lphLocalRho γ y_star y) (lphLocalOmega γ y_star y) ≤
      -farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * (y - y_star) := by
  obtain ⟨hν, _, _, _, _, _, hpt⟩ := lphNu_spec hγ1 hγ2
  set G_fn : ℝ → ℝ := fun z ↦ epG γ z (lphLocalRho γ y_star z) (lphLocalOmega γ y_star z)
  have hG0 : G_fn y_star = 0 := by
    simpa [G_fn, lphLocalRho_self, lphLocalOmega_self] using epG_sonicPair hγ1 hγ2 hy_star
  rcases eq_or_lt_of_le hy.1 with h_eq | hlt
  · subst h_eq; simp [epG_sonicPair hγ1 hγ2 hy_star]
  · have hsub : Set.Icc y_star y ⊆ Set.Icc (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
      fun z hz ↦ ⟨(by linarith : y_star - 2 * lphNu γ ≤ y_star).trans hz.1, hz.2.trans hy.2⟩
    have hcont : ContinuousOn G_fn (Set.Icc y_star y) := fun z hz ↦
      (hpt y_star hy_star z (hsub hz)).2.1.continuousAt.continuousWithinAt
    have hder : ∀ z ∈ Set.Ioo y_star y, HasDerivAt G_fn (lphSonicGDerivExpr γ y_star z) z :=
      fun z hz ↦ (hpt y_star hy_star z (hsub ⟨hz.1.le, hz.2.le⟩)).2.1
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G_fn (lphSonicGDerivExpr γ y_star)
      hlt hcont hder
    have hc_le := (hpt y_star hy_star c (hsub ⟨hc_mem.1.le, hc_mem.2.le⟩)).2.2
    have hpos : 0 < y - y_star := sub_pos.mpr hlt
    have hslope : G_fn y - G_fn y_star = lphSonicGDerivExpr γ y_star c * (y - y_star) :=
      ((eq_div_iff hpos.ne').mp hc_eq).symm
    rw [hG0, sub_zero] at hslope
    have hmul := mul_le_mul_of_nonneg_right hc_le hpos.le
    linarith

/-- $y_*$ is a sonic point of `(lphLocalRho γ y_star, lphLocalOmega γ y_star)`. -/
theorem isSonicPoint_lphLocal_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsSonicPoint γ y_star (lphLocalRho γ y_star) (lphLocalOmega γ y_star) := by
  rw [isSonicPoint_iff, lphLocalRho_self, lphLocalOmega_self]
  exact epG_sonicPair hγ1 hγ2 hy_star

/-- Strict subsonicity of `(lphLocalRho γ y_star, lphLocalOmega γ y_star)` on
$(y_* - 2\nu(\gamma), y_*)$. -/
theorem isSubsonicOn_lphLocal {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsSubsonicOn γ (Set.Ioo (y_star - 2 * lphNu γ) y_star)
      (lphLocalRho γ y_star) (lphLocalOmega γ y_star) := by
  intro y hy
  have hκ_pos : 0 < farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * (y_star - y) :=
    mul_pos (mul_pos (farFieldSonicPoint_pos hγ1 hγ2) (sq_pos_of_pos (friedmanOmega_pos hγ2)))
      (sub_pos.mpr hy.2)
  exact hκ_pos.trans_le (epG_lphLocal_lower_bound_left hγ1 hγ2 hy_star ⟨hy.1.le, hy.2.le⟩)

/-- Strict supersonicity of `(lphLocalRho γ y_star, lphLocalOmega γ y_star)` on
$(y_*, y_* + 2\nu(\gamma))$. -/
theorem isSupersonicOn_lphLocal {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsSupersonicOn γ (Set.Ioo y_star (y_star + 2 * lphNu γ))
      (lphLocalRho γ y_star) (lphLocalOmega γ y_star) := by
  intro y hy
  have hκ_neg : -farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * (y - y_star) < 0 := by
    have hpos : 0 < farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * (y - y_star) :=
      mul_pos (mul_pos (farFieldSonicPoint_pos hγ1 hγ2) (sq_pos_of_pos (friedmanOmega_pos hγ2)))
        (sub_pos.mpr hy.1)
    linarith
  exact (epG_lphLocal_upper_bound_right hγ1 hγ2 hy_star ⟨hy.1.le, hy.2.le⟩).trans_lt hκ_neg

/-- Unique sonic-point characterization on $(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$:
$y$ is a sonic point of `(lphLocalRho γ y_star, lphLocalOmega γ y_star)` if and only if
$y = y_*$. -/
theorem isSonicPoint_lphLocal_iff {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :
    IsSonicPoint γ y (lphLocalRho γ y_star) (lphLocalOmega γ y_star) ↔ y = y_star := by
  refine ⟨fun hsonic ↦ ?_,
    fun h_eq ↦ by rw [h_eq]; exact isSonicPoint_lphLocal_self hγ1 hγ2 hy_star⟩
  rcases lt_trichotomy y y_star with hlt | rfl | hgt
  · exact absurd (isSonicPoint_iff.mp hsonic)
      (isSubsonicOn_lphLocal hγ1 hγ2 hy_star y ⟨hy.1, hlt⟩).ne'
  · rfl
  · exact absurd (isSonicPoint_iff.mp hsonic)
      (isSupersonicOn_lphLocal hγ1 hγ2 hy_star y ⟨hgt, hy.2⟩).ne

/-- Non-sonic quotient Euler-Poisson ODE satisfaction on the left subsonic interval
$(y_* - 2\nu(\gamma), y_*)$. -/
theorem isEulerPoissonSolOn_lphLocal_left {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsEulerPoissonSolOn γ (Set.Ioo (y_star - 2 * lphNu γ) y_star)
      (lphLocalRho γ y_star) (lphLocalOmega γ y_star) := by
  have hν := lphNu_pos hγ1 hγ2
  have h2ν := two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2
  have hsub : Set.Ioo (y_star - 2 * lphNu γ) y_star ⊆
      Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
    fun y hy ↦ ⟨hy.1, hy.2.trans (by linarith)⟩
  refine ((isClearedEulerPoissonSolOn_lphLocal hγ1 hγ2 hy_star).mono hsub).to_nonSonic
    (fun y hy ↦ ?_) (fun y hy ↦ (isSubsonicOn_lphLocal hγ1 hγ2 hy_star y hy).ne')
  have hy_pos : 0 < y := by linarith [hy_star.1, hy.1]
  exact hy_pos.ne'

/-- Non-sonic quotient Euler-Poisson ODE satisfaction on the right supersonic interval
$(y_*, y_* + 2\nu(\gamma))$. -/
theorem isEulerPoissonSolOn_lphLocal_right {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsEulerPoissonSolOn γ (Set.Ioo y_star (y_star + 2 * lphNu γ))
      (lphLocalRho γ y_star) (lphLocalOmega γ y_star) := by
  have hν := lphNu_pos hγ1 hγ2
  have hyf_pos := farFieldSonicPoint_pos hγ1 hγ2
  have hsub : Set.Ioo y_star (y_star + 2 * lphNu γ) ⊆
      Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
    fun y hy ↦ ⟨(by linarith : y_star - 2 * lphNu γ < y_star).trans hy.1, hy.2⟩
  refine ((isClearedEulerPoissonSolOn_lphLocal hγ1 hγ2 hy_star).mono hsub).to_nonSonic
    (fun y hy ↦ ?_) (fun y hy ↦ (isSupersonicOn_lphLocal hγ1 hγ2 hy_star y hy).ne)
  have hy_pos : 0 < y := by linarith [hy_star.1, hy.1]
  exact hy_pos.ne'

end UniformHalfRadius

/-! ### 4. Joint Continuity in $(y_*, y)$ and Uniform Subsonic/Supersonic Bounds -/

section JointContinuity

/-- Joint continuity of `(y_star, y) ↦ lphLocalRho γ y_star y` on
$\{(y_*, y) : y_* \in [y_f(\gamma), y_F(\gamma)], |y - y_*| \le \frac{3}{2} \nu(\gamma)\}$. -/
theorem continuousOn_lphLocalRho_uncurried {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lphLocalRho γ p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        |p.2 - p.1| ≤ (3 / 2) * lphNu γ} := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  exact continuousOn_tsum_uncurried_of_pow_bound
    (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le hC0 (by linarith)
    (fun N ↦ continuousOn_lphRhoCoeff hγ1 hγ2 N)
    (fun y_star hy ↦
      (abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy N hN).1).1)

/-- Joint continuity of `(y_star, y) ↦ lphLocalOmega γ y_star y` on
$\{(y_*, y) : y_* \in [y_f(\gamma), y_F(\gamma)], |y - y_*| \le \frac{3}{2} \nu(\gamma)\}$. -/
theorem continuousOn_lphLocalOmega_uncurried {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lphLocalOmega γ p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        |p.2 - p.1| ≤ (3 / 2) * lphNu γ} := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  exact continuousOn_tsum_uncurried_of_pow_bound
    (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le hC0 (by linarith)
    (fun N ↦ continuousOn_lphOmegaCoeff hγ1 hγ2 N)
    (fun y_star hy ↦
      (abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy N hN).2).1)

/-- Joint continuity of `(y_star, y) ↦ deriv (lphLocalRho γ y_star) y` on
$\{(y_*, y) : y_* \in [y_f(\gamma), y_F(\gamma)], |y - y_*| \le \frac{3}{2} \nu(\gamma)\}$. -/
theorem continuousOn_deriv_lphLocalRho_uncurried {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (lphLocalRho γ p.1) p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        |p.2 - p.1| ≤ (3 / 2) * lphNu γ} := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  refine (continuousOn_tsum_uncurried_of_pow_bound
    (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le hC0 (by linarith)
    (fun N ↦ continuousOn_const.mul (continuousOn_lphRhoCoeff hγ1 hγ2 (N + 1)))
    (fun y_star hy ↦
      (abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy N hN).1).2)).congr
    fun p hp ↦ ?_
  have hlt : |p.2 - p.1| < 2 * lphNu γ := hp.2.trans_lt (by linarith)
  exact deriv_lphLocalRho_eq_tsum hγ1 hγ2 hp.1
    ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩

/-- Joint continuity of `(y_star, y) ↦ deriv (lphLocalOmega γ y_star) y` on
$\{(y_*, y) : y_* \in [y_f(\gamma), y_F(\gamma)], |y - y_*| \le \frac{3}{2} \nu(\gamma)\}$. -/
theorem continuousOn_deriv_lphLocalOmega_uncurried {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (lphLocalOmega γ p.1) p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        |p.2 - p.1| ≤ (3 / 2) * lphNu γ} := by
  obtain ⟨hν, _, C, hC1, h3ν, hC_ind, _⟩ := lphNu_spec hγ1 hγ2
  have hC0 : 0 < C := zero_lt_one.trans hC1
  refine (continuousOn_tsum_uncurried_of_pow_bound
    (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le hC0 (by linarith)
    (fun N ↦ continuousOn_const.mul (continuousOn_lphOmegaCoeff hγ1 hγ2 (N + 1)))
    (fun y_star hy ↦
      (abs_coeff_le_pow_of_three_halves hC1 fun N hN ↦ (hC_ind y_star hy N hN).2).2)).congr
    fun p hp ↦ ?_
  have hlt : |p.2 - p.1| < 2 * lphNu γ := hp.2.trans_lt (by linarith)
  exact deriv_lphLocalOmega_eq_tsum hγ1 hγ2 hp.1
    ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩

/-- Uniform positive subsonic gap at any fixed offset $\theta \in (0, 2\nu(\gamma)]$:
there exists $\eta > 0$ such that $G(y_* - \theta, \rho(y_* - \theta; y_*),
\omega(y_* - \theta; y_*)) \ge \eta$ for every $y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem exists_lphLocal_subsonic_lower_bound_of_offset {γ θ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hθ : θ ∈ Set.Ioc 0 (2 * lphNu γ)) :
    ∃ η > 0, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      η ≤ epG γ (y_star - θ) (lphLocalRho γ y_star (y_star - θ))
        (lphLocalOmega γ y_star (y_star - θ)) := by
  refine ⟨farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * θ,
    mul_pos (mul_pos (farFieldSonicPoint_pos hγ1 hγ2) (sq_pos_of_pos (friedmanOmega_pos hγ2)))
      hθ.1, fun y_star hy_star ↦ ?_⟩
  simpa using epG_lphLocal_lower_bound_left hγ1 hγ2 hy_star
    (y := y_star - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- Uniform positive subsonic gap at $y_* - \nu(\gamma)$ across all
$y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem exists_lphLocal_subsonic_lower_bound {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ η > 0, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      η ≤ epG γ (y_star - lphNu γ) (lphLocalRho γ y_star (y_star - lphNu γ))
        (lphLocalOmega γ y_star (y_star - lphNu γ)) := by
  have hν := lphNu_pos hγ1 hγ2
  exact exists_lphLocal_subsonic_lower_bound_of_offset hγ1 hγ2 ⟨hν, by linarith⟩

/-- Uniform supersonic upper bound at $y_* + \nu(\gamma)$ across all
$y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem exists_lphLocal_supersonic_upper_bound {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ η > 0, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      epG γ (y_star + lphNu γ) (lphLocalRho γ y_star (y_star + lphNu γ))
        (lphLocalOmega γ y_star (y_star + lphNu γ)) ≤ -η := by
  have hν := lphNu_pos hγ1 hγ2
  refine ⟨farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * lphNu γ,
    mul_pos (mul_pos (farFieldSonicPoint_pos hγ1 hγ2) (sq_pos_of_pos (friedmanOmega_pos hγ2)))
      hν, fun y_star hy_star ↦ ?_⟩
  have hbd := epG_lphLocal_upper_bound_right hγ1 hγ2 hy_star
    (y := y_star + lphNu γ) ⟨by linarith, by linarith⟩
  linarith

end JointContinuity

/-! ### 5. Headline Local Taylor Convergence (`\label{thm:Taylor}`) and Analytic Uniqueness -/

section TaylorConvergenceAndUniqueness

/-- Local real-analytic convergence and sonic flow structure of the LPH Taylor series around
every $y_* \in [y_f(\gamma), y_F(\gamma)]$ on $(y_* - \nu(\gamma), y_* + \nu(\gamma))$. -/
theorem lph_taylor_convergence {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < lphNu γ ∧
    2 * lphNu γ < farFieldSonicPoint γ ∧
    (∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      (∀ y ∈ Set.Ioo (y_star - lphNu γ) (y_star + lphNu γ),
        Summable (fun N : ℕ ↦ |lphRhoCoeff γ y_star N * (y - y_star) ^ N|) ∧
        Summable (fun N : ℕ ↦ |lphOmegaCoeff γ y_star N * (y - y_star) ^ N|) ∧
        0 < lphLocalRho γ y_star y) ∧
      AnalyticOnNhd ℝ (lphLocalRho γ y_star) (Set.Ioo (y_star - lphNu γ) (y_star + lphNu γ)) ∧
      AnalyticOnNhd ℝ (lphLocalOmega γ y_star) (Set.Ioo (y_star - lphNu γ) (y_star + lphNu γ)) ∧
      IsClearedEulerPoissonSolOn γ (Set.Ioo (y_star - lphNu γ) (y_star + lphNu γ))
        (lphLocalRho γ y_star) (lphLocalOmega γ y_star) ∧
      IsSonicPoint γ y_star (lphLocalRho γ y_star) (lphLocalOmega γ y_star) ∧
      (∀ y ∈ Set.Ioo (y_star - lphNu γ) (y_star + lphNu γ),
        IsSonicPoint γ y (lphLocalRho γ y_star) (lphLocalOmega γ y_star) ↔ y = y_star) ∧
      IsSubsonicOn γ (Set.Ioo (y_star - lphNu γ) y_star)
        (lphLocalRho γ y_star) (lphLocalOmega γ y_star) ∧
      IsEulerPoissonSolOn γ (Set.Ioo (y_star - lphNu γ) y_star)
        (lphLocalRho γ y_star) (lphLocalOmega γ y_star) ∧
      IsSupersonicOn γ (Set.Ioo y_star (y_star + lphNu γ))
        (lphLocalRho γ y_star) (lphLocalOmega γ y_star) ∧
      IsEulerPoissonSolOn γ (Set.Ioo y_star (y_star + lphNu γ))
        (lphLocalRho γ y_star) (lphLocalOmega γ y_star)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ lphLocalRho γ p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        |p.2 - p.1| ≤ lphNu γ} ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ lphLocalOmega γ p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        |p.2 - p.1| ≤ lphNu γ} := by
  have hν := lphNu_pos hγ1 hγ2
  refine ⟨hν, two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2, fun y_star hy_star ↦ ?_,
    (continuousOn_lphLocalRho_uncurried hγ1 hγ2).mono
      (fun p hp ↦ ⟨hp.1, hp.2.trans (by linarith)⟩),
    (continuousOn_lphLocalOmega_uncurried hγ1 hγ2).mono
      (fun p hp ↦ ⟨hp.1, hp.2.trans (by linarith)⟩)⟩
  have hsub : Set.Ioo (y_star - lphNu γ) (y_star + lphNu γ) ⊆
      Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
    fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub_L : Set.Ioo (y_star - lphNu γ) y_star ⊆
      Set.Ioo (y_star - 2 * lphNu γ) y_star :=
    fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hsub_R : Set.Ioo y_star (y_star + lphNu γ) ⊆
      Set.Ioo y_star (y_star + 2 * lphNu γ) :=
    fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  have hL_sub : IsSubsonicOn γ (Set.Ioo (y_star - lphNu γ) y_star)
      (lphLocalRho γ y_star) (lphLocalOmega γ y_star) :=
    fun y hy ↦ isSubsonicOn_lphLocal hγ1 hγ2 hy_star y (hsub_L hy)
  have hR_sup : IsSupersonicOn γ (Set.Ioo y_star (y_star + lphNu γ))
      (lphLocalRho γ y_star) (lphLocalOmega γ y_star) :=
    fun y hy ↦ isSupersonicOn_lphLocal hγ1 hγ2 hy_star y (hsub_R hy)
  have h2ν := two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2
  refine ⟨fun y hy ↦ ⟨summable_abs_lphLocalRho hγ1 hγ2 hy_star (hsub hy),
      summable_abs_lphLocalOmega hγ1 hγ2 hy_star (hsub hy),
      lphLocalRho_pos hγ1 hγ2 hy_star (hsub hy)⟩,
    (analyticOnNhd_lphLocalRho hγ1 hγ2 hy_star).mono hsub,
    (analyticOnNhd_lphLocalOmega hγ1 hγ2 hy_star).mono hsub,
    (isClearedEulerPoissonSolOn_lphLocal hγ1 hγ2 hy_star).mono hsub,
    isSonicPoint_lphLocal_self hγ1 hγ2 hy_star,
    fun y hy ↦ isSonicPoint_lphLocal_iff hγ1 hγ2 hy_star (hsub hy),
    hL_sub,
    ((isClearedEulerPoissonSolOn_lphLocal hγ1 hγ2 hy_star).mono
      (T := Set.Ioo (y_star - lphNu γ) y_star)
      (fun _ hy ↦ hsub ⟨hy.1, hy.2.trans (by linarith)⟩)).to_nonSonic
      (fun y hy ↦ (by linarith [hy_star.1, hy.1] : 0 < y).ne')
      (fun y hy ↦ (hL_sub y hy).ne'),
    hR_sup,
    ((isClearedEulerPoissonSolOn_lphLocal hγ1 hγ2 hy_star).mono
      (T := Set.Ioo y_star (y_star + lphNu γ))
      (fun _ hy ↦ hsub ⟨(by linarith : y_star - lphNu γ < y_star).trans hy.1, hy.2⟩)).to_nonSonic
      (fun y hy ↦ (by linarith [hy_star.1, hy.1] : 0 < y).ne')
      (fun y hy ↦ (hR_sup y hy).ne)⟩

/-- Local uniqueness from `IsLPHSeq` and `HasFPowerSeriesAt`: if $(f, g)$ are real-analytic on a
preconnected set $U \subseteq (y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$ containing $y_*$ and have
scalar Taylor series $(\rho, \omega)$ at $y_*$ satisfying `IsLPHSeq γ y_star ρ ω`, then $(f, g)$
coincides with `(lphLocalRho γ y_star, lphLocalOmega γ y_star)` on $U$. -/
theorem eqOn_lphLocal_of_hasFPowerSeriesAt_isLPHSeq {γ y_star : ℝ} {f g : ℝ → ℝ}
    {ρ ω : ℕ → ℝ} {U : Set ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hU_conn : IsPreconnected U) (hy_U : y_star ∈ U)
    (hU_sub : U ⊆ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ))
    (hf_an : AnalyticOnNhd ℝ f U) (hg_an : AnalyticOnNhd ℝ g U)
    (hf_ser : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg_ser : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star)
    (hlph : IsLPHSeq γ y_star ρ ω) :
    Set.EqOn f (lphLocalRho γ y_star) U ∧ Set.EqOn g (lphLocalOmega γ y_star) U := by
  obtain ⟨rfl, rfl⟩ := (isLPHSeq_iff_eq_lphCoeff hγ1 hγ2 hy_star).mp hlph
  have hs_ρ := hasFPowerSeriesAt_lphLocalRho hγ1 hγ2 hy_star
  have hs_ω := hasFPowerSeriesAt_lphLocalOmega hγ1 hγ2 hy_star
  have hev_ρ : f =ᶠ[𝓝 y_star] lphLocalRho γ y_star :=
    (hasFPowerSeriesAt_iff'.mp hf_ser).mp
      ((hasFPowerSeriesAt_iff'.mp hs_ρ).mono fun _ h2 h1 ↦ h1.unique h2)
  have hev_ω : g =ᶠ[𝓝 y_star] lphLocalOmega γ y_star :=
    (hasFPowerSeriesAt_iff'.mp hg_ser).mp
      ((hasFPowerSeriesAt_iff'.mp hs_ω).mono fun _ h2 h1 ↦ h1.unique h2)
  exact ⟨hf_an.eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_lphLocalRho hγ1 hγ2 hy_star).mono hU_sub) hU_conn hy_U hev_ρ,
    hg_an.eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_lphLocalOmega hγ1 hγ2 hy_star).mono hU_sub) hU_conn hy_U hev_ω⟩

/-- Local real-analytic uniqueness of cleared LPH solutions: any real-analytic cleared solution
$(f, g)$ on an open set $I$ containing a preconnected neighborhood $U \subseteq I \cap
(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$ of $y_*$ with $g(y_*) > 0$, $G(y_*, f(y_*), g(y_*)) = 0$,
and LPH branch first derivatives agrees with `(lphLocalRho γ y_star, lphLocalOmega γ y_star)` on
$U$. -/
theorem eqOn_lphLocal_of_analytic_clearedSol {γ y_star : ℝ} {f g : ℝ → ℝ} {I U : Set ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hI_open : IsOpen I) (hU_conn : IsPreconnected U) (hy_U : y_star ∈ U)
    (hU_I : U ⊆ I) (hU_sub : U ⊆ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ))
    (hf_an : AnalyticOnNhd ℝ f I) (hg_an : AnalyticOnNhd ℝ g I)
    (hsol : IsClearedEulerPoissonSolOn γ I f g)
    (hg_pos : 0 < g y_star) (hsonic : IsSonicPoint γ y_star f g)
    (hdf : deriv f y_star = lphRho1 γ y_star)
    (hdg : deriv g y_star = lphOmega1 γ y_star) :
    Set.EqOn f (lphLocalRho γ y_star) U ∧ Set.EqOn g (lphLocalOmega γ y_star) U := by
  have hy_I : y_star ∈ I := hU_I hy_U
  have hy_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1
  rcases hsol.2.2 y_star hy_I with ⟨hf_pos, dρ₀, _, _, _, hEq1_0, _⟩
  have hG0 : epG γ y_star (f y_star) (g y_star) = 0 := isSonicPoint_iff.mp hsonic
  have hH0 : epH γ (f y_star) (g y_star) = 0 := by
    rw [hG0, zero_mul, epRhoClearedRHS_def] at hEq1_0
    have hmul_ne : y_star * f y_star ≠ 0 := mul_ne_zero hy_pos.ne' hf_pos.ne'
    exact (mul_eq_zero.mp hEq1_0.symm).resolve_left hmul_ne
  have hpair : (f y_star, g y_star) = (sonicRho0 γ y_star, sonicOmega0 γ y_star) :=
    (existsUnique_sonicPair hγ1 hγ2 hy_star).unique
      (y₁ := (f y_star, g y_star)) (y₂ := (sonicRho0 γ y_star, sonicOmega0 γ y_star))
      ⟨hf_pos, hg_pos, hG0, hH0⟩
      ⟨sonicRho0_pos hγ1 hγ2 hy_star, sonicOmega0_pos hγ1 hγ2 hy_star,
        epG_sonicPair hγ1 hγ2 hy_star, epH_sonicPair hγ1 hγ2 hy_star⟩
  have hf0_eq : f y_star = sonicRho0 γ y_star := congrArg Prod.fst hpair
  have hg0_eq : g y_star = sonicOmega0 γ y_star := congrArg Prod.snd hpair
  set ρ : ℕ → ℝ := fun N ↦ iteratedDeriv N f y_star / (N.factorial : ℝ)
  set ω : ℕ → ℝ := fun N ↦ iteratedDeriv N g y_star / (N.factorial : ℝ)
  have hf_ser : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star :=
    (hf_an y_star hy_I).hasFPowerSeriesAt
  have hg_ser : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star :=
    (hg_an y_star hy_I).hasFPowerSeriesAt
  have hρ0_eq : ρ 0 = sonicRho0 γ y_star := by simp [ρ, hf0_eq]
  have hω0_eq : ω 0 = sonicOmega0 γ y_star := by simp [ω, hg0_eq]
  have hρ1_eq : ρ 1 = lphRho1 γ y_star := by simp [ρ, hdf]
  have hω1_eq : ω 1 = lphOmega1 γ y_star := by simp [ω, hdg]
  have hode1 : ∀ᶠ y in 𝓝 y_star,
      epG γ y (f y) (g y) * deriv f y = epRhoClearedRHS γ y (f y) (g y) := by
    filter_upwards [hI_open.mem_nhds hy_I] with y hyI
    rcases hsol.2.2 y hyI with ⟨_, dρ, _, hdρ, _, heq1, _⟩
    rwa [(hdρ.hasDerivAt (hI_open.mem_nhds hyI)).deriv]
  have hode2 : ∀ᶠ y in 𝓝 y_star,
      y * epG γ y (f y) (g y) * deriv g y = epOmegaClearedRHS γ y (f y) (g y) := by
    filter_upwards [hI_open.mem_nhds hy_I] with y hyI
    rcases hsol.2.2 y hyI with ⟨_, _, dω, _, hdω, _, heq2⟩
    rwa [(hdω.hasDerivAt (hI_open.mem_nhds hyI)).deriv]
  have hcoeff := epCoeffEq_of_eventually_clearedODE hf_ser hg_ser hy_pos.ne'
    (hρ0_eq ▸ sonicRho0_pos hγ1 hγ2 hy_star) hode1 hode2
  have hlph : IsLPHSeq γ y_star ρ ω := by
    rw [isLPHSeq_iff]
    refine ⟨⟨hρ0_eq ▸ sonicRho0_pos hγ1 hγ2 hy_star,
        by rw [hρ0_eq, hω0_eq]; exact epG_sonicPair hγ1 hγ2 hy_star,
        by rw [hρ0_eq, hω0_eq]; exact epH_sonicPair hγ1 hγ2 hy_star⟩,
      ⟨by rw [hρ1_eq, hρ0_eq, hω0_eq, lphRho1_def, lphR1_def],
       by rw [hω1_eq, hω0_eq, lphOmega1_def, lphW1_def]⟩,
      fun N hN ↦ ?_⟩
    have hsys := (epCoeffEq_iff_sonicMatrixA_mulVec hN (by linarith) hy_pos.ne'
      (hρ0_eq ▸ sonicRho0_pos hγ1 hγ2 hy_star)
      (hω0_eq ▸ (sonicOmega0_pos hγ1 hγ2 hy_star).ne')
      (by rw [hρ0_eq, hω0_eq]; exact epG_sonicPair hγ1 hγ2 hy_star)
      (by rw [hρ0_eq, hω0_eq]; exact epH_sonicPair hγ1 hγ2 hy_star)).mp (hcoeff N)
    rw [hρ0_eq, hω0_eq, hρ1_eq, hω1_eq] at hsys ⊢
    exact (sonicMatrixA_mulVec_eq_iff hγ1 hγ2 hy_star hN).mp hsys
  exact eqOn_lphLocal_of_hasFPowerSeriesAt_isLPHSeq hγ1 hγ2 hy_star hU_conn hy_U hU_sub
    (hf_an.mono hU_I) (hg_an.mono hU_I) hf_ser hg_ser hlph

end TaylorConvergenceAndUniqueness

/-! ### 6. Far-Field Coincidence, Friedman Non-Coincidence (`\label{prop:far-field}`), & Witness -/

section FarFieldAndFriedman

private lemma analyticOnNhd_farFieldRho (γ : ℝ) :
    AnalyticOnNhd ℝ (farFieldRho γ) (Set.Ioi 0) := by
  intro y hy
  have hy_pos : 0 < y := hy
  have hsh : AnalyticAt ℝ (fun x : ℝ ↦ (x - y) * y⁻¹) y :=
    (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  have hcomp : AnalyticAt ℝ (fun x : ℝ ↦ (1 + (x - y) * y⁻¹) ^ (-2 / (2 - γ))) y :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := -2 / (2 - γ))).analyticAt.comp_of_eq hsh
      (by simp)
  have hprod : AnalyticAt ℝ
      (fun x : ℝ ↦ farFieldKappa γ * (y ^ (-2 / (2 - γ)) * (1 + (x - y) * y⁻¹) ^ (-2 / (2 - γ))))
      y :=
    (analyticAt_const (v := farFieldKappa γ)).mul
      ((analyticAt_const (v := y ^ (-2 / (2 - γ)))).mul hcomp)
  refine hprod.congr ?_
  filter_upwards [lt_mem_nhds hy_pos] with x hx
  have h1 : y * (1 + (x - y) * y⁻¹) = x := by field_simp [hy_pos.ne']; ring
  have hnn : 0 ≤ 1 + (x - y) * y⁻¹ := ((mul_pos_iff_of_pos_left hy_pos).mp (by rwa [h1])).le
  rw [farFieldRho_def, ← Real.mul_rpow hy_pos.le hnn, h1]

/-- At the far-field sonic point $y_* = y_f(\gamma)$, the local LPH solution coincides identically
with the explicit far-field solution $(\rho_f, \omega_f)$ on
$(y_f(\gamma) - 2\nu(\gamma), y_f(\gamma) + 2\nu(\gamma))$. -/
theorem eqOn_lphLocal_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Set.EqOn (lphLocalRho γ (farFieldSonicPoint γ)) (farFieldRho γ)
      (Set.Ioo (farFieldSonicPoint γ - 2 * lphNu γ) (farFieldSonicPoint γ + 2 * lphNu γ)) ∧
    Set.EqOn (lphLocalOmega γ (farFieldSonicPoint γ)) (fun _ ↦ farFieldOmega γ)
      (Set.Ioo (farFieldSonicPoint γ - 2 * lphNu γ) (farFieldSonicPoint γ + 2 * lphNu γ)) := by
  set y_f := farFieldSonicPoint γ
  have hyf_mem : y_f ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨le_rfl, (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le⟩
  have hν := lphNu_pos hγ1 hγ2
  have h2ν := two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2
  have hyf_pos : 0 < y_f := farFieldSonicPoint_pos hγ1 hγ2
  set U := Set.Ioo (y_f - 2 * lphNu γ) (y_f + 2 * lphNu γ)
  have hU_Ioi : U ⊆ Set.Ioi 0 := fun y hy ↦ by change 0 < y; linarith [hy.1]
  have hpair : (farFieldRho γ y_f, farFieldOmega γ) = (sonicRho0 γ y_f, sonicOmega0 γ y_f) :=
    (existsUnique_sonicPair hγ1 hγ2 hyf_mem).unique
      (y₁ := (farFieldRho γ y_f, farFieldOmega γ))
      (y₂ := (sonicRho0 γ y_f, sonicOmega0 γ y_f))
      ⟨farFieldRho_pos hγ1 hγ2 hyf_pos, farFieldOmega_pos (by linarith),
        isSonicPoint_iff.mp (isSonicPoint_farField hγ1 hγ2), epH_farField_at_sonic hγ1 hγ2⟩
      ⟨sonicRho0_pos hγ1 hγ2 hyf_mem, sonicOmega0_pos hγ1 hγ2 hyf_mem,
        epG_sonicPair hγ1 hγ2 hyf_mem, epH_sonicPair hγ1 hγ2 hyf_mem⟩
  have hρ0_eq : farFieldRho γ y_f = sonicRho0 γ y_f := congrArg Prod.fst hpair
  have hd_f : deriv (farFieldRho γ) y_f = lphRho1 γ y_f := by
    have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (-2 / (2 - γ)))
        ((-2 / (2 - γ)) * y_f ^ (-2 / (2 - γ) - 1)) y_f :=
      Real.hasDerivAt_rpow_const (Or.inl hyf_pos.ne')
    have hd_rho : HasDerivAt (farFieldRho γ)
        (farFieldKappa γ * ((-2 / (2 - γ)) * y_f ^ (-2 / (2 - γ) - 1))) y_f :=
      (hd_pow.const_mul (farFieldKappa γ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ (farFieldRho_def γ x).symm)
    rw [hd_rho.deriv, Real.rpow_sub_one hyf_pos.ne', lphRho1_def, lphR1_farField hγ1 hγ2,
      ← hρ0_eq, farFieldRho_def]
    field_simp [hyf_pos.ne']
  have hd_g : deriv (fun _ : ℝ ↦ farFieldOmega γ) y_f = lphOmega1 γ y_f := by
    rw [deriv_const, lphOmega1_farField hγ1 hγ2]
  have hsym := eqOn_lphLocal_of_analytic_clearedSol hγ1 hγ2 hyf_mem isOpen_Ioi isPreconnected_Ioo
    ⟨by linarith, by linarith⟩ hU_Ioi Subset.rfl (analyticOnNhd_farFieldRho γ)
    (fun _ _ ↦ analyticAt_const) (isClearedEulerPoissonSolOn_farField hγ1 hγ2)
    (farFieldOmega_pos (by linarith)) (isSonicPoint_farField hγ1 hγ2) hd_f hd_g
  exact ⟨hsym.1.symm, hsym.2.symm⟩

/-- At the Friedman sonic point $y_* = y_F(\gamma)$, `lphLocalOmega γ (friedmanSonicPoint γ)` does
not coincide with the constant Friedman velocity $\omega_F(\gamma)$ on
$(y_F(\gamma) - \nu(\gamma), y_F(\gamma) + \nu(\gamma))$. -/
theorem not_eqOn_lphLocalOmega_friedman {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ¬ Set.EqOn (lphLocalOmega γ (friedmanSonicPoint γ)) (fun _ ↦ friedmanOmega γ)
      (Set.Ioo (friedmanSonicPoint γ - lphNu γ) (friedmanSonicPoint γ + lphNu γ)) := by
  intro hEq
  set y_F := friedmanSonicPoint γ
  have hyF_mem : y_F ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩
  have hν := lphNu_pos hγ1 hγ2
  have hev : lphLocalOmega γ y_F =ᶠ[𝓝 y_F] fun _ ↦ friedmanOmega γ :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hEq
  have hd0 : deriv (lphLocalOmega γ y_F) y_F = 0 := by
    rw [hev.deriv_eq, deriv_const]
  rw [deriv_lphLocalOmega_self hγ1 hγ2 hyF_mem, lphOmega1_def] at hd0
  have hpos : 0 < lphW1 γ y_F / y_F :=
    div_pos (lphW1_pos hγ1 hγ2 (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2) le_rfl)
      (friedmanSonicPoint_pos hγ1 hγ2)
  exact hpos.ne' hd0

/-- Endpoint properties of the LPH local Taylor family across $[y_f(\gamma), y_F(\gamma)]$:
(i) $(R_1, W_1)(y_f) = (-\frac{2}{2 - \gamma}, 0)$ and $W_1(y_*) > 0$ on $(y_f, y_F]$;
(ii) at $y_* = y_f(\gamma)$, the local LPH solution equals the explicit far-field solution on
$(y_f - 2\nu, y_f + 2\nu)$;
(iii) at $y_* = y_F(\gamma)$, the local LPH solution differs from the constant Friedman solution on
$(y_F - \nu, y_F + \nu)$. -/
theorem prop_lph_farField_and_friedman {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ((lphR1 γ (farFieldSonicPoint γ), lphW1 γ (farFieldSonicPoint γ)) = (-2 / (2 - γ), 0) ∧
      ∀ y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
        0 < lphW1 γ y_star) ∧
    (Set.EqOn (lphLocalRho γ (farFieldSonicPoint γ)) (farFieldRho γ)
        (Set.Ioo (farFieldSonicPoint γ - 2 * lphNu γ) (farFieldSonicPoint γ + 2 * lphNu γ)) ∧
      Set.EqOn (lphLocalOmega γ (farFieldSonicPoint γ)) (fun _ ↦ farFieldOmega γ)
        (Set.Ioo (farFieldSonicPoint γ - 2 * lphNu γ) (farFieldSonicPoint γ + 2 * lphNu γ))) ∧
    (¬ Set.EqOn (lphLocalOmega γ (friedmanSonicPoint γ)) (fun _ ↦ friedmanOmega γ)
        (Set.Ioo (friedmanSonicPoint γ - lphNu γ) (friedmanSonicPoint γ + lphNu γ)) ∧
      ¬ (Set.EqOn (lphLocalRho γ (friedmanSonicPoint γ)) (fun _ ↦ friedmanRho)
          (Set.Ioo (friedmanSonicPoint γ - lphNu γ) (friedmanSonicPoint γ + lphNu γ)) ∧
        Set.EqOn (lphLocalOmega γ (friedmanSonicPoint γ)) (fun _ ↦ friedmanOmega γ)
          (Set.Ioo (friedmanSonicPoint γ - lphNu γ) (friedmanSonicPoint γ + lphNu γ)))) := by
  refine ⟨⟨Prod.ext (lphR1_farField hγ1 hγ2) (lphW1_farField hγ1 hγ2),
      fun y_star hy ↦ lphW1_pos hγ1 hγ2 hy.1 hy.2⟩,
    eqOn_lphLocal_farField hγ1 hγ2,
    ⟨not_eqOn_lphLocalOmega_friedman hγ1 hγ2,
      fun h ↦ not_eqOn_lphLocalOmega_friedman hγ1 hγ2 h.2⟩⟩

/-- Concrete non-vacuity witness at $\gamma = 7/6$ instantiating `lph_taylor_convergence`,
`exists_lphLocal_subsonic_lower_bound`, and `prop_lph_farField_and_friedman`. -/
theorem witness_lphLocal :
    let γ : ℝ := 7 / 6
    let y_f := farFieldSonicPoint γ
    let y_F := friedmanSonicPoint γ
    0 < lphNu γ ∧
    2 * lphNu γ < y_f ∧
    IsClearedEulerPoissonSolOn γ (Set.Ioo (y_F - 2 * lphNu γ) (y_F + 2 * lphNu γ))
      (lphLocalRho γ y_F) (lphLocalOmega γ y_F) ∧
    IsSubsonicOn γ (Set.Ioo (y_F - 2 * lphNu γ) y_F)
      (lphLocalRho γ y_F) (lphLocalOmega γ y_F) ∧
    IsSupersonicOn γ (Set.Ioo y_F (y_F + 2 * lphNu γ))
      (lphLocalRho γ y_F) (lphLocalOmega γ y_F) ∧
    (∃ η > 0, ∀ y_star ∈ Set.Icc y_f y_F,
      η ≤ epG γ (y_star - lphNu γ) (lphLocalRho γ y_star (y_star - lphNu γ))
        (lphLocalOmega γ y_star (y_star - lphNu γ))) ∧
    Set.EqOn (lphLocalRho γ y_f) (farFieldRho γ)
      (Set.Ioo (y_f - 2 * lphNu γ) (y_f + 2 * lphNu γ)) ∧
    ¬ Set.EqOn (lphLocalOmega γ y_F) (fun _ ↦ friedmanOmega γ)
      (Set.Ioo (y_F - lphNu γ) (y_F + lphNu γ)) := by
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  have hyF : friedmanSonicPoint (7 / 6) ∈
      Set.Icc (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) :=
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩
  exact ⟨lphNu_pos hγ1 hγ2, two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2,
    isClearedEulerPoissonSolOn_lphLocal hγ1 hγ2 hyF,
    isSubsonicOn_lphLocal hγ1 hγ2 hyF,
    isSupersonicOn_lphLocal hγ1 hγ2 hyF,
    exists_lphLocal_subsonic_lower_bound hγ1 hγ2,
    (eqOn_lphLocal_farField hγ1 hγ2).1,
    not_eqOn_lphLocalOmega_friedman hγ1 hγ2⟩

end FarFieldAndFriedman

end Papers.arxiv_2107_12056

end
