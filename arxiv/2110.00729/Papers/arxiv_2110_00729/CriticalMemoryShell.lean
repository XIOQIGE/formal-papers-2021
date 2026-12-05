module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicCapacity.Cutoffs
public import Papers.arxiv_2110_00729.Preliminaries
public import Papers.arxiv_2110_00729.TestCutoffs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2110_00729.SliceCalculus
import Papers.arxiv_2110_00729.WeakIntegrability
import TauCeti.Analysis.Calculus.Gradient

/-!
# Subcritical Scaling Algebra and Dyadic Memory Shell Cutoffs

This module completes the scaling-exponent analysis and provides the smooth dyadic temporal shell
cutoff and spatial power-cutoff capacity ratio bounds needed in Section 3 of Kirane–Fino–Kerbal
(`arXiv:2110.00729v1`) under standard Lean axioms:

1. Small-$\theta$ subcritical scaling algebra when $q < (p - 1) / (1 - \delta)$ and unified
   existence of $\theta > 0$ making both scaling exponents negative across the entire subcritical
   blow-up regime.
2. Smooth unit bump `unitShellBump` on $[3/8, 7/8]$ (equal to $1$ on $[1/2, 3/4]$) and rescaled
   dyadic temporal shell cutoff `dyadicShellTime` supported in $[11R/8, 15R/8] \subset (R, 2R)$,
   with scale-invariant time-derivative bound $C R^{-\delta - 1}$.
3. Uniform lower bound for the Riemann–Liouville memory pairing against `dyadicShellTime` and
   `paperSpatialProfile B₀ ^ k`, yielding the uniform $L^q((0, \infty) \times \mathbb{R}^d)$
   a priori control for critical blow-up arguments.
4. Scale-invariant bound on $\|\nabla(\varphi_1^k)\|^p (\varphi_1^k)^{1 - p} \le C B^{-p}$ for
   $k \ge p$.

## Main declarations

* Subcritical scaling algebra (`Papers.«arxiv-2110.00729»`):
  `exists_theta_pos_scalingExp_neg_of_lt_div`,
  `exists_theta_pos_scalingExp_neg_of_subcritical`.
* Smooth dyadic temporal shell cutoffs:
  `unitShellBump`, `contDiff_unitShellBump`, `unitShellBump_nonneg`, `unitShellBump_le_one`,
  `unitShellBump_eq_one_of_mem`, `unitShellBump_eq_zero_of_le`, `unitShellBump_eq_zero_of_ge`,
  `tsupport_unitShellBump_subset`, `dyadicShellTime`, `contDiff_dyadicShellTime`,
  `dyadicShellTime_nonneg`, `dyadicShellTime_le`, `dyadicShellTime_eq_of_mem`,
  `dyadicShellTime_eq_zero_of_le`, `dyadicShellTime_eq_zero_of_ge`,
  `tsupport_dyadicShellTime_subset`, `exists_abs_deriv_dyadicShellTime_le`,
  `isAdmissibleTestFun_dyadicShellTime_mul_paperSpatialProfile_pow`.
* Memory pairing lower bound and spatial power-cutoff gradient ratio:
  `memory_pairing_dyadicShellTime_ge`, `gradient_paperSpatialProfile_pow`,
  `exists_norm_grad_pow_div_pow_le`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`):
  Section 3, `main.tex:584–595`, `\label{d_0}`, `\label{conditioninfini}`, `\label{2001}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal

/-! ### 1. Subcritical Scaling Algebra -/

section SubcriticalScaling

/-- When $q > \max\{1, p - 1\}$ and $q < (p - 1) / (1 - \delta)$ with $d \ge 1$,
$0 < \delta < 1$, and $p > 1$, taking $\theta > 0$ sufficiently small makes both scaling exponents
`scalingExp1` and `scalingExp2` strictly negative. -/
theorem exists_theta_pos_scalingExp_neg_of_lt_div {d : ℕ} {p q δ : ℝ} (hd : 1 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp : 1 < p) (hq : max 1 (p - 1) < q)
    (hq_lt : q < (p - 1) / (1 - δ)) :
    ∃ θ > 0, scalingExp1 d q δ θ < 0 ∧ scalingExp2 d p q δ θ < 0 := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hq_sub_1 : 0 < q - 1 := sub_pos.mpr hq1
  have hq_sub_p : 0 < q - p + 1 := by linarith
  have hgap1 : 0 < δ * q + 1 := by nlinarith
  have hgap2 : 0 < (p - 1) - (1 - δ) * q := by linarith [(lt_div_iff₀ h1δ).mp hq_lt]
  let θ₁ : ℝ := (δ * q + 1) / (2 * (d : ℝ) * (q - 1))
  let θ₂ : ℝ := ((p - 1) - (1 - δ) * q) / (2 * (d : ℝ) * (q - p + 1))
  have hθ₁_pos : 0 < θ₁ := div_pos hgap1 (by positivity)
  have hθ₂_pos : 0 < θ₂ := div_pos hgap2 (by positivity)
  let θ : ℝ := min θ₁ θ₂
  have hθ_pos : 0 < θ := lt_min hθ₁_pos hθ₂_pos
  refine ⟨θ, hθ_pos, ?_, ?_⟩
  · have hle1 : (d : ℝ) * (q - 1) * θ ≤ (δ * q + 1) / 2 := by
      have hθ_le : θ ≤ θ₁ := min_le_left _ _
      calc (d : ℝ) * (q - 1) * θ ≤ (d : ℝ) * (q - 1) * θ₁ := by gcongr
        _ = (δ * q + 1) / 2 := by
            dsimp [θ₁]; field_simp [hd_pos.ne', hq_sub_1.ne']
    have heq1 : scalingExp1 d q δ θ =
        (-δ * q - 1 + (d : ℝ) * (q - 1) * θ) / (q - 1) := by
      rw [scalingExp1_def]; field_simp [hq_sub_1.ne']; ring
    rw [heq1]
    exact div_neg_of_neg_of_pos (by linarith) hq_sub_1
  · have hle2 : (d : ℝ) * (q - p + 1) * θ ≤ ((p - 1) - (1 - δ) * q) / 2 := by
      have hθ_le : θ ≤ θ₂ := min_le_right _ _
      calc (d : ℝ) * (q - p + 1) * θ ≤ (d : ℝ) * (q - p + 1) * θ₂ := by gcongr
        _ = ((p - 1) - (1 - δ) * q) / 2 := by
            dsimp [θ₂]; field_simp [hd_pos.ne', hq_sub_p.ne']
    have heq2 : scalingExp2 d p q δ θ =
        ((1 - δ) * q - (p - 1) + (d : ℝ) * (q - p + 1) * θ - p * q * θ) / (q - p + 1) := by
      rw [scalingExp2_def]; field_simp [hq_sub_p.ne']; ring
    have hpqθ : 0 < p * q * θ := mul_pos (mul_pos hp0 (zero_lt_one.trans hq1)) hθ_pos
    rw [heq2]
    exact div_neg_of_neg_of_pos (by linarith) hq_sub_p

/-- Across the entire subcritical regime (either $d / \delta \le p$, or $p < d / \delta$ and
$q < \max\{(p - 1)/(1 - \delta), q_c(d, p, 1 - \delta)\}$), there exists $\theta > 0$ such that
both `scalingExp1 d q δ θ < 0` and `scalingExp2 d p q δ θ < 0`. -/
theorem exists_theta_pos_scalingExp_neg_of_subcritical {d : ℕ} {p q δ : ℝ} (hd : 1 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp : 1 < p) (hq : max 1 (p - 1) < q)
    (hsub :
      (p < (d : ℝ) / δ ∧ q < max ((p - 1) / (1 - δ)) (criticalExponentQc d p (1 - δ))) ∨
        (d : ℝ) / δ ≤ p) :
    ∃ θ > 0, scalingExp1 d q δ θ < 0 ∧ scalingExp2 d p q δ θ < 0 := by
  rcases hsub with ⟨hlt_div, hq_max⟩ | hge_div
  · rcases lt_or_ge q ((p - 1) / (1 - δ)) with hq_lt | hq_ge
    · exact exists_theta_pos_scalingExp_neg_of_lt_div hd hδ0 hδ1 hp hq hq_lt
    · have hq_qc : q < criticalExponentQc d p (1 - δ) :=
        (lt_max_iff.mp hq_max).resolve_left hq_ge.not_gt
      let qc := criticalExponentQc d p (1 - δ)
      have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
      have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
      have hqc1 : 1 < qc := hq1.trans hq_qc
      have hqc_div : (p - 1) / (1 - δ) < qc := lt_of_le_of_lt hq_ge hq_qc
      obtain ⟨_, hθ0, hz1, hz2⟩ :=
        scalingExp_eq_zero_at_criticalExponentQc hd hδ0 hδ1 hp hlt_div hqc1 hqc_div
      let θ₀ := criticalTheta0 d p δ
      have hq_sub1 : 0 < q - 1 := sub_pos.mpr hq1
      have hqc_sub1 : 0 < qc - 1 := sub_pos.mpr hqc1
      have hq_subp : 0 < q - p + 1 := by linarith
      have hqc_subp : 0 < qc - p + 1 := by linarith
      refine ⟨θ₀, hθ0, ?_, ?_⟩
      · have hdiff1 : scalingExp1 d q δ θ₀ - scalingExp1 d qc δ θ₀ =
            (δ + 1) * (q - qc) / ((qc - 1) * (q - 1)) := by
          rw [scalingExp1_def, scalingExp1_def]
          field_simp [hq_sub1.ne', hqc_sub1.ne']
          ring
        have hneg1 : (δ + 1) * (q - qc) / ((qc - 1) * (q - 1)) < 0 :=
          div_neg_of_neg_of_pos
            (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hq_qc))
            (mul_pos hqc_sub1 hq_sub1)
        linarith [hz1]
      · have hdiff2 : scalingExp2 d p q δ θ₀ - scalingExp2 d p qc δ θ₀ =
            (δ + θ₀ * p) * (p - 1) * (q - qc) / ((qc - p + 1) * (q - p + 1)) := by
          rw [scalingExp2_def, scalingExp2_def]
          field_simp [hq_subp.ne', hqc_subp.ne']
          ring
        have hB_pos : 0 < (δ + θ₀ * p) * (p - 1) :=
          mul_pos (by positivity) (sub_pos.mpr hp)
        have hneg2 : (δ + θ₀ * p) * (p - 1) * (q - qc) / ((qc - p + 1) * (q - p + 1)) < 0 :=
          div_neg_of_neg_of_pos
            (mul_neg_of_pos_of_neg hB_pos (sub_neg.mpr hq_qc))
            (mul_pos hqc_subp hq_subp)
        linarith [hz2]
  · obtain ⟨hθ, hs1, hs2⟩ := scalingExp_neg_of_ge_div hd hδ0 hp hq hge_div
    exact ⟨δ / (d : ℝ), hθ, hs1, hs2⟩

end SubcriticalScaling

/-! ### 2. Smooth Dyadic Temporal Shell Cutoff -/

section DyadicShellCutoff

/-- Smooth unit shell bump on $\mathbb{R}$, supported in $[3/8, 7/8]$ and equal to $1$ on
$[1/2, 3/4]$. -/
def unitShellBump (s : ℝ) : ℝ :=
  TauCeti.PDE.radialCutoffProfile (5 - 8 * s) * TauCeti.PDE.radialCutoffProfile (8 * s - 5)

/-- Unapplied definitional unfolding of `unitShellBump`. -/
theorem unitShellBump_def :
    unitShellBump = fun s ↦
      TauCeti.PDE.radialCutoffProfile (5 - 8 * s) *
        TauCeti.PDE.radialCutoffProfile (8 * s - 5) := rfl

/-- Pointwise evaluation of `unitShellBump`. -/
@[simp, grind =]
theorem unitShellBump_apply (s : ℝ) :
    unitShellBump s =
      TauCeti.PDE.radialCutoffProfile (5 - 8 * s) *
        TauCeti.PDE.radialCutoffProfile (8 * s - 5) := rfl

/-- `unitShellBump` is infinitely smooth on $\mathbb{R}$. -/
theorem contDiff_unitShellBump {n : ℕ∞} : ContDiff ℝ n unitShellBump :=
  (TauCeti.PDE.contDiff_radialCutoffProfile.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (TauCeti.PDE.contDiff_radialCutoffProfile.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- `unitShellBump` is everywhere nonnegative. -/
theorem unitShellBump_nonneg (s : ℝ) : 0 ≤ unitShellBump s :=
  mul_nonneg (TauCeti.PDE.radialCutoffProfile_nonneg _)
    (TauCeti.PDE.radialCutoffProfile_nonneg _)

/-- `unitShellBump` is bounded above by $1$. -/
theorem unitShellBump_le_one (s : ℝ) : unitShellBump s ≤ 1 := by
  rw [unitShellBump_apply]
  calc TauCeti.PDE.radialCutoffProfile (5 - 8 * s) *
        TauCeti.PDE.radialCutoffProfile (8 * s - 5)
      ≤ 1 * 1 := mul_le_mul (TauCeti.PDE.radialCutoffProfile_le_one _)
        (TauCeti.PDE.radialCutoffProfile_le_one _)
        (TauCeti.PDE.radialCutoffProfile_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- `unitShellBump` equals $1$ on $[1/2, 3/4]$. -/
theorem unitShellBump_eq_one_of_mem {s : ℝ} (hs : s ∈ Set.Icc (1 / 2) (3 / 4)) :
    unitShellBump s = 1 := by
  rw [unitShellBump_apply,
    TauCeti.PDE.radialCutoffProfile_eq_one_of_le (by linarith [hs.1]),
    TauCeti.PDE.radialCutoffProfile_eq_one_of_le (by linarith [hs.2]), mul_one]

/-- `unitShellBump` vanishes on $(-\infty, 3/8]$. -/
theorem unitShellBump_eq_zero_of_le {s : ℝ} (hs : s ≤ 3 / 8) :
    unitShellBump s = 0 := by
  rw [unitShellBump_apply, TauCeti.PDE.radialCutoffProfile_eq_zero_of_ge (by linarith), zero_mul]

/-- `unitShellBump` vanishes on $[7/8, \infty)$. -/
theorem unitShellBump_eq_zero_of_ge {s : ℝ} (hs : 7 / 8 ≤ s) :
    unitShellBump s = 0 := by
  have h0 : TauCeti.PDE.radialCutoffProfile (8 * s - 5) = 0 :=
    TauCeti.PDE.radialCutoffProfile_eq_zero_of_ge (by linarith)
  rw [unitShellBump_apply, h0, mul_zero]

/-- Topological support of `unitShellBump` is contained in $[3/8, 7/8]$. -/
theorem tsupport_unitShellBump_subset :
    tsupport unitShellBump ⊆ Set.Icc (3 / 8) (7 / 8) := by
  refine closure_minimal (fun s hs ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at hs
  exact ⟨le_of_not_gt fun hlt ↦ hs (unitShellBump_eq_zero_of_le hlt.le),
    le_of_not_gt fun hgt ↦ hs (unitShellBump_eq_zero_of_ge hgt.le)⟩

/-- Smooth dyadic temporal shell cutoff $R^{-\delta} \psi((t - R) / R)^m$, supported in
$[11R/8, 15R/8] \subset (R, 2R)$ and equal to $R^{-\delta}$ on $[3R/2, 7R/4]$. -/
def dyadicShellTime (R δ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  R ^ (-δ) * unitShellBump ((t - R) / R) ^ m

/-- Unapplied definitional unfolding of `dyadicShellTime`. -/
theorem dyadicShellTime_def (R δ : ℝ) (m : ℕ) :
    dyadicShellTime R δ m = fun t ↦ R ^ (-δ) * unitShellBump ((t - R) / R) ^ m := rfl

/-- Pointwise evaluation of `dyadicShellTime`. -/
@[simp, grind =]
theorem dyadicShellTime_apply (R δ : ℝ) (m : ℕ) (t : ℝ) :
    dyadicShellTime R δ m t = R ^ (-δ) * unitShellBump ((t - R) / R) ^ m := rfl

/-- `dyadicShellTime R δ m` is infinitely smooth on $\mathbb{R}$. -/
theorem contDiff_dyadicShellTime {n : ℕ∞} (R δ : ℝ) (m : ℕ) :
    ContDiff ℝ n (dyadicShellTime R δ m) :=
  contDiff_const.mul
    ((contDiff_unitShellBump.comp ((contDiff_id.sub contDiff_const).div_const R)).pow m)

/-- For $R > 0$, `dyadicShellTime R δ m` is everywhere nonnegative. -/
theorem dyadicShellTime_nonneg {R : ℝ} (hR : 0 < R) (δ : ℝ) (m : ℕ) (t : ℝ) :
    0 ≤ dyadicShellTime R δ m t :=
  mul_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg (unitShellBump_nonneg _) m)

/-- For $R > 0$, `dyadicShellTime R δ m` is bounded above by $R^{-\delta}$. -/
theorem dyadicShellTime_le {R : ℝ} (hR : 0 < R) (δ : ℝ) (m : ℕ) (t : ℝ) :
    dyadicShellTime R δ m t ≤ R ^ (-δ) := by
  rw [dyadicShellTime_apply]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hR.le _)
    (pow_le_one₀ (unitShellBump_nonneg _) (unitShellBump_le_one _))

/-- For $R > 0$, `dyadicShellTime R δ m` equals $R^{-\delta}$ on $[3R/2, 7R/4]$. -/
theorem dyadicShellTime_eq_of_mem {R : ℝ} (hR : 0 < R) (δ : ℝ) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (3 * R / 2) (7 * R / 4)) :
    dyadicShellTime R δ m t = R ^ (-δ) := by
  have hmem : (t - R) / R ∈ Set.Icc (1 / 2) (3 / 4) := by
    refine ⟨(div_le_div_iff₀ (by norm_num) hR).mpr (by linarith [ht.1]),
      (div_le_div_iff₀ hR (by norm_num)).mpr (by linarith [ht.2])⟩
  rw [dyadicShellTime_apply, unitShellBump_eq_one_of_mem hmem, one_pow, mul_one]

private lemma dyadicShellTime_eq_zero_of_le_eleven_eighths {R : ℝ} (hR : 0 < R) (δ : ℝ)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≤ 11 * R / 8) :
    dyadicShellTime R δ m t = 0 := by
  have hle : (t - R) / R ≤ 3 / 8 :=
    (div_le_div_iff₀ hR (by norm_num)).mpr (by linarith)
  rw [dyadicShellTime_apply, unitShellBump_eq_zero_of_le hle, zero_pow (by omega), mul_zero]

private lemma dyadicShellTime_eq_zero_of_ge_fifteen_eighths {R : ℝ} (hR : 0 < R) (δ : ℝ)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 15 * R / 8 ≤ t) :
    dyadicShellTime R δ m t = 0 := by
  have hge : 7 / 8 ≤ (t - R) / R :=
    (div_le_div_iff₀ (by norm_num) hR).mpr (by linarith)
  rw [dyadicShellTime_apply, unitShellBump_eq_zero_of_ge hge, zero_pow (by omega), mul_zero]

/-- For $R > 0$ and $m \ge 1$, `dyadicShellTime R δ m` vanishes on $(-\infty, R]$. -/
theorem dyadicShellTime_eq_zero_of_le {R : ℝ} (hR : 0 < R) (δ : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : t ≤ R) :
    dyadicShellTime R δ m t = 0 :=
  dyadicShellTime_eq_zero_of_le_eleven_eighths hR δ hm (by linarith)

/-- For $R > 0$ and $m \ge 1$, `dyadicShellTime R δ m` vanishes on $[2R, \infty)$. -/
theorem dyadicShellTime_eq_zero_of_ge {R : ℝ} (hR : 0 < R) (δ : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 2 * R ≤ t) :
    dyadicShellTime R δ m t = 0 :=
  dyadicShellTime_eq_zero_of_ge_fifteen_eighths hR δ hm (by linarith)

/-- For $R > 0$ and $m \ge 1$, `tsupport (dyadicShellTime R δ m) ⊆ [11R/8, 15R/8]`. -/
theorem tsupport_dyadicShellTime_subset {R : ℝ} (hR : 0 < R) (δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    tsupport (dyadicShellTime R δ m) ⊆ Set.Icc (11 * R / 8) (15 * R / 8) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht
  exact ⟨le_of_not_gt fun hlt ↦
      ht (dyadicShellTime_eq_zero_of_le_eleven_eighths hR δ hm hlt.le),
    le_of_not_gt fun hgt ↦
      ht (dyadicShellTime_eq_zero_of_ge_fifteen_eighths hR δ hm hgt.le)⟩

/-- Uniform scale-invariant derivative bound
$|\partial_t(\mathrm{dyadicShellTime}\,R\,\delta\,m)(t)| \le C R^{-\delta - 1}$ for all $R > 0$
and $t \in \mathbb{R}$, with $C > 0$ independent of $R$ and $t$. -/
theorem exists_abs_deriv_dyadicShellTime_le (δ : ℝ) (m : ℕ) :
    ∃ C > 0, ∀ (R : ℝ) (t : ℝ), 0 < R →
      |deriv (dyadicShellTime R δ m) t| ≤ C * R ^ (-δ - 1) := by
  let g : ℝ → ℝ := fun s ↦ unitShellBump s ^ m
  have hg_cd : ContDiff ℝ (1 : ℕ) g := (contDiff_unitShellBump (n := 1)).pow m
  have hdg_cont : Continuous (deriv g) := hg_cd.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdg_cont.continuousOn (s := Set.Icc (3 / 8 : ℝ) (7 / 8)))
  let M₀ := max M 0 + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hdg_le : ∀ s : ℝ, |deriv g s| ≤ M₀ := by
    intro s
    by_cases hs : s ∈ Set.Icc (3 / 8 : ℝ) (7 / 8)
    · have h1 := hM s hs
      rw [Real.norm_eq_abs] at h1
      linarith [le_max_left M 0]
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      have hev : g =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) ^ m := by
        rcases hs with hlt | hgt
        · filter_upwards [Iio_mem_nhds hlt] with y hy
          change unitShellBump y ^ m = 0 ^ m
          rw [unitShellBump_eq_zero_of_le (mem_Iio.mp hy).le]
        · filter_upwards [Ioi_mem_nhds hgt] with y hy
          change unitShellBump y ^ m = 0 ^ m
          rw [unitShellBump_eq_zero_of_ge (mem_Ioi.mp hy).le]
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact hM₀_pos.le
  refine ⟨M₀, hM₀_pos, fun R t hR ↦ ?_⟩
  have hinner : HasDerivAt (fun τ : ℝ ↦ (τ - R) / R) R⁻¹ t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const R).div_const R
  have hg_diff : HasDerivAt g (deriv g ((t - R) / R)) ((t - R) / R) :=
    (hg_cd.differentiable one_ne_zero _).hasDerivAt
  have hder : deriv (dyadicShellTime R δ m) t =
      R ^ (-δ) * (deriv g ((t - R) / R) * R⁻¹) := by
    have hcomp := (hg_diff.comp t hinner).const_mul (R ^ (-δ))
    exact hcomp.deriv
  rw [hder, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _),
    abs_of_pos (inv_pos.mpr hR)]
  calc R ^ (-δ) * (|deriv g ((t - R) / R)| * R⁻¹)
      ≤ R ^ (-δ) * (M₀ * R⁻¹) := by gcongr; exact hdg_le _
    _ = M₀ * (R ^ (-δ) * R ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    _ = M₀ * R ^ (-δ - 1) := by rw [← Real.rpow_add hR]; ring_nf

/-- For $p \ge 1$, $R > 0$, $B > 0$, $m \ge 1$, and $k \ge 1$, the dyadic shell space-time product
`z ↦ dyadicShellTime R δ m z.1 * paperSpatialProfile B z.2 ^ k` is an admissible test function on
`(0, 2 * R)`. -/
theorem isAdmissibleTestFun_dyadicShellTime_mul_paperSpatialProfile_pow {d : ℕ}
    {p R B δ : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hB : 0 < B) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsAdmissibleTestFun d (ENNReal.ofReal p) (2 * R)
      (fun z ↦ dyadicShellTime R δ m z.1 * paperSpatialProfile B z.2 ^ k) := by
  have hcd : ContDiff ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        dyadicShellTime R δ m z.1 * paperSpatialProfile B z.2 ^ k) :=
    ((contDiff_dyadicShellTime R δ m).comp contDiff_fst).mul
      (((contDiff_paperSpatialProfile B).pow k).comp contDiff_snd)
  have hsupp : tsupport
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        dyadicShellTime R δ m z.1 * paperSpatialProfile B z.2 ^ k) ⊆
      Set.Icc 0 (2 * R) ×ˢ Metric.closedBall 0 (2 * B) := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_Icc.prod Metric.isClosed_closedBall)
    rw [Function.mem_support] at hz
    have ht_ne : dyadicShellTime R δ m z.1 ≠ 0 :=
      fun h0 ↦ hz (by rw [h0, zero_mul])
    have hx_ne : paperSpatialProfile B z.2 ≠ 0 :=
      fun h0 ↦ hz (by rw [h0, zero_pow (by omega), mul_zero])
    have ht_mem := tsupport_dyadicShellTime_subset hR δ hm (subset_tsupport _ ht_ne)
    have hx_mem := tsupport_paperSpatialProfile_subset_closedBall hB (subset_tsupport _ hx_ne)
    exact ⟨⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, hx_mem⟩
  exact isAdmissibleTestFun_of_contDiff_tsupport hp hB hcd hsupp

end DyadicShellCutoff

/-! ### 3. Memory Kernel Lower Bound Against `dyadicShellTime` -/

section MemoryShellPairing

private lemma ae_integrableOn_rl_kernel_of_integrableOn {T γ : ℝ} (hγ1 : γ < 1)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioo 0 T) volume) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      IntegrableOn
        (fun s ↦ ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) * w s)
        (Set.Ioo 0 t) volume := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hG : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
  let g : ℝ → ℝ≥0∞ := hw.aestronglyMeasurable.eNorm.mk (fun s ↦ ‖w s‖ₑ)
  have hg_meas : Measurable g := hw.aestronglyMeasurable.eNorm.measurable_mk
  have hg_ae : (fun s ↦ ‖w s‖ₑ) =ᵐ[volume.restrict (Set.Ioo 0 T)] g :=
    hw.aestronglyMeasurable.eNorm.ae_eq_mk
  have hg_lt : ∫⁻ s in Set.Ioo 0 T, g s < ⊤ := by
    rw [← lintegral_congr_ae hg_ae]
    exact hw.hasFiniteIntegral
  let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ if s < t then ENNReal.ofReal ((t - s) ^ (-γ)) else 0
  have hk_meas : Measurable (fun p : ℝ × ℝ ↦ k p.1 p.2 * g p.2) := by
    refine (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_
      measurable_const).mul (hg_meas.comp measurable_snd)
    exact ((measurable_fst.sub measurable_snd).pow_const (-γ)).ennreal_ofReal
  have hcol : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      ∫⁻ t in Set.Ioo 0 T, k t s ≤ ENNReal.ofReal (T ^ (1 - γ) / (1 - γ)) := by
    intro s hs
    have h_int : IntegrableOn (fun t ↦ (t - s) ^ (-γ)) (Set.Ioo s T) volume := by
      have h1 : IntervalIntegrable (fun y ↦ y ^ (-γ)) volume 0 (T - s) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -γ)
      have h2 : IntervalIntegrable (fun t ↦ (t - s) ^ (-γ)) volume s T := by
        simpa using h1.comp_sub_right s
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp h2
    have hset : ∫⁻ t in Set.Ioo 0 T, k t s =
        ∫⁻ t in Set.Ioo s T, ENNReal.ofReal ((t - s) ^ (-γ)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases hst : s < t
      · by_cases htT : t < T
        · have ht0 : 0 < t := hs.1.trans hst
          simp [Set.indicator, ht0, htT, hst, k]
        · simp [Set.indicator, htT, hst, k]
      · have hnot : ¬ (s < t ∧ t < T) := fun h ↦ hst h.1
        by_cases ht0T : t ∈ Set.Ioo 0 T
        · simp [Set.indicator, ht0T, hst, k]
        · simp [Set.indicator, ht0T, hnot]
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal h_int]
    · apply ENNReal.ofReal_le_ofReal
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_comp_sub_right (fun y ↦ y ^ (-γ)) s, sub_self,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -γ)),
        Real.zero_rpow (by linarith : -γ + 1 ≠ 0), sub_zero, show -γ + 1 = 1 - γ by ring]
      gcongr
      · exact sub_nonneg.mpr hs.2.le
      · exact sub_le_self T hs.1.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg (sub_pos.mpr ht.1).le _
  have hswap_lt : ∫⁻ t in Set.Ioo 0 T, ∫⁻ s in Set.Ioo 0 T, k t s * g s < ⊤ := by
    rw [lintegral_lintegral_swap hk_meas.aemeasurable]
    have hle : ∫⁻ s in Set.Ioo 0 T, ∫⁻ t in Set.Ioo 0 T, k t s * g s ≤
        ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (T ^ (1 - γ) / (1 - γ)) * g s := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hkt_meas : Measurable (fun t : ℝ ↦ k t s) :=
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (((measurable_id.sub measurable_const).pow_const (-γ)).ennreal_ofReal)
          measurable_const
      rw [lintegral_mul_const (g s) hkt_meas]
      gcongr
      exact hcol s hs
    rw [lintegral_const_mul _ hg_meas] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt)
  have ht_meas : Measurable (fun t ↦ ∫⁻ s in Set.Ioo 0 T, k t s * g s) :=
    hk_meas.lintegral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_lt_top ht_meas hswap_lt.ne] with t ht hfin
  have hsm_k : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ))
      (Set.Ioo 0 t) := by
    refine ((continuousOn_const.sub continuousOn_id).rpow_const
      fun s (hs : s ∈ Set.Ioo 0 t) ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _
  have hsm : AEStronglyMeasurable
      (fun s ↦ ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) * w s)
      (volume.restrict (Set.Ioo 0 t)) :=
    (hsm_k.aestronglyMeasurable measurableSet_Ioo).mul
      (hw.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2.le) le_rfl))
  refine ⟨hsm, ?_⟩
  rw [HasFiniteIntegral]
  have hg_sub : (fun s ↦ ‖w s‖ₑ) =ᵐ[volume.restrict (Set.Ioo 0 t)] g :=
    ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2.le) le_rfl) hg_ae
  have hbound : ∫⁻ s in Set.Ioo 0 t,
        ‖((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) * w s‖ₑ ≤
      ENNReal.ofReal (Real.Gamma (1 - γ))⁻¹ * ∫⁻ s in Set.Ioo 0 T, k t s * g s := by
    have hprod_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((t - s) ^ (-γ)) * g s) :=
      (((measurable_const.sub measurable_id).pow_const (-γ)).ennreal_ofReal).mul hg_meas
    have hcongr : ∫⁻ s in Set.Ioo 0 t,
          ‖((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) * w s‖ₑ =
        ENNReal.ofReal (Real.Gamma (1 - γ))⁻¹ *
          ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal ((t - s) ^ (-γ)) * g s := by
      refine (lintegral_congr_ae ?_).trans (lintegral_const_mul _ hprod_meas)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub] with s hs hgs
      rw [eNorm_mul, ← ofReal_norm, show 1 - γ - 1 = -γ by ring, div_eq_mul_inv,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          (inv_nonneg.mpr hG.le)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hs.2).le _), hgs]
      ring
    have hsub_lint : ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal ((t - s) ^ (-γ)) * g s ≤
        ∫⁻ s in Set.Ioo 0 T, k t s * g s := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioo 0 t
      · have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem hsT, k, hs.2]
      · simp [Set.indicator_of_notMem hs]
    rw [hcongr]
    gcongr
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- Memory kernel pairing lower bound against the smooth dyadic temporal shell cutoff
`dyadicShellTime R (1 - γ) m` and spatial power cutoff `paperSpatialProfile B₀ ^ k`:
for $2 T_0 \le R$, $0 < \gamma < 1$, $q > 1$, $m \ge 1$, $k \ge 1$, and a nonnegative
$u \in L^{2q}_{\mathrm{loc}}(Q_{2R})$, testing $I_{0^+}^{1 - \gamma}(u^q)$ against the dyadic shell
controls $\int_{(0, T_0) \times B(0, B_0)} u^q$ uniformly in $R$. -/
theorem memory_pairing_dyadicShellTime_ge {d : ℕ} {T₀ B₀ R γ q : ℝ}
    (hT₀ : 0 < T₀) (hB₀ : 0 < B₀) (hR : 2 * T₀ ≤ R) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) (2 * R) u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d (2 * R)), 0 ≤ u z) (hq : 1 < q) :
    ((1 / 4 : ℝ) * (2 : ℝ) ^ (-γ)) * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q ≤
      Real.Gamma (1 - γ) * ∫ z in spaceTimeSlab d (2 * R),
        MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
          (dyadicShellTime R (1 - γ) m z.1 * paperSpatialProfile B₀ z.2 ^ k) := by
  have hR0 : 0 < R := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hG : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h2q0 : 0 < 2 * q := by linarith
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ dyadicShellTime R (1 - γ) m z.1 * paperSpatialProfile B₀ z.2 ^ k
  let RL : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1
  have hφ_adm : IsAdmissibleTestFun d (ENNReal.ofReal 2) (2 * R) φ :=
    isAdmissibleTestFun_dyadicShellTime_mul_paperSpatialProfile_pow one_le_two hR0 hB₀ hm hk
  have hint_slab : IntegrableOn (fun z ↦ RL z * φ z) (spaceTimeSlab d (2 * R)) volume :=
    integrableOn_riemannLiouvilleIntegral_rpow_mul_testFun hγ1 hq0 hu_2q hφ_adm
  have hae_nn_slice : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (2 * R)), 0 ≤ u (s, x) := by
    have hprod : ∀ᵐ z ∂(volume.restrict (Set.Ioo 0 (2 * R))).prod volume, 0 ≤ u z := by
      simpa [spaceTimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ] using hu_nn
    have hswap : ∀ᵐ p ∂volume.prod (volume.restrict (Set.Ioo 0 (2 * R))), 0 ≤ u (p.2, p.1) :=
      (Measure.measurePreserving_swap (μ := volume)
        (ν := volume.restrict (Set.Ioo 0 (2 * R)))).quasiMeasurePreserving.ae hprod
    exact Measure.ae_ae_of_ae_prod hswap
  have hae_rhs_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d (2 * R)), 0 ≤ RL z * φ z := by
    have h_lift_x : ∀ᵐ z ∂(volume.restrict (Set.Ioo 0 (2 * R))).prod volume,
        ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (2 * R)), 0 ≤ u (s, z.2) :=
      Measure.quasiMeasurePreserving_snd.ae hae_nn_slice
    have hlift : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d (2 * R)),
        ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (2 * R)), 0 ≤ u (s, z.2) := by
      simpa [spaceTimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ] using h_lift_x
    filter_upwards [ae_restrict_mem (measurableSet_spaceTimeSlab d (2 * R)), hlift] with z hz hux
    rw [mem_spaceTimeSlab_iff] at hz
    have hφ_nn : 0 ≤ φ z :=
      mul_nonneg (dyadicShellTime_nonneg hR0 (1 - γ) m z.1)
        (pow_nonneg (paperSpatialProfile_nonneg B₀ z.2) k)
    have hRL_nn : 0 ≤ RL z := by
      simp only [RL, MeasureTheory.riemannLiouvilleIntegral_def, smul_eq_mul]
      refine integral_nonneg_of_ae ?_
      have hux_t := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hz.2.le) le_rfl) hux
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hux_t] with s hs hus
      exact mul_nonneg
        (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
        (Real.rpow_nonneg hus q)
    exact mul_nonneg hRL_nn hφ_nn
  let S_shell : Set ℝ := Set.Ioo (3 * R / 2) (7 * R / 4)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 B₀
  have hsub_slab : S_shell ×ˢ B ⊆ spaceTimeSlab d (2 * R) := by
    intro z hz
    rw [mem_spaceTimeSlab_iff]
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hstep1 : ∫ z in S_shell ×ˢ B, RL z * φ z ≤
      ∫ z in spaceTimeSlab d (2 * R), RL z * φ z :=
    setIntegral_mono_set hint_slab hae_rhs_nn hsub_slab.eventuallySubset
  have hφ_eq_on : ∀ z ∈ S_shell ×ˢ B, φ z = R ^ (-(1 - γ)) := by
    intro z hz
    have ht_mem : z.1 ∈ Set.Icc (3 * R / 2) (7 * R / 4) := Ioo_subset_Icc_self hz.1
    have hx_le : ‖z.2‖ ≤ B₀ := (mem_ball_zero_iff.mp hz.2).le
    simp only [φ, dyadicShellTime_eq_of_mem hR0 (1 - γ) m ht_mem,
      paperSpatialProfile_eq_one_of_norm_le hB₀ hx_le, one_pow, mul_one]
  have hstep1_eq : ∫ z in S_shell ×ˢ B, RL z * φ z =
      (∫ z in S_shell ×ˢ B, RL z) * R ^ (-(1 - γ)) := by
    have hcongr_on : EqOn (fun z ↦ RL z * φ z) (fun z ↦ RL z * R ^ (-(1 - γ))) (S_shell ×ˢ B) :=
      fun z hz ↦ by dsimp only; rw [hφ_eq_on z hz]
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_ball) hcongr_on,
      integral_mul_const]
  have hint_RL_shell : IntegrableOn RL (S_shell ×ˢ B) volume := by
    have hint_mul : IntegrableOn (fun z ↦ RL z * R ^ (-(1 - γ))) (S_shell ×ˢ B) volume :=
      (hint_slab.mono_set hsub_slab).congr_fun
        (fun z hz ↦ by dsimp only; rw [hφ_eq_on z hz])
        (measurableSet_Ioo.prod measurableSet_ball)
    have hpow_ne : R ^ (-(1 - γ)) ≠ 0 := (Real.rpow_pos_of_pos hR0 _).ne'
    refine (hint_mul.mul_const (R ^ (-(1 - γ)))⁻¹).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 B₀
  have hK : IsCompact K := isCompact_closedBall 0 B₀
  have hu_memLp : MemLp u (ENNReal.ofReal (2 * q)) (volume.restrict (Set.Ioo 0 (2 * R) ×ˢ K)) :=
    hu_2q K hK
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * R))) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 (2 * R) ×ˢ K)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact (ENNReal.mul_lt_top measure_Ioo_lt_top hK.measure_lt_top).ne
  have hu2q_int : IntegrableOn (fun z ↦ ‖u z‖ ^ (2 * q)) (Set.Ioo 0 (2 * R) ×ˢ K) volume := by
    have h := memLp_one_iff_integrable.mp (hu_memLp.norm_rpow (ENNReal.ofReal_pos.mpr h2q0).ne'
      ENNReal.ofReal_ne_top)
    simpa [IntegrableOn, ENNReal.toReal_ofReal hq0.le] using h
  have huq_memLp2 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q) 2
      (volume.restrict (Set.Ioo 0 (2 * R) ×ˢ K)) := by
    have hm_uq : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q)
        (volume.restrict (Set.Ioo 0 (2 * R) ×ˢ K)) :=
      (hu_memLp.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm_uq).mpr ?_
    refine hu2q_int.mono' (hm_uq.aemeasurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two,
      show (u z ^ q) ^ (2 : ℝ) = |u z ^ q| ^ (2 : ℝ) from by
        rw [Real.rpow_two, Real.rpow_two, sq_abs]]
    calc |u z ^ q| ^ (2 : ℝ) ≤ (‖u z‖ ^ q) ^ (2 : ℝ) := by
          gcongr
          rw [Real.norm_eq_abs]
          exact Real.abs_rpow_le_abs_rpow (u z) q
      _ = ‖u z‖ ^ (2 * q) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_comm q 2]
  have huq_int_B : IntegrableOn (fun z ↦ u z ^ q) (Set.Ioo 0 (2 * R) ×ˢ B) volume :=
    IntegrableOn.mono_set (huq_memLp2.integrable one_le_two)
      (Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall)
  have hT₀_lt_2R : T₀ < 2 * R := by linarith
  have huq_int_T0 : IntegrableOn (fun z ↦ u z ^ q) (Set.Ioo 0 T₀ ×ˢ B) volume :=
    huq_int_B.mono_set (Set.prod_mono (Set.Ioo_subset_Ioo_right hT₀_lt_2R.le) Set.Subset.rfl)
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.2
      (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) hK.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict S_shell) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T₀)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have huq_prod : Integrable (fun z ↦ u z ^ q)
      ((volume.restrict (Set.Ioo 0 (2 * R))).prod (volume.restrict B)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hRL_prod : Integrable RL ((volume.restrict S_shell).prod (volume.restrict B)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have huq_T0_prod : Integrable (fun z ↦ u z ^ q)
      ((volume.restrict (Set.Ioo 0 T₀)).prod (volume.restrict B)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let c_ker : ℝ := (2 * R) ^ (-γ) / Real.Gamma (1 - γ)
  have hae_B : ∀ᵐ x ∂volume.restrict B,
      (R / 4) * (c_ker * ∫ s in Set.Ioo 0 T₀, u (s, x) ^ q) ≤ ∫ t in S_shell, RL (t, x) := by
    filter_upwards [huq_prod.prod_left_ae, hRL_prod.prod_left_ae,
      ae_mono Measure.restrict_le_self hae_nn_slice] with x hux_int hRLx_int hux_nn
    have hker_ae := ae_integrableOn_rl_kernel_of_integrableOn hγ1 hux_int
    have hshell_sub : S_shell ⊆ Set.Ioo 0 (2 * R) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hker_shell := ae_mono (Measure.restrict_mono hshell_sub le_rfl) hker_ae
    have hpt : ∀ᵐ t ∂volume.restrict S_shell,
        c_ker * ∫ s in Set.Ioo 0 T₀, u (s, x) ^ q ≤ RL (t, x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hker_shell] with t ht hker_t
      have hT₀_lt_t : T₀ < t := by linarith [ht.1]
      have hux_nn_t :=
        ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right (by linarith [ht.2])) le_rfl)
          hux_nn
      have hker_nn : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t),
          0 ≤ ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) * u (s, x) ^ q := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hux_nn_t] with s hs hus
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
          (Real.rpow_nonneg hus q)
      have hsub_T0 : Set.Ioo 0 T₀ ⊆ Set.Ioo 0 t := Set.Ioo_subset_Ioo_right hT₀_lt_t.le
      have hmono1 : ∫ s in Set.Ioo 0 T₀,
            ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) * u (s, x) ^ q ≤ RL (t, x) := by
        simpa only [RL, MeasureTheory.riemannLiouvilleIntegral_def, smul_eq_mul] using
          setIntegral_mono_set hker_t hker_nn hsub_T0.eventuallySubset
      have hux_T0 : IntegrableOn (fun s ↦ u (s, x) ^ q) (Set.Ioo 0 T₀) volume :=
        IntegrableOn.mono_set hux_int (Set.Ioo_subset_Ioo_right hT₀_lt_2R.le)
      have hmono2 : c_ker * ∫ s in Set.Ioo 0 T₀, u (s, x) ^ q ≤
          ∫ s in Set.Ioo 0 T₀,
            ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) * u (s, x) ^ q := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hux_T0.const_mul c_ker) (hker_t.mono_set hsub_T0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_mono (Measure.restrict_mono hsub_T0 le_rfl) hux_nn_t] with s hs hus
        have hts_pos : 0 < t - s := by linarith [hs.2]
        have hts_le : t - s ≤ 2 * R := by linarith [hs.1, ht.2]
        have hrpow : (2 * R) ^ (-γ) ≤ (t - s) ^ (1 - γ - 1) := by
          rw [show 1 - γ - 1 = -γ by ring]
          exact Real.rpow_le_rpow_of_nonpos hts_pos hts_le (by linarith)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hrpow hG.le) (Real.rpow_nonneg hus q)
      exact hmono2.trans hmono1
    have hconst_int := integral_mono_ae (integrable_const _) hRLx_int hpt
    have hvol : volume.real S_shell = R / 4 := by
      simp only [S_shell, Real.volume_real_Ioo,
        max_eq_left (by linarith : 0 ≤ 7 * R / 4 - 3 * R / 2)]
      ring
    simpa [integral_const, smul_eq_mul, hvol] using hconst_int
  have hRL_fubini : ∫ z in S_shell ×ˢ B, RL z = ∫ x in B, ∫ t in S_shell, RL (t, x) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm RL hRL_prod
  have huq_fubini : ∫ z in Set.Ioo 0 T₀ ×ˢ B, u z ^ q =
      ∫ x in B, ∫ s in Set.Ioo 0 T₀, u (s, x) ^ q := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm (fun z ↦ u z ^ q) huq_T0_prod
  have hint_B := integral_mono_ae
    ((huq_T0_prod.integral_prod_right).const_mul ((R / 4) * c_ker))
    hRL_prod.integral_prod_right
    (by
      filter_upwards [hae_B] with x hx
      simpa [mul_assoc] using hx)
  rw [integral_const_mul, ← huq_fubini, ← hRL_fubini] at hint_B
  have hstep2 : ((1 / 4 : ℝ) * (2 : ℝ) ^ (-γ)) * ∫ z in Set.Ioo 0 T₀ ×ˢ B, u z ^ q =
      Real.Gamma (1 - γ) *
        (((R / 4) * c_ker * ∫ z in Set.Ioo 0 T₀ ×ˢ B, u z ^ q) * R ^ (-(1 - γ))) := by
    have h2R_pow : (2 * R) ^ (-γ) = (2 : ℝ) ^ (-γ) * R ^ (-γ) :=
      Real.mul_rpow zero_le_two hR0.le
    have hR_combine : R ^ (-γ) * R ^ (-(1 - γ)) = R⁻¹ := by
      rw [← Real.rpow_add hR0, show -γ + -(1 - γ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    dsimp [c_ker]
    rw [h2R_pow]
    calc ((1 / 4 : ℝ) * (2 : ℝ) ^ (-γ)) * ∫ z in Set.Ioo 0 T₀ ×ˢ B, u z ^ q
        = ((R / 4) * R⁻¹ * (2 : ℝ) ^ (-γ)) * ∫ z in Set.Ioo 0 T₀ ×ˢ B, u z ^ q := by
            congr 1; field_simp [hR0.ne']
      _ = ((R / 4) * (R ^ (-γ) * R ^ (-(1 - γ))) * (2 : ℝ) ^ (-γ)) *
            ∫ z in Set.Ioo 0 T₀ ×ˢ B, u z ^ q := by rw [hR_combine]
      _ = Real.Gamma (1 - γ) *
            (((R / 4) * ((2 : ℝ) ^ (-γ) * R ^ (-γ) / Real.Gamma (1 - γ)) *
              ∫ z in Set.Ioo 0 T₀ ×ˢ B, u z ^ q) * R ^ (-(1 - γ))) := by
            field_simp [hG.ne']
  rw [hstep2]
  refine mul_le_mul_of_nonneg_left ?_ hG.le
  calc ((R / 4) * c_ker * ∫ z in Set.Ioo 0 T₀ ×ˢ B, u z ^ q) * R ^ (-(1 - γ))
      ≤ (∫ z in S_shell ×ˢ B, RL z) * R ^ (-(1 - γ)) :=
        mul_le_mul_of_nonneg_right hint_B (Real.rpow_nonneg hR0.le _)
    _ = ∫ z in S_shell ×ˢ B, RL z * φ z := hstep1_eq.symm
    _ ≤ ∫ z in spaceTimeSlab d (2 * R), RL z * φ z := hstep1

end MemoryShellPairing

/-! ### 4. Spatial Gradient-Power Ratio Bound for `paperSpatialProfile B ^ k` -/

section SpatialGradientPowerRatio

/-- Chain-rule formula for the gradient of `y ↦ paperSpatialProfile B y ^ k`. -/
theorem gradient_paperSpatialProfile_pow {d : ℕ} (B : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ paperSpatialProfile B y ^ k) x =
      ((k : ℝ) * paperSpatialProfile B x ^ (k - 1)) • ∇ (paperSpatialProfile B) x := by
  have hf : HasGradientAt (paperSpatialProfile (d := d) B) (∇ (paperSpatialProfile B) x) x :=
    ((contDiff_paperSpatialProfile (d := d) (n := 1) B).differentiable one_ne_zero x).hasGradientAt
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ k)
      ((k : ℝ) * paperSpatialProfile B x ^ (k - 1)) (paperSpatialProfile B x) :=
    hasDerivAt_pow k (paperSpatialProfile B x)
  exact (hpow.comp_hasGradientAt hf).gradient

/-- For $p > 1$ and $k \in \mathbb{N}$ with $p \le k$, there exists $C > 0$ independent of
$B > 0$ and $x \in \mathbb{R}^d$ such that whenever `paperSpatialProfile B x > 0`,
$\|\nabla(\varphi_1^k)(x)\|^p (\varphi_1(x)^k)^{1 - p} \le C B^{-p}$. -/
theorem exists_norm_grad_pow_div_pow_le {d : ℕ} {p : ℝ} (hp : 1 < p) {k : ℕ}
    (hkp : p ≤ (k : ℝ)) :
    ∃ C > 0, ∀ (B : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < B →
      0 < paperSpatialProfile B x →
      ‖∇ (fun y ↦ paperSpatialProfile B y ^ k) x‖ ^ p *
        (paperSpatialProfile B x ^ k) ^ (1 - p) ≤ C * B ^ (-p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hk_pos : (0 : ℝ) < k := hp0.trans_le hkp
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos)
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_norm_gradient_paperSpatialProfile_le d
  refine ⟨(k : ℝ) ^ p * C₁ ^ p, by positivity, fun B x hB hpos ↦ ?_⟩
  let fx := paperSpatialProfile B x
  have hfx_le : fx ≤ 1 := paperSpatialProfile_le_one B x
  have hnorm_pow : ‖∇ (fun y ↦ paperSpatialProfile B y ^ k) x‖ ^ p =
      (k : ℝ) ^ p * fx ^ (((k : ℝ) - 1) * p) * ‖∇ (paperSpatialProfile B) x‖ ^ p := by
    rw [gradient_paperSpatialProfile_pow, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hk_pos.le (pow_nonneg hpos.le _)),
      Real.mul_rpow (mul_nonneg hk_pos.le (pow_nonneg hpos.le _)) (norm_nonneg _),
      Real.mul_rpow hk_pos.le (pow_nonneg hpos.le _),
      ← Real.rpow_natCast fx (k - 1), ← Real.rpow_mul hpos.le, Nat.cast_sub hk1, Nat.cast_one]
  have hfx_combine : fx ^ (((k : ℝ) - 1) * p) * (fx ^ k) ^ (1 - p) = fx ^ ((k : ℝ) - p) := by
    rw [← Real.rpow_natCast fx k, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    congr 1
    ring
  have hfx_rpow_le : fx ^ ((k : ℝ) - p) ≤ 1 :=
    Real.rpow_le_one hpos.le hfx_le (sub_nonneg.mpr hkp)
  have hgrad_pow : ‖∇ (paperSpatialProfile B) x‖ ^ p ≤ C₁ ^ p * B ^ (-p) := by
    calc ‖∇ (paperSpatialProfile B) x‖ ^ p
        ≤ (C₁ / B) ^ p := Real.rpow_le_rpow (norm_nonneg _) (hgrad B x hB) hp0.le
      _ = C₁ ^ p / B ^ p := Real.div_rpow hC₁.le hB.le p
      _ = C₁ ^ p * B ^ (-p) := by rw [div_eq_mul_inv, ← Real.rpow_neg hB.le]
  calc ‖∇ (fun y ↦ paperSpatialProfile B y ^ k) x‖ ^ p * (fx ^ k) ^ (1 - p)
      = (k : ℝ) ^ p * (fx ^ (((k : ℝ) - 1) * p) * (fx ^ k) ^ (1 - p)) *
          ‖∇ (paperSpatialProfile B) x‖ ^ p := by rw [hnorm_pow]; ring
    _ = (k : ℝ) ^ p * fx ^ ((k : ℝ) - p) * ‖∇ (paperSpatialProfile B) x‖ ^ p := by
        rw [hfx_combine]
    _ ≤ (k : ℝ) ^ p * 1 * (C₁ ^ p * B ^ (-p)) := by
        gcongr
    _ = ((k : ℝ) ^ p * C₁ ^ p) * B ^ (-p) := by ring

end SpatialGradientPowerRatio

end Papers.arxiv_2110_00729

end
