/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng, Christopher Felder, "On the
   geometry of the multiplier space of $\ell_A^p$", arXiv:2111.02558v1,
   https://arxiv.org/abs/2111.02558v1, DOI: https://doi.org/10.1515/conop-2022-0126. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02558.OrthogonalityAndMultipliers

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Clarkson

/-!
# Geometry of $\mathscr{M}_p$ and Functionals on $\mathscr{M}_p$ (`arXiv:2111.02558`, §§5–6)

This module formalizes Sections 5 and 6 of Cheng--Felder, *On the geometry of the multiplier space
of $\ell_A^p$* (`arXiv:2111.02558`):

* **Section 5 (Geometry of $\mathscr{M}_p$)**: Cheng--Ross Pythagorean inequalities
  (`cheng_ross_lpyth`, `cheng_ross_upyth` and real-scalar variants), failure of the lower and
  upper weak parallelogram laws on $\mathscr{M}_p$
  (`not_isLowerWeakParallelogram_multiplierSpace`,
  `not_isUpperWeakParallelogram_multiplierSpace`), explicit Birkhoff--James orthogonal pairs
  (`isBirkhoffOrthogonal_one_monomial_one`,
  `isBirkhoffOrthogonal_one_add_monomial_one_sub_monomial`),
  and failure of both Cheng--Ross Pythagorean inequalities on $\mathscr{M}_p$
  (`not_upyth_multiplierSpace`, `not_lpyth_multiplierSpace`).
* **Section 6 (Functionals $\mathscr{S}_p \subseteq \mathscr{M}_p^*$)**: norm bounds
  `FunctionalSeq.norm_toAnalytic_le` and `FunctionalSeq.ofEllpA` (for $1 < p < \infty$, via
  `MultiplierSpace.dualIso`), point-evaluation growth (`FunctionalSeq.norm_toAnalytic_apply_le`
  with sharp `(1 - ‖w‖)⁻¹` denominator, together with the explicit counterexample
  `FunctionalSeq.not_norm_toAnalytic_apply_le_ellp_bound` refuting the `(1 - |w|^p)^{1/p}`
  denominator stated in the source), difference-quotient boundedness
  `FunctionalSeq.diffQuot` (`‖Q_w L‖ ≤ ‖L‖ / (1 - ‖w‖)`) proved via the uniform boundedness
  principle, an isometric real $\ell^\infty_2$ subspace in $\mathscr{M}_p^*$ yielding failure of
  weak parallelogram laws, Pythagorean inequalities, smoothness, and strict convexity on
  $\mathscr{M}_p^*$ as well as non-smoothness of $\mathscr{M}_p$
  (`not_isSmoothNorm_multiplierSpace`), and the explicit computation `1 < ‖oneAddMonomial p‖`
  for `φ ↦ φ_0 + φ_1` in $\mathscr{S}_p$ for all $1 < p < \infty$ (showing in particular that
  `1 + z` does not norm `1` in $\mathscr{M}_p^*$).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open Complex (AnalyticEllpSpace)
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2111_02558

/-! ### Private analytic and exponent helpers -/

private lemma exists_pos_lt_one_add_rpow_sub_const_mul {r : ℝ} (hr : 1 < r) (K : ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, 1 + K * c ^ r < (1 + c) ^ r := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).rpow_const (Or.inl (by norm_num))
  have hslope0 : Tendsto (slope (fun x : ℝ ↦ (1 + x) ^ r) 0) (𝓝[≠] 0) (𝓝 r) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hslope : Tendsto (fun x : ℝ ↦ ((1 + x) ^ r - 1) / x) (𝓝[>] 0) (𝓝 r) := by
    refine (hslope0.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun x ↦ ?_
    simp [slope_def_field]
  have hzero : Tendsto (fun x : ℝ ↦ K * x ^ (r - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ K * x ^ (r - 1)) :=
      continuous_const.mul (Real.continuous_rpow_const (sub_pos.mpr hr).le)
    have h0 : K * (0 : ℝ) ^ (r - 1) = 0 := by
      rw [Real.zero_rpow (sub_pos.mpr hr).ne', mul_zero]
    have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [h0] using hlim
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), K * x ^ (r - 1) < ((1 + x) ^ r - 1) / x :=
    hzero.eventually_lt hslope (zero_lt_one.trans hr)
  obtain ⟨c, hlt, hc_mem⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hmul : c * (K * c ^ (r - 1)) < (1 + c) ^ r - 1 := by
    simpa [mul_comm c _] using (lt_div_iff₀ hc_mem.1).mp hlt
  have hpow : c * (K * c ^ (r - 1)) = K * c ^ r := by
    calc
      c * (K * c ^ (r - 1)) = K * (c ^ (r - 1) * c) := by ring
      _ = K * c ^ r := by rw [← Real.rpow_add_one hc_mem.1.ne' (r - 1), sub_add_cancel]
  rw [hpow] at hmul
  exact ⟨c, hc_mem, by linarith⟩

private lemma exists_r_mem_Ioo_rpow_lt {p : ℝ} (hp : 1 < p) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ p < 1 - r ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
  have hslope0 : Tendsto (slope (fun r : ℝ ↦ r ^ p) 1) (𝓝[≠] 1) (𝓝 p) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hslope : Tendsto (fun r : ℝ ↦ (1 - r ^ p) / (1 - r)) (𝓝[<] 1) (𝓝 p) := by
    refine (hslope0.mono_left (nhdsWithin_mono 1 fun _ hr ↦ ne_of_lt hr)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    rw [slope_def_field, Real.one_rpow]
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.ne'
    have hne' : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne
    field_simp [hne, hne']
    ring
  have hzero : Tendsto (fun r : ℝ ↦ (1 + r) ^ p * (1 - r) ^ (p - 1)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ (1 + r) ^ p * (1 - r) ^ (p - 1)) :=
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hp0.le).mul
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le)
    simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
      (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      (1 + r) ^ p * (1 - r) ^ (p - 1) < (1 - r ^ p) / (1 - r) :=
    hzero.eventually_lt hslope hp0
  obtain ⟨r, hlt, hr_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_mem.2
  have h1r_mul : ((1 + r) ^ p * (1 - r) ^ (p - 1)) * (1 - r) < 1 - r ^ p :=
    (lt_div_iff₀ h1r_pos).mp hlt
  have hpow : ((1 + r) ^ p * (1 - r) ^ (p - 1)) * (1 - r) = (1 - r ^ 2) ^ p := by
    calc
      ((1 + r) ^ p * (1 - r) ^ (p - 1)) * (1 - r)
        = (1 + r) ^ p * ((1 - r) ^ (p - 1) * (1 - r)) := by ring
      _ = (1 + r) ^ p * (1 - r) ^ p := by
          rw [← Real.rpow_add_one h1r_pos.ne' (p - 1), sub_add_cancel]
      _ = ((1 + r) * (1 - r)) ^ p :=
          (Real.mul_rpow (by linarith [hr_mem.1]) h1r_pos.le).symm
      _ = (1 - r ^ 2) ^ p := by ring_nf
  rw [hpow] at h1r_mul
  exact ⟨r, hr_mem, h1r_mul⟩

private lemma holderConjugate_symm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) :
    q.HolderConjugate p := hpq.symm

private lemma toReal_holderConjugate {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    p.toReal.HolderConjugate q.toReal :=
  ENNReal.HolderConjugate.toReal hp1

private lemma conj_toReal_gt_one {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    1 < q.toReal :=
  (toReal_holderConjugate hp1).symm.lt

private lemma conj_ne_top {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    q ≠ ∞ := by
  intro hq
  have h1 : 1 < (0 : ℝ) := by simpa [hq] using conj_toReal_gt_one (p := p) (q := q) hp1
  linarith

/-! ### Section 1: Geometry of $\mathscr{M}_p$ -/

section GeometryOfMultiplierSpace

/-- **Cheng--Ross Pythagorean inequality (lower weak parallelogram case)** for complex smooth
Banach spaces: if `X` satisfies `r`-LWP(`C`), then `0 < C / (2 ^ (r - 1) - 1)` and
`‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r ≤ ‖x + y‖ ^ r` whenever `x ⊥_ℂ y`. -/
theorem cheng_ross_lpyth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [_hcomp : CompleteSpace X] [_hsmooth : NormedSpace.IsSmoothNorm X]
    {r C : ℝ} (h : BanachSpace.IsLowerWeakParallelogram X r C) :
    0 < C / (2 ^ (r - 1) - 1) ∧
      ∀ x y : X, NormedSpace.IsBirkhoffOrthogonal ℂ x y →
        ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r ≤ ‖x + y‖ ^ r := by
  obtain ⟨hC, hr, _⟩ := BanachSpace.isLowerWeakParallelogram_iff.mp h
  refine ⟨div_pos hC (sub_pos.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hr))),
    fun x y horth ↦ h.birkhoffOrthogonal_pythagorean_of_isBirkhoffOrthogonal horth⟩

/-- Real-scalar version of `cheng_ross_lpyth`. -/
theorem cheng_ross_lpyth_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [_hcomp : CompleteSpace X] [_hsmooth : NormedSpace.IsSmoothNorm X] {r C : ℝ}
    (h : BanachSpace.IsLowerWeakParallelogram X r C) :
    0 < C / (2 ^ (r - 1) - 1) ∧
      ∀ x y : X, NormedSpace.IsBirkhoffOrthogonal ℝ x y →
        ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r ≤ ‖x + y‖ ^ r := by
  obtain ⟨hC, hr, _⟩ := BanachSpace.isLowerWeakParallelogram_iff.mp h
  refine ⟨div_pos hC (sub_pos.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hr))),
    fun x y horth ↦ h.birkhoffOrthogonal_pythagorean horth⟩

/-- **Cheng--Ross Pythagorean inequality (upper weak parallelogram case)** for complex smooth
Banach spaces: if `X` satisfies `r`-UWP(`C`), then `0 < C / (2 ^ (r - 1) - 1)` and
`‖x + y‖ ^ r ≤ ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r` whenever `x ⊥_ℂ y`. -/
theorem cheng_ross_upyth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [_hcomp : CompleteSpace X] [_hsmooth : NormedSpace.IsSmoothNorm X]
    {r C : ℝ} (h : BanachSpace.IsUpperWeakParallelogram X r C) :
    0 < C / (2 ^ (r - 1) - 1) ∧
      ∀ x y : X, NormedSpace.IsBirkhoffOrthogonal ℂ x y →
        ‖x + y‖ ^ r ≤ ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r := by
  obtain ⟨hC, hr, _⟩ := BanachSpace.isUpperWeakParallelogram_iff.mp h
  refine ⟨div_pos hC (sub_pos.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hr))),
    fun x y horth ↦ h.birkhoffOrthogonal_pythagorean_of_isBirkhoffOrthogonal horth⟩

/-- Real-scalar version of `cheng_ross_upyth`. -/
theorem cheng_ross_upyth_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [_hcomp : CompleteSpace X] [_hsmooth : NormedSpace.IsSmoothNorm X] {r C : ℝ}
    (h : BanachSpace.IsUpperWeakParallelogram X r C) :
    0 < C / (2 ^ (r - 1) - 1) ∧
      ∀ x y : X, NormedSpace.IsBirkhoffOrthogonal ℝ x y →
        ‖x + y‖ ^ r ≤ ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r := by
  obtain ⟨hC, hr, _⟩ := BanachSpace.isUpperWeakParallelogram_iff.mp h
  refine ⟨div_pos hC (sub_pos.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hr))),
    fun x y horth ↦ h.birkhoffOrthogonal_pythagorean horth⟩

/-- Failure of the Lower Weak Parallelogram law on $\mathscr{M}_p$ for all $1 \le p \le \infty$,
constants $C > 0$, and exponents $r > 1$. -/
theorem not_isLowerWeakParallelogram_multiplierSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (r C : ℝ) :
    ¬ BanachSpace.IsLowerWeakParallelogram (MultiplierSpace p) r C := by
  intro h
  obtain ⟨hC, hr, hineq⟩ := BanachSpace.isLowerWeakParallelogram_iff.mp h
  let x : MultiplierSpace p := 1
  let y : MultiplierSpace p := MultiplierSpace.monomial p 1
  have hxy := hineq x y
  have hadd : ‖x + y‖ = 2 := by
    rw [show x + y = (1 : ℂ) • (1 : MultiplierSpace p) + (1 : ℂ) • y by dsimp [x]; module,
      MultiplierSpace.norm_add_smul_monomial]
    norm_num
  have hsub : ‖x - y‖ = 2 := by
    rw [show x - y = (1 : ℂ) • (1 : MultiplierSpace p) + (-1 : ℂ) • y by dsimp [x]; module,
      MultiplierSpace.norm_add_smul_monomial]
    norm_num
  rw [hadd, hsub, show ‖x‖ = 1 from MultiplierSpace.norm_one,
    show ‖y‖ = 1 from MultiplierSpace.norm_monomial 1, Real.one_rpow] at hxy
  have h2r : (2 : ℝ) ^ (r - 1) * (1 + 1) = (2 : ℝ) ^ r := by
    rw [show (1 : ℝ) + 1 = (2 : ℝ) ^ (1 : ℝ) by norm_num, ← Real.rpow_add two_pos,
      sub_add_cancel]
  rw [h2r] at hxy
  have hpos : 0 < C * (2 : ℝ) ^ r := mul_pos hC (Real.rpow_pos_of_pos two_pos r)
  linarith

/-- Failure of the Upper Weak Parallelogram law on $\mathscr{M}_p$ for all $1 \le p \le \infty$,
constants $C > 0$, and exponents $r > 1$. -/
theorem not_isUpperWeakParallelogram_multiplierSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (r C : ℝ) :
    ¬ BanachSpace.IsUpperWeakParallelogram (MultiplierSpace p) r C := by
  intro h
  obtain ⟨_, hr, hineq⟩ := BanachSpace.isUpperWeakParallelogram_iff.mp h
  obtain ⟨c, hc_mem, hlt⟩ := exists_pos_lt_one_add_rpow_sub_const_mul hr C
  let x : MultiplierSpace p := (1 : ℂ) • 1 + (c : ℂ) • MultiplierSpace.monomial p 1
  let y : MultiplierSpace p := (1 : ℂ) • 1 + (-c : ℂ) • MultiplierSpace.monomial p 1
  have hxy := hineq x y
  have hx : ‖x‖ = 1 + c := by
    rw [MultiplierSpace.norm_add_smul_monomial, norm_one, Complex.norm_real,
      Real.norm_of_nonneg hc_mem.1.le]
  have hy : ‖y‖ = 1 + c := by
    rw [MultiplierSpace.norm_add_smul_monomial, norm_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hc_mem.1.le]
  have hadd : ‖x + y‖ = 2 := by
    rw [show x + y = (2 : ℂ) • (1 : MultiplierSpace p) by dsimp only [x, y]; module, norm_smul,
      MultiplierSpace.norm_one, mul_one]
    norm_num
  have hsub : ‖x - y‖ = 2 * c := by
    rw [show x - y = ((2 * c : ℝ) : ℂ) • MultiplierSpace.monomial p 1 by
        dsimp only [x, y]; push_cast; module,
      norm_smul, MultiplierSpace.norm_monomial, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two hc_mem.1.le)]
  rw [hx, hy, hadd, hsub] at hxy
  have hL : (2 : ℝ) ^ (r - 1) * ((1 + c) ^ r + (1 + c) ^ r) = (2 : ℝ) ^ r * (1 + c) ^ r := by
    rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one two_pos.ne' (r - 1), sub_add_cancel]
  have hR : (2 : ℝ) ^ r + C * (2 * c) ^ r = (2 : ℝ) ^ r * (1 + C * c ^ r) := by
    rw [Real.mul_rpow zero_le_two hc_mem.1.le]; ring
  rw [hL, hR] at hxy
  have hdiv := le_of_mul_le_mul_left hxy (Real.rpow_pos_of_pos two_pos r)
  linarith

/-- Explicit Birkhoff--James orthogonal pair in $\mathscr{M}_p$: `1 ⊥_{ℳ_p} z`. -/
theorem isBirkhoffOrthogonal_one_monomial_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace.IsBirkhoffOrthogonal ℂ (1 : MultiplierSpace p)
      (MultiplierSpace.monomial p 1) := by
  rw [NormedSpace.isBirkhoffOrthogonal_def]
  intro c
  rw [show (1 : MultiplierSpace p) + c • MultiplierSpace.monomial p 1 =
      (1 : ℂ) • (1 : MultiplierSpace p) + c • MultiplierSpace.monomial p 1 by rw [one_smul],
    MultiplierSpace.norm_add_smul_monomial, MultiplierSpace.norm_one, norm_one]
  exact le_add_of_nonneg_right (norm_nonneg c)

/-- Explicit Birkhoff--James orthogonal pair in $\mathscr{M}_p$: `(1 + z) ⊥_{ℳ_p} (1 - z)`. -/
theorem isBirkhoffOrthogonal_one_add_monomial_one_sub_monomial (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace.IsBirkhoffOrthogonal ℂ
      ((1 : MultiplierSpace p) + MultiplierSpace.monomial p 1)
      ((1 : MultiplierSpace p) - MultiplierSpace.monomial p 1) := by
  rw [NormedSpace.isBirkhoffOrthogonal_def]
  intro c
  have hL : (1 : MultiplierSpace p) + MultiplierSpace.monomial p 1 =
      (1 : ℂ) • (1 : MultiplierSpace p) + (1 : ℂ) • MultiplierSpace.monomial p 1 := by simp
  have hadd : (1 : MultiplierSpace p) + MultiplierSpace.monomial p 1 +
      c • ((1 : MultiplierSpace p) - MultiplierSpace.monomial p 1) =
      (1 + c) • (1 : MultiplierSpace p) + (1 - c) • MultiplierSpace.monomial p 1 := by module
  rw [hadd, MultiplierSpace.norm_add_smul_monomial]
  calc
    ‖(1 : MultiplierSpace p) + MultiplierSpace.monomial p 1‖
      = ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ := by rw [hL, MultiplierSpace.norm_add_smul_monomial]
    _ = ‖(2 : ℂ)‖ := by norm_num
    _ = ‖(1 + c) + (1 - c)‖ := by ring_nf
    _ ≤ ‖1 + c‖ + ‖1 - c‖ := norm_add_le _ _

/-- Failure of the upper Cheng--Ross Pythagorean inequality on $\mathscr{M}_p$ for all
$1 \le p \le \infty$, $r > 1$, and $K > 0$. -/
theorem not_upyth_multiplierSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (r K : ℝ) (hr : 1 < r)
    (_hK : 0 < K) :
    ∃ x y : MultiplierSpace p,
      NormedSpace.IsBirkhoffOrthogonal ℂ x y ∧ ¬ (‖x + y‖ ^ r ≤ ‖x‖ ^ r + K * ‖y‖ ^ r) := by
  obtain ⟨c, hc_mem, hlt⟩ := exists_pos_lt_one_add_rpow_sub_const_mul hr K
  let x : MultiplierSpace p := 1
  let y : MultiplierSpace p := (c : ℂ) • MultiplierSpace.monomial p 1
  refine ⟨x, y, (isBirkhoffOrthogonal_one_monomial_one p).smul_right (c : ℂ), ?_⟩
  have hadd : ‖x + y‖ = 1 + c := by
    rw [show x + y = (1 : ℂ) • (1 : MultiplierSpace p) + (c : ℂ) • MultiplierSpace.monomial p 1
        by dsimp [x, y]; module,
      MultiplierSpace.norm_add_smul_monomial, norm_one, Complex.norm_real,
      Real.norm_of_nonneg hc_mem.1.le]
  have hx : ‖x‖ = 1 := MultiplierSpace.norm_one
  have hy : ‖y‖ = c := by
    dsimp only [y]
    rw [norm_smul, MultiplierSpace.norm_monomial, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc_mem.1.le]
  rw [hadd, hx, hy, Real.one_rpow]
  exact not_le.mpr hlt

/-- Failure of the lower Cheng--Ross Pythagorean inequality on $\mathscr{M}_p$ for all
$1 \le p \le \infty$, $r > 1$, and $K > 0$. -/
theorem not_lpyth_multiplierSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (r K : ℝ) (_hr : 1 < r)
    (hK : 0 < K) :
    ∃ x y : MultiplierSpace p,
      NormedSpace.IsBirkhoffOrthogonal ℂ x y ∧ ¬ (‖x‖ ^ r + K * ‖y‖ ^ r ≤ ‖x + y‖ ^ r) := by
  let x : MultiplierSpace p := 1 + MultiplierSpace.monomial p 1
  let y : MultiplierSpace p := ((1 / 2 : ℝ) : ℂ) • (1 - MultiplierSpace.monomial p 1)
  refine ⟨x, y,
    (isBirkhoffOrthogonal_one_add_monomial_one_sub_monomial p).smul_right ((1 / 2 : ℝ) : ℂ), ?_⟩
  have hx : ‖x‖ = 2 := by
    rw [show x = (1 : ℂ) • (1 : MultiplierSpace p) + (1 : ℂ) • MultiplierSpace.monomial p 1 by
        dsimp [x]; module,
      MultiplierSpace.norm_add_smul_monomial]
    norm_num
  have hy : ‖y‖ = 1 := by
    rw [show y = ((1 / 2 : ℝ) : ℂ) • ((1 : ℂ) • (1 : MultiplierSpace p) +
        (-1 : ℂ) • MultiplierSpace.monomial p 1) by dsimp [y]; module,
      norm_smul, MultiplierSpace.norm_add_smul_monomial]
    norm_num
  have hadd : ‖x + y‖ = 2 := by
    rw [show x + y = ((3 / 2 : ℝ) : ℂ) • (1 : MultiplierSpace p) +
        ((1 / 2 : ℝ) : ℂ) • MultiplierSpace.monomial p 1 by
        dsimp only [x, y]; push_cast; module,
      MultiplierSpace.norm_add_smul_monomial]
    norm_num
  rw [hx, hy, hadd, Real.one_rpow, mul_one]
  linarith

end GeometryOfMultiplierSpace

/-! ### Section 2: Functionals in $\mathscr{S}_p$ -/

namespace FunctionalSeq

section DualBoundsAndEllpA

/-- Every functional sequence $L \in \mathscr{S}_p$ defines an analytic function in
$\ell^\infty_A$ with `‖L.toAnalytic‖_∞ ≤ ‖L‖_{ℳ_p^*}`. -/
theorem norm_toAnalytic_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : FunctionalSeq p) :
    ‖L.toAnalytic‖ ≤ ‖L‖ := by
  rw [AnalyticEllpSpace.norm_eq_ciSup_coeff]
  refine ciSup_le fun n ↦ ?_
  rw [coeff_toAnalytic]
  exact L.norm_coeff_le n

private def mkOfSummable {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ℕ → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (hs : ∀ φ : MultiplierSpace p, Summable fun k : ℕ ↦ a k * φ.coeff k)
    (hb : ∀ φ : MultiplierSpace p, ‖∑' k : ℕ, a k * φ.coeff k‖ ≤ C * ‖φ‖) : FunctionalSeq p where
  coeff := a
  toDual := LinearMap.mkContinuous
    { toFun := fun φ ↦ ∑' k : ℕ, a k * φ.coeff k
      map_add' := fun φ ψ ↦ by
        have h : (fun k : ℕ ↦ a k * (φ + ψ).coeff k) =
            fun k : ℕ ↦ a k * φ.coeff k + a k * ψ.coeff k := funext fun k ↦ by
          rw [MultiplierSpace.coeff_add, mul_add]
        rw [h, (hs φ).tsum_add (hs ψ)]
      map_smul' := fun c φ ↦ by
        have h : (fun k : ℕ ↦ a k * (c • φ).coeff k) =
            fun k : ℕ ↦ c * (a k * φ.coeff k) := funext fun k ↦ by
          rw [MultiplierSpace.coeff_smul]
          ring
        rw [h, tsum_mul_left]
        rfl }
    C hb
  tendsto_pairing φ := (hs φ).hasSum.tendsto_sum_nat

private lemma norm_mkOfSummable_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ φ : MultiplierSpace p, Summable fun k : ℕ ↦ a k * φ.coeff k)
    (hb : ∀ φ : MultiplierSpace p, ‖∑' k : ℕ, a k * φ.coeff k‖ ≤ C * ‖φ‖) :
    ‖mkOfSummable a C hC hs hb‖ ≤ C := by
  rw [norm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC hb

private lemma summable_mul_of_ellpA_multiplier {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (g : ellpA p)
    (φ : MultiplierSpace p) :
    Summable (fun k : ℕ ↦ g.coeff k * φ.coeff k) ∧
      ‖∑' k : ℕ, g.coeff k * φ.coeff k‖ ≤ ‖g‖ * ‖φ‖ := by
  have hpq : p.toReal.HolderConjugate q.toReal := toReal_holderConjugate hp1
  let ψ : MultiplierSpace q := MultiplierSpace.dualIso (q := q) hp1 hp_top φ
  have hholder := lp.tsum_mul_le_mul_norm hpq
    (AnalyticEllpSpace.toLp g) (AnalyticEllpSpace.toLp ψ.toEllpA)
  have hnorm_rew : (fun k : ℕ ↦ ‖AnalyticEllpSpace.toLp g k‖ *
      ‖AnalyticEllpSpace.toLp ψ.toEllpA k‖) = fun k : ℕ ↦ ‖g.coeff k * φ.coeff k‖ := by
    ext k
    rw [AnalyticEllpSpace.toLp_apply, AnalyticEllpSpace.toLp_apply,
      MultiplierSpace.coeff_toEllpA, MultiplierSpace.coeff_dualIso, norm_mul]
  have hsum_norm : Summable fun k : ℕ ↦ ‖g.coeff k * φ.coeff k‖ := by
    simpa only [hnorm_rew] using hholder.1
  have hnorm_le : ‖∑' k : ℕ, g.coeff k * φ.coeff k‖ ≤ ‖g‖ * ‖φ‖ := by
    calc
      ‖∑' k : ℕ, g.coeff k * φ.coeff k‖
        ≤ ∑' k : ℕ, ‖g.coeff k * φ.coeff k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ‖AnalyticEllpSpace.toLp g‖ * ‖AnalyticEllpSpace.toLp ψ.toEllpA‖ := by
          simpa only [hnorm_rew] using hholder.2
      _ = ‖g‖ * ‖ψ.toEllpA‖ := by
          rw [AnalyticEllpSpace.toLp.norm_map, AnalyticEllpSpace.toLp.norm_map]
      _ ≤ ‖g‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left ψ.norm_toEllpA_le (norm_nonneg g)
      _ = ‖g‖ * ‖φ‖ := by
          rw [(MultiplierSpace.dualIso (q := q) hp1 hp_top).norm_map]
  exact ⟨hsum_norm.of_norm, hnorm_le⟩

/-- For $1 < p < \infty$, every $g \in \ell^p_A$ defines a functional in $\mathscr{S}_p$ via
`φ ↦ ⟨g, φ⟩`, since $\mathscr{M}_p \subseteq \ell^{p'}_A$ isometrically via `dualIso`. -/
def ofEllpA {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (g : ellpA p) : FunctionalSeq p :=
  mkOfSummable g.coeff ‖g‖ (norm_nonneg g)
    (fun φ ↦ (summable_mul_of_ellpA_multiplier (q := q) hp1 hp_top g φ).1)
    (fun φ ↦ (summable_mul_of_ellpA_multiplier (q := q) hp1 hp_top g φ).2)

@[simp, grind =] theorem coeff_ofEllpA {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (g : ellpA p) (k : ℕ) :
    (ofEllpA (q := q) hp1 hp_top g).coeff k = g.coeff k := by rfl

theorem ofEllpA_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (g : ellpA p) (φ : MultiplierSpace p) :
    ofEllpA (q := q) hp1 hp_top g φ = pairing g φ.toEllpA := by
  rw [pairing_def, apply_def]
  change ∑' k : ℕ, g.coeff k * φ.coeff k = ∑' k : ℕ, g.coeff k * φ.toEllpA.coeff k
  simp [MultiplierSpace.coeff_toEllpA]

theorem norm_ofEllpA_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (g : ellpA p) :
    ‖ofEllpA (q := q) hp1 hp_top g‖ ≤ ‖g‖ :=
  norm_mkOfSummable_le _ ‖g‖ (norm_nonneg g) _ _

/-- Complete norm chain from Section 6 (`mpstarnormineq`): for $1 < p < \infty$ with conjugate
$q$, $g_q \in \ell^q_A$, and $g_p \in \ell^p_A$,
`‖L.toAnalytic‖_∞ ≤ ‖L‖`, `‖ofHolder hp_top g_q‖ ≤ ‖g_q‖`, and
`‖ofEllpA hp1 hp_top g_p‖ ≤ ‖g_p‖`. -/
theorem norm_chain_bounds {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (L : FunctionalSeq p) (gq : ellpA q) (gp : ellpA p) :
    ‖L.toAnalytic‖ ≤ ‖L‖ ∧
      ‖ofHolder (q := q) hp_top gq‖ ≤ ‖gq‖ ∧
      ‖ofEllpA (q := q) hp1 hp_top gp‖ ≤ ‖gp‖ :=
  ⟨L.norm_toAnalytic_le, norm_ofHolder_le (q := q) hp_top gq,
    norm_ofEllpA_le (q := q) hp1 hp_top gp⟩

/-- **Proposition (Section 6, conjugate-power functional)**: for $1 < p < \infty$ with Hölder
conjugate $q$ and $\varphi \in \mathscr{M}_p$, the conjugate-power functional
$\varphi^{\langle p - 1 \rangle}$ belongs to $\mathscr{S}_p$ with dual norm at most
$\|\varphi\|_{\mathscr{M}_p}^{p - 1}$. -/
theorem ofFuncConjPow_norm_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) :
    ‖ofFuncConjPow (q := q) hp1 hp_top φ‖ ≤ ‖φ‖ ^ (p.toReal - 1) :=
  norm_ofFuncConjPow_le (q := q) hp1 hp_top φ

end DualBoundsAndEllpA

section PointEvaluationGrowth

/-- **Sharp repair of Proposition (Section 6, point-evaluation growth)**: for every
$1 \le p \le \infty$, every $L \in \mathscr{S}_p$, and every $w \in \mathbb{D}$,
`‖L.toAnalytic w‖ ≤ ‖L‖ / (1 - ‖w‖)`. -/
theorem norm_toAnalytic_apply_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : FunctionalSeq p) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖L.toAnalytic w‖ ≤ ‖L‖ / (1 - ‖w‖) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hmem : Memℓp (fun n : ℕ ↦ w ^ n) 1 :=
    Memℓp.of_norm_le_geometric (C := 1) (norm_nonneg w) hw_lt
      (fun n ↦ by rw [norm_pow, one_mul]) one_ne_zero
  let kw : ellpA 1 := AnalyticEllpSpace.ofCoeff (fun n : ℕ ↦ w ^ n) hmem
  have hnorm_kw : ‖kw‖ = (1 - ‖w‖)⁻¹ := by
    have h := AnalyticEllpSpace.norm_eq_rpow_tsum ENNReal.one_ne_top kw
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one, AnalyticEllpSpace.coeff_ofCoeff,
      kw] at h
    rw [h]
    have hpow : (fun n : ℕ ↦ ‖w ^ n‖) = fun n : ℕ ↦ ‖w‖ ^ n := funext fun n ↦ norm_pow w n
    rw [hpow, tsum_geometric_of_lt_one (norm_nonneg w) hw_lt]
  let φ : MultiplierSpace p := MultiplierSpace.ofEllOne p kw
  have hφ_norm : ‖φ‖ ≤ (1 - ‖w‖)⁻¹ := (MultiplierSpace.norm_ofEllOne_le kw).trans_eq hnorm_kw
  have hval : L φ = L.toAnalytic w := by
    have h1 := L.tendsto_pairing φ
    have h1' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, L.coeff k * w ^ k) atTop (𝓝 (L φ)) := by
      refine h1.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MultiplierSpace.coeff_ofEllOne, AnalyticEllpSpace.coeff_ofCoeff]
    have h2 : HasSum (fun k : ℕ ↦ L.coeff k * w ^ k) (L.toAnalytic w) := by
      simpa only [coeff_toAnalytic] using L.toAnalytic.hasSum_coeff_mul_pow hw
    exact tendsto_nhds_unique h1' h2.tendsto_sum_nat
  calc
    ‖L.toAnalytic w‖ = ‖L.toDual φ‖ := by rw [← hval, apply_def]
    _ ≤ ‖L‖ * ‖φ‖ := L.toDual.le_opNorm φ
    _ ≤ ‖L‖ * (1 - ‖w‖)⁻¹ := mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _)
    _ = ‖L‖ / (1 - ‖w‖) := (div_eq_mul_inv _ _).symm

/-- Explicit counterexample to the `(1 - |w|^p)^{1/p}` denominator in the source: for every
$1 < p < \infty$, the point-evaluation functional $L_r(\varphi) = \varphi(r)$ at
$w = r \in (0, 1)$ close to $1$ has `‖L_r‖ ≤ 1` and
`L_r(r) = (1 - r^2)⁻¹ > ‖L_r‖ / (1 - r^p)^{1/p}`. -/
theorem exists_norm_toAnalytic_apply_gt_ellp_bound {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p.toReal) (_hp_top : p ≠ ∞) :
    ∃ (L : FunctionalSeq p) (w : ℂ),
      w ∈ Metric.ball (0 : ℂ) 1 ∧
        ‖L‖ / (1 - ‖w‖ ^ p.toReal) ^ (1 / p.toReal) < ‖L.toAnalytic w‖ := by
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp1
  obtain ⟨r, hr_mem, hlt⟩ := exists_r_mem_Ioo_rpow_lt hp1
  let w : ℂ := (r : ℂ)
  have hw_norm : ‖w‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_mem.1.le]
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw_norm]
    exact hr_mem.2
  let L : FunctionalSeq p :=
    { coeff := fun k : ℕ ↦ w ^ k
      toDual := LinearMap.mkContinuous
        { toFun := fun φ ↦ φ w
          map_add' := fun φ ψ ↦ MultiplierSpace.add_apply φ ψ w
          map_smul' := fun c φ ↦ MultiplierSpace.smul_apply c φ w }
        1 fun φ ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [one_mul]
          exact φ.norm_apply_le hw_ball
      tendsto_pairing := fun φ ↦ by
        have h := (φ.hasSum_coeff_mul_pow hw_ball).tendsto_sum_nat
        refine h.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm] }
  have hL_norm : ‖L‖ ≤ 1 := by
    rw [norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    rw [one_mul]
    exact φ.norm_apply_le hw_ball
  have hL_eval : L.toAnalytic w = ((1 - r ^ 2)⁻¹ : ℝ) := by
    rw [L.toAnalytic_apply_of_mem hw_ball]
    have hterm : (fun k : ℕ ↦ L.coeff k * w ^ k) = fun k : ℕ ↦ (((r ^ 2) ^ k : ℝ) : ℂ) := by
      ext k
      change w ^ k * w ^ k = _
      rw [← pow_add, ← two_mul, pow_mul]
      push_cast [w]
      rfl
    rw [hterm, ← Complex.ofReal_tsum]
    have hr2_lt : r ^ 2 < 1 := pow_lt_one₀ hr_mem.1.le hr_mem.2 two_ne_zero
    rw [tsum_geometric_of_lt_one (sq_nonneg r) hr2_lt]
  have hL_val : ‖L.toAnalytic w‖ = (1 - r ^ 2)⁻¹ := by
    rw [hL_eval, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hr_mem.1.le hr_mem.2.le)))]
  have h1r2_pos : 0 < 1 - r ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ hr_mem.1.le hr_mem.2 two_ne_zero)
  have h1rp_pos : 0 < 1 - r ^ p.toReal :=
    sub_pos.mpr (Real.rpow_lt_one hr_mem.1.le hr_mem.2 hp0)
  have hden_lt : 1 - r ^ 2 < (1 - r ^ p.toReal) ^ (1 / p.toReal) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg h1r2_pos.le _) hlt (one_div_pos.mpr hp0)
    rwa [← Real.rpow_mul h1r2_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  have hden_pos : 0 < (1 - r ^ p.toReal) ^ (1 / p.toReal) := Real.rpow_pos_of_pos h1rp_pos _
  have hinv_lt : ((1 - r ^ p.toReal) ^ (1 / p.toReal))⁻¹ < (1 - r ^ 2)⁻¹ :=
    (inv_lt_inv₀ hden_pos h1r2_pos).mpr hden_lt
  refine ⟨L, w, hw_ball, ?_⟩
  rw [hw_norm, hL_val]
  calc
    ‖L‖ / (1 - r ^ p.toReal) ^ (1 / p.toReal)
      ≤ 1 / (1 - r ^ p.toReal) ^ (1 / p.toReal) :=
        div_le_div_of_nonneg_right hL_norm hden_pos.le
    _ = ((1 - r ^ p.toReal) ^ (1 / p.toReal))⁻¹ := one_div _
    _ < (1 - r ^ 2)⁻¹ := hinv_lt

/-- Refutation of the `(1 - |w|^p)^{1/p}` point-evaluation bound in the source for every
$1 < p < \infty$. -/
theorem not_norm_toAnalytic_apply_le_ellp_bound {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) :
    ¬ (∀ (L : FunctionalSeq p) (w : ℂ), w ∈ Metric.ball (0 : ℂ) 1 →
        ‖L.toAnalytic w‖ ≤ ‖L‖ / (1 - ‖w‖ ^ p.toReal) ^ (1 / p.toReal)) := by
  intro h
  obtain ⟨L, w, hw, hlt⟩ := exists_norm_toAnalytic_apply_gt_ellp_bound (p := p) hp1 hp_top
  exact absurd (h L w hw) (not_le.mpr hlt)

end PointEvaluationGrowth

section DiffQuotFunctional

private lemma summable_diffQuot_coeff {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (L : FunctionalSeq p) (j : ℕ) :
    Summable fun n : ℕ ↦ L.coeff (j + 1 + n) * w ^ n := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_left ‖L‖) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (L.norm_coeff_le _) (pow_nonneg (norm_nonneg w) n)

private lemma summable_diffQuot_eval {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (L : FunctionalSeq p) (φ : MultiplierSpace p) :
    Summable fun n : ℕ ↦ w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_left (‖L‖ * ‖φ‖)) fun n ↦ ?_
  rw [norm_mul, norm_pow, mul_comm (‖L‖ * ‖φ‖) (‖w‖ ^ n)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg w) n)
  calc
    ‖L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)‖
      = ‖L.toDual (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)‖ := rfl
    _ ≤ ‖L‖ * ‖MultiplierSpace.forwardShiftPowMul p (n + 1) φ‖ := L.toDual.le_opNorm _
    _ = ‖L‖ * ‖φ‖ := by rw [(MultiplierSpace.forwardShiftPowMul p (n + 1)).norm_map]

private def partialPairingCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : FunctionalSeq p) (M : ℕ) :
    MultiplierSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∑ k ∈ Finset.range M, L.coeff k * ψ.coeff k
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [MultiplierSpace.coeff_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by
        simp only [MultiplierSpace.coeff_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring }
    (∑ k ∈ Finset.range M, ‖L.coeff k‖) fun ψ ↦ by
      calc
        ‖∑ k ∈ Finset.range M, L.coeff k * ψ.coeff k‖
          ≤ ∑ k ∈ Finset.range M, ‖L.coeff k * ψ.coeff k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range M, ‖L.coeff k‖ * ‖ψ‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (ψ.norm_coeff_le k) (norm_nonneg _)
        _ = (∑ k ∈ Finset.range M, ‖L.coeff k‖) * ‖ψ‖ := (Finset.sum_mul _ _ _).symm

private lemma partialPairingCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : FunctionalSeq p) (M : ℕ)
    (ψ : MultiplierSpace p) :
    partialPairingCLM L M ψ = ∑ k ∈ Finset.range M, L.coeff k * ψ.coeff k := by rfl

private lemma partialPairingCLM_shift {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : FunctionalSeq p) (M n : ℕ)
    (φ : MultiplierSpace p) :
    partialPairingCLM L (M + n + 1) (MultiplierSpace.forwardShiftPowMul p (n + 1) φ) =
      ∑ j ∈ Finset.range M, L.coeff (j + 1 + n) * φ.coeff j := by
  rw [partialPairingCLM_apply,
    show M + n + 1 = (n + 1) + M by omega, Finset.sum_range_add]
  have hzero :
      ∑ k ∈ Finset.range (n + 1),
        L.coeff k * (MultiplierSpace.forwardShiftPowMul p (n + 1) φ).coeff k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    rw [MultiplierSpace.coeff_forwardShiftPowMul,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk_lt), mul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MultiplierSpace.coeff_forwardShiftPowMul, ite_eq_left_iff.mpr (by omega),
    show n + 1 + j - (n + 1) = j by omega, show n + 1 + j = j + 1 + n by omega]

private lemma diffQuot_tendsto_pairing {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (L : FunctionalSeq p) (φ : MultiplierSpace p) :
    Tendsto
      (fun M : ℕ ↦
        ∑ j ∈ Finset.range M, (∑' n : ℕ, L.coeff (j + 1 + n) * w ^ n) * φ.coeff j)
      atTop (𝓝 (∑' n : ℕ, w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ))) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpt : ∀ ψ : MultiplierSpace p, ∃ C : ℝ, ∀ M : ℕ, ‖partialPairingCLM L M ψ‖ ≤ C := by
    intro ψ
    have hlim : Tendsto (fun M : ℕ ↦ ‖partialPairingCLM L M ψ‖) atTop (𝓝 ‖L.toDual ψ‖) :=
      (L.tendsto_pairing ψ).norm
    obtain ⟨M₀, hM₀⟩ :=
      Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one))
    let C₀ : ℝ := (Finset.range (M₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun M ↦ ‖partialPairingCLM L M ψ‖
    refine ⟨max C₀ (‖L.toDual ψ‖ + 1), fun M ↦ ?_⟩
    by_cases hM : M ≤ M₀
    · exact le_trans (Finset.le_sup' (fun k ↦ ‖partialPairingCLM L k ψ‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hM))) (le_max_left _ _)
    · have hball := hM₀ M (le_of_not_ge hM)
      rw [Real.dist_eq, abs_lt] at hball
      exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  have hC'_nn : 0 ≤ C' := le_trans (norm_nonneg _) (hC' 0)
  let f : ℕ → ℕ → ℂ := fun M n ↦
    w ^ n * partialPairingCLM L (M + n + 1) (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)
  have hpartial_eq : ∀ M : ℕ,
      (∑ j ∈ Finset.range M, (∑' n : ℕ, L.coeff (j + 1 + n) * w ^ n) * φ.coeff j) =
        ∑' n : ℕ, f M n := fun M ↦ by
    have hswap : ∀ j : ℕ,
        (∑' n : ℕ, L.coeff (j + 1 + n) * w ^ n) * φ.coeff j =
          ∑' n : ℕ, w ^ n * (L.coeff (j + 1 + n) * φ.coeff j) := fun j ↦ by
      rw [← tsum_mul_right]
      exact tsum_congr fun n ↦ by ring
    have hsum_j : ∀ j ∈ Finset.range M,
        Summable fun n : ℕ ↦ w ^ n * (L.coeff (j + 1 + n) * φ.coeff j) := fun j _ ↦ by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        ((summable_diffQuot_coeff hw L j).mul_right (φ.coeff j))
    calc
      ∑ j ∈ Finset.range M, (∑' n : ℕ, L.coeff (j + 1 + n) * w ^ n) * φ.coeff j
        = ∑ j ∈ Finset.range M, ∑' n : ℕ, w ^ n * (L.coeff (j + 1 + n) * φ.coeff j) :=
          Finset.sum_congr rfl fun j _ ↦ hswap j
      _ = ∑' n : ℕ, ∑ j ∈ Finset.range M, w ^ n * (L.coeff (j + 1 + n) * φ.coeff j) :=
          (Summable.tsum_finsetSum hsum_j).symm
      _ = ∑' n : ℕ, f M n := tsum_congr fun n ↦ by
          dsimp only [f]
          rw [← Finset.mul_sum, partialPairingCLM_shift]
  have hdom : ∀ M n : ℕ, ‖f M n‖ ≤ (C' * ‖φ‖) * ‖w‖ ^ n := fun M n ↦ by
    dsimp only [f]
    rw [norm_mul, norm_pow, mul_comm (C' * ‖φ‖) (‖w‖ ^ n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg w) n)
    calc
      ‖partialPairingCLM L (M + n + 1) (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)‖
        ≤ ‖partialPairingCLM L (M + n + 1)‖ *
            ‖MultiplierSpace.forwardShiftPowMul p (n + 1) φ‖ :=
          (partialPairingCLM L (M + n + 1)).le_opNorm _
      _ ≤ C' * ‖φ‖ := by
          rw [(MultiplierSpace.forwardShiftPowMul p (n + 1)).norm_map]
          exact mul_le_mul_of_nonneg_right (hC' (M + n + 1)) (norm_nonneg φ)
  have hlim_n : ∀ n : ℕ, Tendsto (fun M : ℕ ↦ f M n) atTop
      (𝓝 (w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ))) := fun n ↦ by
    have hshift : Tendsto (fun M : ℕ ↦ M + (n + 1)) atTop atTop :=
      tendsto_add_atTop_nat (n + 1)
    have hpair := (L.tendsto_pairing (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)).comp hshift
    have heq : (fun M : ℕ ↦
        partialPairingCLM L (M + n + 1) (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)) =
        (fun M : ℕ ↦
          ∑ k ∈ Finset.range M, L.coeff k *
            (MultiplierSpace.forwardShiftPowMul p (n + 1) φ).coeff k) ∘
          (fun M : ℕ ↦ M + (n + 1)) := by
      ext M
      change partialPairingCLM L (M + n + 1) _ = partialPairingCLM L (M + (n + 1)) _
      rw [add_assoc]
    rw [← heq] at hpair
    exact tendsto_const_nhds.mul hpair
  have htsum_lim := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_left (C' * ‖φ‖))
    hlim_n (Eventually.of_forall hdom)
  exact htsum_lim.congr fun M ↦ (hpartial_eq M).symm

private lemma diffQuot_eval_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (L : FunctionalSeq p) (φ : MultiplierSpace p) :
    ‖∑' n : ℕ, w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)‖ ≤
      (‖L‖ / (1 - ‖w‖)) * ‖φ‖ := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hs := summable_diffQuot_eval hw L φ
  have hgeom : Summable fun n : ℕ ↦ (‖L‖ * ‖φ‖) * ‖w‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_left (‖L‖ * ‖φ‖)
  calc
    ‖∑' n : ℕ, w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)‖
      ≤ ∑' n : ℕ, ‖w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, (‖L‖ * ‖φ‖) * ‖w‖ ^ n := hs.norm.tsum_le_tsum (fun n ↦ by
        rw [norm_mul, norm_pow, mul_comm (‖L‖ * ‖φ‖) (‖w‖ ^ n)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg w) n)
        calc
          ‖L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)‖
            ≤ ‖L‖ * ‖MultiplierSpace.forwardShiftPowMul p (n + 1) φ‖ :=
              L.toDual.le_opNorm _
          _ = ‖L‖ * ‖φ‖ := by rw [(MultiplierSpace.forwardShiftPowMul p (n + 1)).norm_map])
        hgeom
    _ = (‖L‖ * ‖φ‖) * (1 - ‖w‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw_lt]
    _ = (‖L‖ / (1 - ‖w‖)) * ‖φ‖ := by rw [div_eq_mul_inv]; ring

/-- Difference-quotient operator `Q_w L` on `FunctionalSeq p` (`𝒮_p`) for `w ∈ ball 0 1` and
`1 ≤ p ≤ ∞`. -/
def diffQuot {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (L : FunctionalSeq p) : FunctionalSeq p where
  coeff j := ∑' n : ℕ, L.coeff (j + 1 + n) * w ^ n
  toDual := LinearMap.mkContinuous
    { toFun := fun φ ↦
        ∑' n : ℕ, w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)
      map_add' := fun φ ψ ↦ by
        have h :
            (fun n : ℕ ↦ w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) (φ + ψ))) =
              fun n : ℕ ↦
                w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ) +
                  w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) ψ) := by
          ext n
          change w ^ n * L.toDual _ = w ^ n * L.toDual _ + w ^ n * L.toDual _
          rw [map_add, map_add, mul_add]
        rw [h, (summable_diffQuot_eval hw L φ).tsum_add (summable_diffQuot_eval hw L ψ)]
      map_smul' := fun c φ ↦ by
        have h :
            (fun n : ℕ ↦ w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) (c • φ))) =
              fun n : ℕ ↦ c * (w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ)) := by
          ext n
          change w ^ n * L.toDual _ = c * (w ^ n * L.toDual _)
          rw [map_smul, map_smul, smul_eq_mul]
          ring
        rw [h, tsum_mul_left]
        rfl }
    (‖L‖ / (1 - ‖w‖)) (diffQuot_eval_norm_le hw L)
  tendsto_pairing := diffQuot_tendsto_pairing hw L

@[simp, grind =] theorem coeff_diffQuot {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (L : FunctionalSeq p) (j : ℕ) :
    (diffQuot hw L).coeff j = ∑' n : ℕ, L.coeff (j + 1 + n) * w ^ n := by rfl

theorem diffQuot_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (L : FunctionalSeq p) (φ : MultiplierSpace p) :
    diffQuot hw L φ = ∑' n : ℕ, w ^ n * L (MultiplierSpace.forwardShiftPowMul p (n + 1) φ) := by
  rfl

theorem norm_diffQuot_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (L : FunctionalSeq p) :
    ‖diffQuot hw L‖ ≤ ‖L‖ / (1 - ‖w‖) := by
  have h1w : 0 ≤ ‖L‖ / (1 - ‖w‖) :=
    div_nonneg (norm_nonneg _) (sub_nonneg.mpr (mem_ball_zero_iff.mp hw).le)
  rw [norm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ h1w (diffQuot_eval_norm_le hw L)

end DiffQuotFunctional

section FunctionalOneAddMonomial

private def oneAddMonomialCoeff : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

private lemma summable_oneAddMonomial {p : ℝ≥0∞} (φ : MultiplierSpace p) :
    Summable fun k : ℕ ↦ oneAddMonomialCoeff k * φ.coeff k := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases k with _ | _ | k
  · exact absurd rfl hk.1
  · exact absurd rfl hk.2
  · simp [oneAddMonomialCoeff]

private lemma tsum_oneAddMonomial {p : ℝ≥0∞} (φ : MultiplierSpace p) :
    ∑' k : ℕ, oneAddMonomialCoeff k * φ.coeff k = φ.coeff 0 + φ.coeff 1 := by
  rw [tsum_eq_sum (s := {0, 1}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases k with _ | _ | k
    · exact absurd rfl hk.1
    · exact absurd rfl hk.2
    · simp [oneAddMonomialCoeff]]
  simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), oneAddMonomialCoeff]

/-- The functional `φ ↦ φ.coeff 0 + φ.coeff 1` (corresponding to `1 + z`) inside `FunctionalSeq p`
(`𝒮_p`). -/
def oneAddMonomial (p : ℝ≥0∞) [Fact (1 ≤ p)] : FunctionalSeq p :=
  mkOfSummable oneAddMonomialCoeff 2 zero_le_two summable_oneAddMonomial fun φ ↦ by
    rw [tsum_oneAddMonomial]
    calc
      ‖φ.coeff 0 + φ.coeff 1‖ ≤ ‖φ.coeff 0‖ + ‖φ.coeff 1‖ := norm_add_le _ _
      _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_coeff_le 0) (φ.norm_coeff_le 1)
      _ = 2 * ‖φ‖ := (two_mul _).symm

@[simp, grind =] theorem coeff_oneAddMonomial (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    (oneAddMonomial p).coeff k = if k = 0 ∨ k = 1 then 1 else 0 := by
  change oneAddMonomialCoeff k = _
  rcases k with _ | _ | k <;> simp [oneAddMonomialCoeff]

@[simp, grind =] theorem oneAddMonomial_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p) :
    oneAddMonomial p φ = φ.coeff 0 + φ.coeff 1 := by
  change ∑' k : ℕ, oneAddMonomialCoeff k * φ.coeff k = _
  exact tsum_oneAddMonomial φ

theorem oneAddMonomial_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    oneAddMonomial p (1 : MultiplierSpace p) = 1 := by
  simp

theorem norm_oneAddMonomial_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖oneAddMonomial p‖ ≤ 2 :=
  norm_mkOfSummable_le _ 2 zero_le_two _ _

private def blaschkeHalfCoeff : ℕ → ℂ
  | 0 => (1 / 2 : ℝ)
  | k + 1 => ((3 / 4 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) ^ k

private lemma blaschkeHalfCoeff_memℓp_one : Memℓp blaschkeHalfCoeff 1 := by
  rw [memℓp_gen_iff one_pos]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  have hgeom : Summable fun k : ℕ ↦ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 4)
  have hshift : Summable fun n : ℕ ↦ ‖blaschkeHalfCoeff (n + 1)‖ :=
    hgeom.congr fun k ↦ by simp [blaschkeHalfCoeff, norm_pow]
  exact (summable_nat_add_iff 1).mp hshift

private lemma blaschkeHalfCoeff_rec (k : ℕ) :
    blaschkeHalfCoeff (k + 1) + (1 / 2 : ℂ) * blaschkeHalfCoeff k = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [blaschkeHalfCoeff]; norm_num
  · simp [blaschkeHalfCoeff, pow_succ]; ring

private lemma blaschke_step_algebra (u v : ℂ) :
    ‖u - (1 / 2 : ℂ) * v‖ ^ 2 - ‖(1 / 2 : ℂ) * u - v‖ ^ 2 =
      (3 / 4 : ℝ) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num; ring

private lemma blaschke_telescope (f g : ellpA 2)
    (hg0 : g.coeff 0 = (1 / 2 : ℂ) * f.coeff 0)
    (hg_rec : ∀ n : ℕ,
      g.coeff (n + 1) + (1 / 2 : ℂ) * g.coeff n = (1 / 2 : ℂ) * f.coeff (n + 1) + f.coeff n)
    (N : ℕ) :
    (3 / 4 : ℝ) * (∑ n ∈ Finset.range (N + 1), ‖g.coeff n‖ ^ 2) +
        ‖(1 / 2 : ℂ) * g.coeff N - f.coeff N‖ ^ 2 =
      (3 / 4 : ℝ) * (∑ n ∈ Finset.range (N + 1), ‖f.coeff n‖ ^ 2) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, hg0]
    have h1 : (1 / 2 : ℂ) * ((1 / 2 : ℂ) * f.coeff 0) - f.coeff 0 =
        (-(3 / 4 : ℂ)) * f.coeff 0 := by ring
    rw [h1, norm_mul, norm_mul, mul_pow, mul_pow, norm_neg]
    norm_num; ring
  | succ N ih =>
    have hsg := Finset.sum_range_succ (fun n ↦ ‖g.coeff n‖ ^ 2) (N + 1)
    have hsf := Finset.sum_range_succ (fun n ↦ ‖f.coeff n‖ ^ 2) (N + 1)
    rw [hsg, hsf]
    have hrec := hg_rec N
    have hdiff : g.coeff (N + 1) - (1 / 2 : ℂ) * f.coeff (N + 1) =
        -((1 / 2 : ℂ) * g.coeff N - f.coeff N) := by linear_combination hrec
    have hnorm_eq : ‖g.coeff (N + 1) - (1 / 2 : ℂ) * f.coeff (N + 1)‖ ^ 2 =
        ‖(1 / 2 : ℂ) * g.coeff N - f.coeff N‖ ^ 2 := by rw [hdiff, norm_neg]
    have halg := blaschke_step_algebra (g.coeff (N + 1)) (f.coeff (N + 1))
    linarith

/-- Explicit Blaschke-factor bound at $p = 2$: the functional `φ ↦ φ_0 + φ_1` has dual norm at
least `5 / 4` (witnessed by $b_{1/2}(z) = (1/2 + z)/(1 + z/2)$). -/
theorem five_fourths_le_norm_oneAddMonomial_two : (5 / 4 : ℝ) ≤ ‖oneAddMonomial 2‖ := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let bEllOne : ellpA 1 := AnalyticEllpSpace.ofCoeff blaschkeHalfCoeff blaschkeHalfCoeff_memℓp_one
  let bHalf : MultiplierSpace 2 := MultiplierSpace.ofEllOne 2 bEllOne
  have hb_norm : ‖bHalf‖ ≤ 1 := by
    refine MultiplierSpace.norm_le_of_bound zero_le_one fun f ↦ ?_
    rw [one_mul]
    let g : ellpA 2 := bHalf.mul f
    have hg_coeff : ∀ n : ℕ, g.coeff n = ∑ k ∈ Finset.range (n + 1),
        blaschkeHalfCoeff k * f.coeff (n - k) := fun n ↦ by
      change (bHalf.mul f).coeff n = _
      rw [MultiplierSpace.mul_ofEllOne, AnalyticEllpSpace.coeff_mulOfEllOne]
      simp_rw [bEllOne, AnalyticEllpSpace.coeff_ofCoeff]
    have hg0 : g.coeff 0 = (1 / 2 : ℂ) * f.coeff 0 := by
      rw [hg_coeff 0, Finset.sum_range_one]; simp [blaschkeHalfCoeff]
    have hg_rec : ∀ n : ℕ,
        g.coeff (n + 1) + (1 / 2 : ℂ) * g.coeff n =
          (1 / 2 : ℂ) * f.coeff (n + 1) + f.coeff n := by
      intro n
      rw [hg_coeff (n + 1), hg_coeff n, Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      have h0 : blaschkeHalfCoeff 0 = (1 / 2 : ℂ) := by simp [blaschkeHalfCoeff]
      have hsum : ∑ k ∈ Finset.range (n + 1),
          (blaschkeHalfCoeff (k + 1) * f.coeff (n - k) +
            (1 / 2 : ℂ) * (blaschkeHalfCoeff k * f.coeff (n - k))) = f.coeff n := by
        have hrew : (fun k : ℕ ↦
            blaschkeHalfCoeff (k + 1) * f.coeff (n - k) +
              (1 / 2 : ℂ) * (blaschkeHalfCoeff k * f.coeff (n - k))) =
            fun k : ℕ ↦
              (blaschkeHalfCoeff (k + 1) + (1 / 2 : ℂ) * blaschkeHalfCoeff k) * f.coeff (n - k) :=
          funext fun k ↦ by ring
        rw [hrew]
        simp_rw [blaschkeHalfCoeff_rec]
        rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by simp [hk0])
          (fun h0' ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0')]
        simp
      rw [hsum, h0]; ring
    have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖g.coeff n‖ ^ 2 ≤ ‖f‖ ^ 2 := fun N ↦ by
      cases N with
      | zero => simp
      | succ M =>
        have htel := blaschke_telescope f g hg0 hg_rec M
        have hsum_le : ∑ n ∈ Finset.range (M + 1), ‖g.coeff n‖ ^ 2 ≤
            ∑ n ∈ Finset.range (M + 1), ‖f.coeff n‖ ^ 2 := by
          linarith [sq_nonneg ‖(1 / 2 : ℂ) * g.coeff M - f.coeff M‖]
        have hf_rpow : ‖f‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖f.coeff n‖ ^ (2 : ℝ) :=
          AnalyticEllpSpace.norm_rpow_eq_tsum (by simp) f
        have hsumm := (f.hasSum_norm (by simp)).summable
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf_rpow hsumm
        have hf_sum : ∑ n ∈ Finset.range (M + 1), ‖f.coeff n‖ ^ 2 ≤ ‖f‖ ^ 2 := by
          rw [hf_rpow]
          exact hsumm.sum_le_tsum (Finset.range (M + 1)) fun _ _ ↦ sq_nonneg _
        exact hsum_le.trans hf_sum
    have hsq : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have hg_rpow : ‖g‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖g.coeff n‖ ^ (2 : ℝ) :=
        AnalyticEllpSpace.norm_rpow_eq_tsum (by simp) g
      simp only [Real.rpow_two] at hg_rpow
      rw [hg_rpow]
      refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ ?_
      let N : ℕ := s.sup id + 1
      have hs_sub : s ⊆ Finset.range N := fun n hn ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ sq_nonneg _).trans (hfin N)
    exact le_of_sq_le_sq hsq (norm_nonneg f)
  have heval : oneAddMonomial 2 bHalf = ((5 / 4 : ℝ) : ℂ) := by
    rw [oneAddMonomial_apply]
    simp only [bHalf, MultiplierSpace.coeff_ofEllOne, bEllOne, AnalyticEllpSpace.coeff_ofCoeff,
      blaschkeHalfCoeff, pow_zero, mul_one]
    norm_num
  have hle : ‖oneAddMonomial 2 bHalf‖ ≤ ‖oneAddMonomial 2‖ * ‖bHalf‖ :=
    (oneAddMonomial 2).toDual.le_opNorm bHalf
  rw [heval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  exact hle.trans
    ((mul_le_mul_of_nonneg_left hb_norm (norm_nonneg (oneAddMonomial 2))).trans_eq (mul_one _))

/-- At $p = 2$, `‖oneAddMonomial 2‖ > 1`. -/
theorem one_lt_norm_oneAddMonomial_two : 1 < ‖oneAddMonomial 2‖ :=
  lt_of_lt_of_le (by norm_num) five_fourths_le_norm_oneAddMonomial_two

private lemma norm_oneAddMonomial_witness_ge_two {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp2 : 2 ≤ p.toReal) (hp_top : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ‖(1 : MultiplierSpace p) + ((1 + ε : ℝ) : ℂ) • MultiplierSpace.monomial p 1 -
        (ε : ℂ) • MultiplierSpace.monomial p 2‖ ≤
      2 * (1 + ε ^ q.toReal) ^ (1 / q.toReal) := by
  have hp1 : 1 < p.toReal := by linarith
  have hpq : p.toReal.HolderConjugate q.toReal := toReal_holderConjugate hp1
  have hq0 : 0 < q.toReal := zero_lt_one.trans hpq.symm.lt
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp1
  let φ : MultiplierSpace p :=
    1 + ((1 + ε : ℝ) : ℂ) • MultiplierSpace.monomial p 1 -
      (ε : ℂ) • MultiplierSpace.monomial p 2
  refine MultiplierSpace.norm_le_of_bound (by positivity) fun f ↦ ?_
  let Sf : ellpA p := AnalyticEllpSpace.forwardShift f
  have hmul : φ.mul f = (f + Sf) + (ε : ℂ) • AnalyticEllpSpace.forwardShift (f - Sf) :=
    AnalyticEllpSpace.ext fun z hz ↦ by
      simp only [φ, MultiplierSpace.mul_apply_of_mem _ _ hz, MultiplierSpace.sub_apply,
        MultiplierSpace.add_apply, MultiplierSpace.one_apply_of_mem hz,
        MultiplierSpace.smul_apply, MultiplierSpace.monomial_apply_of_mem _ hz,
        AnalyticEllpSpace.add_apply, AnalyticEllpSpace.smul_apply,
        AnalyticEllpSpace.forwardShift_apply_of_mem _ hz, AnalyticEllpSpace.sub_apply, Sf]
      push_cast; ring
  have htri : ‖φ.mul f‖ ≤ 1 * ‖f + Sf‖ + ε * ‖f - Sf‖ := by
    rw [hmul, one_mul]
    calc
      ‖(f + Sf) + (ε : ℂ) • AnalyticEllpSpace.forwardShift (f - Sf)‖
        ≤ ‖f + Sf‖ + ‖(ε : ℂ) • AnalyticEllpSpace.forwardShift (f - Sf)‖ := norm_add_le _ _
      _ = ‖f + Sf‖ + ε * ‖f - Sf‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le,
            AnalyticEllpSpace.forwardShift.norm_map]
  have hholder : 1 * ‖f + Sf‖ + ε * ‖f - Sf‖ ≤
      (1 + ε ^ q.toReal) ^ (1 / q.toReal) *
        (‖f + Sf‖ ^ p.toReal + ‖f - Sf‖ ^ p.toReal) ^ (1 / p.toReal) := by
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else ε
    let b : ℕ → ℝ := fun k ↦ if k = 0 then ‖f + Sf‖ else ‖f - Sf‖
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range 2) (f := b) (g := a) hpq
      (fun k _ ↦ by dsimp [b]; split_ifs <;> exact norm_nonneg _)
      (fun k _ ↦ by dsimp [a]; split_ifs <;> linarith)
    simp only [Finset.sum_range_succ, a, b] at hh
    simpa [mul_comm, Real.one_rpow] using hh
  have hclark_pw : ∀ k : ℕ,
      ‖(f + Sf).coeff k‖ ^ p.toReal + ‖(f - Sf).coeff k‖ ^ p.toReal ≤
        (2 : ℝ) ^ (p.toReal - 1) * (‖f.coeff k‖ ^ p.toReal + ‖Sf.coeff k‖ ^ p.toReal) :=
    fun k ↦ by
      rw [AnalyticEllpSpace.coeff_add, AnalyticEllpSpace.coeff_sub]
      exact TauCeti.norm_add_rpow_add_norm_sub_rpow_le hp2 (f.coeff k) (Sf.coeff k)
  have hclark : ‖f + Sf‖ ^ p.toReal + ‖f - Sf‖ ^ p.toReal ≤ (2 * ‖f‖) ^ p.toReal := by
    have hs_add := (f + Sf).hasSum_norm hp_top |>.summable
    have hs_sub := (f - Sf).hasSum_norm hp_top |>.summable
    have hs_f := f.hasSum_norm hp_top |>.summable
    have hs_Sf := Sf.hasSum_norm hp_top |>.summable
    have hts := (hs_add.add hs_sub).tsum_le_tsum hclark_pw ((hs_f.add hs_Sf).mul_left _)
    rw [hs_add.tsum_add hs_sub, (hs_f.add hs_Sf).tsum_mul_left _, hs_f.tsum_add hs_Sf,
      ← AnalyticEllpSpace.norm_rpow_eq_tsum hp_top, ← AnalyticEllpSpace.norm_rpow_eq_tsum hp_top,
      ← AnalyticEllpSpace.norm_rpow_eq_tsum hp_top, ← AnalyticEllpSpace.norm_rpow_eq_tsum hp_top,
      AnalyticEllpSpace.forwardShift.norm_map] at hts
    have hrhs : (2 : ℝ) ^ (p.toReal - 1) * (‖f‖ ^ p.toReal + ‖f‖ ^ p.toReal) =
        (2 * ‖f‖) ^ p.toReal := by
      rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one two_pos.ne' (p.toReal - 1), sub_add_cancel,
        Real.mul_rpow zero_le_two (norm_nonneg f)]
    rwa [hrhs] at hts
  have hrpow : (‖f + Sf‖ ^ p.toReal + ‖f - Sf‖ ^ p.toReal) ^ (1 / p.toReal) ≤ 2 * ‖f‖ := by
    have hle := Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      hclark (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul (mul_nonneg zero_le_two (norm_nonneg f)),
      mul_one_div_cancel hp0.ne', Real.rpow_one] at hle
  calc
    ‖φ.mul f‖ ≤ 1 * ‖f + Sf‖ + ε * ‖f - Sf‖ := htri
    _ ≤ (1 + ε ^ q.toReal) ^ (1 / q.toReal) *
          (‖f + Sf‖ ^ p.toReal + ‖f - Sf‖ ^ p.toReal) ^ (1 / p.toReal) := hholder
    _ ≤ (1 + ε ^ q.toReal) ^ (1 / q.toReal) * (2 * ‖f‖) :=
        mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (by positivity) _)
    _ = 2 * (1 + ε ^ q.toReal) ^ (1 / q.toReal) * ‖f‖ := by ring

private lemma exists_oneAddMonomial_gt_norm_ge_two {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p.toReal) (hp_top : p ≠ ∞) :
    1 < ‖oneAddMonomial p‖ := by
  have hp1 : 1 < p.toReal := by linarith
  have hq1 : 1 < q.toReal := (toReal_holderConjugate hp1).symm.lt
  have hq0 : 0 < q.toReal := zero_lt_one.trans hq1
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ q.toReal) q.toReal 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).rpow_const (Or.inl (by norm_num))
  have hhalf : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using (continuous_id.div_const 2).tendsto (0 : ℝ) :
          Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ (half_pos hε).ne'⟩
  have hslope : Tendsto (fun ε : ℝ ↦ ((1 + ε / 2) ^ q.toReal - 1) / (ε / 2))
      (𝓝[>] 0) (𝓝 q.toReal) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp hhalf).congr fun ε ↦ ?_
    simp [slope_def_field]
  have hzero : Tendsto (fun ε : ℝ ↦ 2 * ε ^ (q.toReal - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ 2 * ε ^ (q.toReal - 1)) :=
      continuous_const.mul (Real.continuous_rpow_const (sub_pos.mpr hq1).le)
    have h0 : 2 * (0 : ℝ) ^ (q.toReal - 1) = 0 := by
      rw [Real.zero_rpow (sub_pos.mpr hq1).ne', mul_zero]
    have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [h0] using hlim
  obtain ⟨ε, hlt, hε⟩ :=
    ((hzero.eventually_lt hslope hq0).and self_mem_nhdsWithin).exists
  have hε_pos : 0 < ε := hε
  have hmul : (ε / 2) * (2 * ε ^ (q.toReal - 1)) < (1 + ε / 2) ^ q.toReal - 1 := by
    simpa [mul_comm (ε / 2) _] using (lt_div_iff₀ (half_pos hε_pos)).mp hlt
  have hpow : (ε / 2) * (2 * ε ^ (q.toReal - 1)) = ε ^ q.toReal := by
    calc
      (ε / 2) * (2 * ε ^ (q.toReal - 1)) = ε ^ (q.toReal - 1) * ε := by ring
      _ = ε ^ q.toReal := by rw [← Real.rpow_add_one hε_pos.ne' (q.toReal - 1), sub_add_cancel]
  rw [hpow] at hmul
  have hlt_root : (1 + ε ^ q.toReal) ^ (1 / q.toReal) < 1 + ε / 2 := by
    have h := Real.rpow_lt_rpow (by positivity)
      (by linarith : 1 + ε ^ q.toReal < (1 + ε / 2) ^ q.toReal) (one_div_pos.mpr hq0)
    rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hq0.ne', Real.rpow_one] at h
  let φ : MultiplierSpace p :=
    1 + ((1 + ε : ℝ) : ℂ) • MultiplierSpace.monomial p 1 -
      (ε : ℂ) • MultiplierSpace.monomial p 2
  have hφ_norm_lt : ‖φ‖ < 2 + ε :=
    (norm_oneAddMonomial_witness_ge_two (q := q) hp2 hp_top hε_pos).trans_lt (by linarith)
  have hφ_pos : 0 < ‖φ‖ := by
    have hc0 : φ.coeff 0 = 1 := by simp [φ]
    have h1 : (1 : ℝ) ≤ ‖φ.coeff 0‖ := by rw [hc0, norm_one]
    exact zero_lt_one.trans_le (h1.trans (φ.norm_coeff_le 0))
  have heval : oneAddMonomial p φ = ((2 + ε : ℝ) : ℂ) := by
    rw [oneAddMonomial_apply]; simp [φ]; ring
  have hle : ‖oneAddMonomial p φ‖ ≤ ‖oneAddMonomial p‖ * ‖φ‖ :=
    (oneAddMonomial p).toDual.le_opNorm φ
  rw [heval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
  exact lt_of_mul_lt_mul_right (by linarith : 1 * ‖φ‖ < ‖oneAddMonomial p‖ * ‖φ‖) (norm_nonneg φ)

/-- For every $1 < p < \infty$, the functional `oneAddMonomial p` (`φ ↦ φ_0 + φ_1`) has dual norm
strictly greater than $1$ in $\mathscr{M}_p^*$. -/
theorem one_lt_norm_oneAddMonomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) : 1 < ‖oneAddMonomial p‖ := by
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpq : p.HolderConjugate q := by
    rw [ENNReal.holderConjugate_iff, _root_.inv_inv]
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)
  have _ : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  by_cases hp2 : 2 ≤ p.toReal
  · exact exists_oneAddMonomial_gt_norm_ge_two (q := q) hp2 hp_top
  · have hq_top : q ≠ ∞ := conj_ne_top (p := p) (q := q) hp1
    have hpq_real := toReal_holderConjugate (p := p) (q := q) hp1
    have hq2 : 2 ≤ q.toReal := by
      have hinv := hpq_real.inv_add_inv_eq_one
      have hpinv : (2 : ℝ)⁻¹ < p.toReal⁻¹ := inv_strictAnti₀ (by positivity) (lt_of_not_ge hp2)
      have hqinv : q.toReal⁻¹ < (2 : ℝ)⁻¹ := by linarith
      exact ((inv_lt_inv₀ (zero_lt_one.trans hpq_real.symm.lt) (by norm_num)).mp hqinv).le
    have hq_gt : 1 < ‖oneAddMonomial q‖ :=
      exists_oneAddMonomial_gt_norm_ge_two (q := p) hq2 hq_top
    have hnorm_eq : ‖oneAddMonomial q‖ = ‖oneAddMonomial p‖ := by
      refine le_antisymm ?_ ?_
      · rw [norm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
        have hψ : ψ = MultiplierSpace.dualIso (q := q) hp1 hp_top
            ((MultiplierSpace.dualIso (q := q) hp1 hp_top).symm ψ) := by simp
        let φ : MultiplierSpace p := (MultiplierSpace.dualIso (q := q) hp1 hp_top).symm ψ
        have hcoeff : ∀ n : ℕ, ψ.coeff n = φ.coeff n := fun n ↦ by
          change ψ.coeff n = ((MultiplierSpace.dualIso (q := q) hp1 hp_top).symm ψ).coeff n
          conv_lhs => rw [hψ, MultiplierSpace.coeff_dualIso]
        have heval : (oneAddMonomial q).toDual ψ = (oneAddMonomial p).toDual φ := by
          rw [← apply_def, ← apply_def, oneAddMonomial_apply, oneAddMonomial_apply,
            hcoeff 0, hcoeff 1]
        have hnorm_φ : ‖φ‖ = ‖ψ‖ := by
          rw [← (MultiplierSpace.dualIso (q := q) hp1 hp_top).norm_map φ, ← hψ]
        rw [heval, ← hnorm_φ]
        exact (oneAddMonomial p).toDual.le_opNorm φ
      · rw [norm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
        let ψ : MultiplierSpace q := MultiplierSpace.dualIso (q := q) hp1 hp_top φ
        have heval : (oneAddMonomial p).toDual φ = (oneAddMonomial q).toDual ψ := by
          rw [← apply_def, ← apply_def, oneAddMonomial_apply, oneAddMonomial_apply,
            ← MultiplierSpace.coeff_dualIso (q := q) hp1 hp_top φ 0,
            ← MultiplierSpace.coeff_dualIso (q := q) hp1 hp_top φ 1]
        have hnorm_ψ : ‖ψ‖ = ‖φ‖ := (MultiplierSpace.dualIso (q := q) hp1 hp_top).norm_map φ
        rw [heval, ← hnorm_ψ]
        exact (oneAddMonomial q).toDual.le_opNorm ψ
    rwa [hnorm_eq] at hq_gt

/-- Consequently, `oneAddMonomial p` (`1 + z` in $\mathscr{S}_p$) does not norm the multiplier
`1` in $\mathscr{M}_p^*$ for any $1 < p < \infty$. -/
theorem not_norm_oneAddMonomial_eq_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) : ‖oneAddMonomial p‖ ≠ 1 :=
  (one_lt_norm_oneAddMonomial hp1 hp_top).ne'

end FunctionalOneAddMonomial

end FunctionalSeq

/-! ### Section 3: Dual Geometry ($\ell^\infty_2 \hookrightarrow \mathscr{M}_p^*$) and
Non-Smoothness -/

section DualGeometryAndNonSmoothness

private lemma exists_ellInftyTwo_pair (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ u v : StrongDual ℂ (MultiplierSpace p),
      u (1 : MultiplierSpace p) = 1 ∧
      u (MultiplierSpace.monomial p 1) = 0 ∧
      v (1 : MultiplierSpace p) = 0 ∧
      v (MultiplierSpace.monomial p 1) = 1 ∧
      (∀ a b : ℝ, ‖a • u + b • v‖ = max |a| |b|) := by
  have hbound_pos : ∀ a b : ℂ,
      ‖a * (1 : ℂ) + b * (1 : ℂ)‖ ≤
        ‖a • (1 : MultiplierSpace p) + b • MultiplierSpace.monomial p 1‖ := fun a b ↦ by
    rw [MultiplierSpace.norm_add_smul_monomial, mul_one, mul_one]
    exact norm_add_le a b
  have hbound_neg : ∀ a b : ℂ,
      ‖a * (1 : ℂ) + b * (-1 : ℂ)‖ ≤
        ‖a • (1 : MultiplierSpace p) + b • MultiplierSpace.monomial p 1‖ := fun a b ↦ by
    rw [MultiplierSpace.norm_add_smul_monomial, mul_one, mul_neg_one, ← sub_eq_add_neg]
    exact norm_sub_le a b
  obtain ⟨Λ₁, hΛ₁_norm, hΛ₁1, hΛ₁z⟩ :=
    NormedSpace.exists_strongDual_norm_le_one_of_two_bound
      (1 : MultiplierSpace p) (MultiplierSpace.monomial p 1) 1 1 hbound_pos
  obtain ⟨Λ₂, hΛ₂_norm, hΛ₂1, hΛ₂z⟩ :=
    NormedSpace.exists_strongDual_norm_le_one_of_two_bound
      (1 : MultiplierSpace p) (MultiplierSpace.monomial p 1) 1 (-1) hbound_neg
  let u : StrongDual ℂ (MultiplierSpace p) := ((1 / 2 : ℝ) : ℂ) • (Λ₁ + Λ₂)
  let v : StrongDual ℂ (MultiplierSpace p) := ((1 / 2 : ℝ) : ℂ) • (Λ₁ - Λ₂)
  have hu1 : u 1 = 1 := by simp [u, hΛ₁1, hΛ₂1]; norm_num
  have huz : u (MultiplierSpace.monomial p 1) = 0 := by simp [u, hΛ₁z, hΛ₂z]
  have hv1 : v 1 = 0 := by simp [v, hΛ₁1, hΛ₂1]
  have hvz : v (MultiplierSpace.monomial p 1) = 1 := by simp [v, hΛ₁z, hΛ₂z]; norm_num
  refine ⟨u, v, hu1, huz, hv1, hvz, fun a b ↦ le_antisymm ?_ ?_⟩
  · have hcomb : a • u + b • v =
        (((a + b) / 2 : ℝ) : ℂ) • Λ₁ + (((a - b) / 2 : ℝ) : ℂ) • Λ₂ := by
      ext φ
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Complex.real_smul, u, v]
      push_cast
      ring
    rw [hcomb]
    calc
      ‖(((a + b) / 2 : ℝ) : ℂ) • Λ₁ + (((a - b) / 2 : ℝ) : ℂ) • Λ₂‖
        ≤ ‖(((a + b) / 2 : ℝ) : ℂ) • Λ₁‖ + ‖(((a - b) / 2 : ℝ) : ℂ) • Λ₂‖ := norm_add_le _ _
      _ = |(a + b) / 2| * ‖Λ₁‖ + |(a - b) / 2| * ‖Λ₂‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |(a + b) / 2| * 1 + |(a - b) / 2| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hΛ₁_norm (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hΛ₂_norm (abs_nonneg _))
      _ = max |a| |b| := by
          rw [mul_one, mul_one, abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num, ← add_div]
          rcases le_total (a + b) 0 with h1 | h1 <;> rcases le_total (a - b) 0 with h2 | h2
          · rw [abs_of_nonpos h1, abs_of_nonpos h2,
              show (-(a + b) + -(a - b)) / 2 = -a by ring,
              show |a| = -a from abs_of_nonpos (by linarith), eq_comm]
            exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          · rw [abs_of_nonpos h1, abs_of_nonneg h2,
              show (-(a + b) + (a - b)) / 2 = -b by ring,
              show |b| = -b from abs_of_nonpos (by linarith), eq_comm]
            exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          · rw [abs_of_nonneg h1, abs_of_nonpos h2,
              show ((a + b) + -(a - b)) / 2 = b by ring,
              show |b| = b from abs_of_nonneg (by linarith), eq_comm]
            exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          · rw [abs_of_nonneg h1, abs_of_nonneg h2,
              show ((a + b) + (a - b)) / 2 = a by ring,
              show |a| = a from abs_of_nonneg (by linarith), eq_comm]
            exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have ha : |a| ≤ ‖a • u + b • v‖ := by
      have h := (a • u + b • v).le_opNorm (1 : MultiplierSpace p)
      have hval : (a • u + b • v) (1 : MultiplierSpace p) = (a : ℂ) := by
        simp [hu1, hv1, Complex.real_smul]
      rwa [hval, MultiplierSpace.norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    have hb : |b| ≤ ‖a • u + b • v‖ := by
      have h := (a • u + b • v).le_opNorm (MultiplierSpace.monomial p 1)
      have hval : (a • u + b • v) (MultiplierSpace.monomial p 1) = (b : ℂ) := by
        simp [huz, hvz, Complex.real_smul]
      rwa [hval, MultiplierSpace.norm_monomial, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact max_le ha hb

/-- Isometric copy of real $\ell^\infty_2$ inside $\mathscr{M}_p^*$ with complex Birkhoff--James
orthogonal pairs `u ⊥ v` and `(u + v) ⊥ (u - v)`. -/
theorem exists_birkhoffOrthogonal_strongDual (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ u v : StrongDual ℂ (MultiplierSpace p),
      u ≠ 0 ∧ v ≠ 0 ∧
      NormedSpace.IsBirkhoffOrthogonal ℂ u v ∧
      NormedSpace.IsBirkhoffOrthogonal ℂ (u + v) (u - v) ∧
      ∀ a b : ℝ, ‖a • u + b • v‖ = max |a| |b| := by
  obtain ⟨u, v, hu1, huz, hv1, hvz, hiso⟩ := exists_ellInftyTwo_pair p
  have hu_norm : ‖u‖ = 1 := by simpa using hiso 1 0
  have hv_norm : ‖v‖ = 1 := by simpa using hiso 0 1
  have huv_norm : ‖u + v‖ = 1 := by simpa using hiso 1 1
  have hu_ne : u ≠ 0 := by rw [← norm_pos_iff, hu_norm]; exact zero_lt_one
  have hv_ne : v ≠ 0 := by rw [← norm_pos_iff, hv_norm]; exact zero_lt_one
  have horth₁ : NormedSpace.IsBirkhoffOrthogonal ℂ u v := by
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    have h := (u + c • v).le_opNorm (1 : MultiplierSpace p)
    have hval : (u + c • v) (1 : MultiplierSpace p) = 1 := by simp [hu1, hv1]
    rw [hval, norm_one, MultiplierSpace.norm_one, mul_one] at h
    simpa [hu_norm] using h
  have horth₂ : NormedSpace.IsBirkhoffOrthogonal ℂ (u + v) (u - v) := by
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    have h1 := ((u + v) + c • (u - v)).le_opNorm (1 : MultiplierSpace p)
    have hval1 : ((u + v) + c • (u - v)) (1 : MultiplierSpace p) = 1 + c := by simp [hu1, hv1]
    rw [hval1, MultiplierSpace.norm_one, mul_one] at h1
    have h2 := ((u + v) + c • (u - v)).le_opNorm (MultiplierSpace.monomial p 1)
    have hval2 : ((u + v) + c • (u - v)) (MultiplierSpace.monomial p 1) = 1 - c := by
      simp [huz, hvz]; ring
    rw [hval2, MultiplierSpace.norm_monomial, mul_one] at h2
    have hsum : ‖(1 : ℂ) + c‖ + ‖(1 : ℂ) - c‖ ≥ 2 := by
      calc
        (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
        _ = ‖(1 + c) + (1 - c)‖ := by ring_nf
        _ ≤ ‖1 + c‖ + ‖1 - c‖ := norm_add_le _ _
    rw [huv_norm]
    linarith
  exact ⟨u, v, hu_ne, hv_ne, horth₁, horth₂, hiso⟩

/-- Failure of the Lower Weak Parallelogram law on $\mathscr{M}_p^*$ for all $1 \le p \le \infty$,
constants $C > 0$, and exponents $r > 1$. -/
theorem not_isLowerWeakParallelogram_strongDual (p : ℝ≥0∞) [Fact (1 ≤ p)] (r C : ℝ) :
    ¬ BanachSpace.IsLowerWeakParallelogram (StrongDual ℂ (MultiplierSpace p)) r C := by
  intro h
  obtain ⟨hC, hr, hineq⟩ := BanachSpace.isLowerWeakParallelogram_iff.mp h
  obtain ⟨u, v, _, _, _, _, hiso⟩ := exists_birkhoffOrthogonal_strongDual p
  have hxy := hineq (u + v) (u - v)
  have hx : ‖u + v‖ = 1 := by simpa using hiso 1 1
  have hy : ‖u - v‖ = 1 := by
    rw [show u - v = (1 : ℝ) • u + (-1 : ℝ) • v by module, hiso]; norm_num
  have hadd : ‖(u + v) + (u - v)‖ = 2 := by
    rw [show (u + v) + (u - v) = (2 : ℝ) • u + (0 : ℝ) • v by module, hiso]; norm_num
  have hsub : ‖(u + v) - (u - v)‖ = 2 := by
    rw [show (u + v) - (u - v) = (0 : ℝ) • u + (2 : ℝ) • v by module, hiso]; norm_num
  rw [hx, hy, hadd, hsub, Real.one_rpow] at hxy
  have h2r : (2 : ℝ) ^ (r - 1) * (1 + 1) = (2 : ℝ) ^ r := by
    rw [show (1 : ℝ) + 1 = (2 : ℝ) ^ (1 : ℝ) by norm_num, ← Real.rpow_add two_pos,
      sub_add_cancel]
  rw [h2r] at hxy
  have hpos : 0 < C * (2 : ℝ) ^ r := mul_pos hC (Real.rpow_pos_of_pos two_pos r)
  linarith

/-- Failure of the Upper Weak Parallelogram law on $\mathscr{M}_p^*$ for all $1 \le p \le \infty$,
constants $C > 0$, and exponents $r > 1$. -/
theorem not_isUpperWeakParallelogram_strongDual (p : ℝ≥0∞) [Fact (1 ≤ p)] (r C : ℝ) :
    ¬ BanachSpace.IsUpperWeakParallelogram (StrongDual ℂ (MultiplierSpace p)) r C := by
  intro h
  obtain ⟨_, hr, hineq⟩ := BanachSpace.isUpperWeakParallelogram_iff.mp h
  obtain ⟨u, v, _, _, _, _, hiso⟩ := exists_birkhoffOrthogonal_strongDual p
  obtain ⟨c, hc_mem, hlt⟩ := exists_pos_lt_one_add_rpow_sub_const_mul hr C
  let x : StrongDual ℂ (MultiplierSpace p) := (1 + c) • u + (1 - c) • v
  let y : StrongDual ℂ (MultiplierSpace p) := (1 - c) • u + (1 + c) • v
  have hxy := hineq x y
  have hx : ‖x‖ = 1 + c := by
    rw [show x = (1 + c) • u + (1 - c) • v from rfl, hiso,
      abs_of_nonneg (by linarith [hc_mem.1]), abs_of_nonneg (by linarith [hc_mem.2])]
    exact max_eq_left (by linarith [hc_mem.1])
  have hy : ‖y‖ = 1 + c := by
    rw [show y = (1 - c) • u + (1 + c) • v from rfl, hiso,
      abs_of_nonneg (by linarith [hc_mem.2]), abs_of_nonneg (by linarith [hc_mem.1])]
    exact max_eq_right (by linarith [hc_mem.1])
  have hadd : ‖x + y‖ = 2 := by
    rw [show x + y = (2 : ℝ) • u + (2 : ℝ) • v by dsimp only [x, y]; module, hiso]; norm_num
  have hsub : ‖x - y‖ = 2 * c := by
    rw [show x - y = (2 * c) • u + (-(2 * c)) • v by dsimp only [x, y]; module, hiso, abs_neg,
      abs_of_nonneg (by linarith [hc_mem.1]), max_self]
  rw [hx, hy, hadd, hsub] at hxy
  have hL : (2 : ℝ) ^ (r - 1) * ((1 + c) ^ r + (1 + c) ^ r) = (2 : ℝ) ^ r * (1 + c) ^ r := by
    rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one two_pos.ne' (r - 1), sub_add_cancel]
  have hR : (2 : ℝ) ^ r + C * (2 * c) ^ r = (2 : ℝ) ^ r * (1 + C * c ^ r) := by
    rw [Real.mul_rpow zero_le_two hc_mem.1.le]; ring
  rw [hL, hR] at hxy
  have hdiv := le_of_mul_le_mul_left hxy (Real.rpow_pos_of_pos two_pos r)
  linarith

/-- Failure of the lower Cheng--Ross Pythagorean inequality on $\mathscr{M}_p^*$ for all
$1 \le p \le \infty$, $r > 1$, and $K > 0$. -/
theorem not_lpyth_strongDual (p : ℝ≥0∞) [Fact (1 ≤ p)] (r K : ℝ) (_hr : 1 < r) (hK : 0 < K) :
    ∃ x y : StrongDual ℂ (MultiplierSpace p),
      NormedSpace.IsBirkhoffOrthogonal ℂ x y ∧ ¬ (‖x‖ ^ r + K * ‖y‖ ^ r ≤ ‖x + y‖ ^ r) := by
  obtain ⟨u, v, _, _, horth, _, hiso⟩ := exists_birkhoffOrthogonal_strongDual p
  refine ⟨u, v, horth, ?_⟩
  have hu : ‖u‖ = 1 := by simpa using hiso 1 0
  have hv : ‖v‖ = 1 := by simpa using hiso 0 1
  have huv : ‖u + v‖ = 1 := by simpa using hiso 1 1
  rw [hu, hv, huv, Real.one_rpow, mul_one]
  linarith

/-- Failure of the upper Cheng--Ross Pythagorean inequality on $\mathscr{M}_p^*$ for all
$1 \le p \le \infty$, $r > 1$, and $K > 0$. -/
theorem not_upyth_strongDual (p : ℝ≥0∞) [Fact (1 ≤ p)] (r K : ℝ) (hr : 1 < r) (_hK : 0 < K) :
    ∃ x y : StrongDual ℂ (MultiplierSpace p),
      NormedSpace.IsBirkhoffOrthogonal ℂ x y ∧ ¬ (‖x + y‖ ^ r ≤ ‖x‖ ^ r + K * ‖y‖ ^ r) := by
  obtain ⟨u, v, _, _, _, horth, hiso⟩ := exists_birkhoffOrthogonal_strongDual p
  obtain ⟨c, hc_mem, hlt⟩ := exists_pos_lt_one_add_rpow_sub_const_mul hr K
  let x : StrongDual ℂ (MultiplierSpace p) := u + v
  let y : StrongDual ℂ (MultiplierSpace p) := (c : ℂ) • (u - v)
  refine ⟨x, y, horth.smul_right (c : ℂ), ?_⟩
  have hx : ‖x‖ = 1 := by simpa [x] using hiso 1 1
  have hy : ‖y‖ = c := by
    have huv : ‖u - v‖ = 1 := by
      rw [show u - v = (1 : ℝ) • u + (-1 : ℝ) • v by module, hiso]; norm_num
    rw [show y = (c : ℂ) • (u - v) from rfl, norm_smul, huv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc_mem.1.le]
  have hadd : ‖x + y‖ = 1 + c := by
    have heq : x + y = (1 + c) • u + (1 - c) • v := by
      have hcy : y = c • (u - v) := Complex.coe_smul c (u - v)
      rw [hcy, show x = u + v from rfl]; module
    rw [heq, hiso, abs_of_nonneg (by linarith [hc_mem.1]), abs_of_nonneg (by linarith [hc_mem.2])]
    exact max_eq_left (by linarith [hc_mem.1])
  rw [hx, hy, hadd, Real.one_rpow]
  exact not_le.mpr hlt

private lemma not_isSmoothNorm_of_tangent_jump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (hx : ‖x‖ = 1)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖x + t • y‖ = 1 + t)
    (hneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖x - t • y‖ = 1 + t) :
    ¬ NormedSpace.IsSmoothNorm E := by
  intro hs
  have hpos_x : 0 < ‖x‖ := by rw [hx]; exact zero_lt_one
  have heq := (NormedSpace.dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hpos_x).mp
    (hs.dualitySet_subsingleton x) y
  have hpos_lim : NormedSpace.normTangentPos x y = 1 := by
    refine tendsto_nhds_unique (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero x y) ?_
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [hpos t ht, hx, add_sub_cancel_left, div_self ht.1.ne']
  have hneg_lim : NormedSpace.normTangentNeg x y = -1 := by
    refine tendsto_nhds_unique (NormedSpace.tendsto_norm_sub_norm_sub_div_nhdsGT_zero x y) ?_
    refine (tendsto_const_nhds (x := (-1 : ℝ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [hneg t ht, hx, sub_add_cancel_left, neg_div, div_self ht.1.ne']
  rw [hneg_lim, hpos_lim] at heq
  norm_num at heq

/-- For every $1 \le p \le \infty$, the dual space $\mathscr{M}_p^*$ fails to have a smooth
norm. -/
theorem not_isSmoothNorm_strongDual (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ NormedSpace.IsSmoothNorm (StrongDual ℂ (MultiplierSpace p)) := by
  obtain ⟨u, v, _, _, _, _, hiso⟩ := exists_birkhoffOrthogonal_strongDual p
  refine not_isSmoothNorm_of_tangent_jump (u + v) (u - v) (by simpa using hiso 1 1)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [show (u + v) + t • (u - v) = (1 + t) • u + (1 - t) • v by module, hiso,
      abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith [ht.2])]
    exact max_eq_left (by linarith [ht.1])
  · rw [show (u + v) - t • (u - v) = (1 - t) • u + (1 + t) • v by module, hiso,
      abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg (by linarith [ht.1])]
    exact max_eq_right (by linarith [ht.1])

/-- For every $1 \le p \le \infty$, the dual space $\mathscr{M}_p^*$ fails to be strictly
convex. -/
theorem not_strictConvexSpace_strongDual (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ StrictConvexSpace ℝ (StrongDual ℂ (MultiplierSpace p)) := by
  intro _
  obtain ⟨u, v, _, hv_ne, _, _, hiso⟩ := exists_birkhoffOrthogonal_strongDual p
  let x : StrongDual ℂ (MultiplierSpace p) := u + v
  let y : StrongDual ℂ (MultiplierSpace p) := u - v
  have hx : ‖x‖ = 1 := by simpa [x] using hiso 1 1
  have hy : ‖y‖ = 1 := by
    rw [show y = (1 : ℝ) • u + (-1 : ℝ) • v by dsimp only [y]; module, hiso]; norm_num
  have hxy : x ≠ y := fun h ↦ by
    have h2 : (2 : ℝ) • v = 0 := by
      rw [show (2 : ℝ) • v = (u + v) - (u - v) by module, show u + v = x from rfl,
        show u - v = y from rfl, h, sub_self]
    exact hv_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hlt := (norm_midpoint_lt_iff (hx.trans hy.symm)).mpr hxy
  have hmid : (1 / 2 : ℝ) • (x + y) = u := by dsimp only [x, y]; module
  have hu : ‖u‖ = 1 := by simpa using hiso 1 0
  rw [hmid, hu, hx] at hlt
  exact lt_irrefl (1 : ℝ) hlt

/-- For every $1 \le p \le \infty$, the multiplier space $\mathscr{M}_p$ fails to have a smooth
norm. -/
theorem not_isSmoothNorm_multiplierSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ NormedSpace.IsSmoothNorm (MultiplierSpace p) := by
  refine not_isSmoothNorm_of_tangent_jump (1 : MultiplierSpace p) (MultiplierSpace.monomial p 1)
    MultiplierSpace.norm_one (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [show (1 : MultiplierSpace p) + t • MultiplierSpace.monomial p 1 =
        (1 : ℂ) • (1 : MultiplierSpace p) + (t : ℂ) • MultiplierSpace.monomial p 1 by
      rw [one_smul, Complex.coe_smul], MultiplierSpace.norm_add_smul_monomial, norm_one,
      Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  · rw [show (1 : MultiplierSpace p) - t • MultiplierSpace.monomial p 1 =
        (1 : ℂ) • (1 : MultiplierSpace p) + ((-t : ℝ) : ℂ) • MultiplierSpace.monomial p 1 by
      rw [one_smul, sub_eq_add_neg, ← neg_smul, Complex.coe_smul],
      MultiplierSpace.norm_add_smul_monomial, norm_one, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg ht.1.le]

end DualGeometryAndNonSmoothness

end Papers.arxiv_2111_02558
