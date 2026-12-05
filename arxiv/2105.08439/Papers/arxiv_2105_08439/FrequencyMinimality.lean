module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minimality of Truncated-Frequency Exponentials for a Flexible Beam with Attached Mass

Formalizes Lemma 3 (``) of Julia Kalosha and Alexander Zuyev,
*Asymptotic Stabilization of a Flexible Beam with an Attached Mass* (`arXiv:2105.08439`,
`Asymptotic.tex`, 2021-05-18): when `l₀ / l` is rational, every
sequence of pairwise distinct nonnegative roots `μ_j` of the truncated frequency equation
`\eqref{Frq}` yields a minimal exponential family `{exp (λ_j t)}` in `L²(0, τ; ℂ)` for
sufficiently large `τ > 0` (proven directly under standard Lean axioms via periodicity, analytic
isolated zeros, quadratic root separation, and the Schur–Gershgorin Riesz-sequence criterion).

## Main declarations

- `Papers.arxiv_2105_08439.truncatedFreq`, `Papers.arxiv_2105_08439.truncatedFreq_def`,
  `Papers.arxiv_2105_08439.truncatedFreq_zero`,
  `Papers.arxiv_2105_08439.continuous_truncatedFreq`,
  `Papers.arxiv_2105_08439.hasDerivAt_truncatedFreq_zero`,
  `Papers.arxiv_2105_08439.truncatedFreq_analyticOnNhd`,
  `Papers.arxiv_2105_08439.truncatedFreq_periodic`,
  `Papers.arxiv_2105_08439.finite_truncatedFreq_roots_Icc`,
  `Papers.arxiv_2105_08439.exists_root_gap_truncatedFreq`: truncated frequency function,
  analyticity, periodicity for rational `l₀ / l`, local finiteness, and positive root gap.
- `Papers.arxiv_2105_08439.freqEigenvalue`, `Papers.arxiv_2105_08439.freqEigenvalue_def`,
  `Papers.arxiv_2105_08439.memLp_exp_I_mul`, `Papers.arxiv_2105_08439.memLp_exp_freqEigenvalue`,
  `Papers.arxiv_2105_08439.expFreqLp`, `Papers.arxiv_2105_08439.expFreqLp_def`,
  `Papers.arxiv_2105_08439.coeFn_expFreqLp`,
  `Papers.arxiv_2105_08439.expFreqLp_freqEigenvalue_eq`,
  `Papers.arxiv_2105_08439.norm_expFreqLp_sq`,
  `Papers.arxiv_2105_08439.inner_expFreqLp_eq_integral`,
  `Papers.arxiv_2105_08439.norm_inner_expFreqLp_le`: `L²(0, τ; ℂ)` exponential representatives,
  exact `L²` norm and inner-product integral formula, and off-diagonal `2 / |ω₁ - ω₂|` bound.
- `Papers.arxiv_2105_08439.isMinimalFamily_comp_injective`,
  `Papers.arxiv_2105_08439.isMinimalFamily_expFreqLp_truncatedFreq`,
  `Papers.arxiv_2105_08439.isMinimalFamily_exp_truncatedFreq`: minimality of `{exp (λ_j t)}` in
  `L²(0, τ; ℂ)` for sufficiently large `τ > 0`.
- `Papers.arxiv_2105_08439.exists_tau_isMinimalFamily_midpoint`,
  `Papers.arxiv_2105_08439.not_isMinimalFamily_exp_repeated_root`,
  `Papers.arxiv_2105_08439.not_isMinimalFamily_exp_signed_roots`: concrete midpoint
  (`l = 2, l₀ = 1`) witness and sharpness counterexamples for repeated or signed roots.

## Source correspondence

From `Asymptotic.tex` (arXiv:2105.08439, 2021-05-18):
- Equation `\eqref{Frq}` (lines 354–360): `Papers.arxiv_2105_08439.truncatedFreq`,
  `Papers.arxiv_2105_08439.freqEigenvalue`.
- Lemma 3 (``, lines 363–385):
  `Papers.arxiv_2105_08439.isMinimalFamily_exp_truncatedFreq`,
  `Papers.arxiv_2105_08439.isMinimalFamily_expFreqLp_truncatedFreq`.

## Formalization Notes

In `Asymptotic.tex`, the proof of Lemma 3 (``) computes
the period of `\Phi_0` via `P = (2π / |2 l₀ - l|) * (|2 p₁ - p₂| / GCD(p₂, 2 p₁ - p₂))` for
`l₀ / l = p₁ / p₂ ∈ ℚ`. When `l₀ = l / 2`, both `|2 l₀ - l|` and `2 p₁ - p₂` vanish, so that
formula divides by zero. The period `P = 2π p₂ / l` works unconditionally for every rational
`l₀ / l`, including `l₀ = l / 2` (witnessed by
`Papers.arxiv_2105_08439.exists_tau_isMinimalFamily_midpoint`). In addition, the standing
definition `\mu = ((ρ / (EI)) ω^2)^{1/4} ≥ 0` (eq. `\eqref{Frq}` and the proof restriction
`μ ∈ [0, +∞)`) is essential for ``: at `l₀ = l / 2`, `±π` are distinct roots of
`\Phi_0` with equal `μ^2` (witnessed by
`Papers.arxiv_2105_08439.not_isMinimalFamily_exp_signed_roots`).
-/

@[expose] public section

namespace Papers.arxiv_2105_08439

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

section FrequencyFunction

/-- Truncated frequency function
$\Phi_0(\mu) = 2 \sin(\mu (l - l_0)) \sin(\mu l_0) - \sin(\mu l)$
from the truncated frequency equation. -/
noncomputable def truncatedFreq (l l₀ μ : ℝ) : ℝ :=
  2 * Real.sin (μ * (l - l₀)) * Real.sin (μ * l₀) - Real.sin (μ * l)

/-- Definitional equation for `Papers.arxiv_2105_08439.truncatedFreq`. -/
theorem truncatedFreq_def (l l₀ μ : ℝ) :
    truncatedFreq l l₀ μ =
      2 * Real.sin (μ * (l - l₀)) * Real.sin (μ * l₀) - Real.sin (μ * l) := rfl

/-- Evaluation of `Papers.arxiv_2105_08439.truncatedFreq` at `0`: `truncatedFreq l l₀ 0 = 0`. -/
@[simp, grind =]
theorem truncatedFreq_zero (l l₀ : ℝ) : truncatedFreq l l₀ 0 = 0 := by
  simp [truncatedFreq]

/-- Continuity of `Papers.arxiv_2105_08439.truncatedFreq l l₀`. -/
@[fun_prop]
theorem continuous_truncatedFreq (l l₀ : ℝ) : Continuous (truncatedFreq l l₀) := by
  change Continuous fun μ ↦
    2 * Real.sin (μ * (l - l₀)) * Real.sin (μ * l₀) - Real.sin (μ * l)
  fun_prop

/-- Derivative of `Papers.arxiv_2105_08439.truncatedFreq l l₀` at `0` equals `-l`. -/
theorem hasDerivAt_truncatedFreq_zero (l l₀ : ℝ) : HasDerivAt (truncatedFreq l l₀) (-l) 0 := by
  have h1 : HasDerivAt (fun μ : ℝ ↦ Real.sin (μ * (l - l₀))) (l - l₀) 0 := by
    have hlin : HasDerivAt (fun μ : ℝ ↦ μ * (l - l₀)) (l - l₀) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (l - l₀)
    simpa using hlin.sin
  have h2 : HasDerivAt (fun μ : ℝ ↦ Real.sin (μ * l₀)) l₀ 0 := by
    have hlin : HasDerivAt (fun μ : ℝ ↦ μ * l₀) l₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const l₀
    simpa using hlin.sin
  have h3 : HasDerivAt (fun μ : ℝ ↦ Real.sin (μ * l)) l 0 := by
    have hlin : HasDerivAt (fun μ : ℝ ↦ μ * l) l 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const l
    simpa using hlin.sin
  have hprod :
      HasDerivAt (fun μ : ℝ ↦ 2 * Real.sin (μ * (l - l₀)) * Real.sin (μ * l₀)) 0 0 :=
    (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).mul h1).mul h2).congr_deriv (by simp)
  change HasDerivAt
    (fun μ : ℝ ↦ 2 * Real.sin (μ * (l - l₀)) * Real.sin (μ * l₀) - Real.sin (μ * l)) (-l) 0
  exact (hprod.sub h3).congr_deriv (by ring)

/-- Real-analyticity of `Papers.arxiv_2105_08439.truncatedFreq l l₀` on all of `ℝ`. -/
theorem truncatedFreq_analyticOnNhd (l l₀ : ℝ) :
    AnalyticOnNhd ℝ (truncatedFreq l l₀) Set.univ := by
  intro x _
  have h1 : AnalyticAt ℝ (fun μ : ℝ ↦ Real.sin (μ * (l - l₀))) x :=
    Real.analyticAt_sin.comp (analyticAt_id.mul analyticAt_const)
  have h2 : AnalyticAt ℝ (fun μ : ℝ ↦ Real.sin (μ * l₀)) x :=
    Real.analyticAt_sin.comp (analyticAt_id.mul analyticAt_const)
  have h3 : AnalyticAt ℝ (fun μ : ℝ ↦ Real.sin (μ * l)) x :=
    Real.analyticAt_sin.comp (analyticAt_id.mul analyticAt_const)
  have hprod : AnalyticAt ℝ (fun μ : ℝ ↦ 2 * Real.sin (μ * (l - l₀)) * Real.sin (μ * l₀)) x :=
    ((analyticAt_const.mul h1).mul h2)
  change AnalyticAt ℝ
    (fun μ : ℝ ↦ 2 * Real.sin (μ * (l - l₀)) * Real.sin (μ * l₀) - Real.sin (μ * l)) x
  exact hprod.sub h3

/-- When `l ≠ 0` and `l₀ / l = p₁ / p₂` with `p₁ : ℤ` and `0 < p₂`, `truncatedFreq l l₀` is
periodic with period `2 * π * p₂ / l`. -/
theorem truncatedFreq_periodic {l l₀ : ℝ} (hl : l ≠ 0) (p₁ : ℤ) {p₂ : ℕ} (hp₂ : 0 < p₂)
    (hq : l₀ / l = (p₁ : ℝ) / p₂) :
    Function.Periodic (truncatedFreq l l₀) (2 * Real.pi * (p₂ : ℝ) / l) := by
  intro μ
  have hp₂_ne : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne'
  have hl₀ : l₀ = (p₁ : ℝ) / p₂ * l := (div_eq_iff hl).mp hq
  have hmul_l : (μ + 2 * Real.pi * (p₂ : ℝ) / l) * l =
      μ * l + ((p₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    field_simp [hl]
    push_cast
    ring
  have hmul_l₀ : (μ + 2 * Real.pi * (p₂ : ℝ) / l) * l₀ =
      μ * l₀ + (p₁ : ℝ) * (2 * Real.pi) := by
    rw [hl₀]
    field_simp [hl, hp₂_ne]
  have hmul_diff : (μ + 2 * Real.pi * (p₂ : ℝ) / l) * (l - l₀) =
      μ * (l - l₀) + (((p₂ : ℤ) - p₁ : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [mul_sub, hmul_l, hmul_l₀]
    push_cast
    ring
  simp only [truncatedFreq_def, hmul_l, hmul_l₀, hmul_diff, Real.sin_add_int_mul_two_pi]

/-- For `l ≠ 0`, `truncatedFreq l l₀` has only finitely many roots in any compact interval
`[a, b]`. -/
theorem finite_truncatedFreq_roots_Icc {l l₀ : ℝ} (hl : l ≠ 0) (a b : ℝ) :
    {μ ∈ Set.Icc a b | truncatedFreq l l₀ μ = 0}.Finite := by
  have hne : ¬EqOn (truncatedFreq l l₀) 0 Set.univ := by
    intro hzero
    have hderiv0 : HasDerivAt (truncatedFreq l l₀) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ hzero (Set.mem_univ x))
    have heq := (hasDerivAt_truncatedFreq_zero l l₀).unique hderiv0
    exact hl (neg_eq_zero.mp heq)
  have hcod : {μ : ℝ | truncatedFreq l l₀ μ ≠ 0} ∈ codiscreteWithin Set.univ :=
    ((truncatedFreq_analyticOnNhd l l₀).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ).resolve_left hne
  have hcod_Icc : {μ : ℝ | truncatedFreq l l₀ μ ≠ 0} ∈ codiscreteWithin (Set.Icc a b) :=
    Filter.codiscreteWithin_mono (Set.subset_univ (Set.Icc a b)) hcod
  have hfin := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hcod_Icc
  convert hfin using 1
  ext μ
  simp

private theorem exists_root_enumeration_truncatedFreq {l l₀ : ℝ} (hl : 0 < l)
    (hq : ∃ q : ℚ, l₀ / l = (q : ℝ)) :
    ∃ (ν : ℕ → ℝ) (δ₀ : ℝ),
      0 < δ₀ ∧
      (∀ n : ℕ, 0 ≤ ν n) ∧
      (∀ n : ℕ, truncatedFreq l l₀ (ν n) = 0) ∧
      (∀ m d : ℕ, (d : ℝ) * δ₀ ≤ ν (m + d) - ν m) ∧
      {μ : ℝ | 0 ≤ μ ∧ truncatedFreq l l₀ μ = 0} ⊆ Set.range ν := by
  classical
  obtain ⟨q, hq⟩ := hq
  let P : ℝ := 2 * Real.pi * (q.den : ℝ) / l
  have hP : 0 < P := by positivity [q.den_pos]
  have hper : Function.Periodic (truncatedFreq l l₀) P :=
    truncatedFreq_periodic hl.ne' q.num q.den_pos (by simpa [Rat.cast_def] using hq)
  let Z₀ : Set ℝ := {μ ∈ Set.Ico 0 P | truncatedFreq l l₀ μ = 0}
  have hZ₀_fin : Z₀.Finite :=
    (finite_truncatedFreq_roots_Icc hl.ne' 0 P).subset fun μ hμ ↦ ⟨Ico_subset_Icc_self hμ.1, hμ.2⟩
  let S₀ : Finset ℝ := hZ₀_fin.toFinset
  have h0_mem : (0 : ℝ) ∈ S₀ := hZ₀_fin.mem_toFinset.mpr ⟨⟨le_rfl, hP⟩, truncatedFreq_zero l l₀⟩
  have hk_pos : 0 < S₀.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  let k : ℕ := S₀.card
  let r : Fin k ↪o ℝ := S₀.orderEmbOfFin rfl
  have hr_mem : ∀ i : Fin k, r i ∈ Z₀ := fun i ↦
    hZ₀_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem S₀ rfl i)
  have hr_zero : r ⟨0, hk_pos⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero rfl hk_pos]
    exact le_antisymm (Finset.min'_le S₀ 0 h0_mem)
      (hZ₀_fin.mem_toFinset.mp (Finset.min'_mem S₀ ⟨0, h0_mem⟩)).1.1
  let ν : ℕ → ℝ := fun n ↦ ((n / k : ℕ) : ℝ) * P + r ⟨n % k, Nat.mod_lt n hk_pos⟩
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩
  let stepFin : Fin k → ℝ := fun i ↦
    if h : i.1 + 1 < k then r ⟨i.1 + 1, h⟩ - r i else P - r lastIdx
  have hstep_pos : ∀ i : Fin k, 0 < stepFin i := fun i ↦ by
    dsimp only [stepFin]
    split_ifs with hi
    · exact sub_pos.mpr (r.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
    · exact sub_pos.mpr (hr_mem lastIdx).1.2
  let gaps : Finset ℝ := Finset.univ.image stepFin
  have hgaps_ne : gaps.Nonempty :=
    ⟨stepFin ⟨0, hk_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let δ₀ : ℝ := gaps.min' hgaps_ne
  have hδ₀_pos : 0 < δ₀ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne)
    dsimp only [δ₀]
    rw [← hi]
    exact hstep_pos i
  have hstep : ∀ n : ℕ, δ₀ ≤ ν (n + 1) - ν n := fun n ↦ by
    have hmod : n % k < k := Nat.mod_lt n hk_pos
    have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
    by_cases hlt : n % k + 1 < k
    · have hn_add : n + 1 = k * (n / k) + (n % k + 1) := by
        calc n + 1 = k * (n / k) + n % k + 1 := by rw [hdm]
          _ = k * (n / k) + (n % k + 1) := add_assoc _ _ _
      have hdiv : (n + 1) / k = n / k := by
        rw [hn_add, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hlt, add_zero]
      have hrem : (n + 1) % k = n % k + 1 := by
        rw [hn_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hstep_eq : ν (n + 1) - ν n = stepFin ⟨n % k, hmod⟩ := by
        dsimp only [ν, stepFin]
        rw [dite_eq_left hlt]
        simp [hdiv, hrem]
      rw [hstep_eq]
      exact Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · have hlast : n % k = k - 1 := by omega
      have hn1 : n + 1 = k * (n / k + 1) := by
        calc n + 1 = k * (n / k) + n % k + 1 := by rw [hdm]
          _ = k * (n / k) + (k - 1 + 1) := by rw [hlast, add_assoc]
          _ = k * (n / k) + k := by rw [Nat.sub_add_cancel hk_pos]
          _ = k * (n / k + 1) := by rw [mul_add_one]
      have hdiv : (n + 1) / k = n / k + 1 := by
        rw [hn1, Nat.mul_div_right _ hk_pos]
      have hrem : (n + 1) % k = 0 := by
        rw [hn1, Nat.mul_mod_right]
      have hstep_eq : ν (n + 1) - ν n = stepFin ⟨n % k, hmod⟩ := by
        dsimp only [ν, stepFin]
        rw [dite_eq_right hlt]
        have hr0' : r ⟨(n + 1) % k, Nat.mod_lt (n + 1) hk_pos⟩ = 0 := by
          convert hr_zero using 2
          exact Fin.ext hrem
        have hrlast : r ⟨n % k, hmod⟩ = r lastIdx := by
          congr 1
          exact Fin.ext hlast
        rw [hdiv, hr0', hrlast]
        push_cast
        ring
      rw [hstep_eq]
      exact Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨ν, δ₀, hδ₀_pos, fun n ↦ ?_, fun n ↦ ?_, fun m d ↦ ?_, fun μ hμ ↦ ?_⟩
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hP.le) (hr_mem _).1.1
  · dsimp only [ν]
    rw [add_comm, hper.nat_mul]
    exact (hr_mem _).2
  · induction d with
    | zero => simp
    | succ d ih =>
      have hs := hstep (m + d)
      rw [Nat.add_assoc] at hs
      push_cast
      linarith
  · let m : ℕ := Nat.floor (μ / P)
    have hdiv_nn : 0 ≤ μ / P := div_nonneg hμ.1 hP.le
    have hm_le : (m : ℝ) * P ≤ μ := by
      have := Nat.floor_le hdiv_nn
      exact (le_div_iff₀ hP).mp this
    have hlt_m : μ < ((m : ℝ) + 1) * P := by
      have := Nat.lt_floor_add_one (μ / P)
      exact (div_lt_iff₀ hP).mp this
    let μ₀ : ℝ := μ - (m : ℝ) * P
    have hμ₀_Ico : μ₀ ∈ Set.Ico 0 P := ⟨sub_nonneg.mpr hm_le, by linarith⟩
    have hμ₀_root : truncatedFreq l l₀ μ₀ = 0 := by
      have := hper.sub_nat_mul_eq (x := μ) m
      simpa [μ₀, this] using hμ.2
    have hμ₀_S₀ : μ₀ ∈ S₀ := hZ₀_fin.mem_toFinset.mpr ⟨hμ₀_Ico, hμ₀_root⟩
    have hμ₀_rng : μ₀ ∈ Set.range r := by
      rw [Finset.range_orderEmbOfFin]
      exact hμ₀_S₀
    obtain ⟨a, ha⟩ := hμ₀_rng
    refine ⟨m * k + a.1, ?_⟩
    have hdiv_idx : (m * k + a.1) / k = m := by
      rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt a.2, add_zero]
    have hrem_idx : (m * k + a.1) % k = a.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
    dsimp only [ν]
    rw [hdiv_idx, show r ⟨(m * k + a.1) % k, Nat.mod_lt _ hk_pos⟩ = r a from by
      congr 1; exact Fin.ext hrem_idx, ha]
    simp [μ₀]

/-- When `0 < l` and `l₀ / l` is rational, the nonnegative roots of `truncatedFreq l l₀` have a
uniform positive separation gap `δ₀ > 0`. -/
theorem exists_root_gap_truncatedFreq {l l₀ : ℝ} (hl : 0 < l)
    (hq : ∃ q : ℚ, l₀ / l = (q : ℝ)) :
    ∃ δ₀ > 0, ∀ {μ₁ μ₂ : ℝ}, 0 ≤ μ₁ → 0 ≤ μ₂ →
      truncatedFreq l l₀ μ₁ = 0 → truncatedFreq l l₀ μ₂ = 0 → μ₁ ≠ μ₂ →
      δ₀ ≤ |μ₁ - μ₂| := by
  obtain ⟨ν, δ₀, hδ₀, _, _, hdiff, hsub⟩ := exists_root_enumeration_truncatedFreq hl hq
  refine ⟨δ₀, hδ₀, fun {μ₁ μ₂} h₁ h₂ hr₁ hr₂ hne ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hsub ⟨h₁, hr₁⟩
  obtain ⟨j, rfl⟩ := hsub ⟨h₂, hr₂⟩
  have hij : i ≠ j := fun h ↦ hne (congrArg ν h)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hle : δ₀ ≤ ((d + 1 : ℕ) : ℝ) * δ₀ := by
      have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by norm_cast; omega
      nlinarith
    have hsub_le := hle.trans (hdiff i (d + 1))
    rw [abs_sub_comm]
    exact hsub_le.trans (le_abs_self _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hle : δ₀ ≤ ((d + 1 : ℕ) : ℝ) * δ₀ := by
      have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by norm_cast; omega
      nlinarith
    have hsub_le := hle.trans (hdiff j (d + 1))
    exact hsub_le.trans (le_abs_self _)

end FrequencyFunction

section ExpFreqLp

/-- Eigenvalue $\lambda(\mu) = i \sqrt{E I / \rho}\, \mu^2$ associated with frequency parameter
$\mu$. -/
noncomputable def freqEigenvalue (E I rho μ : ℝ) : ℂ :=
  Complex.I * ((Real.sqrt (E * I / rho) * μ ^ 2 : ℝ) : ℂ)

/-- Definitional equation for `Papers.arxiv_2105_08439.freqEigenvalue`. -/
theorem freqEigenvalue_def (E I rho μ : ℝ) :
    freqEigenvalue E I rho μ = Complex.I * ((Real.sqrt (E * I / rho) * μ ^ 2 : ℝ) : ℂ) := rfl

/-- Every complex exponential `t ↦ exp (i ω t)` with real frequency `ω` belongs to
`L²(0, τ; ℂ)`. -/
theorem memLp_exp_I_mul (τ ω : ℝ) :
    MemLp (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) 2
      (volume.restrict (Set.Ioo 0 τ)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 τ)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun t ↦ ?_)
  rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Every eigenvalue exponential `t ↦ exp (freqEigenvalue E I rho μ * t)` belongs to
`L²(0, τ; ℂ)`. -/
theorem memLp_exp_freqEigenvalue (τ E I rho μ : ℝ) :
    MemLp (fun t : ℝ ↦ Complex.exp (freqEigenvalue E I rho μ * (t : ℂ))) 2
      (volume.restrict (Set.Ioo 0 τ)) := by
  convert memLp_exp_I_mul τ (Real.sqrt (E * I / rho) * μ ^ 2) using 2 with t
  simp [freqEigenvalue, mul_assoc]

/-- The `L²(0, τ; ℂ)` equivalence class of the exponential `t ↦ exp (i ω t)`. -/
noncomputable def expFreqLp (τ ω : ℝ) : Lp ℂ 2 (volume.restrict (Set.Ioo 0 τ)) :=
  (memLp_exp_I_mul τ ω).toLp (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))

/-- Definitional equation for `Papers.arxiv_2105_08439.expFreqLp`. -/
theorem expFreqLp_def (τ ω : ℝ) :
    expFreqLp τ ω =
      (memLp_exp_I_mul τ ω).toLp (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
  rfl

/-- Pointwise almost-everywhere representative of `Papers.arxiv_2105_08439.expFreqLp`. -/
theorem coeFn_expFreqLp (τ ω : ℝ) :
    (expFreqLp τ ω : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 τ)]
      fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) :=
  (memLp_exp_I_mul τ ω).coeFn_toLp

/-- Identification of `expFreqLp` at $\omega = \sqrt{EI/\rho}\,\mu^2$ with the `L²(0, τ; ℂ)` class
of `t ↦ exp (freqEigenvalue E I rho μ * t)`. -/
theorem expFreqLp_freqEigenvalue_eq (τ E I rho μ : ℝ) :
    expFreqLp τ (Real.sqrt (E * I / rho) * μ ^ 2) =
      (memLp_exp_freqEigenvalue τ E I rho μ).toLp
        (fun t : ℝ ↦ Complex.exp (freqEigenvalue E I rho μ * (t : ℂ))) := by
  rw [expFreqLp_def]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun t ↦ ?_)
  simp [freqEigenvalue, mul_assoc]

/-- Exact `L²(0, τ; ℂ)` squared norm `‖expFreqLp τ ω‖ ^ 2 = τ` for `0 ≤ τ`. -/
theorem norm_expFreqLp_sq {τ : ℝ} (hτ : 0 ≤ τ) (ω : ℝ) : ‖expFreqLp τ ω‖ ^ 2 = τ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (expFreqLp τ ω), MeasureTheory.L2.inner_def]
  have hae :
      (fun t : ℝ ↦ ⟪(expFreqLp τ ω) t, (expFreqLp τ ω) t⟫_ℂ) =ᵐ[volume.restrict (Set.Ioo 0 τ)]
        fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_expFreqLp τ ω] with t ht
    rw [ht, inner_self_eq_norm_sq_to_K,
      show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [integral_congr_ae hae, setIntegral_const, Complex.real_smul, mul_one,
    Real.volume_real_Ioo_of_le hτ, sub_zero, RCLike.re_to_complex, Complex.ofReal_re]

/-- Exact interval-integral formula for the `L²(0, τ; ℂ)` inner product of two frequency
exponentials when `0 ≤ τ`. -/
theorem inner_expFreqLp_eq_integral {τ : ℝ} (hτ : 0 ≤ τ) (ω₁ ω₂ : ℝ) :
    ⟪expFreqLp τ ω₁, expFreqLp τ ω₂⟫_ℂ =
      ∫ t in (0 : ℝ)..τ, Complex.exp (Complex.I * ((ω₂ - ω₁ : ℝ) : ℂ) * (t : ℂ)) := by
  rw [MeasureTheory.L2.inner_def]
  have hae :
      (fun t : ℝ ↦ ⟪(expFreqLp τ ω₁) t, (expFreqLp τ ω₂) t⟫_ℂ) =ᵐ[volume.restrict (Set.Ioo 0 τ)]
        fun t : ℝ ↦ Complex.exp (Complex.I * ((ω₂ - ω₁ : ℝ) : ℂ) * (t : ℂ)) := by
    filter_upwards [coeFn_expFreqLp τ ω₁, coeFn_expFreqLp τ ω₂] with t ht₁ ht₂
    rw [ht₁, ht₂, RCLike.inner_apply, mul_comm (Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ))),
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hτ]

/-- Off-diagonal inner-product decay bound `‖⟪expFreqLp τ ω₁, expFreqLp τ ω₂⟫_ℂ‖ ≤ 2 / |ω₁ - ω₂|`
for `0 ≤ τ` and `ω₁ ≠ ω₂`. -/
theorem norm_inner_expFreqLp_le {τ : ℝ} (hτ : 0 ≤ τ) {ω₁ ω₂ : ℝ} (hne : ω₁ ≠ ω₂) :
    ‖⟪expFreqLp τ ω₁, expFreqLp τ ω₂⟫_ℂ‖ ≤ 2 / |ω₁ - ω₂| := by
  rw [inner_expFreqLp_eq_integral hτ]
  let c : ℂ := Complex.I * ((ω₂ - ω₁ : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    simp [c, Complex.I_ne_zero, sub_eq_zero, hne.symm]
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) 0 τ
  have hderiv : ∀ x ∈ Set.uIcc 0 τ,
      HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hcx : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa using hx.const_mul c
    have hmul := (hcx.cexp).const_mul c⁻¹
    have hsimp : c⁻¹ * (Complex.exp (c * (x : ℂ)) * c) = Complex.exp (c * (x : ℂ)) := by
      rw [mul_left_comm, inv_mul_cancel₀ hc, mul_one]
    simpa [hsimp] using hmul
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  change ‖∫ t in (0 : ℝ)..τ, Complex.exp (c * (t : ℂ))‖ ≤ 2 / |ω₁ - ω₂|
  rw [heval]
  have hnorm_c : ‖c‖ = |ω₁ - ω₂| := by
    rw [show c = ((ω₂ - ω₁ : ℝ) : ℂ) * Complex.I by simp [c, mul_comm]]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hnorm_exp : ‖Complex.exp (c * (τ : ℂ))‖ = 1 := by
    rw [show c * (τ : ℂ) = (((ω₂ - ω₁) * τ : ℝ) : ℂ) * Complex.I by
      dsimp only [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  calc ‖c⁻¹ * Complex.exp (c * (τ : ℂ)) - c⁻¹ * Complex.exp (c * (0 : ℝ))‖
      = ‖c⁻¹‖ * ‖Complex.exp (c * (τ : ℂ)) - 1‖ := by
          rw [← mul_sub, norm_mul]; simp
    _ ≤ ‖c‖⁻¹ * (‖Complex.exp (c * (τ : ℂ))‖ + ‖(1 : ℂ)‖) := by
          rw [norm_inv]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (norm_nonneg c))
    _ = 2 / |ω₁ - ω₂| := by
          rw [hnorm_c, hnorm_exp, norm_one, one_add_one_eq_two, div_eq_inv_mul]

end ExpFreqLp

section Minimality

/-- Precomposing a minimal family with an injective reindexing preserves minimality. -/
theorem isMinimalFamily_comp_injective {𝕜 H ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {v : ι → H} (hm : InnerProductSpace.IsMinimalFamily 𝕜 v)
    {f : ι' → ι} (hf : Function.Injective f) :
    InnerProductSpace.IsMinimalFamily 𝕜 (v ∘ f) := by
  rw [InnerProductSpace.isMinimalFamily_iff] at hm ⊢
  intro i hmem
  have himg : (v ∘ f) '' {j : ι' | j ≠ i} ⊆ v '' {k : ι | k ≠ f i} := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨f j, hf.ne hj, rfl⟩
  exact hm (f i) (Submodule.topologicalClosure_mono (Submodule.span_mono himg) hmem)

private theorem isMinimalFamily_const_smul {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {v : ι → H} (hm : InnerProductSpace.IsMinimalFamily 𝕜 v)
    {c : 𝕜} (hc : c ≠ 0) :
    InnerProductSpace.IsMinimalFamily 𝕜 (fun i ↦ c • v i) := by
  rw [InnerProductSpace.isMinimalFamily_iff] at hm ⊢
  intro i hmem
  have hmap :
      Submodule.span 𝕜 ((fun j ↦ c • v j) '' {j : ι | j ≠ i}) =
        Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, hj, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      rw [show v j = c⁻¹ • (c • v j) by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]]
      exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨j, hj, rfl⟩)
  rw [hmap] at hmem
  have hvi : v i ∈ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure := by
    rw [show v i = c⁻¹ • (c • v i) by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]]
    exact Submodule.smul_mem _ c⁻¹ hmem
  exact hm i hvi

private theorem sum_inv_abs_nat_sub_sq_le (i : ℕ) (F : Finset ℕ) (hiF : i ∉ F) :
    ∑ j ∈ F, (|(j : ℝ) - i| ^ 2)⁻¹ ≤ 4 := by
  let N : ℕ := F.sup id + i + 1
  let Fgt : Finset ℕ := F.filter (fun j ↦ i < j)
  let Flt : Finset ℕ := F.filter (fun j ↦ j < i)
  have hsplit : F = Fgt ∪ Flt := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Fgt, Flt]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · have hne : j ≠ i := fun h ↦ hiF (h ▸ hj)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inr ⟨hj, hlt⟩
      · exact Or.inl ⟨hj, hlt⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj : Disjoint Fgt Flt := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Fgt, Flt] at h1 h2
    omega
  have hgt_bound : ∑ j ∈ Fgt, (|(j : ℝ) - i| ^ 2)⁻¹ ≤ 2 := by
    have hinj : Set.InjOn (fun j : ℕ ↦ j - i) (Fgt : Set ℕ) := by
      intro a ha b hb hab
      have ha' : i < a := (Finset.mem_filter.mp ha).2
      have hb' : i < b := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      omega
    have heq : ∑ j ∈ Fgt, (|(j : ℝ) - i| ^ 2)⁻¹ =
        ∑ d ∈ Fgt.image (fun j ↦ j - i), ((d : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have habs : |(j : ℝ) - i| = ((j - i : ℕ) : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij.le)), Nat.cast_sub hij.le]
      rw [habs]
    have hsub : Fgt.image (fun j ↦ j - i) ⊆ Finset.Ioo 0 N := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hj_le : j ≤ F.sup id := Finset.le_sup (f := id) hjF
      exact Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt hij, by omega⟩
    rw [heq]
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)
      hsub (fun _ _ _ ↦ by positivity)
    exact hmono.trans ((sum_Ioo_inv_sq_le (α := ℝ) 0 N).trans (by norm_num))
  have hlt_bound : ∑ j ∈ Flt, (|(j : ℝ) - i| ^ 2)⁻¹ ≤ 2 := by
    have hinj : Set.InjOn (fun j : ℕ ↦ i - j) (Flt : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a < i := (Finset.mem_filter.mp ha).2
      have hb' : b < i := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      omega
    have heq : ∑ j ∈ Flt, (|(j : ℝ) - i| ^ 2)⁻¹ =
        ∑ d ∈ Flt.image (fun j ↦ i - j), ((d : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.mp hj).2
      have habs : |(j : ℝ) - i| = ((i - j : ℕ) : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hji.le)), neg_sub,
          Nat.cast_sub hji.le]
      rw [habs]
    have hsub : Flt.image (fun j ↦ i - j) ⊆ Finset.Ioo 0 N := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have hji : j < i := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt hji, by omega⟩
    rw [heq]
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)
      hsub (fun _ _ _ ↦ by positivity)
    exact hmono.trans ((sum_Ioo_inv_sq_le (α := ℝ) 0 N).trans (by norm_num))
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- Minimality of `expFreqLp` exponentials for the truncated frequency equation `\eqref{Frq}`
(`Lemma 3` / ``): when `0 < l`, `0 < E, I, rho`, `l₀ / l ∈ ℚ`, and `μ : ℕ → ℝ`
enumerates pairwise distinct nonnegative roots of `truncatedFreq l l₀`, there exists `τ > 0`
such that `j ↦ expFreqLp τ (Real.sqrt (E * I / rho) * (μ j) ^ 2)` is minimal in
`L²(0, τ; ℂ)`. -/
theorem isMinimalFamily_expFreqLp_truncatedFreq {l l₀ E I rho : ℝ}
    (hl : 0 < l) (hE : 0 < E) (hI : 0 < I) (hrho : 0 < rho)
    (hq : ∃ q : ℚ, l₀ / l = (q : ℝ))
    {μ : ℕ → ℝ} (hμ_nonneg : ∀ j : ℕ, 0 ≤ μ j)
    (hμ_root : ∀ j : ℕ, truncatedFreq l l₀ (μ j) = 0)
    (hμ_inj : Function.Injective μ) :
    ∃ τ > 0, InnerProductSpace.IsMinimalFamily ℂ
      (fun j : ℕ ↦ expFreqLp τ (Real.sqrt (E * I / rho) * (μ j) ^ 2)) := by
  classical
  obtain ⟨ν, δ₀, hδ₀, hν_nn, _, hdiff, hsub⟩ := exists_root_enumeration_truncatedFreq hl hq
  let c : ℝ := Real.sqrt (E * I / rho)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (mul_pos hE hI) hrho)
  let τ : ℝ := 16 / (c * δ₀ ^ 2)
  have hτ : 0 < τ := by positivity
  have hgap : ∀ {i j : ℕ}, i ≠ j → |(j : ℝ) - i| * δ₀ ≤ |ν i - ν j| := fun {i j} hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hd : |(↑(i + d + 1) : ℝ) - i| = ((d + 1 : ℕ) : ℝ) := by
        push_cast
        rw [add_assoc, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      rw [hd, abs_sub_comm]
      exact (hdiff i (d + 1)).trans (le_abs_self _)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hd : |(j : ℝ) - ↑(j + d + 1)| = ((d + 1 : ℕ) : ℝ) := by
        push_cast
        rw [show (j : ℝ) - (j + (d : ℝ) + 1) = -((d : ℝ) + 1) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [hd]
      exact (hdiff j (d + 1)).trans (le_abs_self _)
  let ω : ℕ → ℝ := fun n ↦ c * (ν n) ^ 2
  let u : ℕ → Lp ℂ 2 (volume.restrict (Set.Ioo 0 τ)) :=
    fun n ↦ (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) • expFreqLp τ (ω n)
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
    dsimp only [u]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg τ))]
    have hnorm_e : ‖expFreqLp τ (ω n)‖ = Real.sqrt τ := by
      rw [← Real.sqrt_sq (norm_nonneg (expFreqLp τ (ω n))), norm_expFreqLp_sq hτ.le]
    rw [hnorm_e, inv_mul_cancel₀ (Real.sqrt_pos.mpr hτ).ne']
  have hschur_fin : ∀ (i : ℕ) (F : Finset ℕ), i ∉ F → ∑ j ∈ F, ‖⟪u i, u j⟫_ℂ‖ ≤ (1 / 2 : ℝ) := by
    intro i F hiF
    have hterm : ∀ j ∈ F, ‖⟪u i, u j⟫_ℂ‖ ≤
        (2 / (τ * c * δ₀ ^ 2)) * (|(j : ℝ) - i| ^ 2)⁻¹ := fun j hj ↦ by
      have hij : i ≠ j := fun h ↦ hiF (h ▸ hj)
      have hω_lb : c * δ₀ ^ 2 * |(j : ℝ) - i| ^ 2 ≤ |ω i - ω j| := by
        have hg := hgap hij
        have hsum_ge : |ν i - ν j| ≤ ν i + ν j :=
          abs_le.mpr ⟨by linarith [hν_nn i, hν_nn j], by linarith [hν_nn i, hν_nn j]⟩
        have hsq_gap : |(j : ℝ) - i| ^ 2 * δ₀ ^ 2 ≤ |ν i - ν j| ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hg 2
        have hsq_prod : |ν i - ν j| ^ 2 ≤ |(ν i) ^ 2 - (ν j) ^ 2| := by
          rw [sq, show (ν i) ^ 2 - (ν j) ^ 2 = (ν i - ν j) * (ν i + ν j) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (hν_nn i) (hν_nn j))]
          exact mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
        rw [show ω i - ω j = c * ((ν i) ^ 2 - (ν j) ^ 2) by simp only [ω]; ring, abs_mul,
          abs_of_nonneg hc.le]
        nlinarith [hc, hsq_gap, hsq_prod]
      have hpos_dist : (0 : ℝ) < |(j : ℝ) - i| :=
        abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hij.symm))
      have hω_pos : 0 < |ω i - ω j| :=
        lt_of_lt_of_le (by positivity) hω_lb
      have hω_ne : ω i ≠ ω j := sub_ne_zero.mp (abs_pos.mp hω_pos)
      have hinner_u : ‖⟪u i, u j⟫_ℂ‖ = τ⁻¹ * ‖⟪expFreqLp τ (ω i), expFreqLp τ (ω j)⟫_ℂ‖ := by
        dsimp only [u]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hτ.le, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
      have hle1 : ‖⟪u i, u j⟫_ℂ‖ ≤ τ⁻¹ * (2 / |ω i - ω j|) := by
        rw [hinner_u]
        exact mul_le_mul_of_nonneg_left (norm_inner_expFreqLp_le hτ.le hω_ne)
          (inv_nonneg.mpr hτ.le)
      have hle2 : 2 / |ω i - ω j| ≤ 2 / (c * δ₀ ^ 2 * |(j : ℝ) - i| ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hω_lb
      refine hle1.trans ((mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr hτ.le)).trans_eq ?_)
      field_simp [hτ.ne', hc.ne', hδ₀.ne', hpos_dist.ne']
    calc ∑ j ∈ F, ‖⟪u i, u j⟫_ℂ‖
        ≤ ∑ j ∈ F, (2 / (τ * c * δ₀ ^ 2)) * (|(j : ℝ) - i| ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (2 / (τ * c * δ₀ ^ 2)) * ∑ j ∈ F, (|(j : ℝ) - i| ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / (τ * c * δ₀ ^ 2)) * 4 := by
          exact mul_le_mul_of_nonneg_left (sum_inv_abs_nat_sub_sq_le i F hiF) (by positivity)
      _ = (1 / 2 : ℝ) := by
          dsimp only [τ]
          field_simp [hc.ne', hδ₀.ne']
          norm_num
  have hriesz : InnerProductSpace.IsRieszSequence ℂ u (1 - (1 / 2 : ℝ)) (1 + (1 / 2 : ℝ)) :=
    InnerProductSpace.isRieszSequence_of_schur_finset hu_norm (by norm_num) (by norm_num) hschur_fin
  have hmin_u : InnerProductSpace.IsMinimalFamily ℂ u := hriesz.isMinimalFamily
  have hmin_e : InnerProductSpace.IsMinimalFamily ℂ (fun n : ℕ ↦ expFreqLp τ (ω n)) := by
    have hsqrt_ne : ((Real.sqrt τ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
    have hsmul := isMinimalFamily_const_smul hmin_u hsqrt_ne
    convert hsmul using 2 with n
    dsimp only [u]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hτ).ne',
      Complex.ofReal_one, one_smul]
  have hf_ex : ∀ j : ℕ, ∃ idx : ℕ, ν idx = μ j := fun j ↦ hsub ⟨hμ_nonneg j, hμ_root j⟩
  let f : ℕ → ℕ := fun j ↦ Classical.choose (hf_ex j)
  have hf_spec : ∀ j : ℕ, ν (f j) = μ j := fun j ↦ Classical.choose_spec (hf_ex j)
  have hf_inj : Function.Injective f := fun i j hij ↦
    hμ_inj (by rw [← hf_spec i, ← hf_spec j, hij])
  refine ⟨τ, hτ, ?_⟩
  convert isMinimalFamily_comp_injective hmin_e hf_inj using 2 with j
  simp [ω, c, hf_spec j]

/-- Minimality of eigenvalue exponentials for the truncated frequency equation: when `0 < l`,
`0 < E, I, rho`, `l₀ / l` is rational, and `μ : ℕ → ℝ`
is an injective sequence of nonnegative roots of `truncatedFreq l l₀`, there exists `τ > 0` such
that the exponential system `{exp (freqEigenvalue E I rho (μ j) * t)}` is minimal in
`L²(0, τ; ℂ)`. -/
theorem isMinimalFamily_exp_truncatedFreq {l l₀ E I rho : ℝ}
    (hl : 0 < l) (hE : 0 < E) (hI : 0 < I) (hrho : 0 < rho)
    (hq : ∃ q : ℚ, l₀ / l = (q : ℝ))
    {μ : ℕ → ℝ} (hμ_nonneg : ∀ j : ℕ, 0 ≤ μ j)
    (hμ_root : ∀ j : ℕ, truncatedFreq l l₀ (μ j) = 0)
    (hμ_inj : Function.Injective μ) :
    ∃ τ > 0, InnerProductSpace.IsMinimalFamily ℂ
      (fun j : ℕ ↦ (memLp_exp_freqEigenvalue τ E I rho (μ j)).toLp
        (fun t : ℝ ↦ Complex.exp (freqEigenvalue E I rho (μ j) * (t : ℂ)))) := by
  obtain ⟨τ, hτ, hmin⟩ :=
    isMinimalFamily_expFreqLp_truncatedFreq hl hE hI hrho hq hμ_nonneg hμ_root hμ_inj
  refine ⟨τ, hτ, ?_⟩
  convert hmin using 2 with j
  exact (expFreqLp_freqEigenvalue_eq τ E I rho (μ j)).symm

end Minimality

section Witnesses

private theorem truncatedFreq_midpoint_nat_mul_pi (j : ℕ) :
    truncatedFreq 2 1 ((j : ℝ) * Real.pi) = 0 := by
  rw [truncatedFreq_def]
  have h1 : Real.sin ((j : ℝ) * Real.pi * (2 - 1)) = 0 := by
    rw [show (2 - 1 : ℝ) = 1 by norm_num, mul_one, Real.sin_nat_mul_pi]
  have h2 : Real.sin ((j : ℝ) * Real.pi * 2) = 0 := by
    rw [show (j : ℝ) * Real.pi * 2 = ((2 * j : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  rw [h1, h2]
  ring

/-- Concrete non-vacuity and midpoint-case witness at `l = 2`, `l₀ = 1` (`l₀ = l / 2`, where the
source proof's denominator `|2 l₀ - l|` vanishes), `E = I = rho = 1`, and `μ j = j * π`:
the resulting exponential system is minimal in `L²(0, τ; ℂ)` for some `τ > 0`. -/
theorem exists_tau_isMinimalFamily_midpoint :
    ∃ τ > 0, InnerProductSpace.IsMinimalFamily ℂ
      (fun j : ℕ ↦ (memLp_exp_freqEigenvalue τ 1 1 1 ((j : ℝ) * Real.pi)).toLp
        (fun t : ℝ ↦ Complex.exp (freqEigenvalue 1 1 1 ((j : ℝ) * Real.pi) * (t : ℂ)))) := by
  refine isMinimalFamily_exp_truncatedFreq (l := 2) (l₀ := 1) (E := 1) (I := 1) (rho := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨1 / 2, by norm_num⟩
    (fun j ↦ by positivity) truncatedFreq_midpoint_nat_mul_pi ?_
  intro i j hij
  exact Nat.cast_injective ((mul_left_injective₀ Real.pi_ne_zero) hij)

/-- Negative sharpness witness for repeated roots: when `μ 0 = μ 1 = 0` (even though every `μ j ≥ 0`
is a root of `truncatedFreq 2 1`), the exponential system fails minimality in `L²(0, τ; ℂ)` for
every `τ : ℝ`. -/
theorem not_isMinimalFamily_exp_repeated_root (τ : ℝ) :
    let μ : ℕ → ℝ := fun j ↦ if j ≤ 1 then 0 else (j : ℝ) * Real.pi
    (∀ j : ℕ, 0 ≤ μ j) ∧ (∀ j : ℕ, truncatedFreq 2 1 (μ j) = 0) ∧
      ¬InnerProductSpace.IsMinimalFamily ℂ
        (fun j : ℕ ↦ expFreqLp τ (Real.sqrt (1 * 1 / 1) * (μ j) ^ 2)) := by
  intro μ
  refine ⟨fun j ↦ by dsimp only [μ]; split_ifs <;> positivity, fun j ↦ ?_, fun hm ↦ ?_⟩
  · dsimp only [μ]
    split_ifs
    · exact truncatedFreq_zero 2 1
    · exact truncatedFreq_midpoint_nat_mul_pi j
  · have hinj := hm.injective
    have heq :
        expFreqLp τ (Real.sqrt (1 * 1 / 1) * (μ 0) ^ 2) =
          expFreqLp τ (Real.sqrt (1 * 1 / 1) * (μ 1) ^ 2) := by
      simp [μ]
    exact absurd (hinj heq) (by norm_num)

/-- Negative sharpness witness for signed roots: at `l = 2, l₀ = 1`, `μ 0 = π` and `μ 1 = -π` are
distinct roots of `truncatedFreq 2 1` (`Function.Injective μ`), yet `(μ 0)^2 = (μ 1)^2` produces
equal exponentials, so the nonnegativity condition `0 ≤ μ j` cannot be omitted. -/
theorem not_isMinimalFamily_exp_signed_roots (τ : ℝ) :
    let μ : ℕ → ℝ := fun j ↦ if j = 0 then Real.pi else if j = 1 then -Real.pi else
      ((j : ℝ) * Real.pi)
    Function.Injective μ ∧ (∀ j : ℕ, truncatedFreq 2 1 (μ j) = 0) ∧
      ¬InnerProductSpace.IsMinimalFamily ℂ
        (fun j : ℕ ↦ (memLp_exp_freqEigenvalue τ 1 1 1 (μ j)).toLp
          (fun t : ℝ ↦ Complex.exp (freqEigenvalue 1 1 1 (μ j) * (t : ℂ)))) := by
  intro μ
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun hm ↦ ?_⟩
  · dsimp only [μ] at hij
    rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
    · rfl
    · rcases eq_or_ne j 1 with rfl | hj1
      · simp only [↓reduceIte, Nat.one_ne_zero] at hij
        linarith [Real.pi_pos]
      · simp only [↓reduceIte, hj0, hj1] at hij
        have hge : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
        nlinarith [Real.pi_pos]
    · rcases eq_or_ne i 1 with rfl | hi1
      · simp only [↓reduceIte, Nat.one_ne_zero] at hij
        linarith [Real.pi_pos]
      · simp only [hi0, hi1, ↓reduceIte] at hij
        have hge : (2 : ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
        nlinarith [Real.pi_pos]
    · rcases eq_or_ne i 1 with rfl | hi1 <;> rcases eq_or_ne j 1 with rfl | hj1
      · rfl
      · simp only [Nat.one_ne_zero, ↓reduceIte, hj0, hj1] at hij
        have hge : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
        nlinarith [Real.pi_pos]
      · simp only [hi0, hi1, ↓reduceIte, Nat.one_ne_zero] at hij
        have hge : (2 : ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
        nlinarith [Real.pi_pos]
      · simp only [hi0, hi1, ↓reduceIte, hj0, hj1] at hij
        exact Nat.cast_injective ((mul_left_injective₀ Real.pi_ne_zero) hij)
  · dsimp only [μ]
    split_ifs
    · rw [truncatedFreq_def]
      simp [show Real.pi * 2 = ((2 : ℕ) : ℝ) * Real.pi by ring]
    · rw [truncatedFreq_def]
      simp [show -(Real.pi * 2) = -(((2 : ℕ) : ℝ) * Real.pi) by ring]
    · exact truncatedFreq_midpoint_nat_mul_pi j
  · have hinj := hm.injective
    have heq :
        (memLp_exp_freqEigenvalue τ 1 1 1 (μ 0)).toLp
          (fun t : ℝ ↦ Complex.exp (freqEigenvalue 1 1 1 (μ 0) * (t : ℂ))) =
        (memLp_exp_freqEigenvalue τ 1 1 1 (μ 1)).toLp
          (fun t : ℝ ↦ Complex.exp (freqEigenvalue 1 1 1 (μ 1) * (t : ℂ))) := by
      refine MemLp.toLp_congr _ _ (ae_of_all _ fun t ↦ ?_)
      simp [μ, freqEigenvalue]
    exact absurd (hinj heq) (by norm_num)

end Witnesses

end Papers.arxiv_2105_08439
