/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Barnabé Monnot, Daniël
   Reijsbergen, Stratis Skoulakis, Georgios Piliouras, "Dynamical Analysis of the EIP-1559
   Ethereum Fee Market", arXiv:2102.10567 (v3), https://arxiv.org/abs/2102.10567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.LiYorkeChaos
public import Papers.arxiv_2102_10567.Model
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Instability and Li--Yorke Chaos in EIP-1559 Base Fee Dynamics

This module formalizes Section 3.3 of Leonardos et al. (`arXiv:2102.10567v3`), establishing:

1. Periodic orbits, Li--Yorke pairs, scrambled sets, and full Li--Yorke chaos (Definition 3.10) via
   `Dynamics.IsLiYorkeChaosOn` from `PaperLib.Dynamics.Interval.LiYorkeChaos`.
2. Theorem 3.11: the Li--Yorke (1975) "Period Three Implies Chaos" theorem for continuous
   self-maps of compact intervals $[L, U] \subseteq \mathbb{R}$.
3. Theorem 3.12 (`(PO)`):
   - the paper's explicit $\mathrm{Uniform}[\mu - 1/2, \mu + 1/2]$ construction for $0 < d < 1$
     with $\lambda = 1$, $\varepsilon = 0$ on the forward-invariant interval
     $[(1 - d)\mu, (1 + d)\mu]$;
   - the full theorem for *every* $d > 0$, $\lambda > 1/2$, and $\varepsilon \in \mathbb{R}$ via a
     piecewise-uniform continuous probability measure whose CDF is strictly increasing on its
     support, achieving an exact period-$3$ orbit inside a compact forward-invariant interval
     $[b_0, b_2] \subseteq (0, \infty)$ and hence full Li--Yorke chaos.
4. Example 3.13 (`d = 9/10`, `b_0 ∈ (0, 1)`) from the end of Section 3.3.
5. Formalized note witnesses (Definition 3.10 condition 2(b) typo, Theorem 3.12 `d > 1`
   and `δ ≤ 1/2` issues, and Example 3.13 `7/18` arithmetic / flat-CDF / `b_0 < 1` issues).

## Source correspondence

* `theoretical_analysis.tex`:
  - Definitions 3.8, 3.9, and 3.10 (Periodic Orbits and Points, Li--Yorke pair, Li--Yorke chaos)
  - Theorem 3.11 (Li--Yorke 1975)
  - Theorem 3.12, Eq. (8), `(PO)`, `(*)`, `(C1)`--`(C4)`
  - Example 3.13 (A Specific Instance with Period 3)

## Formalization notes

* Condition 2(b) of Definition 3.10 omits "periodic" before "point $y \in X$" (disproved at $y =
  x$).
* In the Theorem 3.12 uniform proof, `(C3)` requires $d < 1$ and $\delta \le 1/2$; for $d > 1$
  the orbit exits $[(1-d)\mu, (1+d)\mu]$ into negative values and diverges.
* In Example 3.13, the $b_1$ formula prints `7/18` instead of `11/18`, $F$ is flat on
  $[0.8 b_0, b_0]$, and $F(1) = 1$ implicitly requires $b_0 < 1$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_10567

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

section LiYorkeDefinitionsAndTheorem

/-- A finite list `pts : List ℝ` of length `k ≥ 1` forms a periodic orbit of period `k` under `g`
if `pts[i + 1] = g pts[i]` for `i + 1 < pts.length` and `g (pts.getLast _) = pts[0]`. -/
def IsPeriodicOrbitList (g : ℝ → ℝ) (pts : List ℝ) : Prop :=
  0 < pts.length ∧
    (∀ i (hi : i + 1 < pts.length), pts[i + 1] = g pts[i]) ∧
    ∀ hlen : 0 < pts.length, g (pts.getLast (List.ne_nil_of_length_pos hlen)) = pts[0]'hlen

/-- Definitional unfolding of `IsPeriodicOrbitList`. -/
theorem isPeriodicOrbitList_def (g : ℝ → ℝ) (pts : List ℝ) :
    IsPeriodicOrbitList g pts =
      (0 < pts.length ∧
        (∀ i (hi : i + 1 < pts.length), pts[i + 1] = g pts[i]) ∧
        ∀ hlen : 0 < pts.length,
          g (pts.getLast (List.ne_nil_of_length_pos hlen)) = pts[0]'hlen) := by
  rfl

/-- Characterization of `IsPeriodicOrbitList`. -/
@[simp, grind =]
theorem isPeriodicOrbitList_iff {g : ℝ → ℝ} {pts : List ℝ} :
    IsPeriodicOrbitList g pts ↔
      0 < pts.length ∧
        (∀ i (hi : i + 1 < pts.length), pts[i + 1] = g pts[i]) ∧
        ∀ hlen : 0 < pts.length,
          g (pts.getLast (List.ne_nil_of_length_pos hlen)) = pts[0]'hlen := by
  exact Iff.rfl

/-- If `pts` is a periodic orbit list of length `k`, then `pts[0]` is a `k`-periodic point of `g`.
-/
theorem isPeriodicPt_head_of_isPeriodicOrbitList {g : ℝ → ℝ} {pts : List ℝ}
    (h : IsPeriodicOrbitList g pts) :
    Function.IsPeriodicPt g pts.length (pts[0]'(isPeriodicOrbitList_iff.mp h).1) := by
  rw [isPeriodicOrbitList_iff] at h
  rcases h with ⟨hlen, hstep, hlast⟩
  have hwalk : ∀ m (hm : m < pts.length), g^[m] (pts[0]'hlen) = pts[m]'hm := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hm), (hstep m hm).symm]
  have hne : pts ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨m, hm_eq⟩ : ∃ m, pts.length = m + 1 := Nat.exists_eq_succ_of_ne_zero hlen.ne'
  have hwalk_m : g^[m] (pts[0]'hlen) = pts[m]'(by omega) := hwalk m (by omega)
  have hlast_eq : pts.getLast hne = pts[m]'(by omega) := by
    rw [List.getLast_eq_getElem]
    congr 1
    omega
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  have hpow : g^[pts.length] (pts[0]'hlen) = g (g^[m] (pts[0]'hlen)) := by
    conv_lhs => rw [hm_eq, Function.iterate_succ_apply']
  rw [hpow, hwalk_m, ← hlast_eq]
  exact hlast hlen

/-- A pair `(x, y)` in `[L, U]` is a Li--Yorke pair under `g` (`theoretical_analysis.tex`,
Definition (Li-Yorke pair)) realized via `Dynamics.IsMetricLiYorkePair`. -/
def IsLiYorkePair (g : ℝ → ℝ) (x y : ℝ) : Prop :=
  Dynamics.IsMetricLiYorkePair g x y

/-- Definitional unfolding of `IsLiYorkePair`. -/
theorem isLiYorkePair_def (g : ℝ → ℝ) (x y : ℝ) :
    IsLiYorkePair g x y = Dynamics.IsMetricLiYorkePair g x y := by
  rfl

/-- Characterization of `IsLiYorkePair`. -/
@[simp, grind =]
theorem isLiYorkePair_iff {g : ℝ → ℝ} {x y : ℝ} :
    IsLiYorkePair g x y ↔ Dynamics.IsMetricLiYorkePair g x y := by
  exact Iff.rfl

/-- Equivalence between `IsLiYorkePair` and the `Filter.liminf` / `Filter.limsup` condition
$\liminf_{t \to \infty} |g^t(x) - g^t(y)| = 0 < \limsup_{t \to \infty} |g^t(x) - g^t(y)|$ on a
forward-invariant compact interval `[L, U]`. -/
theorem isLiYorkePair_iff_liminf_limsup_of_mapsTo {g : ℝ → ℝ} {L U x y : ℝ}
    (hmaps : MapsTo g (Icc L U) (Icc L U)) (hx : x ∈ Icc L U) (hy : y ∈ Icc L U) :
    IsLiYorkePair g x y ↔
      liminf (fun n ↦ |g^[n] x - g^[n] y|) atTop = 0 ∧
        0 < limsup (fun n ↦ |g^[n] x - g^[n] y|) atTop := by
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ dist (g^[n] x) (g^[n] y)) :=
    Filter.isBoundedUnder_of ⟨U - L, fun n ↦ by
      have hxn := (hmaps.iterate n) hx
      have hyn := (hmaps.iterate n) hy
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hxn.1, hyn.2], by linarith [hxn.2, hyn.1]⟩⟩
  simpa only [isLiYorkePair_iff, Real.dist_eq] using
    Dynamics.isMetricLiYorkePair_iff_liminf_limsup hbdd

/-- Full Li--Yorke chaos on `[L, U]` (Definition 3.10) realized via `Dynamics.IsLiYorkeChaosOn`. -/
def IsLiYorkeChaoticOnIcc (g : ℝ → ℝ) (L U : ℝ) : Prop :=
  Dynamics.IsLiYorkeChaosOn g (Icc L U)

/-- Definitional unfolding of `IsLiYorkeChaoticOnIcc`. -/
theorem isLiYorkeChaoticOnIcc_def (g : ℝ → ℝ) (L U : ℝ) :
    IsLiYorkeChaoticOnIcc g L U = Dynamics.IsLiYorkeChaosOn g (Icc L U) := by
  rfl

/-- Characterization of `IsLiYorkeChaoticOnIcc`. -/
@[simp, grind =]
theorem isLiYorkeChaoticOnIcc_iff {g : ℝ → ℝ} {L U : ℝ} :
    IsLiYorkeChaoticOnIcc g L U ↔ Dynamics.IsLiYorkeChaosOn g (Icc L U) := by
  exact Iff.rfl

/-- Equivalence between `IsLiYorkeChaoticOnIcc g L U` and the explicit `Filter.liminf` /
`Filter.limsup` formulation of Definition 3.10 for a self-map `g : [L, U] → [L, U]`. -/
theorem isLiYorkeChaoticOnIcc_iff_liminf_limsup {g : ℝ → ℝ} {L U : ℝ}
    (hmaps : MapsTo g (Icc L U) (Icc L U)) :
    IsLiYorkeChaoticOnIcc g L U ↔
      (∀ k : ℕ, 1 ≤ k → ∃ z ∈ Icc L U, Function.minimalPeriod g z = k) ∧
        ∃ S ⊆ Icc L U, ¬ S.Countable ∧ (∀ x ∈ S, x ∉ Function.periodicPts g) ∧
          (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
            liminf (fun n ↦ |g^[n] x - g^[n] y|) atTop = 0 ∧
              0 < limsup (fun n ↦ |g^[n] x - g^[n] y|) atTop) ∧
          (∀ x ∈ S, ∀ p ∈ Icc L U, p ∈ Function.periodicPts g →
            0 < limsup (fun n ↦ |g^[n] x - g^[n] p|) atTop) := by
  have hbdd : ∀ x ∈ Icc L U, ∀ y ∈ Icc L U,
      atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ dist (g^[n] x) (g^[n] y)) :=
    fun x hx y hy ↦ Filter.isBoundedUnder_of ⟨U - L, fun n ↦ by
      have hxn := (hmaps.iterate n) hx
      have hyn := (hmaps.iterate n) hy
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hxn.1, hyn.2], by linarith [hxn.2, hyn.1]⟩⟩
  rw [isLiYorkeChaoticOnIcc_iff, Dynamics.isLiYorkeChaosOn_iff]
  refine and_congr_right fun _ ↦ exists_congr fun S ↦ and_congr_right fun hSU ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ?_ ?_
  · rw [Dynamics.isScrambledSet_iff]
    refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ forall_congr' fun _ ↦ ?_
    simpa only [Real.dist_eq] using Dynamics.isMetricLiYorkePair_iff_liminf_limsup
      (hbdd x (hSU hx) y (hSU hy))
  · refine forall₂_congr fun x hx ↦ forall₂_congr fun p hp ↦ forall_congr' fun _ ↦ ?_
    simpa only [Real.dist_eq] using Dynamics.frequently_le_dist_iff_lt_limsup
      (hbdd x (hSU hx) p hp)

/-- **Theorem 3.11 (Li--Yorke 1975)**: if `g` is continuous on `[L, U]` with
`g([L, U]) ⊆ [L, U]` and there exists `x₀ ∈ [L, U]` satisfying either
`g^[3] x₀ ≤ x₀ < g x₀ < g^[2] x₀` or `g^[2] x₀ < g x₀ < x₀ ≤ g^[3] x₀`, then `g` exhibits full
Li--Yorke chaos on `[L, U]`. -/
theorem li_yorke_period_three {g : ℝ → ℝ} {L U x₀ : ℝ}
    (hg : ContinuousOn g (Icc L U)) (hmaps : MapsTo g (Icc L U) (Icc L U))
    (hx₀ : x₀ ∈ Icc L U)
    (htriple : (g^[3] x₀ ≤ x₀ ∧ x₀ < g x₀ ∧ g x₀ < g^[2] x₀) ∨
      (g^[2] x₀ < g x₀ ∧ g x₀ < x₀ ∧ x₀ ≤ g^[3] x₀)) :
    IsLiYorkeChaoticOnIcc g L U := by
  rw [isLiYorkeChaoticOnIcc_iff]
  exact Dynamics.isLiYorkeChaosOn_of_liYorkeTriple hg hmaps hx₀ htriple

/-- If `g` is continuous on `[L, U]` with `g([L, U]) ⊆ [L, U]` and admits a point `x ∈ [L, U]` of
minimal period `3`, then `g` satisfies the Li--Yorke triple hypothesis and exhibits full Li--Yorke
chaos on `[L, U]` (`theoretical_analysis.tex:250`). -/
theorem li_yorke_of_minimalPeriod_three {g : ℝ → ℝ} {L U x : ℝ}
    (hg : ContinuousOn g (Icc L U)) (hmaps : MapsTo g (Icc L U) (Icc L U))
    (hx : x ∈ Icc L U) (hper : Function.minimalPeriod g x = 3) :
    IsLiYorkeChaoticOnIcc g L U := by
  have hpt : Function.IsPeriodicPt g 3 x := hper ▸ Function.isPeriodicPt_minimalPeriod g x
  have hfix : g (g (g x)) = x := hpt.eq
  have hne01 : x ≠ g x := fun h ↦ by
    have h1 : Function.IsPeriodicPt g 1 x := h.symm
    have hle := h1.minimalPeriod_le (by decide)
    omega
  have hne02 : x ≠ g^[2] x := fun h ↦ by
    have h2 : Function.IsPeriodicPt g 2 x := h.symm
    have hle := h2.minimalPeriod_le (by decide)
    omega
  have hne12 : g x ≠ g^[2] x := fun h ↦ by
    have hgg : g (g x) = g x := by change g^[2] x = g x; exact h.symm
    have hfix' : g (g (g x)) = x := hfix
    rw [hgg, hgg] at hfix'
    exact hne01 hfix'.symm
  have triple_of_min : ∀ z ∈ Icc L U, g^[3] z = z → z < g z → z < g^[2] z → g z ≠ g^[2] z →
      IsLiYorkeChaoticOnIcc g L U := fun z hz hzfix hz1 hz2 h12 ↦ by
    rcases lt_or_gt_of_ne h12 with hlt | hgt
    · exact li_yorke_period_three hg hmaps hz (Or.inl ⟨hzfix.le, hz1, hlt⟩)
    · have hz2' : g^[2] (g z) = z := by change g (g (g z)) = z; exact hzfix
      have hz3' : g^[3] (g z) = g z := by
        change g (g^[2] (g z)) = g z
        rw [hz2']
      have hz1' : g (g z) = g^[2] z := rfl
      refine li_yorke_period_three hg hmaps (hmaps hz) (Or.inr ⟨?_, ?_, ?_⟩)
      · rw [hz2', hz1']; exact hz2
      · rw [hz1']; exact hgt
      · rw [hz3']
  have h1_g1 : g (g x) = g^[2] x := rfl
  have h1_g2 : g^[2] (g x) = x := hfix
  have h1_g3 : g^[3] (g x) = g x := by
    change g (g^[2] (g x)) = g x
    rw [h1_g2]
  have h2_g1 : g (g^[2] x) = x := hfix
  have h2_g2 : g^[2] (g^[2] x) = g x := by
    change g (g (g^[2] x)) = g x
    rw [h2_g1]
  have h2_g3 : g^[3] (g^[2] x) = g^[2] x := by
    change g (g^[2] (g^[2] x)) = g^[2] x
    rw [h2_g2]
    rfl
  rcases lt_or_gt_of_ne hne01 with h01 | h10
  · rcases lt_or_gt_of_ne hne02 with h02 | h20
    · exact triple_of_min x hx hpt.eq h01 h02 hne12
    · exact triple_of_min (g^[2] x) ((hmaps.iterate 2) hx) h2_g3
        (by rw [h2_g1]; exact h20) (by rw [h2_g2]; exact h20.trans h01)
        (by rw [h2_g1, h2_g2]; exact hne01)
  · rcases lt_or_gt_of_ne hne12 with h12 | h21
    · exact triple_of_min (g x) (hmaps hx) h1_g3
        (by rw [h1_g1]; exact h12) (by rw [h1_g2]; exact h10)
        (by rw [h1_g1, h1_g2]; exact hne02.symm)
    · exact triple_of_min (g^[2] x) ((hmaps.iterate 2) hx) h2_g3
        (by rw [h2_g1]; exact h21.trans h10) (by rw [h2_g2]; exact h21)
        (by rw [h2_g1, h2_g2]; exact hne01)

end LiYorkeDefinitionsAndTheorem

section UniformMixtureHelpers

private noncomputable def uniformMixture {n : ℕ} (a b w : Fin n → ℝ) : Measure ℝ :=
  Measure.sum fun i : Fin n ↦ ENNReal.ofReal (w i) • TauCeti.Probability.uniformMeasure (a i) (b i)

private lemma isProbabilityMeasure_uniformMixture {n : ℕ} {a b w : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    IsProbabilityMeasure (uniformMixture a b w) := by
  refine ⟨?_⟩
  rw [uniformMixture, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hterm : ∀ i : Fin n,
      (ENNReal.ofReal (w i) • TauCeti.Probability.uniformMeasure (a i) (b i)) Set.univ =
        ENNReal.ofReal (w i) := fun i ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
    simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hsum, ENNReal.ofReal_one]

private lemma cdf_uniformMixture {n : ℕ} {a b w : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ℝ) :
    cdf (uniformMixture a b w) x =
      ∑ i : Fin n, w i * cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) x := by
  have : IsProbabilityMeasure (uniformMixture a b w) :=
    isProbabilityMeasure_uniformMixture hab hw hsum
  rw [cdf_eq_real, measureReal_def, uniformMixture,
    Measure.sum_apply _ measurableSet_Iic, tsum_fintype]
  have hterm : ∀ i : Fin n,
      (ENNReal.ofReal (w i) • TauCeti.Probability.uniformMeasure (a i) (b i)) (Iic x) =
        ENNReal.ofReal (w i * cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) x) := fun i ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
    rw [_root_.smul_apply, smul_eq_mul, ← ofReal_cdf, ENNReal.ofReal_mul (hw i)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw i) (cdf_nonneg _ x)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (cdf_nonneg _ x))]

private lemma cdf_uniformMixture_five {k₀ k₁ k₂ k₃ k₄ k₅ w₀ w₁ w₂ w₃ w₄ : ℝ}
    (hk01 : k₀ < k₁) (hk12 : k₁ < k₂) (hk23 : k₂ < k₃) (hk34 : k₃ < k₄) (hk45 : k₄ < k₅)
    (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw3 : 0 ≤ w₃) (hw4 : 0 ≤ w₄)
    (hsum : w₀ + w₁ + w₂ + w₃ + w₄ = 1) (x : ℝ) :
    cdf (uniformMixture ![k₀, k₁, k₂, k₃, k₄] ![k₁, k₂, k₃, k₄, k₅] ![w₀, w₁, w₂, w₃, w₄]) x =
      w₀ * cdf (TauCeti.Probability.uniformMeasure k₀ k₁) x +
        w₁ * cdf (TauCeti.Probability.uniformMeasure k₁ k₂) x +
        w₂ * cdf (TauCeti.Probability.uniformMeasure k₂ k₃) x +
        w₃ * cdf (TauCeti.Probability.uniformMeasure k₃ k₄) x +
        w₄ * cdf (TauCeti.Probability.uniformMeasure k₄ k₅) x := by
  let a : Fin 5 → ℝ := ![k₀, k₁, k₂, k₃, k₄]
  let b : Fin 5 → ℝ := ![k₁, k₂, k₃, k₄, k₅]
  let w : Fin 5 → ℝ := ![w₀, w₁, w₂, w₃, w₄]
  have hab : ∀ i : Fin 5, a i < b i := fun i ↦ by fin_cases i <;> assumption
  have hw : ∀ i : Fin 5, 0 ≤ w i := fun i ↦ by fin_cases i <;> assumption
  have ha0 : a 0 = k₀ := rfl
  have ha1 : a 1 = k₁ := rfl
  have ha2 : a 2 = k₂ := rfl
  have ha3 : a 3 = k₃ := rfl
  have ha4 : a 4 = k₄ := rfl
  have hb0 : b 0 = k₁ := rfl
  have hb1 : b 1 = k₂ := rfl
  have hb2 : b 2 = k₃ := rfl
  have hb3 : b 3 = k₄ := rfl
  have hb4 : b 4 = k₅ := rfl
  have hw_0 : w 0 = w₀ := rfl
  have hw_1 : w 1 = w₁ := rfl
  have hw_2 : w 2 = w₂ := rfl
  have hw_3 : w 3 = w₃ := rfl
  have hw_4 : w 4 = w₄ := rfl
  have hs : ∑ i : Fin 5, w i = 1 := by
    rw [Fin.sum_univ_five, hw_0, hw_1, hw_2, hw_3, hw_4]
    linarith
  change cdf (uniformMixture a b w) x = _
  rw [cdf_uniformMixture hab hw hs x, Fin.sum_univ_five, ha0, ha1, ha2, ha3, ha4,
    hb0, hb1, hb2, hb3, hb4, hw_0, hw_1, hw_2, hw_3, hw_4]

private lemma continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (cdf (TauCeti.Probability.uniformMeasure a b)) := by
  have heq : (cdf (TauCeti.Probability.uniformMeasure a b) : ℝ → ℝ) =
      fun x ↦ min 1 (max 0 ((x - a) / (b - a))) := by
    ext x
    rw [TauCeti.Probability.cdf_uniformMeasure hab x]
    have hpos : 0 < b - a := sub_pos.mpr hab
    split_ifs with h1 h2
    · have hle : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hpos.le
      rw [max_eq_left hle, min_eq_right zero_le_one]
    · have hge : 1 ≤ (x - a) / (b - a) := (one_le_div hpos).mpr (by linarith)
      rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
    · have hx0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hpos.le
      have hx1 : (x - a) / (b - a) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      rw [max_eq_right hx0, min_eq_right hx1]
  rw [heq]
  exact continuous_const.min
    (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun x ↦ ∑ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert has
    rw [heq]
    exact continuous_add.comp (hfa.prodMk hfs)

private lemma continuous_cdf_uniformMixture {n : ℕ} {a b w : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    Continuous (cdf (uniformMixture a b w)) := by
  have heq : (cdf (uniformMixture a b w) : ℝ → ℝ) =
      fun x ↦ ∑ i : Fin n, w i * cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) x := by
    ext x; exact cdf_uniformMixture hab hw hsum x
  rw [heq]
  exact continuous_finset_sum_real Finset.univ _ fun i _ ↦
    continuous_const.mul (continuous_cdf_uniformMeasure (hab i))

private lemma cdf_uniformMeasure_of_le {a b x : ℝ} (hab : a < b) (hxa : x ≤ a) :
    cdf (TauCeti.Probability.uniformMeasure a b) x = 0 := by
  rw [TauCeti.Probability.cdf_uniformMeasure hab x, ite_eq_left_iff.mpr fun h ↦ absurd hxa h]

private lemma cdf_uniformMeasure_of_ge {a b x : ℝ} (hab : a < b) (hbx : b ≤ x) :
    cdf (TauCeti.Probability.uniformMeasure a b) x = 1 := by
  rw [TauCeti.Probability.cdf_uniformMeasure hab x,
    ite_eq_right_iff.mpr fun h ↦ absurd (hab.trans_le hbx) (not_lt.mpr h),
    ite_eq_left_iff.mpr fun h ↦ absurd hbx h]

private lemma cdf_uniformMeasure_of_mem {a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    cdf (TauCeti.Probability.uniformMeasure a b) x = (x - a) / (b - a) := by
  rw [TauCeti.Probability.cdf_uniformMeasure hab x]
  rcases eq_or_lt_of_le hax with rfl | hax'
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_self, zero_div]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hax')]
    rcases eq_or_lt_of_le hxb with rfl | hxb'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, div_self (sub_pos.mpr hab).ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hxb')]

private lemma strictMonoOn_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    StrictMonoOn (cdf (TauCeti.Probability.uniformMeasure a b)) (Icc a b) := by
  rintro x ⟨hax, hxb⟩ y ⟨hay, hyb⟩ hxy
  rw [cdf_uniformMeasure_of_mem hab hax hxb, cdf_uniformMeasure_of_mem hab hay hyb]
  exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hab)

private lemma strictMonoOn_cdf_uniformMixture_five
    {k₀ k₁ k₂ k₃ k₄ k₅ : ℝ} {w : Fin 5 → ℝ}
    (hk01 : k₀ < k₁) (hk12 : k₁ < k₂) (hk23 : k₂ < k₃) (hk34 : k₃ < k₄) (hk45 : k₄ < k₅)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    let a : Fin 5 → ℝ := ![k₀, k₁, k₂, k₃, k₄]
    let b : Fin 5 → ℝ := ![k₁, k₂, k₃, k₄, k₅]
    StrictMonoOn (cdf (uniformMixture a b w)) (cdf (uniformMixture a b w) ⁻¹' Ioo 0 1) := by
  intro a b
  have hab : ∀ i : Fin 5, a i < b i := fun i ↦ by fin_cases i <;> assumption
  have hw0 : ∀ i : Fin 5, 0 ≤ w i := fun i ↦ (hw i).le
  have hcdf_k0 : cdf (uniformMixture a b w) k₀ = 0 := by
    rw [cdf_uniformMixture hab hw0 hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hle : k₀ ≤ a i := by
      fin_cases i
      · exact le_rfl
      · exact hk01.le
      · exact (hk01.trans hk12).le
      · exact ((hk01.trans hk12).trans hk23).le
      · exact (((hk01.trans hk12).trans hk23).trans hk34).le
    rw [cdf_uniformMeasure_of_le (hab i) hle, mul_zero]
  have hcdf_k5 : cdf (uniformMixture a b w) k₅ = 1 := by
    rw [cdf_uniformMixture hab hw0 hsum]
    have h1 : ∀ i : Fin 5, cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) k₅ = 1 := fun i ↦ by
      refine cdf_uniformMeasure_of_ge (hab i) ?_
      fin_cases i
      · exact (((hk12.trans hk23).trans hk34).trans hk45).le
      · exact ((hk23.trans hk34).trans hk45).le
      · exact (hk34.trans hk45).le
      · exact hk45.le
      · exact le_rfl
    simp_rw [h1, mul_one, hsum]
  have hsub : cdf (uniformMixture a b w) ⁻¹' Ioo 0 1 ⊆ Icc k₀ k₅ := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have hle := monotone_cdf (uniformMixture a b w) hlt.le
      rw [hcdf_k0] at hle
      linarith [hx.1]
    · by_contra! hlt
      have hle := monotone_cdf (uniformMixture a b w) hlt.le
      rw [hcdf_k5] at hle
      linarith [hx.2]
  have hstrict : StrictMonoOn (cdf (uniformMixture a b w)) (Icc k₀ k₅) := by
    rintro x ⟨hx0, hx5⟩ y ⟨hy0, hy5⟩ hxy
    rw [cdf_uniformMixture hab hw0 hsum, cdf_uniformMixture hab hw0 hsum]
    have hmono : ∀ i : Fin 5,
        w i * cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) x ≤
          w i * cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) y := fun i ↦
      mul_le_mul_of_nonneg_left (monotone_cdf _ hxy.le) (hw0 i)
    have hhit : ∃ i : Fin 5,
        w i * cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) x <
          w i * cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) y := by
      have hcov : x ∈ Ico k₀ k₅ := ⟨hx0, hxy.trans_le hy5⟩
      have hpart : ∃ i : Fin 5, x ∈ Ico (a i) (b i) := by
        by_cases hx1 : x < k₁
        · exact ⟨0, hx0, hx1⟩
        · by_cases hx2 : x < k₂
          · exact ⟨1, not_lt.mp hx1, hx2⟩
          · by_cases hx3 : x < k₃
            · exact ⟨2, not_lt.mp hx2, hx3⟩
            · by_cases hx4 : x < k₄
              · exact ⟨3, not_lt.mp hx3, hx4⟩
              · exact ⟨4, not_lt.mp hx4, hcov.2⟩
      obtain ⟨i, hxi_lo, hxi_hi⟩ := hpart
      refine ⟨i, mul_lt_mul_of_pos_left ?_ (hw i)⟩
      let y' := min y (b i)
      have hxy' : x < y' := lt_min hxy hxi_hi
      have hy'a : a i ≤ y' := hxi_lo.trans hxy'.le
      have hy'b : y' ≤ b i := min_le_right _ _
      calc cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) x
          < cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) y' :=
            strictMonoOn_cdf_uniformMeasure (hab i) ⟨hxi_lo, hxi_hi.le⟩ ⟨hy'a, hy'b⟩ hxy'
        _ ≤ cdf (TauCeti.Probability.uniformMeasure (a i) (b i)) y :=
            monotone_cdf _ (min_le_left _ _)
    obtain ⟨i, hi⟩ := hhit
    exact Finset.sum_lt_sum (fun j _ ↦ hmono j) ⟨i, Finset.mem_univ i, hi⟩
  exact hstrict.mono hsub

end UniformMixtureHelpers

section UniformChaosCase

/-- Forward invariance of `[(1 - d) μ, (1 + d) μ]` for `Uniform[μ - 1/2, μ + 1/2]` when
`0 < d < 1`, `μ > 1/2`, `λ = 1`, and `ε = 0`. -/
theorem mapsTo_uniform_band_of_lt_one {d mu : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hmu : 1 / 2 < mu) :
    MapsTo (nonAtomicMap (TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)) d 1 0)
      (Icc ((1 - d) * mu) ((1 + d) * mu)) (Icc ((1 - d) * mu) ((1 + d) * mu)) := by
  let μ := TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)
  have hab : mu - 1 / 2 < mu + 1 / 2 := by linarith
  have hcdf_mem : ∀ x, cdf μ x ∈ Icc (0 : ℝ) 1 := fun x ↦ ⟨cdf_nonneg μ x, cdf_le_one μ x⟩
  intro b hb
  rw [nonAtomicMap_one_zero]
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos (sub_pos.mpr hd1) (by linarith)) hb.1
  have hF0 : 0 ≤ cdf μ b := (hcdf_mem b).1
  have hF1 : cdf μ b ≤ 1 := (hcdf_mem b).2
  have hsub_pos : 0 ≤ 1 + d - 2 * d * cdf μ b := by nlinarith
  rcases le_or_gt b (mu - 1 / 2) with hlo | hgt_lo
  · have hF : cdf μ b = 0 := cdf_uniformMeasure_of_le hab hlo
    rw [hF]
    constructor
    · nlinarith [hb.1]
    · nlinarith
  · rcases le_or_gt (mu + 1 / 2) b with hhi | hlt_hi
    · have hF : cdf μ b = 1 := cdf_uniformMeasure_of_ge hab hhi
      rw [hF]
      constructor
      · nlinarith
      · nlinarith [hb.2]
    · have hF : cdf μ b = b - (mu - 1 / 2) := by
        rw [cdf_uniformMeasure_of_mem hab hgt_lo.le hlt_hi.le]
        ring
      rw [hF]
      rcases le_total b mu with hbm | hmb
      · constructor
        · have h1 : 1 ≤ 1 + d - 2 * d * (b - (mu - 1 / 2)) := by nlinarith
          nlinarith [hb.1, h1]
        · have h1 : 1 + d - 2 * d * (b - (mu - 1 / 2)) ≤ 1 + d := by nlinarith
          calc b * (1 + d - 2 * d * (b - (mu - 1 / 2)))
              ≤ b * (1 + d) := mul_le_mul_of_nonneg_left h1 hb0.le
            _ ≤ mu * (1 + d) := mul_le_mul_of_nonneg_right hbm (by linarith)
            _ = (1 + d) * mu := by ring
      · constructor
        · have h1 : 1 - d ≤ 1 + d - 2 * d * (b - (mu - 1 / 2)) := by nlinarith
          calc (1 - d) * mu = mu * (1 - d) := by ring
            _ ≤ b * (1 - d) := mul_le_mul_of_nonneg_right hmb (by linarith)
            _ ≤ b * (1 + d - 2 * d * (b - (mu - 1 / 2))) := mul_le_mul_of_nonneg_left h1 hb0.le
        · have h1 : 1 + d - 2 * d * (b - (mu - 1 / 2)) ≤ 1 := by nlinarith
          nlinarith [hb.2, h1, hb0]

/-- Paper's Uniform$[\mu - 1/2, \mu + 1/2]$ construction for Theorem 3.12 (`(PO)`,
`(*)` and `(C1)`--`(C4)`) when `0 < d < 1`, `λ = 1`, `ε = 0`, using `δ = min (1/4) (d / (2(1-d^2)))`
to ensure both `(C3)` and `μ - δ ∈ [μ - 1/2, μ + 1/2]`. -/
theorem chaos_uniform_of_lt_one {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ (mu b₀ : ℝ), 1 / 2 < mu ∧
      let μ := TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)
      let g := nonAtomicMap μ d 1 0
      b₀ ∈ Icc ((1 - d) * mu) ((1 + d) * mu) ∧
      (g^[3] b₀ ≤ b₀ ∧ b₀ < g b₀ ∧ g b₀ < g^[2] b₀) ∧
      IsLiYorkeChaoticOnIcc g ((1 - d) * mu) ((1 + d) * mu) := by
  let delta := min (1 / 4 : ℝ) (d / (2 * (1 - d ^ 2)))
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hdelta_pos : 0 < delta := lt_min (by norm_num) (div_pos hd0 (mul_pos (by norm_num) h1d2))
  have hdelta_le_quarter : delta ≤ 1 / 4 := min_le_left _ _
  have hdelta_le_half : delta ≤ 1 / 2 := hdelta_le_quarter.trans (by norm_num)
  have hdelta_le_C3 : delta ≤ d / (2 * (1 - d ^ 2)) := min_le_right _ _
  let mu := max ((1 + d - delta) / (2 * d))
    (max ((d * delta ^ 2 + delta + 1 / 2) / (delta * d)) (delta / d ^ 2)) + 1
  have hC1 : (1 + d - delta) / (2 * d) ≤ mu :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC2_pre : (d * delta ^ 2 + delta + 1 / 2) / (delta * d) ≤ mu :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hC_band : delta / d ^ 2 ≤ mu :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hpos_C2 : 0 < (d * delta ^ 2 + delta + 1 / 2) / (delta * d) := by positivity
  have hmu_gt1 : 1 < mu := by
    have hlt : 0 < max ((1 + d - delta) / (2 * d))
        (max ((d * delta ^ 2 + delta + 1 / 2) / (delta * d)) (delta / d ^ 2)) :=
      lt_max_of_lt_right (lt_max_of_lt_left hpos_C2)
    dsimp only [mu]
    exact lt_add_of_pos_left 1 hlt
  have hmu : 1 / 2 < mu := by linarith only [hmu_gt1]
  let b₀ : ℝ := (mu - delta) / (1 + d)
  let μ := TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)
  let g := nonAtomicMap μ d 1 0
  have hab : mu - 1 / 2 < mu + 1 / 2 := by linarith only
  have h1d_pos : 0 < 1 + d := by linarith only [hd0]
  have hb0_lo : (1 - d) * mu ≤ b₀ := by
    have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd0
    have hmul : delta ≤ mu * d ^ 2 := (div_le_iff₀ hd2_pos).mp hC_band
    have hnum : (1 - d) * mu * (1 + d) ≤ mu - delta := by nlinarith only [hmul]
    exact (le_div_iff₀ h1d_pos).mpr hnum
  have hb0_hi : b₀ ≤ (1 + d) * mu := by
    have h1 : mu - delta ≤ mu := sub_le_self mu hdelta_pos.le
    have h2 : mu ≤ (1 + d) * mu :=
      le_mul_of_one_le_left (by linarith only [hmu_gt1]) (by linarith only [hd0])
    have h3 : (mu - delta) / (1 + d) ≤ mu - delta :=
      div_le_self (by linarith only [hmu_gt1, hdelta_le_quarter]) (by linarith only [hd0])
    exact h3.trans (h1.trans h2)
  have hb0_pos : 0 < b₀ := lt_of_lt_of_le (mul_pos (sub_pos.mpr hd1) (by linarith only [hmu_gt1]))
    hb0_lo
  have hC1_mul : 1 + d - delta ≤ mu * (2 * d) := (div_le_iff₀ (by linarith only [hd0])).mp hC1
  have hb0_le_lo : b₀ ≤ mu - 1 / 2 := by
    refine (div_le_iff₀ h1d_pos).mpr ?_
    linarith only [hC1_mul, hdelta_pos]
  have hg1 : g b₀ = mu - delta := by
    rw [show g = nonAtomicMap μ d 1 0 from rfl, nonAtomicMap_one_zero,
      cdf_uniformMeasure_of_le hab hb0_le_lo]
    change (mu - delta) / (1 + d) * (1 + d - 2 * d * 0) = mu - delta
    field_simp [h1d_pos.ne']
    ring
  have hmem_mid : mu - 1 / 2 ≤ mu - delta ∧ mu - delta ≤ mu + 1 / 2 :=
    ⟨by linarith only [hdelta_le_half], by linarith only [hdelta_pos]⟩
  have hcdf_mid : cdf μ (mu - delta) = 1 / 2 - delta := by
    rw [cdf_uniformMeasure_of_mem hab hmem_mid.1 hmem_mid.2]
    ring
  have hg2 : g^[2] b₀ = (mu - delta) * (1 + 2 * d * delta) := by
    change g (g b₀) = (mu - delta) * (1 + 2 * d * delta)
    rw [hg1, show g = nonAtomicMap μ d 1 0 from rfl, nonAtomicMap_one_zero, hcdf_mid]
    ring
  have hC2_mul : d * delta ^ 2 + delta + 1 / 2 ≤ mu * (delta * d) :=
    (div_le_iff₀ (mul_pos hdelta_pos hd0)).mp hC2_pre
  have hg2_ge_hi : mu + 1 / 2 ≤ g^[2] b₀ := by
    rw [hg2]
    nlinarith only [hC2_mul, hdelta_pos]
  have hcdf_hi : cdf μ (g^[2] b₀) = 1 := cdf_uniformMeasure_of_ge hab hg2_ge_hi
  have hg3 : g^[3] b₀ = b₀ * (1 - d ^ 2) * (1 + 2 * d * delta) := by
    change g (g^[2] b₀) = b₀ * (1 - d ^ 2) * (1 + 2 * d * delta)
    rw [show g = nonAtomicMap μ d 1 0 from rfl, nonAtomicMap_one_zero, hcdf_hi, hg2]
    change (mu - delta) * (1 + 2 * d * delta) * (1 + d - 2 * d * 1) =
        ((mu - delta) / (1 + d)) * (1 - d ^ 2) * (1 + 2 * d * delta)
    field_simp [h1d_pos.ne']
    ring
  have hC3_mul : delta * (2 * (1 - d ^ 2)) ≤ d :=
    (le_div_iff₀ (mul_pos (by norm_num) h1d2)).mp hdelta_le_C3
  have hfac_le1 : (1 - d ^ 2) * (1 + 2 * d * delta) ≤ 1 := by
    nlinarith only [hC3_mul, hd0]
  have hg3_le : g^[3] b₀ ≤ b₀ := by
    rw [hg3, mul_assoc]
    exact mul_le_of_le_one_right hb0_pos.le hfac_le1
  have hb0_lt_g1 : b₀ < g b₀ := by
    rw [hg1]
    change (mu - delta) / (1 + d) < mu - delta
    have hnum_pos : 0 < mu - delta := by linarith only [hmu_gt1, hdelta_le_quarter]
    exact (div_lt_iff₀ h1d_pos).mpr (by nlinarith only [hnum_pos, hd0])
  have hg1_lt_g2 : g b₀ < g^[2] b₀ := by
    rw [hg1, hg2]
    have hnum_pos : 0 < mu - delta := by linarith only [hmu_gt1, hdelta_le_quarter]
    have hdd_pos : 0 < 2 * d * delta := by positivity
    nlinarith only [hnum_pos, hdd_pos]
  have hmaps := mapsTo_uniform_band_of_lt_one hd0 hd1 hmu
  have hcont_g : ContinuousOn g (Icc ((1 - d) * mu) ((1 + d) * mu)) :=
    (continuous_nonAtomicMap (continuous_cdf_uniformMeasure hab) d 1 0).continuousOn
  exact ⟨mu, b₀, hmu, ⟨hb0_lo, hb0_hi⟩, ⟨hg3_le, hb0_lt_g1, hg1_lt_g2⟩,
    li_yorke_period_three hcont_g hmaps ⟨hb0_lo, hb0_hi⟩
      (Or.inl ⟨hg3_le, hb0_lt_g1, hg1_lt_g2⟩)⟩

end UniformChaosCase

section GeneralChaosTheorem

private lemma affine_mul_ge_endpoints {t x₀ x₁ y₀ y₁ m : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : x₀ ≤ x₁) (hy : y₁ ≤ y₀)
    (hm0 : m ≤ x₀ * y₀) (hm1 : m ≤ x₁ * y₁) :
    m ≤ ((1 - t) * x₀ + t * x₁) * ((1 - t) * y₀ + t * y₁) := by
  have hid : ((1 - t) * x₀ + t * x₁) * ((1 - t) * y₀ + t * y₁) =
      ((1 - t) * (x₀ * y₀) + t * (x₁ * y₁)) + (1 - t) * t * (x₁ - x₀) * (y₀ - y₁) := by
    ring
  have hconv : m ≤ (1 - t) * (x₀ * y₀) + t * (x₁ * y₁) := by
    have h0 : (1 - t) * m ≤ (1 - t) * (x₀ * y₀) :=
      mul_le_mul_of_nonneg_left hm0 (sub_nonneg.mpr ht1)
    have h1 : t * m ≤ t * (x₁ * y₁) := mul_le_mul_of_nonneg_left hm1 ht0
    linarith only [h0, h1]
  have hextra : 0 ≤ (1 - t) * t * (x₁ - x₀) * (y₀ - y₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ht0) (sub_nonneg.mpr hx))
      (sub_nonneg.mpr hy)
  linarith only [hid, hconv, hextra]

private lemma chaos_of_rates {d lam eps r₀ r₁ r₂ rc b₀ c b₁ b₂ : ℝ}
    (hd : 0 < d) (hlam : 1 / 2 < lam) (hb0_pos : 0 < b₀)
    (hr0_pos : 0 < r₀) (hr0_le1 : r₀ ≤ 1)
    (hr1_pos : 0 < r₁) (hr1_lt_r0 : r₁ < r₀)
    (hrc_gt_r1 : r₁ < rc) (hrc_lt_r0 : rc < r₀)
    (hr2_neg : r₂ < 0) (hr2_gt_neg1 : -1 < r₂)
    (hp0_lt_1 : (1 + r₀) / (2 * lam) < 1)
    (hb0_lt_c : b₀ < c) (hc_lt_b1 : c < b₁) (hb1_lt_b2 : b₁ < b₂)
    (hb1_eq : b₁ = b₀ * (1 + d * r₀)) (hb2_eq : b₂ = b₁ * (1 + d * r₁))
    (hb0_eq : b₂ * (1 + d * r₂) = b₀)
    (hc_bound : c * (1 + d * r₀) ≤ b₂)
    (hrc_slope : d * b₁ * (rc - r₁) ≤ (b₁ - c) * (1 + d * r₁))
    (hdr2_cond : d * r₁ ^ 2 + r₂ ≤ 0) :
    ∃ (μ : Measure ℝ),
      IsProbabilityMeasure μ ∧
      Continuous (cdf μ) ∧
      StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) ∧
      MapsTo (nonAtomicMap μ d lam eps) (Icc b₀ b₂) (Icc b₀ b₂) ∧
      (let g := nonAtomicMap μ d lam eps
       g^[3] b₀ ≤ b₀ ∧ b₀ < g b₀ ∧ g b₀ < g^[2] b₀) ∧
      IsLiYorkeChaoticOnIcc (nonAtomicMap μ d lam eps) b₀ b₂ := by
  have hb1_pos : 0 < b₁ := hb0_pos.trans (hb0_lt_c.trans hc_lt_b1)
  have hb2_pos : 0 < b₂ := hb1_pos.trans hb1_lt_b2
  have hlam2 : 0 < 2 * lam := by linarith only [hlam]
  have hlam2_ne : 2 * lam ≠ 0 := hlam2.ne'
  let p₀ : ℝ := (1 + r₀) / (2 * lam)
  let pc : ℝ := (1 + rc) / (2 * lam)
  let p₁ : ℝ := (1 + r₁) / (2 * lam)
  let p₂ : ℝ := (1 + r₂) / (2 * lam)
  have hp2_pos : 0 < p₂ := div_pos (by linarith only [hr2_gt_neg1]) hlam2
  have hp2_lt_p1 : p₂ < p₁ := div_lt_div_of_pos_right (by linarith only [hr2_neg, hr1_pos]) hlam2
  have hp1_lt_pc : p₁ < pc := div_lt_div_of_pos_right (by linarith only [hrc_gt_r1]) hlam2
  have hpc_lt_p0 : pc < p₀ := div_lt_div_of_pos_right (by linarith only [hrc_lt_r0]) hlam2
  let k₀ : ℝ := b₀ + eps - 1
  let k₁ : ℝ := b₀ + eps
  let k₂ : ℝ := c + eps
  let k₃ : ℝ := b₁ + eps
  let k₄ : ℝ := b₂ + eps
  let k₅ : ℝ := b₂ + eps + 1
  have hk01 : k₀ < k₁ := by change b₀ + eps - 1 < b₀ + eps; linarith only
  have hk12 : k₁ < k₂ := by change b₀ + eps < c + eps; linarith only [hb0_lt_c]
  have hk23 : k₂ < k₃ := by change c + eps < b₁ + eps; linarith only [hc_lt_b1]
  have hk34 : k₃ < k₄ := by change b₁ + eps < b₂ + eps; linarith only [hb1_lt_b2]
  have hk45 : k₄ < k₅ := by change b₂ + eps < b₂ + eps + 1; linarith only
  let a : Fin 5 → ℝ := ![k₀, k₁, k₂, k₃, k₄]
  let b_end : Fin 5 → ℝ := ![k₁, k₂, k₃, k₄, k₅]
  let w : Fin 5 → ℝ := ![1 - p₀, p₀ - pc, pc - p₁, p₁ - p₂, p₂]
  have hab : ∀ i : Fin 5, a i < b_end i := fun i ↦ by
    fin_cases i <;> assumption
  have hw0 : 0 ≤ 1 - p₀ := by change 0 ≤ 1 - (1 + r₀) / (2 * lam); linarith only [hp0_lt_1]
  have hw1 : 0 ≤ p₀ - pc := sub_nonneg.mpr hpc_lt_p0.le
  have hw2 : 0 ≤ pc - p₁ := sub_nonneg.mpr hp1_lt_pc.le
  have hw3 : 0 ≤ p₁ - p₂ := sub_nonneg.mpr hp2_lt_p1.le
  have hw4 : 0 ≤ p₂ := hp2_pos.le
  have hsum5 : (1 - p₀) + (p₀ - pc) + (pc - p₁) + (p₁ - p₂) + p₂ = 1 := by ring
  have hw_pos : ∀ i : Fin 5, 0 < w i := fun i ↦ by
    fin_cases i
    · change 0 < 1 - (1 + r₀) / (2 * lam); linarith only [hp0_lt_1]
    · exact sub_pos.mpr hpc_lt_p0
    · exact sub_pos.mpr hp1_lt_pc
    · exact sub_pos.mpr hp2_lt_p1
    · exact hp2_pos
  have hw_nonneg : ∀ i : Fin 5, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hsum : ∑ i : Fin 5, w i = 1 := by
    rw [Fin.sum_univ_five]
    change (1 - p₀) + (p₀ - pc) + (pc - p₁) + (p₁ - p₂) + p₂ = 1
    ring
  let μ : Measure ℝ := uniformMixture a b_end w
  let g : ℝ → ℝ := nonAtomicMap μ d lam eps
  have hcdf_eq : ∀ x, cdf μ x =
      (1 - p₀) * cdf (TauCeti.Probability.uniformMeasure k₀ k₁) x +
        (p₀ - pc) * cdf (TauCeti.Probability.uniformMeasure k₁ k₂) x +
        (pc - p₁) * cdf (TauCeti.Probability.uniformMeasure k₂ k₃) x +
        (p₁ - p₂) * cdf (TauCeti.Probability.uniformMeasure k₃ k₄) x +
        p₂ * cdf (TauCeti.Probability.uniformMeasure k₄ k₅) x := fun x ↦
    cdf_uniformMixture_five hk01 hk12 hk23 hk34 hk45 hw0 hw1 hw2 hw3 hw4 hsum5 x
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMixture hab hw_nonneg hsum
  have hcont_cdf : Continuous (cdf μ) := continuous_cdf_uniformMixture hab hw_nonneg hsum
  have hstrict_cdf : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) :=
    strictMonoOn_cdf_uniformMixture_five hk01 hk12 hk23 hk34 hk45 hw_pos hsum
  have hcdf_b0 : cdf μ (b₀ + eps) = 1 - p₀ := by
    rw [hcdf_eq]
    have hx1 : b₀ + eps = k₁ := rfl
    rw [cdf_uniformMeasure_of_ge hk01 hx1.ge,
      cdf_uniformMeasure_of_le hk12 hx1.le,
      cdf_uniformMeasure_of_le hk23 (hx1 ▸ hk12.le),
      cdf_uniformMeasure_of_le hk34 (hx1 ▸ (hk12.trans hk23).le),
      cdf_uniformMeasure_of_le hk45 (hx1 ▸ ((hk12.trans hk23).trans hk34).le)]
    ring
  have hcdf_c : cdf μ (c + eps) = 1 - pc := by
    rw [hcdf_eq]
    have hx2 : c + eps = k₂ := rfl
    rw [cdf_uniformMeasure_of_ge hk01 (hx2 ▸ hk12.le),
      cdf_uniformMeasure_of_ge hk12 hx2.ge,
      cdf_uniformMeasure_of_le hk23 hx2.le,
      cdf_uniformMeasure_of_le hk34 (hx2 ▸ hk23.le),
      cdf_uniformMeasure_of_le hk45 (hx2 ▸ (hk23.trans hk34).le)]
    ring
  have hcdf_b1 : cdf μ (b₁ + eps) = 1 - p₁ := by
    rw [hcdf_eq]
    have hx3 : b₁ + eps = k₃ := rfl
    rw [cdf_uniformMeasure_of_ge hk01 (hx3 ▸ (hk12.trans hk23).le),
      cdf_uniformMeasure_of_ge hk12 (hx3 ▸ hk23.le),
      cdf_uniformMeasure_of_ge hk23 hx3.ge,
      cdf_uniformMeasure_of_le hk34 hx3.le,
      cdf_uniformMeasure_of_le hk45 (hx3 ▸ hk34.le)]
    ring
  have hcdf_b2 : cdf μ (b₂ + eps) = 1 - p₂ := by
    rw [hcdf_eq]
    have hx4 : b₂ + eps = k₄ := rfl
    rw [cdf_uniformMeasure_of_ge hk01 (hx4 ▸ ((hk12.trans hk23).trans hk34).le),
      cdf_uniformMeasure_of_ge hk12 (hx4 ▸ (hk23.trans hk34).le),
      cdf_uniformMeasure_of_ge hk23 (hx4 ▸ hk34.le),
      cdf_uniformMeasure_of_ge hk34 hx4.ge,
      cdf_uniformMeasure_of_le hk45 hx4.le]
    ring
  have hrate : ∀ x r, survivalFun μ (x + eps) = (1 + r) / (2 * lam) → r ≤ 1 →
      g x = x * (1 + d * r) := fun x r hsurv hr1 ↦ by
    rw [show g = nonAtomicMap μ d lam eps from rfl, nonAtomicMap_eq_mul, hsurv]
    have h2lam : 2 * lam * ((1 + r) / (2 * lam)) - 1 = r := by
      field_simp [hlam2_ne]
      ring
    rw [h2lam, min_eq_right hr1]
  have hsurv_b0 : survivalFun μ (b₀ + eps) = (1 + r₀) / (2 * lam) := by
    rw [survivalFun_apply, hcdf_b0]; change 1 - (1 - (1 + r₀) / (2 * lam)) = _; ring
  have hsurv_c : survivalFun μ (c + eps) = (1 + rc) / (2 * lam) := by
    rw [survivalFun_apply, hcdf_c]; change 1 - (1 - (1 + rc) / (2 * lam)) = _; ring
  have hsurv_b1 : survivalFun μ (b₁ + eps) = (1 + r₁) / (2 * lam) := by
    rw [survivalFun_apply, hcdf_b1]; change 1 - (1 - (1 + r₁) / (2 * lam)) = _; ring
  have hsurv_b2 : survivalFun μ (b₂ + eps) = (1 + r₂) / (2 * lam) := by
    rw [survivalFun_apply, hcdf_b2]; change 1 - (1 - (1 + r₂) / (2 * lam)) = _; ring
  have hg_b0 : g b₀ = b₁ := by
    rw [hrate b₀ r₀ hsurv_b0 hr0_le1, hb1_eq]
  have hg_b1 : g b₁ = b₂ := by
    rw [hrate b₁ r₁ hsurv_b1 (hr1_lt_r0.le.trans hr0_le1), hb2_eq]
  have hg_b2 : g b₂ = b₀ := by
    rw [hrate b₂ r₂ hsurv_b2 (by linarith only [hr2_neg]), hb0_eq]
  have hsurv_seg : ∀ x u v ru rv, u < v →
      survivalFun μ (u + eps) = (1 + ru) / (2 * lam) →
      survivalFun μ (v + eps) = (1 + rv) / (2 * lam) →
      (∀ y ∈ Icc u v, cdf μ (y + eps) =
        (1 - (y - u) / (v - u)) * cdf μ (u + eps) +
          ((y - u) / (v - u)) * cdf μ (v + eps)) →
      ru ≤ 1 → rv ≤ 1 → u ≤ x → x ≤ v →
      ∃ t ∈ Icc (0 : ℝ) 1,
        x = (1 - t) * u + t * v ∧
        g x = x * (1 + d * ((1 - t) * ru + t * rv)) := by
    intro x u v ru rv huv hsu hsv haff hru1 hrv1 hux hxv
    let t := (x - u) / (v - u)
    have huv_pos : 0 < v - u := sub_pos.mpr huv
    have huv_ne : v - u ≠ 0 := huv_pos.ne'
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hux) huv_pos.le
    have ht1 : t ≤ 1 := (div_le_one huv_pos).mpr (sub_le_sub_right hxv u)
    have hx_eq : x = (1 - t) * u + t * v := by
      dsimp only [t]
      field_simp [huv_ne]
      ring
    have hsurv_x : survivalFun μ (x + eps) = (1 + ((1 - t) * ru + t * rv)) / (2 * lam) := by
      rw [survivalFun_apply, haff x ⟨hux, hxv⟩]
      have hcu : cdf μ (u + eps) = 1 - (1 + ru) / (2 * lam) := by
        rw [← hsu, survivalFun_apply]; ring
      have hcv : cdf μ (v + eps) = 1 - (1 + rv) / (2 * lam) := by
        rw [← hsv, survivalFun_apply]; ring
      rw [hcu, hcv]
      change 1 - ((1 - t) * (1 - (1 + ru) / (2 * lam)) + t * (1 - (1 + rv) / (2 * lam))) = _
      ring
    have hr_le : (1 - t) * ru + t * rv ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hru1 (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left hrv1 ht0
      linarith only [h1, h2]
    exact ⟨t, ⟨ht0, ht1⟩, hx_eq, hrate x ((1 - t) * ru + t * rv) hsurv_x hr_le⟩
  have hmaps : MapsTo g (Icc b₀ b₂) (Icc b₀ b₂) := by
    intro x ⟨hx_lo, hx_hi⟩
    rcases le_or_gt x c with hxc | hcx
    · have haff : ∀ y ∈ Icc b₀ c, cdf μ (y + eps) =
          (1 - (y - b₀) / (c - b₀)) * cdf μ (b₀ + eps) +
            ((y - b₀) / (c - b₀)) * cdf μ (c + eps) := fun y ⟨hy0, hyc⟩ ↦ by
        have hy1 : k₁ ≤ y + eps := by change b₀ + eps ≤ y + eps; linarith only [hy0]
        have hy2 : y + eps ≤ k₂ := by change y + eps ≤ c + eps; linarith only [hyc]
        rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 hy1,
          cdf_uniformMeasure_of_mem hk12 hy1 hy2,
          cdf_uniformMeasure_of_le hk23 hy2,
          cdf_uniformMeasure_of_le hk34 (hy2.trans hk23.le),
          cdf_uniformMeasure_of_le hk45 ((hy2.trans hk23.le).trans hk34.le),
          hcdf_b0, hcdf_c]
        have hs : (y + eps - k₁) / (k₂ - k₁) = (y - b₀) / (c - b₀) := by
          change (y + eps - (b₀ + eps)) / (c + eps - (b₀ + eps)) = _; ring
        rw [hs]; ring
      obtain ⟨t, ⟨ht0, ht1⟩, _, hgx⟩ := hsurv_seg x b₀ c r₀ rc hb0_lt_c hsurv_b0 hsurv_c
        haff hr0_le1 (hrc_lt_r0.le.trans hr0_le1) hx_lo hxc
      rw [hgx]
      have hr_ge : 0 ≤ (1 - t) * r₀ + t * rc :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hr0_pos.le)
          (mul_nonneg ht0 (hr1_pos.le.trans hrc_gt_r1.le))
      have hr_le : (1 - t) * r₀ + t * rc ≤ r₀ := by
        have h1 := mul_le_mul_of_nonneg_left hrc_lt_r0.le ht0
        nlinarith only [h1]
      constructor
      · have hfac : 1 ≤ 1 + d * ((1 - t) * r₀ + t * rc) := by nlinarith only [hd, hr_ge]
        nlinarith only [hb0_pos, hx_lo, hfac]
      · have hfac : 1 + d * ((1 - t) * r₀ + t * rc) ≤ 1 + d * r₀ := by
          nlinarith only [hd, hr_le]
        have hx0 : 0 ≤ x := hb0_pos.le.trans hx_lo
        have hpos_fac : 0 ≤ 1 + d * ((1 - t) * r₀ + t * rc) :=
          add_nonneg zero_le_one (mul_nonneg hd.le hr_ge)
        exact (mul_le_mul hxc hfac hpos_fac (hb0_pos.trans hb0_lt_c).le).trans hc_bound
    · rcases le_or_gt x b₁ with hxb1 | hb1x
      · have haff : ∀ y ∈ Icc c b₁, cdf μ (y + eps) =
            (1 - (y - c) / (b₁ - c)) * cdf μ (c + eps) +
              ((y - c) / (b₁ - c)) * cdf μ (b₁ + eps) := fun y ⟨hyc, hy1⟩ ↦ by
          have hy2 : k₂ ≤ y + eps := by change c + eps ≤ y + eps; linarith only [hyc]
          have hy3 : y + eps ≤ k₃ := by change y + eps ≤ b₁ + eps; linarith only [hy1]
          rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 (hk12.le.trans hy2),
            cdf_uniformMeasure_of_ge hk12 hy2,
            cdf_uniformMeasure_of_mem hk23 hy2 hy3,
            cdf_uniformMeasure_of_le hk34 hy3,
            cdf_uniformMeasure_of_le hk45 (hy3.trans hk34.le),
            hcdf_c, hcdf_b1]
          have hs : (y + eps - k₂) / (k₃ - k₂) = (y - c) / (b₁ - c) := by
            change (y + eps - (c + eps)) / (b₁ + eps - (c + eps)) = _; ring
          rw [hs]; ring
        obtain ⟨t, ⟨ht0, ht1⟩, hx_eq, hgx⟩ := hsurv_seg x c b₁ rc r₁ hc_lt_b1 hsurv_c hsurv_b1
          haff (hrc_lt_r0.le.trans hr0_le1) (hr1_lt_r0.le.trans hr0_le1) hcx.le hxb1
        rw [hgx]
        have hr_ge : 0 ≤ (1 - t) * rc + t * r₁ :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hr1_pos.le.trans hrc_gt_r1.le))
            (mul_nonneg ht0 hr1_pos.le)
        constructor
        · have hfac : 1 ≤ 1 + d * ((1 - t) * rc + t * r₁) := by nlinarith only [hd, hr_ge]
          nlinarith only [hb0_pos, hb0_lt_c, hcx, hfac]
        · let u := 1 - t
          have hu0 : 0 ≤ u := sub_nonneg.mpr ht1
          have hxu : x = b₁ - u * (b₁ - c) := by rw [hx_eq]; dsimp only [u]; ring
          have hru : (1 - t) * rc + t * r₁ = r₁ + u * (rc - r₁) := by dsimp only [u]; ring
          rw [hxu, hru]
          have hdiff : (b₁ - u * (b₁ - c)) * (1 + d * (r₁ + u * (rc - r₁))) - b₁ * (1 + d * r₁) =
              u * (d * b₁ * (rc - r₁) - (b₁ - c) * (1 + d * r₁) -
                d * u * (b₁ - c) * (rc - r₁)) := by
            ring
          have hinner : d * b₁ * (rc - r₁) - (b₁ - c) * (1 + d * r₁) -
              d * u * (b₁ - c) * (rc - r₁) ≤ 0 := by
            have hterm : 0 ≤ d * u * (b₁ - c) * (rc - r₁) :=
              mul_nonneg (mul_nonneg (mul_nonneg hd.le hu0) (sub_nonneg.mpr hc_lt_b1.le))
                (sub_nonneg.mpr hrc_gt_r1.le)
            linarith only [hrc_slope, hterm]
          have hneg : u * (d * b₁ * (rc - r₁) - (b₁ - c) * (1 + d * r₁) -
              d * u * (b₁ - c) * (rc - r₁)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hu0 hinner
          linarith only [hdiff, hneg, hb2_eq, hb1_lt_b2]
      · have haff : ∀ y ∈ Icc b₁ b₂, cdf μ (y + eps) =
            (1 - (y - b₁) / (b₂ - b₁)) * cdf μ (b₁ + eps) +
              ((y - b₁) / (b₂ - b₁)) * cdf μ (b₂ + eps) := fun y ⟨hy1, hy2⟩ ↦ by
          have hy3 : k₃ ≤ y + eps := by change b₁ + eps ≤ y + eps; linarith only [hy1]
          have hy4 : y + eps ≤ k₄ := by change y + eps ≤ b₂ + eps; linarith only [hy2]
          rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 ((hk12.trans hk23).le.trans hy3),
            cdf_uniformMeasure_of_ge hk12 (hk23.le.trans hy3),
            cdf_uniformMeasure_of_ge hk23 hy3,
            cdf_uniformMeasure_of_mem hk34 hy3 hy4,
            cdf_uniformMeasure_of_le hk45 hy4,
            hcdf_b1, hcdf_b2]
          have hs : (y + eps - k₃) / (k₄ - k₃) = (y - b₁) / (b₂ - b₁) := by
            change (y + eps - (b₁ + eps)) / (b₂ + eps - (b₁ + eps)) = _; ring
          rw [hs]; ring
        obtain ⟨t, ⟨ht0, ht1⟩, hx_eq, hgx⟩ := hsurv_seg x b₁ b₂ r₁ r₂ hb1_lt_b2 hsurv_b1 hsurv_b2
          haff (hr1_lt_r0.le.trans hr0_le1) (by linarith only [hr2_neg]) hb1x.le hx_hi
        rw [hgx]
        constructor
        · have hy1 : 1 + d * r₂ ≤ 1 + d * r₁ := by nlinarith only [hd, hr2_neg, hr1_pos]
          have hm2 : b₀ ≤ b₂ * (1 + d * r₂) := hb0_eq.ge
          have hm1 : b₀ ≤ b₁ * (1 + d * r₁) :=
            hb2_eq ▸ (hb0_lt_c.trans hc_lt_b1).le.trans hb1_lt_b2.le
          have hcomb := affine_mul_ge_endpoints ht0 ht1 hb1_lt_b2.le hy1 hm1 hm2
          have hlin : (1 - t) * (1 + d * r₁) + t * (1 + d * r₂) =
              1 + d * ((1 - t) * r₁ + t * r₂) := by ring
          rwa [← hx_eq, hlin] at hcomb
        · have hdiff : ((1 - t) * b₁ + t * b₂) * (1 + d * ((1 - t) * r₁ + t * r₂)) - b₂ =
              t * (d * b₁ * (d * r₁ ^ 2 + r₂) - t * d * (b₂ - b₁) * (r₁ - r₂)) := by
            rw [hb2_eq]; ring
          have hneg : t * (d * b₁ * (d * r₁ ^ 2 + r₂) - t * d * (b₂ - b₁) * (r₁ - r₂)) ≤ 0 := by
            refine mul_nonpos_of_nonneg_of_nonpos ht0 ?_
            have hterm1 : d * b₁ * (d * r₁ ^ 2 + r₂) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hdr2_cond
            have hterm2 : 0 ≤ t * d * (b₂ - b₁) * (r₁ - r₂) :=
              mul_nonneg (mul_nonneg (mul_nonneg ht0 hd.le) (sub_pos.mpr hb1_lt_b2).le)
                (by linarith only [hr1_pos, hr2_neg])
            linarith only [hterm1, hterm2]
          rw [← hx_eq] at hdiff
          linarith only [hdiff, hneg]
  have hPO : g^[3] b₀ ≤ b₀ ∧ b₀ < g b₀ ∧ g b₀ < g^[2] b₀ := by
    have h2 : g^[2] b₀ = b₂ := by change g (g b₀) = b₂; rw [hg_b0, hg_b1]
    have h3 : g^[3] b₀ = b₀ := by change g (g^[2] b₀) = b₀; rw [h2, hg_b2]
    exact ⟨h3.le, hg_b0 ▸ hb0_lt_c.trans hc_lt_b1, hg_b0 ▸ h2 ▸ hb1_lt_b2⟩
  have hcont_g : ContinuousOn g (Icc b₀ b₂) :=
    (continuous_nonAtomicMap hcont_cdf d lam eps).continuousOn
  exact ⟨μ, hprob, hcont_cdf, hstrict_cdf, hmaps, hPO,
    li_yorke_period_three hcont_g hmaps ⟨le_rfl, (hb0_lt_c.trans hc_lt_b1).le.trans hb1_lt_b2.le⟩
      (Or.inl hPO)⟩

/-- **Theorem 3.12 (full generality)**: for **every** step size `d > 0`, arrival rate
`lam > 1 / 2`, and miner threshold `eps : ℝ`, there exists a continuous probability measure `μ`
whose CDF is strictly increasing on its support, together with a positive base fee `b₀ > 0` and a
compact forward-invariant interval `[L, U] ⊆ (0, ∞)` containing `b₀`, such that:
1. `(PO)` holds with exact period-3 orbit `g^[3] b₀ = b₀ < g b₀ < g^[2] b₀`, and
2. `g = nonAtomicMap μ d lam eps` exhibits full Li--Yorke chaos on `[L, U]`. -/
theorem chaos_of_pos {d lam eps : ℝ} (hd : 0 < d) (hlam : 1 / 2 < lam) :
    ∃ (μ : Measure ℝ) (b₀ L U : ℝ),
      IsProbabilityMeasure μ ∧
      Continuous (cdf μ) ∧
      StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) ∧
      0 < L ∧ L ≤ b₀ ∧ b₀ ≤ U ∧
      MapsTo (nonAtomicMap μ d lam eps) (Icc L U) (Icc L U) ∧
      (let g := nonAtomicMap μ d lam eps
       g^[3] b₀ ≤ b₀ ∧ b₀ < g b₀ ∧ g b₀ < g^[2] b₀) ∧
      IsLiYorkeChaoticOnIcc (nonAtomicMap μ d lam eps) L U := by
  let r₀ : ℝ := min (1 / 4) ((2 * lam - 1) / 3)
  have hr0_pos : 0 < r₀ := lt_min (by norm_num) (div_pos (by linarith only [hlam]) (by norm_num))
  have hr0_le : r₀ ≤ 1 / 4 := min_le_left _ _
  have hr0_lam : r₀ ≤ (2 * lam - 1) / 3 := min_le_right _ _
  let r₁ : ℝ := min (r₀ / 4) (1 / (4 * max 1 d * (1 + d * r₀)))
  have hmax1d : 1 ≤ max 1 d := le_max_left _ _
  have hd_le_max : d ≤ max 1 d := le_max_right _ _
  have hr1_pos : 0 < r₁ :=
    lt_min (div_pos hr0_pos (by norm_num)) (div_pos one_pos (by positivity))
  have hr1_le_r0 : r₁ ≤ r₀ / 4 := min_le_left _ _
  have hr1_le_inv : r₁ ≤ 1 / (4 * max 1 d * (1 + d * r₀)) := min_le_right _ _
  have hr1_lt_r0 : r₁ < r₀ := hr1_le_r0.trans_lt (by linarith only [hr0_pos])
  let b₀ : ℝ := max 1 (1 - eps)
  have hb0_pos : 0 < b₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let b₁ : ℝ := b₀ * (1 + d * r₀)
  let b₂ : ℝ := b₁ * (1 + d * r₁)
  have hb0_lt_b1 : b₀ < b₁ := by
    change b₀ < b₀ * (1 + d * r₀)
    have hdr0 : 0 < d * r₀ := mul_pos hd hr0_pos
    nlinarith only [hb0_pos, hdr0]
  have hb1_pos : 0 < b₁ := hb0_pos.trans hb0_lt_b1
  have hb1_lt_b2 : b₁ < b₂ := by
    change b₁ < b₁ * (1 + d * r₁)
    have hdr1 : 0 < d * r₁ := mul_pos hd hr1_pos
    nlinarith only [hb1_pos, hdr1]
  have hb2_pos : 0 < b₂ := hb1_pos.trans hb1_lt_b2
  let c : ℝ := b₀ * (1 + d * r₁ / 2)
  have hb0_lt_c : b₀ < c := by
    change b₀ < b₀ * (1 + d * r₁ / 2)
    have hdr1 : 0 < d * r₁ / 2 := div_pos (mul_pos hd hr1_pos) (by norm_num)
    nlinarith only [hb0_pos, hdr1]
  have hc_lt_b1 : c < b₁ := by
    change b₀ * (1 + d * r₁ / 2) < b₀ * (1 + d * r₀)
    have hdiff : d * r₁ / 2 < d * r₀ := by nlinarith only [hd, hr1_pos, hr1_lt_r0]
    exact mul_lt_mul_of_pos_left (by linarith only [hdiff]) hb0_pos
  let rc : ℝ := r₁ + min ((r₀ - r₁) / 2) ((b₁ - c) * (1 + d * r₁) / (2 * d * b₁))
  have hrc_gt_r1 : r₁ < rc := by
    have h1 : 0 < (r₀ - r₁) / 2 := by linarith only [hr1_lt_r0]
    have h2 : 0 < (b₁ - c) * (1 + d * r₁) / (2 * d * b₁) :=
      div_pos (mul_pos (sub_pos.mpr hc_lt_b1) (by positivity)) (by positivity)
    change r₁ < r₁ + min ((r₀ - r₁) / 2) ((b₁ - c) * (1 + d * r₁) / (2 * d * b₁))
    linarith only [lt_min h1 h2]
  have hrc_lt_r0 : rc < r₀ := by
    change r₁ + min ((r₀ - r₁) / 2) ((b₁ - c) * (1 + d * r₁) / (2 * d * b₁)) < r₀
    linarith only [min_le_left ((r₀ - r₁) / 2) ((b₁ - c) * (1 + d * r₁) / (2 * d * b₁)),
      hr1_lt_r0]
  have hrc_slope : d * b₁ * (rc - r₁) ≤ (b₁ - c) * (1 + d * r₁) := by
    have hle : rc - r₁ ≤ (b₁ - c) * (1 + d * r₁) / (2 * d * b₁) := by
      change r₁ + min ((r₀ - r₁) / 2) ((b₁ - c) * (1 + d * r₁) / (2 * d * b₁)) - r₁ ≤ _
      linarith only [min_le_right ((r₀ - r₁) / 2) ((b₁ - c) * (1 + d * r₁) / (2 * d * b₁))]
    have h2db1 : 0 < 2 * d * b₁ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle h2db1.le
    have hs : 2 * d * b₁ * ((b₁ - c) * (1 + d * r₁) / (2 * d * b₁)) =
        (b₁ - c) * (1 + d * r₁) := by
      field_simp [h2db1.ne']
    have hpos : 0 ≤ (b₁ - c) * (1 + d * r₁) :=
      mul_nonneg (sub_pos.mpr hc_lt_b1).le (by positivity)
    linarith only [hmul, hs, hpos]
  let r₂ : ℝ := -(1 - b₀ / b₂) / d
  have hr2_neg : r₂ < 0 := by
    change -(1 - b₀ / b₂) / d < 0
    have hb0_div : b₀ / b₂ < 1 := (div_lt_one hb2_pos).mpr (hb0_lt_b1.trans hb1_lt_b2)
    exact div_neg_of_neg_of_pos (by linarith only [hb0_div]) hd
  have h1dr0 : 0 < 1 + d * r₀ := by positivity
  have h1dr1 : 0 < 1 + d * r₁ := by positivity
  have hden_pos : 0 < (1 + d * r₀) * (1 + d * r₁) := mul_pos h1dr0 h1dr1
  have hr2_eq : r₂ = -(r₀ + r₁ + d * r₀ * r₁) / ((1 + d * r₀) * (1 + d * r₁)) := by
    change -(1 - b₀ / (b₀ * (1 + d * r₀) * (1 + d * r₁))) / d = _
    field_simp [hd.ne', hb0_pos.ne', h1dr0.ne', h1dr1.ne']
    ring
  have hr2_gt_neg1 : -1 < r₂ := by
    rw [hr2_eq, lt_div_iff₀ hden_pos]
    have hpos_r : 0 < 1 - r₀ - r₁ := by linarith only [hr0_le, hr1_le_r0, hr0_pos]
    have hpos_d : 0 ≤ d * (r₀ + r₁ - r₀ * r₁) := by
      have h1 : 0 ≤ r₀ * (1 - r₁) :=
        mul_nonneg hr0_pos.le (by linarith only [hr1_lt_r0, hr0_le])
      have h2 : 0 ≤ r₀ + r₁ - r₀ * r₁ := by linarith only [h1, hr1_pos]
      exact mul_nonneg hd.le h2
    have hpos_d2 : 0 ≤ d ^ 2 * r₀ * r₁ := by positivity
    have hid : (1 + d * r₀) * (1 + d * r₁) - (r₀ + r₁ + d * r₀ * r₁) =
        (1 - r₀ - r₁) + d * (r₀ + r₁ - r₀ * r₁) + d ^ 2 * r₀ * r₁ := by
      ring
    linarith only [hid, hpos_r, hpos_d, hpos_d2]
  have hdr2_cond : d * r₁ ^ 2 + r₂ ≤ 0 := by
    rw [hr2_eq]
    have heq : d * r₁ ^ 2 + -(r₀ + r₁ + d * r₀ * r₁) / ((1 + d * r₀) * (1 + d * r₁)) =
        (d * r₁ ^ 2 * ((1 + d * r₀) * (1 + d * r₁)) - (r₀ + r₁ + d * r₀ * r₁)) /
          ((1 + d * r₀) * (1 + d * r₁)) := by
      field_simp [hden_pos.ne']
      ring
    rw [heq, div_le_iff₀ hden_pos, zero_mul]
    have hdenom_max : 0 < 4 * max 1 d * (1 + d * r₀) := by positivity
    have h4max : 4 * max 1 d * (1 + d * r₀) * r₁ ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hr1_le_inv hdenom_max.le
      have hs : 4 * max 1 d * (1 + d * r₀) * (1 / (4 * max 1 d * (1 + d * r₀))) = 1 := by
        field_simp [hdenom_max.ne']
      linarith only [hmul, hs]
    have hsub1 : d * r₁ * (1 + d * r₀) ≤ 1 / 4 := by
      have hprod : 0 ≤ r₁ * (1 + d * r₀) := mul_nonneg hr1_pos.le h1dr0.le
      calc d * r₁ * (1 + d * r₀) = d * (r₁ * (1 + d * r₀)) := by ring
        _ ≤ max 1 d * (r₁ * (1 + d * r₀)) := mul_le_mul_of_nonneg_right hd_le_max hprod
        _ = (4 * max 1 d * (1 + d * r₀) * r₁) / 4 := by ring
        _ ≤ 1 / 4 := div_le_div_of_nonneg_right h4max (by norm_num)
    have hdr1_le : d * r₁ ≤ 1 / 4 := by
      have hdr0 : 0 ≤ d * r₀ := mul_nonneg hd.le hr0_pos.le
      have hle : d * r₁ ≤ d * r₁ * (1 + d * r₀) :=
        le_mul_of_one_le_right (mul_nonneg hd.le hr1_pos.le) (by linarith only [hdr0])
      linarith only [hle, hsub1]
    have hsub2 : 1 + d * r₁ ≤ 5 / 4 := by linarith only [hdr1_le]
    have hquad : d * r₁ ^ 2 * ((1 + d * r₀) * (1 + d * r₁)) ≤ r₀ := by
      calc d * r₁ ^ 2 * ((1 + d * r₀) * (1 + d * r₁))
          = r₁ * (d * r₁ * (1 + d * r₀)) * (1 + d * r₁) := by ring
        _ ≤ (r₀ / 4) * (1 / 4) * (5 / 4) := by
            refine mul_le_mul (mul_le_mul hr1_le_r0 hsub1 (by positivity) (by positivity)) hsub2
              (by positivity) (by positivity)
        _ ≤ r₀ := by linarith only [hr0_pos]
    have hrem : 0 ≤ r₁ + d * r₀ * r₁ := by positivity
    linarith only [hquad, hrem]
  have hp0_lt_1 : (1 + r₀) / (2 * lam) < 1 := by
    rw [div_lt_one (by linarith only [hlam])]
    linarith only [hr0_lam, hlam]
  have hb0_eq : b₂ * (1 + d * r₂) = b₀ := by
    change b₂ * (1 + d * (-(1 - b₀ / b₂) / d)) = b₀
    field_simp [hd.ne', hb2_pos.ne']
    ring
  have hc_bound : c * (1 + d * r₀) ≤ b₂ := by
    change b₀ * (1 + d * r₁ / 2) * (1 + d * r₀) ≤ b₀ * (1 + d * r₀) * (1 + d * r₁)
    have hdr1 : 0 ≤ d * r₁ := mul_nonneg hd.le hr1_pos.le
    have h1 : 1 + d * r₁ / 2 ≤ 1 + d * r₁ := by linarith only [hdr1]
    have h2 : b₀ * (1 + d * r₁ / 2) ≤ b₀ * (1 + d * r₁) :=
      mul_le_mul_of_nonneg_left h1 hb0_pos.le
    calc b₀ * (1 + d * r₁ / 2) * (1 + d * r₀)
        ≤ b₀ * (1 + d * r₁) * (1 + d * r₀) := mul_le_mul_of_nonneg_right h2 h1dr0.le
      _ = b₀ * (1 + d * r₀) * (1 + d * r₁) := by ring
  obtain ⟨μ, hprob, hcont, hstrict, hmaps, hPO, hchaos⟩ :=
    chaos_of_rates hd hlam hb0_pos hr0_pos (by linarith only [hr0_le]) hr1_pos hr1_lt_r0
      hrc_gt_r1 hrc_lt_r0 hr2_neg hr2_gt_neg1 hp0_lt_1 hb0_lt_c hc_lt_b1 hb1_lt_b2
      rfl rfl hb0_eq hc_bound hrc_slope hdr2_cond
  exact ⟨μ, b₀, b₀, b₂, hprob, hcont, hstrict, hb0_pos, le_rfl,
    (hb0_lt_c.trans hc_lt_b1).le.trans hb1_lt_b2.le, hmaps, hPO, hchaos⟩

end GeneralChaosTheorem

section PeriodThreeExample

/-- **Example 3.13 (A Specific Instance with Period 3)** (`theoretical_analysis.tex:326-328`):
for any `b₀ ∈ (0, 1)`, `d = 9 / 10`, `λ = 1`, `ε = 0`, there exists a continuous probability
measure `μ` satisfying `cdf μ (0.64 * b₀) = 6 / 32`, `cdf μ (0.8 * b₀) = 11 / 18`,
`cdf μ b₀ = 11 / 18`, and `cdf μ 1 = 1` such that `b₀` has exact period `3`
(`g b₀ = 0.8 * b₀`, `g^[2] b₀ = 0.64 * b₀`, `g^[3] b₀ = b₀`) and `g` exhibits full Li--Yorke
chaos on `[0.64 * b₀, b₀]`. -/
theorem period_three_example {b₀ : ℝ} (hb0_pos : 0 < b₀) (hb0_lt_one : b₀ < 1) :
    ∃ μ : Measure ℝ,
      IsProbabilityMeasure μ ∧
      Continuous (cdf μ) ∧
      cdf μ (0.64 * b₀) = 6 / 32 ∧
      cdf μ (0.8 * b₀) = 11 / 18 ∧
      cdf μ b₀ = 11 / 18 ∧
      cdf μ 1 = 1 ∧
      let g := nonAtomicMap μ (9 / 10) 1 0
      g b₀ = 0.8 * b₀ ∧
      g^[2] b₀ = 0.64 * b₀ ∧
      g^[3] b₀ = b₀ ∧
      MapsTo g (Icc (0.64 * b₀) b₀) (Icc (0.64 * b₀) b₀) ∧
      IsLiYorkeChaoticOnIcc g (0.64 * b₀) b₀ := by
  have hk01 : (0 : ℝ) < 0.64 * b₀ := by linarith only [hb0_pos]
  have hk12 : 0.64 * b₀ < 0.8 * b₀ := by linarith only [hb0_pos]
  have hkb0 : b₀ < 1 := hb0_lt_one
  let a : Fin 3 → ℝ := ![0, 0.64 * b₀, b₀]
  let b_end : Fin 3 → ℝ := ![0.64 * b₀, 0.8 * b₀, 1]
  let w : Fin 3 → ℝ := ![6 / 32, 61 / 144, 7 / 18]
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = 0.64 * b₀ := rfl
  have ha2 : a 2 = b₀ := rfl
  have hb0' : b_end 0 = 0.64 * b₀ := rfl
  have hb1' : b_end 1 = 0.8 * b₀ := rfl
  have hb2' : b_end 2 = 1 := rfl
  have hw0 : w 0 = 6 / 32 := rfl
  have hw1 : w 1 = 61 / 144 := rfl
  have hw2 : w 2 = 7 / 18 := rfl
  have hab : ∀ i : Fin 3, a i < b_end i := fun i ↦ by
    fin_cases i
    · simpa [a, b_end] using hk01
    · simpa [a, b_end] using hk12
    · simpa [a, b_end] using hkb0
  have hw : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
    fin_cases i
    · simp [w]; norm_num
    · simp [w]; norm_num
    · simp [w]; norm_num
  have hsum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three, hw0, hw1, hw2]
    norm_num
  let μ : Measure ℝ := uniformMixture a b_end w
  let g : ℝ → ℝ := nonAtomicMap μ (9 / 10) 1 0
  have hcdf_eq : ∀ x, cdf μ x =
      (6 / 32 : ℝ) * cdf (TauCeti.Probability.uniformMeasure 0 (0.64 * b₀)) x +
        (61 / 144 : ℝ) * cdf (TauCeti.Probability.uniformMeasure (0.64 * b₀) (0.8 * b₀)) x +
        (7 / 18 : ℝ) * cdf (TauCeti.Probability.uniformMeasure b₀ 1) x := fun x ↦ by
    change cdf (uniformMixture a b_end w) x = _
    rw [cdf_uniformMixture hab hw hsum x, Fin.sum_univ_three,
      ha0, ha1, ha2, hb0', hb1', hb2', hw0, hw1, hw2]
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMixture hab hw hsum
  have hcont_cdf : Continuous (cdf μ) := continuous_cdf_uniformMixture hab hw hsum
  have hcdf_064 : cdf μ (0.64 * b₀) = 6 / 32 := by
    rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 le_rfl, cdf_uniformMeasure_of_le hk12 le_rfl,
      cdf_uniformMeasure_of_le hkb0 (by linarith only [hb0_pos])]
    norm_num
  have hcdf_08 : cdf μ (0.8 * b₀) = 11 / 18 := by
    rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 (by linarith only [hb0_pos]),
      cdf_uniformMeasure_of_ge hk12 le_rfl,
      cdf_uniformMeasure_of_le hkb0 (by linarith only [hb0_pos])]
    norm_num
  have hcdf_b0 : cdf μ b₀ = 11 / 18 := by
    rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 (by linarith only [hb0_pos]),
      cdf_uniformMeasure_of_ge hk12 (by linarith only [hb0_pos]),
      cdf_uniformMeasure_of_le hkb0 le_rfl]
    norm_num
  have hcdf_1 : cdf μ 1 = 1 := by
    rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 (by linarith only [hb0_pos, hb0_lt_one]),
      cdf_uniformMeasure_of_ge hk12 (by linarith only [hb0_pos, hb0_lt_one]),
      cdf_uniformMeasure_of_ge hkb0 le_rfl]
    norm_num
  have hg1 : g b₀ = 0.8 * b₀ := by
    rw [show g = nonAtomicMap μ (9 / 10) 1 0 from rfl, nonAtomicMap_one_zero, hcdf_b0]
    ring
  have hg2 : g^[2] b₀ = 0.64 * b₀ := by
    change g (g b₀) = 0.64 * b₀
    rw [hg1, show g = nonAtomicMap μ (9 / 10) 1 0 from rfl, nonAtomicMap_one_zero, hcdf_08]
    ring
  have hg3 : g^[3] b₀ = b₀ := by
    change g (g^[2] b₀) = b₀
    rw [hg2, show g = nonAtomicMap μ (9 / 10) 1 0 from rfl, nonAtomicMap_one_zero, hcdf_064]
    ring
  have hb0_ne : b₀ ≠ 0 := hb0_pos.ne'
  have hmaps : MapsTo g (Icc (0.64 * b₀) b₀) (Icc (0.64 * b₀) b₀) := by
    intro x ⟨hx_lo, hx_hi⟩
    rw [show g = nonAtomicMap μ (9 / 10) 1 0 from rfl, nonAtomicMap_one_zero]
    rcases le_or_gt x (0.8 * b₀) with hx08 | hx08
    · have hFx : cdf μ x = 6 / 32 + (61 / 144) * ((x - 0.64 * b₀) / (0.16 * b₀)) := by
        rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 hx_lo,
          cdf_uniformMeasure_of_mem hk12 hx_lo hx08,
          cdf_uniformMeasure_of_le hkb0 (by linarith only [hx08, hb0_pos])]
        have hs : 0.8 * b₀ - 0.64 * b₀ = 0.16 * b₀ := by ring
        rw [hs]; ring
      rw [hFx]
      let t := (x - 0.64 * b₀) / (0.16 * b₀)
      have ht0 : 0 ≤ t := div_nonneg (by linarith only [hx_lo]) (by linarith only [hb0_pos])
      have ht1 : t ≤ 1 := (div_le_one (by linarith only [hb0_pos])).mpr (by linarith only [hx08])
      have hx_eq : x = (0.64 + 0.16 * t) * b₀ := by
        dsimp only [t]
        field_simp [hb0_ne]
        ring
      have hsub_t : (x - 0.64 * b₀) / (0.16 * b₀) = t := rfl
      rw [hsub_t]
      have hcalc_hi : x * (1 + 9 / 10 - 2 * (9 / 10) * (6 / 32 + 61 / 144 * t)) =
          b₀ * (1 - (119 / 500) * t - (61 / 500) * t ^ 2) := by
        rw [hx_eq]; ring
      have hcalc_lo : x * (1 + 9 / 10 - 2 * (9 / 10) * (6 / 32 + 61 / 144 * t)) =
          b₀ * (0.64 + (1 - t) * (180 + 61 * t) / 500) := by
        rw [hx_eq]; ring
      constructor
      · rw [hcalc_lo]
        have hpos_coef : 0 ≤ (1 - t) * (180 + 61 * t) / 500 := by positivity
        nlinarith only [hb0_pos, hpos_coef]
      · rw [hcalc_hi]
        have hneg_coef : 0 ≤ 119 / 500 * t + 61 / 500 * t ^ 2 := by positivity
        nlinarith only [hb0_pos, hneg_coef]
    · have hFx : cdf μ x = 11 / 18 := by
        rw [hcdf_eq, cdf_uniformMeasure_of_ge hk01 (by linarith only [hx_lo]),
          cdf_uniformMeasure_of_ge hk12 hx08.le,
          cdf_uniformMeasure_of_le hkb0 hx_hi]
        norm_num
      rw [hFx]
      constructor <;> nlinarith only [hb0_pos, hx08, hx_hi]
  have hcont_g : ContinuousOn g (Icc (0.64 * b₀) b₀) :=
    (continuous_nonAtomicMap hcont_cdf (9 / 10) 1 0).continuousOn
  have hb0_mem : b₀ ∈ Icc (0.64 * b₀) b₀ := ⟨by linarith only [hb0_pos], le_rfl⟩
  have htriple : g^[2] b₀ < g b₀ ∧ g b₀ < b₀ ∧ b₀ ≤ g^[3] b₀ := by
    rw [hg1, hg2, hg3]
    exact ⟨by linarith only [hb0_pos], by linarith only [hb0_pos], le_rfl⟩
  exact ⟨μ, hprob, hcont_cdf, hcdf_064, hcdf_08, hcdf_b0, hcdf_1,
    hg1, hg2, hg3, hmaps, li_yorke_period_three hcont_g hmaps hb0_mem (Or.inr htriple)⟩

end PeriodThreeExample

section ErrataChaos

/-- **Note (Definition 3.10, condition 2(b), `theoretical_analysis.tex:201`)**:
omitting the qualifier "periodic" before "point $y \in X$" in condition 2(b)
(`∀ x ∈ S, ∀ y ∈ X, limsup |g^n x - g^n y| > 0`) makes the condition unsatisfiable for every
nonempty set `S ⊆ X` (choose `y = x`). -/
theorem erratum_def_liyorke_unperiodic (g : ℝ → ℝ) {S X : Set ℝ} (hSX : S ⊆ X)
    (hne : S.Nonempty) :
    ¬ (∀ x ∈ S, ∀ y ∈ X, 0 < limsup (fun n ↦ |g^[n] x - g^[n] y|) atTop) := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have hpos := h x hx x (hSX hx)
  have hzero : limsup (fun n ↦ |g^[n] x - g^[n] x|) atTop = 0 := by
    simp only [sub_self, abs_zero]
    exact Filter.limsup_const 0
  linarith

/-- **Note (Theorem 3.12, `(C3)` vs `μ - δ ≥ μ - 1/2`, `theoretical_analysis.tex:297,310`)**:
evaluating the `Uniform[μ - 1/2, μ + 1/2]` CDF as `F(μ - δ) = 1/2 - δ` requires `δ ≤ 1/2`, which
is not implied by `(C3)` alone (`δ ≤ d / (2 * (1 - d^2))`). At `d = 4 / 5`, `δ = 1` satisfies
`0 < δ ≤ d / (2 * (1 - d^2)) = 10 / 9`, yet `cdf μ (mu - 1) = 0 ≠ 1 / 2 - 1`. -/
theorem erratum_thm_chaos_uniform_delta_gt_half (mu : ℝ) :
    let d : ℝ := 4 / 5
    let delta : ℝ := 1
    let μ := TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)
    0 < delta ∧ delta ≤ d / (2 * (1 - d ^ 2)) ∧
      cdf μ (mu - delta) ≠ 1 / 2 - delta := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [cdf_uniformMeasure_of_le (by linarith) (by linarith)]
  norm_num

/-- **Note (Theorem 3.12, uniform construction for `d > 1`, `theoretical_analysis.tex:308-310`)**:
the Uniform`[μ - 1/2, μ + 1/2]` construction requires `d < 1`. At `d = 2`, the `(C3)` bound
`d / (2 * (1 - d^2)) = -1 / 3 < 0` admits no `δ > 0`; moreover, for any `μ > 1/2` and any
`b₂ ≥ μ + 1/2`, one step exits the band `[(1 - d) μ, (1 + d) μ]` and subsequent iterates
diverge negatively as `-(3 ^ n) * b₂`. -/
theorem erratum_thm_chaos_uniform_gt_one {mu b₂ : ℝ} (hmu : 1 / 2 < mu)
    (hb2 : mu + 1 / 2 ≤ b₂) :
    let d : ℝ := 2
    let μ := TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)
    let g := nonAtomicMap μ d 1 0
    d / (2 * (1 - d ^ 2)) < 0 ∧
      g b₂ = -b₂ ∧ g b₂ < (1 - d) * mu ∧
      ∀ n : ℕ, g^[n + 1] b₂ = -(3 : ℝ) ^ n * b₂ := by
  have hab : mu - 1 / 2 < mu + 1 / 2 := by linarith
  have hb2_pos : 0 < b₂ := by linarith
  have h1 : nonAtomicMap (TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)) 2 1 0 b₂ =
      -b₂ := by
    rw [nonAtomicMap_one_zero, cdf_uniformMeasure_of_ge hab hb2]
    ring
  have hneg_step : ∀ x : ℝ, x ≤ mu - 1 / 2 →
      nonAtomicMap (TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)) 2 1 0 x =
        3 * x := fun x hx ↦ by
    rw [nonAtomicMap_one_zero, cdf_uniformMeasure_of_le hab hx]
    ring
  have hiter : ∀ n : ℕ,
      (nonAtomicMap (TauCeti.Probability.uniformMeasure (mu - 1 / 2) (mu + 1 / 2)) 2 1 0)^[n + 1]
        b₂ = -(3 : ℝ) ^ n * b₂ := fun n ↦ by
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have h3_ge : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      have hle : -(3 : ℝ) ^ n * b₂ ≤ mu - 1 / 2 := by nlinarith
      rw [hneg_step _ hle, pow_succ']
      ring
  have hlt : -b₂ < (1 - 2) * mu := by linarith
  exact ⟨by norm_num, h1, h1 ▸ hlt, hiter⟩

/-- **Note (`theoretical_analysis.tex:327`, Example 3.13 arithmetic & consistency)**:
1. The printed formula `1 + (9/10) * (2 * (1 - 7/18) - 1)` evaluates to `6/5` (`1.2 ≠ 0.8`); the
   intended survival fraction is `1 - 11/18 = 7/18`, giving `0.8`.
2. Any probability measure `μ` with `cdf μ (0.8 * b₀) = 11/18`, `cdf μ b₀ = 11/18`, and
   `cdf μ 1 = 1` for `b₀ > 0` necessarily satisfies `b₀ < 1` and fails strict monotonicity on
   `[0.64 * b₀, 1]`. -/
theorem erratum_period_three_example_discrepancies {μ : Measure ℝ} {b₀ : ℝ}
    (hb0_pos : 0 < b₀) (hcdf08 : cdf μ (0.8 * b₀) = 11 / 18)
    (hcdf_b0 : cdf μ b₀ = 11 / 18) (hcdf_1 : cdf μ 1 = 1) :
    ((1 : ℝ) + (9 / 10) * (2 * (1 - 7 / 18) - 1) ≠ 0.8) ∧
      ((1 : ℝ) + (9 / 10) * (2 * (7 / 18) - 1) = 0.8) ∧
      b₀ < 1 ∧
      ¬ StrictMonoOn (cdf μ) (Icc (0.64 * b₀) 1) := by
  have hb0_lt1 : b₀ < 1 := by
    by_contra! hle
    have hmono := monotone_cdf μ hle
    rw [hcdf_1, hcdf_b0] at hmono
    norm_num at hmono
  refine ⟨by norm_num, by norm_num, hb0_lt1, fun hstrict ↦ ?_⟩
  have hm08 : (0.8 * b₀ : ℝ) ∈ Icc (0.64 * b₀) 1 := ⟨by linarith, by linarith⟩
  have hmb0 : b₀ ∈ Icc (0.64 * b₀) 1 := ⟨by linarith, hb0_lt1.le⟩
  have hlt := hstrict hm08 hmb0 (by linarith)
  rw [hcdf08, hcdf_b0] at hlt
  exact lt_irrefl _ hlt

end ErrataChaos

end Papers.arxiv_2102_10567
