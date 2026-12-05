module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_06112.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Existence, Uniqueness, Regularity, and Affine Equivariance of the Cauchy MLE

This module establishes the analytical, topological, measure-theoretic, and equivariance
properties of the joint location-scale Cauchy maximum likelihood estimator `cauchyMLE` under
standard Lean axioms:

* Combinatorial consequences of `HasSubhalfMultiplicity`: any tuple satisfying
  `HasSubhalfMultiplicity x` has sample size `n ≥ 3` and at least `3` distinct sample values.
* Coercivity of `cauchyLogLikelihood` along `Filter.cocompact ℍ` (both locally uniformly on open
  balls in `{x | HasSubhalfMultiplicity x}` and pointwise), yielding existence of a global
  maximizer in `ℍ`.
* Score and critical-point equation: `cauchyScore` sums to zero at `α₀ : ℍ` if and only if
  `∑ j, cayleyKernel (x j : ℂ) α₀ = 0`, and every local or global maximizer of
  `cauchyLogLikelihood x` solves the complex likelihood equation.
* Global uniqueness of roots of `∑ j, cayleyKernel (x j : ℂ) α = 0` in `ℍ` whenever `x` takes at
  least `3` distinct values, proved via the Cayley disc identity, making `cauchyMLETuple n x`
  both the unique solution of the likelihood equation and the unique global maximizer of
  `cauchyLogLikelihood x` under `HasSubhalfMultiplicity x`.
* Openness of `{x | HasSubhalfMultiplicity x}`, continuity of `cauchyMLETuple n` on that open
  set, Borel measurability of `cauchyMLETuple n` and `cauchyMLE X n`, and almost-sure pairwise
  distinctness and likelihood-equation validity for i.i.d. `cauchyUHP θ` samples (`n ≥ 3`).
* Appendix A affine equivariance of `cauchyMLETuple` and law invariance showing that
  `((cauchyMLE X n ω : ℂ) - θ.re) / θ.im` under `cauchyUHP θ` has the same distribution as
  `(cauchyMLE Z n ω : ℂ)` under `cauchyUHP UpperHalfPlane.I`.

## Main declarations

* `Papers.«arxiv-2104.06112».tendsto_cauchyLogLikelihood_cocompact_atBot`
* `Papers.«arxiv-2104.06112».sum_cauchyScore_eq_zero_iff`
* `Papers.«arxiv-2104.06112».eq_of_sum_cayleyKernel_eq_zero`
* `Papers.«arxiv-2104.06112».existsUnique_sum_cayleyKernel_eq_zero`
* `Papers.«arxiv-2104.06112».cauchyLogLikelihood_lt_cauchyMLETuple`
* `Papers.«arxiv-2104.06112».isOpen_hasSubhalfMultiplicity`
* `Papers.«arxiv-2104.06112».continuousOn_cauchyMLETuple`
* `Papers.«arxiv-2104.06112».measurable_cauchyMLETuple`
* `Papers.«arxiv-2104.06112».ae_sum_cayleyKernel_cauchyMLE_eq_zero`
* `Papers.«arxiv-2104.06112».coe_cauchyMLETuple_affine`
* `Papers.«arxiv-2104.06112».identDistrib_cauchyMLE_standardized`
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### 1. Multiplicity and distinct-value bounds -/

/-- Any tuple `x : Fin n → ℝ` satisfying `HasSubhalfMultiplicity x` has length `n ≥ 3`. -/
theorem three_le_of_hasSubhalfMultiplicity {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) : 3 ≤ n := by
  rw [hasSubhalfMultiplicity_iff] at hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (hx 0) (by omega)
  · let j₀ : Fin n := ⟨0, hn⟩
    have hj₀ : 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ x j = x j₀)).card :=
      Finset.card_pos.mpr ⟨j₀, by simp⟩
    have hlt := hx (x j₀)
    omega

/-- Any tuple satisfying `HasSubhalfMultiplicity x` takes at least `3` distinct values. -/
theorem three_le_card_image_of_hasSubhalfMultiplicity {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) : 3 ≤ (Finset.univ.image x).card := by
  classical
  have hn3 : 3 ≤ n := three_le_of_hasSubhalfMultiplicity hx
  have hn0 : 0 < n := by omega
  have hne : (Finset.univ.image x).Nonempty := by
    refine Finset.Nonempty.image ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ x
  have hpart :
      n = ∑ a ∈ Finset.univ.image x, (Finset.univ.filter (fun j : Fin n ↦ x j = a)).card := by
    simpa using Finset.card_eq_sum_card_image x (Finset.univ : Finset (Fin n))
  have hsum_lt :
      ∑ a ∈ Finset.univ.image x, 2 * (Finset.univ.filter (fun j : Fin n ↦ x j = a)).card <
        ∑ _a ∈ Finset.univ.image x, n := by
    refine Finset.sum_lt_sum_of_nonempty hne ?_
    intro a _ha
    exact hasSubhalfMultiplicity_iff.mp hx a
  rw [← Finset.mul_sum, ← hpart, Finset.sum_const, smul_eq_mul] at hsum_lt
  by_contra hlt
  have hle2 : (Finset.univ.image x).card ≤ 2 := by omega
  have hmul : (Finset.univ.image x).card * n ≤ 2 * n := Nat.mul_le_mul_right n hle2
  omega

/-- Any injective tuple of length `n ≥ 3` satisfies `HasSubhalfMultiplicity`. -/
theorem hasSubhalfMultiplicity_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hn : 3 ≤ n) (hinj : Function.Injective x) : HasSubhalfMultiplicity x := by
  rw [hasSubhalfMultiplicity_iff]
  intro a
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ x j = a)).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro j₁ j₂ hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hinj (hj₁.trans hj₂.symm)
  omega

/-! ### 2. Openness of `HasSubhalfMultiplicity` and locally uniform coercivity -/

private theorem exists_sep_radius_of_hasSubhalfMultiplicity {n : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : HasSubhalfMultiplicity x₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ j k : Fin n, x₀ j ≠ x₀ k → 3 * r ≤ |x₀ j - x₀ k| := by
  classical
  have hcard : 3 ≤ (Finset.univ.image x₀).card :=
    three_le_card_image_of_hasSubhalfMultiplicity hx₀
  let P : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ x₀ p.1 ≠ x₀ p.2)
  have hPne : P.Nonempty := by
    by_contra hP
    rw [Finset.not_nonempty_iff_eq_empty] at hP
    have hconst : ∀ j k : Fin n, x₀ j = x₀ k := by
      intro j k
      by_contra hjk
      have hmem : (j, k) ∈ P := by simp [P, hjk]
      rw [hP] at hmem
      exact Finset.notMem_empty _ hmem
    have hn3 : 3 ≤ n := three_le_of_hasSubhalfMultiplicity hx₀
    let j₀ : Fin n := ⟨0, by omega⟩
    have hsub : Finset.univ.image x₀ ⊆ {x₀ j₀} := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, -, rfl⟩
      simp [hconst j j₀]
    have hle1 : (Finset.univ.image x₀).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  let dmin : ℝ := (P.image (fun p ↦ |x₀ p.1 - x₀ p.2|)).min' (hPne.image _)
  have hdmin_pos : 0 < dmin := by
    have hmem := Finset.min'_mem (P.image (fun p ↦ |x₀ p.1 - x₀ p.2|)) (hPne.image _)
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hval⟩
    rw [show dmin = |x₀ p.1 - x₀ p.2| from hval.symm]
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  refine ⟨dmin / 3, by positivity, fun j k hjk ↦ ?_⟩
  have hp : (j, k) ∈ P := by simp [P, hjk]
  have hle : dmin ≤ |x₀ j - x₀ k| :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(j, k), hp, rfl⟩)
  linarith

private theorem card_near_lt_of_sep_radius {n : ℕ} {x₀ x : Fin n → ℝ} {r : ℝ}
    (hx₀ : HasSubhalfMultiplicity x₀)
    (hsep : ∀ j k : Fin n, x₀ j ≠ x₀ k → 3 * r ≤ |x₀ j - x₀ k|)
    (hx : x ∈ Metric.ball x₀ r) (a : ℝ) :
    2 * (Finset.univ.filter (fun j : Fin n ↦ |x j - a| < r / 2)).card < n := by
  have hn3 : 3 ≤ n := three_le_of_hasSubhalfMultiplicity hx₀
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ |x j - a| < r / 2)
  change 2 * S.card < n
  rcases S.eq_empty_or_nonempty with hS | ⟨j₁, hj₁⟩
  · simp [hS]
    omega
  · have hj₁_lt : |x j₁ - a| < r / 2 := (Finset.mem_filter.mp hj₁).2
    have hr_pos : 0 < r := by linarith [abs_nonneg (x j₁ - a)]
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ x₀ j = x₀ j₁) := by
      intro j hj
      have hj_lt : |x j - a| < r / 2 := (Finset.mem_filter.mp hj).2
      have hxj : |x j - x₀ j| < r := (dist_pi_lt_iff hr_pos).mp (Metric.mem_ball.mp hx) j
      have hxj₁ : |x j₁ - x₀ j₁| < r := (dist_pi_lt_iff hr_pos).mp (Metric.mem_ball.mp hx) j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hne
      have hge : 3 * r ≤ |x₀ j - x₀ j₁| := hsep j j₁ hne
      cases abs_cases (x₀ j - x₀ j₁) <;> cases abs_cases (x j - x₀ j) <;>
        cases abs_cases (x j - a) <;> cases abs_cases (x j₁ - a) <;>
        cases abs_cases (x j₁ - x₀ j₁) <;> linarith
    have hcard : S.card ≤ (Finset.univ.filter (fun j : Fin n ↦ x₀ j = x₀ j₁)).card :=
      Finset.card_le_card hsub
    have hmult := hasSubhalfMultiplicity_iff.mp hx₀ (x₀ j₁)
    omega

private theorem hasSubhalfMultiplicity_of_sep_radius {n : ℕ} {x₀ x : Fin n → ℝ} {r : ℝ}
    (hx₀ : HasSubhalfMultiplicity x₀) (hr : 0 < r)
    (hsep : ∀ j k : Fin n, x₀ j ≠ x₀ k → 3 * r ≤ |x₀ j - x₀ k|)
    (hx : x ∈ Metric.ball x₀ r) : HasSubhalfMultiplicity x := by
  rw [hasSubhalfMultiplicity_iff]
  intro a
  have hsub :
      Finset.univ.filter (fun j : Fin n ↦ x j = a) ⊆
        Finset.univ.filter (fun j : Fin n ↦ |x j - a| < r / 2) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hj, sub_self, abs_zero]
    linarith
  have hle := Finset.card_le_card hsub
  have hlt := card_near_lt_of_sep_radius hx₀ hsep hx a
  omega

/-- The set `{x : Fin n → ℝ | HasSubhalfMultiplicity x}` is open in `Fin n → ℝ`. -/
theorem isOpen_hasSubhalfMultiplicity (n : ℕ) :
    IsOpen {x : Fin n → ℝ | HasSubhalfMultiplicity x} := by
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  rcases exists_sep_radius_of_hasSubhalfMultiplicity hx₀ with ⟨r, hr, hsep⟩
  exact ⟨r, hr, fun x hx ↦ hasSubhalfMultiplicity_of_sep_radius hx₀ hr hsep hx⟩

private theorem cauchyLogLikelihood_eq_sum {n : ℕ} (x : Fin n → ℝ) (α : ℍ) :
    cauchyLogLikelihood x α =
      -(n : ℝ) * Real.log Real.pi + (n : ℝ) * Real.log α.im -
        ∑ j : Fin n, Real.log ((x j - α.re) ^ 2 + α.im ^ 2) := by
  rw [cauchyLogLikelihood_apply]
  have hterm : ∀ j : Fin n,
      Real.log (cauchyUHPPDFReal α (x j)) =
        -Real.log Real.pi + Real.log α.im - Real.log ((x j - α.re) ^ 2 + α.im ^ 2) := by
    intro j
    rw [cauchyUHPPDFReal_apply]
    have hpi : (Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero Real.pi_ne_zero
    have him : α.im ≠ 0 := α.im_pos.ne'
    have hden_pos : 0 < (x j - α.re) ^ 2 + α.im ^ 2 := by positivity
    rw [Real.log_mul (mul_ne_zero hpi him) (inv_ne_zero hden_pos.ne'),
      Real.log_mul hpi him, Real.log_inv, Real.log_inv]
    ring
  simp_rw [hterm]
  simp [Finset.sum_sub_distrib]

private theorem exists_compact_uniform_coercive {n : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : HasSubhalfMultiplicity x₀) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ {x : Fin n → ℝ | HasSubhalfMultiplicity x} ∧
      ∃ K : Set ℍ, IsCompact K ∧
        ∀ x ∈ Metric.ball x₀ r, ∀ α : ℍ, α ∉ K → cauchyLogLikelihood x α < M := by
  have hn3 : 3 ≤ n := three_le_of_hasSubhalfMultiplicity hx₀
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rcases exists_sep_radius_of_hasSubhalfMultiplicity hx₀ with ⟨r, hr, hsep⟩
  have hball_sub : Metric.ball x₀ r ⊆ {x : Fin n → ℝ | HasSubhalfMultiplicity x} :=
    fun x hx ↦ hasSubhalfMultiplicity_of_sep_radius hx₀ hr hsep hx
  -- Upper bound for small `α.im ≤ 1`
  let C₁ : ℝ := 2 * (n : ℝ) * |Real.log (r / 2)| + (n : ℝ) * |Real.log Real.pi|
  have hsmall : ∀ x ∈ Metric.ball x₀ r, ∀ α : ℍ, α.im ≤ 1 →
      cauchyLogLikelihood x α ≤ Real.log α.im + C₁ := by
    intro x hx α him1
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ |x j - α.re| < r / 2)
    have hScard : 2 * S.card < n := card_near_lt_of_sep_radius hx₀ hsep hx α.re
    have hSdiff : (1 : ℝ) ≤ (n : ℝ) - 2 * (S.card : ℝ) := by
      have : 2 * S.card + 1 ≤ n := by omega
      have hcast : (2 * (S.card : ℝ) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hsum_split :
        ∑ j : Fin n, Real.log ((x j - α.re) ^ 2 + α.im ^ 2) ≥
          (S.card : ℝ) * (2 * Real.log α.im) +
            ((Finset.univ \ S).card : ℝ) * (2 * Real.log (r / 2)) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hpart1 :
          (S.card : ℝ) * (2 * Real.log α.im) ≤
            ∑ j ∈ S, Real.log ((x j - α.re) ^ 2 + α.im ^ 2) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j _hj ↦ ?_
        have hsq : α.im ^ 2 ≤ (x j - α.re) ^ 2 + α.im ^ 2 := by nlinarith
        calc
          2 * Real.log α.im = Real.log (α.im ^ 2) := by
            rw [Real.log_pow, Nat.cast_ofNat]
          _ ≤ Real.log ((x j - α.re) ^ 2 + α.im ^ 2) :=
            Real.log_le_log (sq_pos_of_pos α.im_pos) hsq
      have hpart2 :
          ((Finset.univ \ S).card : ℝ) * (2 * Real.log (r / 2)) ≤
            ∑ j ∈ Finset.univ \ S, Real.log ((x j - α.re) ^ 2 + α.im ^ 2) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjnot : ¬ |x j - α.re| < r / 2 := by
          simpa [S] using (Finset.mem_sdiff.mp hj).2
        have hrle : r / 2 ≤ |x j - α.re| := not_lt.mp hjnot
        have hsq : (r / 2) ^ 2 ≤ (x j - α.re) ^ 2 + α.im ^ 2 := by
          have h1 : (r / 2) ^ 2 ≤ |x j - α.re| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hrle 2
          rw [sq_abs] at h1
          nlinarith
        calc
          2 * Real.log (r / 2) = Real.log ((r / 2) ^ 2) := by
            rw [Real.log_pow, Nat.cast_ofNat]
          _ ≤ Real.log ((x j - α.re) ^ 2 + α.im ^ 2) :=
            Real.log_le_log (by positivity) hsq
      linarith
    have hlog_nonpos : Real.log α.im ≤ 0 := Real.log_nonpos α.im_pos.le him1
    have hmul_log : ((n : ℝ) - 2 * (S.card : ℝ)) * Real.log α.im ≤ Real.log α.im := by
      nlinarith
    have hcard_le : ((Finset.univ \ S).card : ℝ) ≤ (n : ℝ) := by
      have : (Finset.univ \ S).card ≤ n := (Finset.card_le_univ _).trans_eq (by simp)
      exact_mod_cast this
    have hrem :
        -((Finset.univ \ S).card : ℝ) * (2 * Real.log (r / 2)) ≤
          2 * (n : ℝ) * |Real.log (r / 2)| := by
      calc
        -((Finset.univ \ S).card : ℝ) * (2 * Real.log (r / 2))
          ≤ ((Finset.univ \ S).card : ℝ) * (2 * |Real.log (r / 2)|) := by
            have := neg_le_abs (Real.log (r / 2))
            nlinarith [Nat.cast_nonneg (α := ℝ) (Finset.univ \ S).card]
        _ ≤ (n : ℝ) * (2 * |Real.log (r / 2)|) := by gcongr
        _ = 2 * (n : ℝ) * |Real.log (r / 2)| := by ring
    have hpi_bound : -(n : ℝ) * Real.log Real.pi ≤ (n : ℝ) * |Real.log Real.pi| := by
      have := neg_le_abs (Real.log Real.pi)
      nlinarith
    rw [cauchyLogLikelihood_eq_sum]
    linarith
  -- Upper bound for large `‖(α : ℂ)‖`
  let B : ℝ := max 1 (‖x₀‖ + r)
  let C₂ : ℝ := (n : ℝ) * (2 * Real.log 2 + |Real.log Real.pi|)
  have hlarge : ∀ x ∈ Metric.ball x₀ r, ∀ α : ℍ, 2 * B ≤ ‖(α : ℂ)‖ →
      cauchyLogLikelihood x α ≤ -Real.log ‖(α : ℂ)‖ + C₂ := by
    intro x hx α hnorm
    have hB1 : 1 ≤ B := le_max_left _ _
    have hα_pos : 2 ≤ ‖(α : ℂ)‖ := by linarith
    have hx_norm : ‖x‖ < ‖x₀‖ + r := by
      have := Metric.mem_ball.mp hx
      rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le x x₀]
    rw [cauchyLogLikelihood_apply]
    have hterm : ∀ j : Fin n,
        Real.log (cauchyUHPPDFReal α (x j)) ≤
          -Real.log ‖(α : ℂ)‖ + (2 * Real.log 2 + |Real.log Real.pi|) := by
      intro j
      have hxj : |x j| ≤ B := by
        have hle : |x j| ≤ ‖x‖ := norm_le_pi_norm x j
        exact hle.trans (hx_norm.le.trans (le_max_right _ _))
      have hsub_norm : ‖(α : ℂ)‖ / 2 ≤ ‖(x j : ℂ) - (α : ℂ)‖ := by
        have htri : ‖(α : ℂ)‖ - ‖(x j : ℂ)‖ ≤ ‖(x j : ℂ) - (α : ℂ)‖ := by
          rw [norm_sub_rev]
          exact norm_sub_norm_le _ _
        simp only [Complex.norm_real, Real.norm_eq_abs] at htri
        linarith
      have him_le : α.im ≤ ‖(α : ℂ)‖ :=
        (le_abs_self α.im).trans (Complex.abs_im_le_norm (α : ℂ))
      have hsub_pos : 0 < ‖(x j : ℂ) - (α : ℂ)‖ := by linarith
      have hsq_ne : ‖(x j : ℂ) - (α : ℂ)‖ ^ 2 ≠ 0 := (sq_pos_of_pos hsub_pos).ne'
      rw [cauchyUHPPDFReal_eq_div_norm_sq,
        Real.log_div α.im_pos.ne' (mul_ne_zero Real.pi_ne_zero hsq_ne),
        Real.log_mul Real.pi_ne_zero hsq_ne, Real.log_pow, Nat.cast_ofNat]
      have hlog1 : Real.log α.im ≤ Real.log ‖(α : ℂ)‖ :=
        Real.log_le_log α.im_pos him_le
      have hlog2 : Real.log (‖(α : ℂ)‖ / 2) ≤ Real.log ‖(x j : ℂ) - (α : ℂ)‖ :=
        Real.log_le_log (by linarith) hsub_norm
      have hlog_div : Real.log (‖(α : ℂ)‖ / 2) = Real.log ‖(α : ℂ)‖ - Real.log 2 :=
        Real.log_div (by linarith) two_ne_zero
      have hpi : -Real.log Real.pi ≤ |Real.log Real.pi| := neg_le_abs _
      linarith
    have hsum :
        ∑ j : Fin n, Real.log (cauchyUHPPDFReal α (x j)) ≤
          (n : ℝ) * (-Real.log ‖(α : ℂ)‖ + (2 * Real.log 2 + |Real.log Real.pi|)) := by
      calc
        ∑ j : Fin n, Real.log (cauchyUHPPDFReal α (x j))
          ≤ ∑ _j : Fin n, (-Real.log ‖(α : ℂ)‖ + (2 * Real.log 2 + |Real.log Real.pi|)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (n : ℝ) * (-Real.log ‖(α : ℂ)‖ + (2 * Real.log 2 + |Real.log Real.pi|)) := by
            simp; ring
    have hlog_pos : 0 ≤ Real.log ‖(α : ℂ)‖ := Real.log_nonneg (by linarith)
    have hn_mul : (n : ℝ) * (-Real.log ‖(α : ℂ)‖) ≤ -Real.log ‖(α : ℂ)‖ := by nlinarith
    calc
      ∑ j : Fin n, Real.log (cauchyUHPPDFReal α (x j))
        ≤ (n : ℝ) * (-Real.log ‖(α : ℂ)‖) + C₂ := by linarith
      _ ≤ -Real.log ‖(α : ℂ)‖ + C₂ := by linarith
  -- Choose `η ∈ (0, 1]` and `R ≥ 2 * B` defining the compact rectangle `K`
  let η : ℝ := min 1 (Real.exp (M - C₁ - 1))
  have hη_pos : 0 < η := lt_min zero_lt_one (Real.exp_pos _)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  let R : ℝ := max (2 * B) (Real.exp (C₂ - M + 1))
  let K : Set ℍ := {α : ℍ | α.re ∈ Icc (-R) R ∧ α.im ∈ Icc η R}
  have hK : IsCompact K := TauCeti.UpperHalfPlane.isCompact_setOf_re_mem_Icc_im_mem_Icc hη_pos
  refine ⟨r, hr, hball_sub, K, hK, fun x hx α hαK ↦ ?_⟩
  by_cases him_lt : α.im < η
  · have him1 : α.im ≤ 1 := him_lt.le.trans hη_le1
    have h1 := hsmall x hx α him1
    have hlog_lt : Real.log α.im < Real.log η := Real.log_lt_log α.im_pos him_lt
    have hlog_η : Real.log η ≤ M - C₁ - 1 := by
      have : η ≤ Real.exp (M - C₁ - 1) := min_le_right _ _
      exact (Real.log_le_log hη_pos this).trans_eq (Real.log_exp _)
    linarith
  · have hη_le_im : η ≤ α.im := not_lt.mp him_lt
    have hR_lt_norm : R < ‖(α : ℂ)‖ := by
      by_contra hnorm_le
      push Not at hnorm_le
      apply hαK
      have hre := Complex.abs_re_le_norm (α : ℂ)
      simp only [UpperHalfPlane.coe_re, abs_le] at hre
      have him := Complex.abs_im_le_norm (α : ℂ)
      simp only [UpperHalfPlane.coe_im, abs_le] at him
      exact ⟨⟨by linarith, by linarith⟩, ⟨hη_le_im, by linarith⟩⟩
    have h2B_le : 2 * B ≤ ‖(α : ℂ)‖ := (le_max_left _ _).trans hR_lt_norm.le
    have h2 := hlarge x hx α h2B_le
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : 0 < Real.exp (C₂ - M + 1))
      (le_max_right _ _)
    have hlog_R_lt : Real.log R < Real.log ‖(α : ℂ)‖ := Real.log_lt_log hR_pos hR_lt_norm
    have hlog_R_ge : C₂ - M + 1 ≤ Real.log R := by
      rw [← Real.log_exp (C₂ - M + 1)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    linarith

/-- The Cauchy log-likelihood `cauchyLogLikelihood x` is continuous on `ℍ`. -/
theorem continuous_cauchyLogLikelihood {n : ℕ} (x : Fin n → ℝ) :
    Continuous (cauchyLogLikelihood x) := by
  have hfun : cauchyLogLikelihood x =
      fun α : ℍ ↦ -(n : ℝ) * Real.log Real.pi + (n : ℝ) * Real.log α.im -
        ∑ j : Fin n, Real.log ((x j - α.re) ^ 2 + α.im ^ 2) :=
    funext (cauchyLogLikelihood_eq_sum x)
  rw [hfun]
  have h1 : Continuous (fun α : ℍ ↦ Real.log α.im) :=
    UpperHalfPlane.continuous_im.log fun α ↦ α.im_pos.ne'
  have h2 : ∀ j : Fin n, Continuous (fun α : ℍ ↦ Real.log ((x j - α.re) ^ 2 + α.im ^ 2)) := by
    intro j
    refine Continuous.log ?_ fun α ↦ by positivity
    exact ((continuous_const.sub UpperHalfPlane.continuous_re).pow 2).add
      (UpperHalfPlane.continuous_im.pow 2)
  fun_prop

/-- Under `HasSubhalfMultiplicity x`, `cauchyLogLikelihood x` tends to `-∞` along
`Filter.cocompact ℍ`. -/
theorem tendsto_cauchyLogLikelihood_cocompact_atBot {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) :
    Tendsto (cauchyLogLikelihood x) (Filter.cocompact ℍ) atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  rcases exists_compact_uniform_coercive hx M with ⟨r, hr, -, K, hK, hbound⟩
  rw [Filter.Eventually, Filter.mem_cocompact]
  refine ⟨K, hK, fun α hα ↦ ?_⟩
  exact (hbound x (Metric.mem_ball_self hr) α hα).le

/-- Under `HasSubhalfMultiplicity x`, `cauchyLogLikelihood x` attains a global maximum on `ℍ`. -/
theorem exists_forall_cauchyLogLikelihood_le {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) :
    ∃ α₀ : ℍ, ∀ α : ℍ, cauchyLogLikelihood x α ≤ cauchyLogLikelihood x α₀ := by
  have hcocomp :
      ∀ᶠ α in Filter.cocompact ℍ ⊓ 𝓟 (univ : Set ℍ),
        cauchyLogLikelihood x α ≤ cauchyLogLikelihood x UpperHalfPlane.I := by
    simp only [principal_univ, inf_top_eq]
    exact (tendsto_cauchyLogLikelihood_cocompact_atBot hx).eventually
      (eventually_le_atBot _)
  rcases (continuous_cauchyLogLikelihood x).continuousOn.exists_isMaxOn' isClosed_univ
      (mem_univ UpperHalfPlane.I) hcocomp with ⟨α₀, -, hmax⟩
  exact ⟨α₀, fun α ↦ hmax (mem_univ α)⟩

/-! ### 3. Score identity and critical-point likelihood equation -/

private theorem hasDerivAt_log_cauchy_loc_point (x : ℝ) (θ : ℍ) :
    HasDerivAt (fun μ : ℝ ↦ Real.log (Real.pi⁻¹ * θ.im * ((x - μ) ^ 2 + θ.im ^ 2)⁻¹))
      (2 * (x - θ.re) / ((x - θ.re) ^ 2 + θ.im ^ 2)) θ.re := by
  have hden_pos : 0 < (x - θ.re) ^ 2 + θ.im ^ 2 := by positivity
  have hc_pos : 0 < Real.pi⁻¹ * θ.im := mul_pos (inv_pos.mpr Real.pi_pos) θ.im_pos
  have h1 : HasDerivAt (fun μ : ℝ ↦ x - μ) (-(1 : ℝ)) θ.re :=
    (hasDerivAt_id θ.re).const_sub x
  have h2 : HasDerivAt (fun μ : ℝ ↦ (x - μ) ^ 2 + θ.im ^ 2)
      ((2 : ℕ) * (x - θ.re) ^ (2 - 1) * (-(1 : ℝ))) θ.re :=
    (h1.pow 2).add_const (θ.im ^ 2)
  have hd_inv : HasDerivAt (fun μ : ℝ ↦ ((x - μ) ^ 2 + θ.im ^ 2)⁻¹) _ θ.re :=
    h2.inv hden_pos.ne'
  have hd_mul := hd_inv.const_mul (Real.pi⁻¹ * θ.im)
  have hd_log := hd_mul.log (mul_pos hc_pos (inv_pos.mpr hden_pos)).ne'
  convert hd_log using 1
  field_simp [hc_pos.ne', hden_pos.ne']
  ring

private theorem deriv_log_cauchy_loc (x : ℝ) (θ : ℍ) :
    deriv (fun μ : ℝ ↦ Real.log (ProbabilityTheory.cauchyPDFReal μ (cauchyScale θ) x)) θ.re =
      2 * (x - θ.re) / ((x - θ.re) ^ 2 + θ.im ^ 2) := by
  have hfun :
      (fun μ : ℝ ↦ Real.log (ProbabilityTheory.cauchyPDFReal μ (cauchyScale θ) x)) =
        fun μ : ℝ ↦ Real.log (Real.pi⁻¹ * θ.im * ((x - μ) ^ 2 + θ.im ^ 2)⁻¹) := by
    ext μ
    rw [ProbabilityTheory.cauchyPDFReal_def, coe_cauchyScale]
  rw [hfun]
  exact (hasDerivAt_log_cauchy_loc_point x θ).deriv

private theorem hasDerivAt_log_cauchy_scale_point (x : ℝ) (θ : ℍ) :
    HasDerivAt (fun σ : ℝ ↦ Real.log (Real.pi⁻¹ * σ * ((x - θ.re) ^ 2 + σ ^ 2)⁻¹))
      (((x - θ.re) ^ 2 - θ.im ^ 2) / (θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2))) θ.im := by
  have hden_pos : 0 < (x - θ.re) ^ 2 + θ.im ^ 2 := by positivity
  have him_pos : 0 < θ.im := θ.im_pos
  have hd_num : HasDerivAt (fun σ : ℝ ↦ Real.pi⁻¹ * σ) (Real.pi⁻¹ * 1) θ.im :=
    (hasDerivAt_id θ.im).const_mul Real.pi⁻¹
  have hd_den : HasDerivAt (fun σ : ℝ ↦ (x - θ.re) ^ 2 + σ ^ 2)
      ((2 : ℕ) * θ.im ^ (2 - 1) * 1) θ.im :=
    ((hasDerivAt_id θ.im).pow 2).const_add ((x - θ.re) ^ 2)
  have hd_prod :
      HasDerivAt (fun σ : ℝ ↦ (Real.pi⁻¹ * σ) * ((x - θ.re) ^ 2 + σ ^ 2)⁻¹) _ θ.im :=
    hd_num.mul (hd_den.inv hden_pos.ne')
  have hval_pos : 0 < Real.pi⁻¹ * θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹ :=
    mul_pos (mul_pos (inv_pos.mpr Real.pi_pos) him_pos) (inv_pos.mpr hden_pos)
  have hd_log := hd_prod.log hval_pos.ne'
  convert hd_log using 1
  field_simp [Real.pi_ne_zero, him_pos.ne', hden_pos.ne']
  ring

private theorem deriv_log_cauchy_scale (x : ℝ) (θ : ℍ) :
    deriv (fun σ : ℝ ↦ Real.log (Real.pi⁻¹ * σ * ((x - θ.re) ^ 2 + σ ^ 2)⁻¹)) θ.im =
      ((x - θ.re) ^ 2 - θ.im ^ 2) / (θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)) :=
  (hasDerivAt_log_cauchy_scale_point x θ).deriv

private theorem cayleyKernel_re_eq (x : ℝ) (θ : ℍ) :
    (cayleyKernel (x : ℂ) θ).re =
      ((x - θ.re) ^ 2 - θ.im ^ 2) / ((x - θ.re) ^ 2 + θ.im ^ 2) := by
  have hns : Complex.normSq ((x : ℂ) - starRingEnd ℂ (θ : ℂ)) = (x - θ.re) ^ 2 + θ.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  have hpos : (x - θ.re) ^ 2 + θ.im ^ 2 ≠ 0 := by positivity
  rw [cayleyKernel_apply, Complex.div_re, hns]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hpos]
  ring

private theorem cayleyKernel_im_eq (x : ℝ) (θ : ℍ) :
    (cayleyKernel (x : ℂ) θ).im =
      -2 * θ.im * (x - θ.re) / ((x - θ.re) ^ 2 + θ.im ^ 2) := by
  have hns : Complex.normSq ((x : ℂ) - starRingEnd ℂ (θ : ℂ)) = (x - θ.re) ^ 2 + θ.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  have hpos : (x - θ.re) ^ 2 + θ.im ^ 2 ≠ 0 := by positivity
  rw [cayleyKernel_apply, Complex.div_im, hns]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hpos]
  ring

/-- Explicit components of the Cauchy score `cauchyScore x θ` in terms of `cayleyKernel`:
`cauchyScore x θ = (-Im h(x, θ) / Im(θ), Re h(x, θ) / Im(θ))`. -/
theorem cauchyScore_eq_cayleyKernel (x : ℝ) (θ : ℍ) :
    cauchyScore x θ =
      WithLp.toLp 2 ![-(cayleyKernel (x : ℂ) θ).im / θ.im, (cayleyKernel (x : ℂ) θ).re / θ.im] := by
  rw [cauchyScore_apply, deriv_log_cauchy_loc, deriv_log_cauchy_scale,
    cayleyKernel_re_eq, cayleyKernel_im_eq]
  have him : θ.im ≠ 0 := θ.im_pos.ne'
  have hden : (x - θ.re) ^ 2 + θ.im ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change 2 * (x - θ.re) / ((x - θ.re) ^ 2 + θ.im ^ 2) =
      -(-2 * θ.im * (x - θ.re) / ((x - θ.re) ^ 2 + θ.im ^ 2)) / θ.im
    field_simp [him, hden]
  · change ((x - θ.re) ^ 2 - θ.im ^ 2) / (θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)) =
      (((x - θ.re) ^ 2 - θ.im ^ 2) / ((x - θ.re) ^ 2 + θ.im ^ 2)) / θ.im
    field_simp [him, hden]

/-- The log-likelihood score gradient `∑ j, cauchyScore (x j) α₀` vanishes at `α₀ : ℍ` if and
only if the complex likelihood equation `∑ j, cayleyKernel (x j : ℂ) α₀ = 0` holds. -/
theorem sum_cauchyScore_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) (α₀ : ℍ) :
    ∑ j : Fin n, cauchyScore (x j) α₀ = 0 ↔ ∑ j : Fin n, cayleyKernel (x j : ℂ) α₀ = 0 := by
  have him : α₀.im ≠ 0 := α₀.im_pos.ne'
  simp_rw [cauchyScore_eq_cayleyKernel]
  constructor
  · intro h
    have h0 : (∑ j : Fin n, WithLp.toLp 2
        ![-(cayleyKernel (x j : ℂ) α₀).im / α₀.im,
          (cayleyKernel (x j : ℂ) α₀).re / α₀.im]).ofLp 0 = 0 :=
      congrArg (fun v ↦ v.ofLp 0) h
    have h1 : (∑ j : Fin n, WithLp.toLp 2
        ![-(cayleyKernel (x j : ℂ) α₀).im / α₀.im,
          (cayleyKernel (x j : ℂ) α₀).re / α₀.im]).ofLp 1 = 0 :=
      congrArg (fun v ↦ v.ofLp 1) h
    rw [WithLp.ofLp_sum, Finset.sum_apply] at h0 h1
    simp only [Matrix.cons_val_zero] at h0
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div, neg_eq_zero, div_eq_zero_iff] at h0
    rw [← Finset.sum_div, div_eq_zero_iff] at h1
    apply Complex.ext
    · simpa [Complex.re_sum] using h1.resolve_right him
    · simpa [Complex.im_sum] using h0.resolve_right him
  · intro h
    have hre : ∑ j : Fin n, (cayleyKernel (x j : ℂ) α₀).re = 0 := by
      simpa [Complex.re_sum] using congrArg Complex.re h
    have him_sum : ∑ j : Fin n, (cayleyKernel (x j : ℂ) α₀).im = 0 := by
      simpa [Complex.im_sum] using congrArg Complex.im h
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    fin_cases i
    · simp [← Finset.sum_div, Finset.sum_neg_distrib, him_sum]
    · simp [← Finset.sum_div, hre]

/-- Directional derivative of `cauchyLogLikelihood x` along the horizontal line
`μ ↦ μ + i Im(α₀)` at `μ = Re(α₀)`. -/
theorem hasDerivAt_cauchyLogLikelihood_re {n : ℕ} (x : Fin n → ℝ) (α₀ : ℍ) :
    HasDerivAt
      (fun μ : ℝ ↦ cauchyLogLikelihood x
        ⟨(μ : ℂ) + (α₀.im : ℂ) * Complex.I, by simp [α₀.im_pos]⟩)
      (-(∑ j : Fin n, cayleyKernel (x j : ℂ) α₀).im / α₀.im) α₀.re := by
  have him : α₀.im ≠ 0 := α₀.im_pos.ne'
  have hfun :
      (fun μ : ℝ ↦ cauchyLogLikelihood x
        ⟨(μ : ℂ) + (α₀.im : ℂ) * Complex.I, by simp [α₀.im_pos]⟩) =
      fun μ : ℝ ↦ ∑ j : Fin n,
        Real.log (Real.pi⁻¹ * α₀.im * ((x j - μ) ^ 2 + α₀.im ^ 2)⁻¹) := by
    ext μ
    simp [cauchyLogLikelihood_apply, cauchyUHPPDFReal_apply]
  rw [hfun]
  have hterm : ∀ j : Fin n,
      HasDerivAt (fun μ : ℝ ↦ Real.log (Real.pi⁻¹ * α₀.im * ((x j - μ) ^ 2 + α₀.im ^ 2)⁻¹))
        (-(cayleyKernel (x j : ℂ) α₀).im / α₀.im) α₀.re := by
    intro j
    convert hasDerivAt_log_cauchy_loc_point (x j) α₀ using 1
    rw [cayleyKernel_im_eq]
    have hden_pos : 0 < (x j - α₀.re) ^ 2 + α₀.im ^ 2 := by positivity
    field_simp [him, hden_pos.ne']
  have hsum :
      HasDerivAt
        (fun μ : ℝ ↦ ∑ j : Fin n, Real.log (Real.pi⁻¹ * α₀.im * ((x j - μ) ^ 2 + α₀.im ^ 2)⁻¹))
        (∑ j : Fin n, -(cayleyKernel (x j : ℂ) α₀).im / α₀.im) α₀.re :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  convert hsum using 1
  simp [Complex.im_sum, Finset.sum_neg_distrib, ← Finset.sum_div]

/-- Directional derivative of `cauchyLogLikelihood x` along the vertical ray at `σ = Im(α₀)`
(clamped below by `Im(α₀) / 2 > 0` so the curve is globally defined on `ℝ`). -/
theorem hasDerivAt_cauchyLogLikelihood_im {n : ℕ} (x : Fin n → ℝ) (α₀ : ℍ) :
    HasDerivAt
      (fun σ : ℝ ↦ cauchyLogLikelihood x
        ⟨(α₀.re : ℂ) + ((max σ (α₀.im / 2) : ℝ) : ℂ) * Complex.I, by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          exact lt_of_lt_of_le (half_pos α₀.im_pos) (le_max_right _ _)⟩)
      ((∑ j : Fin n, cayleyKernel (x j : ℂ) α₀).re / α₀.im) α₀.im := by
  have him_pos : 0 < α₀.im := α₀.im_pos
  have him : α₀.im ≠ 0 := him_pos.ne'
  have hterm : ∀ j : Fin n,
      HasDerivAt (fun σ : ℝ ↦ Real.log (Real.pi⁻¹ * σ * ((x j - α₀.re) ^ 2 + σ ^ 2)⁻¹))
        ((cayleyKernel (x j : ℂ) α₀).re / α₀.im) α₀.im := by
    intro j
    convert hasDerivAt_log_cauchy_scale_point (x j) α₀ using 1
    rw [cayleyKernel_re_eq]
    have hden_pos : 0 < (x j - α₀.re) ^ 2 + α₀.im ^ 2 := by positivity
    field_simp [him, hden_pos.ne']
  have hsum :
      HasDerivAt
        (fun σ : ℝ ↦ ∑ j : Fin n, Real.log (Real.pi⁻¹ * σ * ((x j - α₀.re) ^ 2 + σ ^ 2)⁻¹))
        (∑ j : Fin n, (cayleyKernel (x j : ℂ) α₀).re / α₀.im) α₀.im :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hsum' :
      HasDerivAt
        (fun σ : ℝ ↦ ∑ j : Fin n, Real.log (Real.pi⁻¹ * σ * ((x j - α₀.re) ^ 2 + σ ^ 2)⁻¹))
        ((∑ j : Fin n, cayleyKernel (x j : ℂ) α₀).re / α₀.im) α₀.im := by
    convert hsum using 1
    simp [Complex.re_sum, ← Finset.sum_div]
  refine hsum'.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (half_lt_self him_pos)] with σ hσ
  have hmax : max σ (α₀.im / 2) = σ := max_eq_left hσ.le
  let pt : ℍ := ⟨(α₀.re : ℂ) + ((max σ (α₀.im / 2) : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact lt_of_lt_of_le (half_pos α₀.im_pos) (le_max_right _ _)⟩
  have hpt_re : pt.re = α₀.re := by change (pt : ℂ).re = α₀.re; simp [pt]
  have hpt_im : pt.im = σ := by change (pt : ℂ).im = σ; simp [pt, hmax]
  change cauchyLogLikelihood x pt = _
  simp [cauchyLogLikelihood_apply, cauchyUHPPDFReal_apply, hpt_re, hpt_im]

/-- Every local maximizer `α₀ : ℍ` of `cauchyLogLikelihood x` solves the complex likelihood
equation `∑ j, cayleyKernel (x j : ℂ) α₀ = 0`. -/
theorem sum_cayleyKernel_eq_zero_of_isLocalMax {n : ℕ} {x : Fin n → ℝ} {α₀ : ℍ}
    (hmax : IsLocalMax (cauchyLogLikelihood x) α₀) :
    ∑ j : Fin n, cayleyKernel (x j : ℂ) α₀ = 0 := by
  have him : α₀.im ≠ 0 := α₀.im_pos.ne'
  -- Horizontal slice
  let c₁ : ℝ → ℍ := fun μ ↦ ⟨(μ : ℂ) + (α₀.im : ℂ) * Complex.I, by simp [α₀.im_pos]⟩
  have hc₁_cont : Continuous c₁ := by
    dsimp [c₁]
    exact Continuous.upperHalfPlaneMk (Complex.continuous_ofReal.add continuous_const) _
  have hc₁_at : c₁ α₀.re = α₀ := by
    ext
    change (α₀.re : ℂ) + (α₀.im : ℂ) * Complex.I = (α₀ : ℂ)
    exact Complex.re_add_im (α₀ : ℂ)
  have hloc₁ : IsLocalMax (cauchyLogLikelihood x ∘ c₁) α₀.re := by
    rw [← hc₁_at] at hmax
    exact hmax.comp_continuous hc₁_cont.continuousAt
  have hd₁ : -(∑ j : Fin n, cayleyKernel (x j : ℂ) α₀).im / α₀.im = 0 := by
    rw [← (hasDerivAt_cauchyLogLikelihood_re x α₀).deriv]
    exact hloc₁.deriv_eq_zero
  -- Vertical slice
  let c₂ : ℝ → ℍ := fun σ ↦
    ⟨(α₀.re : ℂ) + ((max σ (α₀.im / 2) : ℝ) : ℂ) * Complex.I, by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact lt_of_lt_of_le (half_pos α₀.im_pos) (le_max_right _ _)⟩
  have hc₂_cont : Continuous c₂ := by
    dsimp [c₂]
    refine Continuous.upperHalfPlaneMk ?_ _
    fun_prop
  have hc₂_at : c₂ α₀.im = α₀ := by
    ext
    have hmax_eq : max α₀.im (α₀.im / 2) = α₀.im := max_eq_left (half_le_self α₀.im_pos.le)
    change (α₀.re : ℂ) + ((max α₀.im (α₀.im / 2) : ℝ) : ℂ) * Complex.I = (α₀ : ℂ)
    rw [hmax_eq]
    exact Complex.re_add_im (α₀ : ℂ)
  have hloc₂ : IsLocalMax (cauchyLogLikelihood x ∘ c₂) α₀.im := by
    rw [← hc₂_at] at hmax
    exact hmax.comp_continuous hc₂_cont.continuousAt
  have hd₂ : (∑ j : Fin n, cayleyKernel (x j : ℂ) α₀).re / α₀.im = 0 := by
    rw [← (hasDerivAt_cauchyLogLikelihood_im x α₀).deriv]
    exact hloc₂.deriv_eq_zero
  rw [div_eq_zero_iff] at hd₁ hd₂
  have him_zero : (∑ j : Fin n, cayleyKernel (x j : ℂ) α₀).im = 0 := by
    rcases hd₁ with h | h
    · linarith
    · exact absurd h him
  have hre_zero : (∑ j : Fin n, cayleyKernel (x j : ℂ) α₀).re = 0 :=
    hd₂.resolve_right him
  exact Complex.ext hre_zero him_zero

/-- Every global maximizer `α₀ : ℍ` of `cauchyLogLikelihood x` solves the complex likelihood
equation `∑ j, cayleyKernel (x j : ℂ) α₀ = 0`. -/
theorem sum_cayleyKernel_eq_zero_of_forall_le {n : ℕ} {x : Fin n → ℝ} {α₀ : ℍ}
    (hmax : ∀ α : ℍ, cauchyLogLikelihood x α ≤ cauchyLogLikelihood x α₀) :
    ∑ j : Fin n, cayleyKernel (x j : ℂ) α₀ = 0 :=
  sum_cayleyKernel_eq_zero_of_isLocalMax (Filter.Eventually.of_forall hmax)

/-! ### 4. Global uniqueness of roots via the Cayley disc identity -/

private theorem norm_cayleyKernel_uhp_lt_one (α₁ α₂ : ℍ) :
    ‖cayleyKernel (α₂ : ℂ) α₁‖ < 1 := by
  have hden_ne : (α₂ : ℂ) - starRingEnd ℂ (α₁ : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg α₂.im_pos.le α₁
  have hden_pos : 0 < ‖(α₂ : ℂ) - starRingEnd ℂ (α₁ : ℂ)‖ :=
    norm_pos_iff.mpr hden_ne
  rw [cayleyKernel_apply, norm_div, div_lt_one hden_pos]
  have hsq : ‖(α₂ : ℂ) - (α₁ : ℂ)‖ ^ 2 < ‖(α₂ : ℂ) - starRingEnd ℂ (α₁ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [α₁.im_pos, α₂.im_pos]
  nlinarith [norm_nonneg ((α₂ : ℂ) - (α₁ : ℂ)), hden_pos]

private theorem cayleyKernel_mobius_identity (x : ℝ) (α₁ α₂ : ℍ) :
    let u := cayleyKernel (x : ℂ) α₁
    let w := cayleyKernel (α₂ : ℂ) α₁
    cayleyKernel (x : ℂ) α₂ =
      ((1 - starRingEnd ℂ w) / (1 - w)) * ((u - w) / (1 - starRingEnd ℂ w * u)) := by
  dsimp only
  have hw_lt : ‖cayleyKernel (α₂ : ℂ) α₁‖ < 1 := norm_cayleyKernel_uhp_lt_one α₁ α₂
  have hw1 : 1 - cayleyKernel (α₂ : ℂ) α₁ ≠ 0 := by
    intro h
    have : cayleyKernel (α₂ : ℂ) α₁ = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw_lt
    exact lt_irrefl _ hw_lt
  have hwu1 : 1 - starRingEnd ℂ (cayleyKernel (α₂ : ℂ) α₁) * cayleyKernel (x : ℂ) α₁ ≠ 0 := by
    intro h
    have heq : starRingEnd ℂ (cayleyKernel (α₂ : ℂ) α₁) * cayleyKernel (x : ℂ) α₁ = 1 :=
      (sub_eq_zero.mp h).symm
    have hn : ‖starRingEnd ℂ (cayleyKernel (α₂ : ℂ) α₁) * cayleyKernel (x : ℂ) α₁‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, norm_cayleyKernel_ofReal, mul_one]
      exact hw_lt
    rw [heq, norm_one] at hn
    exact lt_irrefl _ hn
  have hx1 : (x : ℂ) - starRingEnd ℂ (α₁ : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x α₁
  have hx2 : (x : ℂ) - starRingEnd ℂ (α₂ : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero x α₂
  have hα21 : (α₂ : ℂ) - starRingEnd ℂ (α₁ : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg α₂.im_pos.le α₁
  have hα21c : starRingEnd ℂ (α₂ : ℂ) - (α₁ : ℂ) ≠ 0 := by
    intro h
    apply hα21
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have hα1_diff : (α₁ : ℂ) - starRingEnd ℂ (α₁ : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, sub_neg_eq_add,
      Complex.zero_im] at him
    linarith [α₁.im_pos]
  -- Expand `w` and `u` and verify cross-multiplied identity
  rw [div_mul_div_comm]
  have hden_prod :
      (1 - cayleyKernel (α₂ : ℂ) α₁) *
        (1 - starRingEnd ℂ (cayleyKernel (α₂ : ℂ) α₁) * cayleyKernel (x : ℂ) α₁) ≠ 0 :=
    mul_ne_zero hw1 hwu1
  rw [cayleyKernel_apply (x : ℂ) α₂, div_eq_div_iff hx2 hden_prod]
  simp only [cayleyKernel_apply, map_div₀, map_sub, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  field_simp [hx1, hx2, hα21, hα21c]
  ring

private theorem re_cayley_disc_term {ζ : ℂ} {ρ : ℝ} (hζ : ‖ζ‖ = ρ) (hρ : ρ < 1) :
    (((ζ - (ρ : ℂ) ^ 2) / (1 - ζ)) - ζ).re = -2 * ζ.im ^ 2 / ‖1 - ζ‖ ^ 2 := by
  have h1ζ : 1 - ζ ≠ 0 := by
    intro h
    have heq : ζ = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one] at hζ
    linarith
  have hns_ne : Complex.normSq (1 - ζ) ≠ 0 := (Complex.normSq_pos.mpr h1ζ).ne'
  have hρ_sq : ρ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← hζ, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsub : (ζ - (ρ : ℂ) ^ 2) / (1 - ζ) - ζ = (ζ ^ 2 - (ρ : ℂ) ^ 2) / (1 - ζ) := by
    field_simp [h1ζ]
    ring
  rw [hsub, Complex.div_re, Complex.sq_norm (1 - ζ), ← add_div]
  rw [div_eq_div_iff hns_ne hns_ne]
  have hre : (ζ ^ 2 - (ρ : ℂ) ^ 2).re = ζ.re ^ 2 - ζ.im ^ 2 - ρ ^ 2 := by
    simp [sq]
  have him : (ζ ^ 2 - (ρ : ℂ) ^ 2).im = 2 * ζ.re * ζ.im := by
    simp [sq]
    ring
  rw [hre, him]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  rw [hρ_sq]
  ring

private theorem cayleyKernel_ofReal_injective (α : ℍ) :
    Function.Injective (fun t : ℝ ↦ cayleyKernel (t : ℂ) α) := by
  intro t₁ t₂ h
  dsimp only at h
  have ht₁ : (t₁ : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero t₁ α
  have ht₂ : (t₂ : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero t₂ α
  rw [cayleyKernel_apply, cayleyKernel_apply, div_eq_div_iff ht₁ ht₂] at h
  have hdiff : ((t₁ : ℂ) - (t₂ : ℂ)) * ((α : ℂ) - starRingEnd ℂ (α : ℂ)) = 0 := by
    linear_combination h
  have hα : (α : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, sub_neg_eq_add,
      Complex.zero_im] at him
    linarith [α.im_pos]
  have ht_eq : (t₁ : ℂ) = (t₂ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hα)
  exact Complex.ofReal_injective ht_eq

/-- **Global uniqueness of the Cauchy likelihood equation**: if `x : Fin n → ℝ` takes at least
`3` distinct values and `α₁, α₂ : ℍ` both satisfy `∑ j, cayleyKernel (x j : ℂ) αₖ = 0`, then
`α₁ = α₂`. -/
theorem eq_of_sum_cayleyKernel_eq_zero {n : ℕ} {x : Fin n → ℝ}
    (hcard : 3 ≤ (Finset.univ.image x).card) {α₁ α₂ : ℍ}
    (h₁ : ∑ j : Fin n, cayleyKernel (x j : ℂ) α₁ = 0)
    (h₂ : ∑ j : Fin n, cayleyKernel (x j : ℂ) α₂ = 0) : α₁ = α₂ := by
  classical
  by_contra hne
  let w : ℂ := cayleyKernel (α₂ : ℂ) α₁
  let ρ : ℝ := ‖w‖
  have hρ_lt : ρ < 1 := norm_cayleyKernel_uhp_lt_one α₁ α₂
  have hw_ne : w ≠ 0 := by
    change cayleyKernel (α₂ : ℂ) α₁ ≠ 0
    rw [cayleyKernel_apply]
    exact div_ne_zero (sub_ne_zero.mpr fun hc ↦ hne (UpperHalfPlane.ext hc.symm))
      (sub_conj_ne_zero_of_im_nonneg α₂.im_pos.le α₁)
  have hconj_w_ne : starRingEnd ℂ w ≠ 0 := star_ne_zero.mpr hw_ne
  have hw1 : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    have : ρ = 1 := by simp [ρ, this]
    linarith
  have hcw1 : 1 - starRingEnd ℂ w ≠ 0 := by
    intro h
    have : starRingEnd ℂ w = 1 := (sub_eq_zero.mp h).symm
    have : ρ = 1 := by
      calc
        ρ = ‖starRingEnd ℂ w‖ := (Complex.norm_conj w).symm
        _ = 1 := by rw [this, norm_one]
    linarith
  have hsum_disc :
      ∑ j : Fin n,
        (cayleyKernel (x j : ℂ) α₁ - w) /
          (1 - starRingEnd ℂ w * cayleyKernel (x j : ℂ) α₁) = 0 := by
    have hid :
        ∑ j : Fin n, cayleyKernel (x j : ℂ) α₂ =
          ((1 - starRingEnd ℂ w) / (1 - w)) *
            ∑ j : Fin n,
              (cayleyKernel (x j : ℂ) α₁ - w) /
                (1 - starRingEnd ℂ w * cayleyKernel (x j : ℂ) α₁) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ cayleyKernel_mobius_identity (x j) α₁ α₂
    rw [h₂] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left (div_ne_zero hcw1 hw1)
  let ζ : Fin n → ℂ := fun j ↦ starRingEnd ℂ w * cayleyKernel (x j : ℂ) α₁
  have hζ_norm : ∀ j : Fin n, ‖ζ j‖ = ρ := by
    intro j
    simp [ζ, ρ, norm_cayleyKernel_ofReal]
  have hζ_sum : ∑ j : Fin n, ζ j = 0 := by
    simp only [ζ, ← Finset.mul_sum, h₁, mul_zero]
  have hcw_mul_w : starRingEnd ℂ w * w = (ρ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj']
  have hζ_eq :
      ∑ j : Fin n, (((ζ j - (ρ : ℂ) ^ 2) / (1 - ζ j)) - ζ j) = 0 := by
    rw [Finset.sum_sub_distrib, hζ_sum, sub_zero]
    have hmul :
        starRingEnd ℂ w *
          ∑ j : Fin n,
            (cayleyKernel (x j : ℂ) α₁ - w) /
              (1 - starRingEnd ℂ w * cayleyKernel (x j : ℂ) α₁) = 0 := by
      rw [hsum_disc, mul_zero]
    rw [Finset.mul_sum] at hmul
    convert hmul using 2 with j
    dsimp [ζ]
    rw [← mul_div_assoc, mul_sub, hcw_mul_w]
  have hre_sum :
      ∑ j : Fin n, (-2 * (ζ j).im ^ 2 / ‖1 - ζ j‖ ^ 2) = 0 := by
    have hre0 : (∑ j : Fin n, (((ζ j - (ρ : ℂ) ^ 2) / (1 - ζ j)) - ζ j)).re = 0 := by
      rw [hζ_eq, Complex.zero_re]
    rw [Complex.re_sum] at hre0
    rw [← hre0]
    exact Finset.sum_congr rfl fun j _ ↦ (re_cayley_disc_term (hζ_norm j) hρ_lt).symm
  have hnonneg :
      ∑ j : Fin n, (2 * (ζ j).im ^ 2 / ‖1 - ζ j‖ ^ 2) = 0 := by
    have : -(∑ j : Fin n, (-2 * (ζ j).im ^ 2 / ‖1 - ζ j‖ ^ 2)) = 0 := by
      rw [hre_sum, neg_zero]
    rw [← Finset.sum_neg_distrib] at this
    convert this using 2 with j
    ring
  have him_zero : ∀ j : Fin n, (ζ j).im = 0 := by
    intro j
    have hterm0 : 2 * (ζ j).im ^ 2 / ‖1 - ζ j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by positivity)).mp hnonneg j
        (Finset.mem_univ j)
    have h1ζ : 1 - ζ j ≠ 0 := by
      intro h0
      have : ζ j = 1 := (sub_eq_zero.mp h0).symm
      have hn := hζ_norm j
      rw [this, norm_one] at hn
      linarith
    have hnum0 : 2 * (ζ j).im ^ 2 = 0 :=
      (div_eq_zero_iff.mp hterm0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1ζ))
    nlinarith
  have hζ_mem : ∀ j : Fin n, ζ j ∈ ({(ρ : ℂ), -(ρ : ℂ)} : Finset ℂ) := by
    intro j
    have hsq : (ζ j).re ^ 2 = ρ ^ 2 := by
      have hn : (ζ j).re ^ 2 + (ζ j).im ^ 2 = ρ ^ 2 := by
        rw [← hζ_norm j, Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [him_zero j] at hn
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hre | hre
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      exact Complex.ext (by simp [hre]) (by simp [him_zero j])
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      exact Complex.ext (by simp [hre]) (by simp [him_zero j])
  have hinj_map : Function.Injective (fun t : ℝ ↦ starRingEnd ℂ w * cayleyKernel (t : ℂ) α₁) :=
    (mul_right_injective₀ hconj_w_ne).comp (cayleyKernel_ofReal_injective α₁)
  have hcard_eq : (Finset.univ.image ζ).card = (Finset.univ.image x).card := by
    have hcomp :
        Finset.univ.image ζ =
          (Finset.univ.image x).image (fun t : ℝ ↦ starRingEnd ℂ w * cayleyKernel (t : ℂ) α₁) := by
      rw [Finset.image_image]
      rfl
    rw [hcomp, Finset.card_image_of_injective _ hinj_map]
  have hsub_two : Finset.univ.image ζ ⊆ {(ρ : ℂ), -(ρ : ℂ)} := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, -, rfl⟩
    exact hζ_mem j
  have hle2 : (Finset.univ.image ζ).card ≤ 2 :=
    (Finset.card_le_card hsub_two).trans ((Finset.card_insert_le _ _).trans (by simp))
  omega

/-- Under `HasSubhalfMultiplicity x`, the complex likelihood equation
`∑ j, cayleyKernel (x j : ℂ) α = 0` has a unique solution in `ℍ`. -/
theorem existsUnique_sum_cayleyKernel_eq_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) :
    ∃! α : ℍ, ∑ j : Fin n, cayleyKernel (x j : ℂ) α = 0 := by
  rcases exists_forall_cauchyLogLikelihood_le hx with ⟨α₀, hmax⟩
  refine ⟨α₀, sum_cayleyKernel_eq_zero_of_forall_le hmax, fun α hα ↦ ?_⟩
  exact eq_of_sum_cayleyKernel_eq_zero (three_le_card_image_of_hasSubhalfMultiplicity hx)
    hα (sum_cayleyKernel_eq_zero_of_forall_le hmax)

/-- Under `HasSubhalfMultiplicity x`, `cauchyMLETuple n x` solves the complex likelihood
equation `∑ j, cayleyKernel (x j : ℂ) (cauchyMLETuple n x) = 0`. -/
theorem sum_cayleyKernel_cauchyMLETuple {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) :
    ∑ j : Fin n, cayleyKernel (x j : ℂ) (cauchyMLETuple n x) = 0 :=
  cauchyMLETuple_spec hx (existsUnique_sum_cayleyKernel_eq_zero hx).exists

/-- Under `HasSubhalfMultiplicity x`, `α = cauchyMLETuple n x` if and only if
`∑ j, cayleyKernel (x j : ℂ) α = 0`. -/
theorem eq_cauchyMLETuple_iff_sum_cayleyKernel_eq_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) (α : ℍ) :
    α = cauchyMLETuple n x ↔ ∑ j : Fin n, cayleyKernel (x j : ℂ) α = 0 := by
  constructor
  · rintro rfl
    exact sum_cayleyKernel_cauchyMLETuple hx
  · intro hα
    exact eq_of_sum_cayleyKernel_eq_zero (three_le_card_image_of_hasSubhalfMultiplicity hx)
      hα (sum_cayleyKernel_cauchyMLETuple hx)

/-- Under `HasSubhalfMultiplicity x`, `cauchyMLETuple n x` is a global maximizer of
`cauchyLogLikelihood x`. -/
theorem cauchyLogLikelihood_le_cauchyMLETuple {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) (α : ℍ) :
    cauchyLogLikelihood x α ≤ cauchyLogLikelihood x (cauchyMLETuple n x) := by
  rcases exists_forall_cauchyLogLikelihood_le hx with ⟨α₀, hmax⟩
  have hα₀ : α₀ = cauchyMLETuple n x :=
    (eq_cauchyMLETuple_iff_sum_cayleyKernel_eq_zero hx α₀).mpr
      (sum_cayleyKernel_eq_zero_of_forall_le hmax)
  rw [← hα₀]
  exact hmax α

/-- Under `HasSubhalfMultiplicity x`, `cauchyMLETuple n x` is the strict unique global maximizer
of `cauchyLogLikelihood x` on `ℍ`. -/
theorem cauchyLogLikelihood_lt_cauchyMLETuple {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) {α : ℍ} (hα : α ≠ cauchyMLETuple n x) :
    cauchyLogLikelihood x α < cauchyLogLikelihood x (cauchyMLETuple n x) := by
  refine lt_of_le_of_ne (cauchyLogLikelihood_le_cauchyMLETuple hx α) fun heq ↦ hα ?_
  have hmax : ∀ β : ℍ, cauchyLogLikelihood x β ≤ cauchyLogLikelihood x α := by
    intro β
    rw [heq]
    exact cauchyLogLikelihood_le_cauchyMLETuple hx β
  exact (eq_cauchyMLETuple_iff_sum_cayleyKernel_eq_zero hx α).mpr
    (sum_cayleyKernel_eq_zero_of_forall_le hmax)

/-- Under `HasSubhalfMultiplicity x`, `α` globally maximizes `cauchyLogLikelihood x` on `ℍ` if
and only if `α = cauchyMLETuple n x`. -/
theorem forall_cauchyLogLikelihood_le_iff {n : ℕ} {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) (α : ℍ) :
    (∀ β : ℍ, cauchyLogLikelihood x β ≤ cauchyLogLikelihood x α) ↔ α = cauchyMLETuple n x := by
  constructor
  · intro hmax
    exact (eq_cauchyMLETuple_iff_sum_cayleyKernel_eq_zero hx α).mpr
      (sum_cayleyKernel_eq_zero_of_forall_le hmax)
  · rintro rfl β
    exact cauchyLogLikelihood_le_cauchyMLETuple hx β

/-! ### 5. Continuity, Borel measurability, and almost-sure likelihood equation -/

/-- `cauchyMLETuple n` is continuous on the open set
`{x : Fin n → ℝ | HasSubhalfMultiplicity x}`. -/
theorem continuousOn_cauchyMLETuple (n : ℕ) :
    ContinuousOn (cauchyMLETuple n) {x : Fin n → ℝ | HasSubhalfMultiplicity x} := by
  rw [(isOpen_hasSubhalfMultiplicity n).continuousOn_iff]
  intro x₀ hx₀
  let θ₀ : ℍ := cauchyMLETuple n x₀
  let M : ℝ := cauchyLogLikelihood x₀ θ₀ - 1
  rcases exists_compact_uniform_coercive hx₀ M with ⟨r, hr, hball_sub, K, hK, hcoerc⟩
  have hcont_at_θ₀ : Continuous (fun x : Fin n → ℝ ↦ cauchyLogLikelihood x θ₀) := by
    simp only [cauchyLogLikelihood_apply, cauchyUHPPDFReal_apply]
    have hterm : ∀ j : Fin n,
        Continuous (fun x : Fin n → ℝ ↦
          Real.log (Real.pi⁻¹ * θ₀.im * ((x j - θ₀.re) ^ 2 + θ₀.im ^ 2)⁻¹)) := by
      intro j
      refine Continuous.log ?_ fun x ↦
        (mul_pos (mul_pos (inv_pos.mpr Real.pi_pos) θ₀.im_pos)
          (inv_pos.mpr (by positivity))).ne'
      refine continuous_const.mul (Continuous.inv₀ ?_ fun x ↦ by positivity)
      exact (((continuous_apply j).sub continuous_const).pow 2).add continuous_const
    fun_prop
  have hev_mem_K : ∀ᶠ x in 𝓝 x₀, cauchyMLETuple n x ∈ K := by
    have hev_ball : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ r := Metric.ball_mem_nhds x₀ hr
    have hev_gt : ∀ᶠ x in 𝓝 x₀, M < cauchyLogLikelihood x θ₀ :=
      hcont_at_θ₀.continuousAt.eventually (lt_mem_nhds (by dsimp [M]; linarith))
    filter_upwards [hev_ball, hev_gt] with x hx hgt
    by_contra hnotK
    have hlt : cauchyLogLikelihood x (cauchyMLETuple n x) < M := hcoerc x hx _ hnotK
    have hle : cauchyLogLikelihood x θ₀ ≤ cauchyLogLikelihood x (cauchyMLETuple n x) :=
      cauchyLogLikelihood_le_cauchyMLETuple (hball_sub hx) θ₀
    linarith
  have hjoint_cont :
      Continuous (fun p : (Fin n → ℝ) × ℍ ↦ ∑ j : Fin n, cayleyKernel (p.1 j : ℂ) p.2) := by
    have hterm : ∀ j : Fin n,
        Continuous (fun p : (Fin n → ℝ) × ℍ ↦ cayleyKernel (p.1 j : ℂ) p.2) := by
      intro j
      simp only [cayleyKernel_apply]
      have hnum : Continuous (fun p : (Fin n → ℝ) × ℍ ↦ (p.1 j : ℂ) - (p.2 : ℂ)) :=
        (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).sub
          (UpperHalfPlane.continuous_coe.comp continuous_snd)
      have hden :
          Continuous (fun p : (Fin n → ℝ) × ℍ ↦ (p.1 j : ℂ) - starRingEnd ℂ (p.2 : ℂ)) :=
        (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).sub
          (Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp continuous_snd))
      exact hnum.div hden fun p ↦ ofReal_sub_conj_ne_zero (p.1 j) p.2
    fun_prop
  rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
  intro u hu
  change Tendsto (fun k ↦ cauchyMLETuple n (u k)) atTop (𝓝 θ₀)
  by_contra hnot_tendsto
  rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot_tendsto
  rcases hnot_tendsto with ⟨V, hV, hfreq⟩
  rcases mem_nhds_iff.mp hV with ⟨W, hWV, hWopen, hθ₀W⟩
  have hfreqW : ∃ᶠ k in atTop, cauchyMLETuple n (u k) ∉ W :=
    hfreq.mono fun k hk hmemW ↦ hk (hWV hmemW)
  have hev_uK : ∀ᶠ k in atTop, cauchyMLETuple n (u k) ∈ K := hu.eventually hev_mem_K
  have hev_umult : ∀ᶠ k in atTop, HasSubhalfMultiplicity (u k) :=
    hu.eventually ((isOpen_hasSubhalfMultiplicity n).mem_nhds hx₀)
  have hfreqKW :
      ∃ᶠ k in atTop,
        cauchyMLETuple n (u k) ∈ K \ W ∧ HasSubhalfMultiplicity (u k) :=
    (hfreqW.and_eventually (hev_uK.and hev_umult)).mono fun k ⟨hnW, hK', hm⟩ ↦
      ⟨⟨hK', hnW⟩, hm⟩
  rcases Filter.extraction_of_frequently_atTop hfreqKW with ⟨φ, hφ_mono, hφ_prop⟩
  have hKW_compact : IsCompact (K \ W) := hK.diff hWopen
  rcases hKW_compact.tendsto_subseq (fun m ↦ (hφ_prop m).1) with
    ⟨α_star, hα_mem, ψ, hψ_mono, hψ_lim⟩
  have hu_sub : Tendsto (fun m ↦ u (φ (ψ m))) atTop (𝓝 x₀) :=
    hu.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hpair_lim :
      Tendsto (fun m ↦ (u (φ (ψ m)), cauchyMLETuple n (u (φ (ψ m)))))
        atTop (𝓝 (x₀, α_star)) :=
    hu_sub.prodMk_nhds hψ_lim
  have hsum_lim :
      Tendsto (fun m ↦ ∑ j : Fin n, cayleyKernel (u (φ (ψ m)) j : ℂ)
        (cauchyMLETuple n (u (φ (ψ m))))) atTop
        (𝓝 (∑ j : Fin n, cayleyKernel (x₀ j : ℂ) α_star)) :=
    (hjoint_cont.tendsto (x₀, α_star)).comp hpair_lim
  have hsum_zero_seq :
      (fun m ↦ ∑ j : Fin n, cayleyKernel (u (φ (ψ m)) j : ℂ)
        (cauchyMLETuple n (u (φ (ψ m))))) = fun _ ↦ (0 : ℂ) := by
    ext m
    exact sum_cayleyKernel_cauchyMLETuple (hφ_prop (ψ m)).2
  rw [hsum_zero_seq] at hsum_lim
  have hstar_zero : ∑ j : Fin n, cayleyKernel (x₀ j : ℂ) α_star = 0 :=
    tendsto_nhds_unique hsum_lim tendsto_const_nhds
  have hstar_eq : α_star = θ₀ :=
    (eq_cauchyMLETuple_iff_sum_cayleyKernel_eq_zero hx₀ α_star).mpr hstar_zero
  exact hα_mem.2 (hstar_eq ▸ hθ₀W)

/-- `cauchyMLETuple n : (Fin n → ℝ) → ℍ` is Borel-measurable for every `n : ℕ`. -/
theorem measurable_cauchyMLETuple (n : ℕ) : Measurable (cauchyMLETuple n) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  let U : Set (Fin n → ℝ) := {x | HasSubhalfMultiplicity x}
  have hU : IsOpen U := isOpen_hasSubhalfMultiplicity n
  have hpart :
      cauchyMLETuple n ⁻¹' V =
        (U ∩ cauchyMLETuple n ⁻¹' V) ∪ (Uᶜ ∩ cauchyMLETuple n ⁻¹' V) := by
    rw [← union_inter_distrib_right, union_compl_self, univ_inter]
  rw [hpart]
  refine MeasurableSet.union ?_ ?_
  · exact ((continuousOn_cauchyMLETuple n).isOpen_inter_preimage hU hV).measurableSet
  · by_cases hI : UpperHalfPlane.I ∈ V
    · have heq : Uᶜ ∩ cauchyMLETuple n ⁻¹' V = Uᶜ := by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, mem_preimage, and_iff_left_iff_imp]
        intro hx
        rw [cauchyMLETuple_of_not_hasSubhalfMultiplicity hx]
        exact hI
      rw [heq]
      exact hU.measurableSet.compl
    · have heq : Uᶜ ∩ cauchyMLETuple n ⁻¹' V = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false, iff_false,
          not_and]
        intro hx
        rw [cauchyMLETuple_of_not_hasSubhalfMultiplicity hx]
        exact hI
      rw [heq]
      exact MeasurableSet.empty

/-- `cauchyMLE X n : Ω → ℍ` is measurable whenever `X 0, …, X (n - 1)` are measurable. -/
theorem measurable_cauchyMLE_of_lt {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (n : ℕ) (hX : ∀ j < n, Measurable (X j)) : Measurable (cauchyMLE X n) := by
  rw [cauchyMLE_def]
  exact (measurable_cauchyMLETuple n).comp (measurable_pi_iff.mpr fun j ↦ hX j.1 j.2)

/-- `cauchyMLE X n : Ω → ℍ` is measurable whenever every `X j` is measurable. -/
theorem measurable_cauchyMLE {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (n : ℕ) (hX : ∀ j, Measurable (X j)) : Measurable (cauchyMLE X n) :=
  measurable_cauchyMLE_of_lt n fun j _ ↦ hX j

/-- Every Cauchy distribution `cauchyUHP θ` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassCauchyUHP (θ : ℍ) : NullSingletonClass (cauchyUHP θ) := by
  refine ⟨fun x ↦ ?_⟩
  rw [cauchyUHP_eq_withDensity]
  exact withDensity_absolutelyContinuous volume (cauchyUHPPDF θ) (measure_singleton x)

/-- Under i.i.d. observations `X_j ~ cauchyUHP θ`, the first `n` observations are almost surely
pairwise distinct, and for `n ≥ 3` they almost surely satisfy `HasSubhalfMultiplicity`. -/
theorem ae_injective_and_hasSubhalfMultiplicity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {θ : ℍ} {n : ℕ} (hn : 3 ≤ n)
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᵐ ω ∂P,
      Function.Injective (fun j : Fin n ↦ X j ω) ∧
        HasSubhalfMultiplicity (fun j : Fin n ↦ X j ω) := by
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) (hlaw 0).map_eq
    rwa [Measure.map_apply_of_aemeasurable (hlaw 0).aemeasurable MeasurableSet.univ,
      measure_univ, preimage_univ] at h1
  have hpair : ∀ j k : Fin n, j ≠ k → ∀ᵐ ω ∂P, X j ω ≠ X k ω := by
    intro j k hjk
    have hval_ne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
    have hind_jk : IndepFun (X j) (X k) P := hind.indepFun hval_ne
    have hlaw_prod :
        HasLaw (fun ω ↦ (X j ω, X k ω)) ((cauchyUHP θ).prod (cauchyUHP θ)) P :=
      hind_jk.hasLaw_prod (hlaw j) (hlaw k)
    let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hdiag_meas : MeasurableSet diag :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hdiag_null : ((cauchyUHP θ).prod (cauchyUHP θ)) diag = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      have hsec : ∀ x : ℝ, cauchyUHP θ (Prod.mk x ⁻¹' diag) = 0 := by
        intro x
        have : Prod.mk x ⁻¹' diag = {x} := by
          ext y
          simp [diag, eq_comm]
        rw [this, measure_singleton]
      simp [hsec]
    rw [ae_iff]
    have hpre : {ω | ¬ X j ω ≠ X k ω} = (fun ω ↦ (X j ω, X k ω)) ⁻¹' diag := by
      ext ω
      simp [diag]
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw_prod.aemeasurable hdiag_meas,
      hlaw_prod.map_eq]
    exact hdiag_null
  have hall : ∀ᵐ ω ∂P, ∀ j k : Fin n, j ≠ k → X j ω ≠ X k ω := by
    simp_rw [ae_all_iff]
    exact fun j k hjk ↦ hpair j k hjk
  filter_upwards [hall] with ω hω
  have hinj : Function.Injective (fun j : Fin n ↦ X j ω) := by
    intro j k heq
    by_contra hne
    exact hω j k hne heq
  exact ⟨hinj, hasSubhalfMultiplicity_of_injective hn hinj⟩

/-- For `n ≥ 3` and i.i.d. observations `X_j ~ cauchyUHP θ`, `cauchyMLE X n` almost surely
solves `∑ j : Fin n, cayleyKernel (X j ω : ℂ) (cauchyMLE X n ω) = 0`. -/
theorem ae_sum_cayleyKernel_cauchyMLE_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {θ : ℍ} {n : ℕ} (hn : 3 ≤ n)
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᵐ ω ∂P, ∑ j : Fin n, cayleyKernel (X j ω : ℂ) (cauchyMLE X n ω) = 0 := by
  filter_upwards [ae_injective_and_hasSubhalfMultiplicity hn hind hlaw] with ω ⟨_, hmult⟩
  rw [cauchyMLE_apply]
  exact sum_cayleyKernel_cauchyMLETuple hmult

/-! ### 6. Affine equivariance and law invariance -/

/-- Positive affine transformation `z ↦ t z + y` on the upper half-plane `ℍ` (`t > 0`, `y ∈ ℝ`). -/
noncomputable def affineUHP (t : ℝ) (ht : 0 < t) (y : ℝ) (z : ℍ) : ℍ :=
  ⟨(t : ℂ) * (z : ℂ) + (y : ℂ), by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_im, zero_mul, add_zero, add_zero]
    exact mul_pos ht z.im_pos⟩

@[simp]
theorem coe_affineUHP (t : ℝ) (ht : 0 < t) (y : ℝ) (z : ℍ) :
    (affineUHP t ht y z : ℂ) = (t : ℂ) * (z : ℂ) + (y : ℂ) := by rfl

@[simp]
theorem re_affineUHP (t : ℝ) (ht : 0 < t) (y : ℝ) (z : ℍ) :
    (affineUHP t ht y z).re = t * z.re + y := by
  change ((t : ℂ) * (z : ℂ) + (y : ℂ)).re = t * z.re + y
  simp

@[simp]
theorem im_affineUHP (t : ℝ) (ht : 0 < t) (y : ℝ) (z : ℍ) :
    (affineUHP t ht y z).im = t * z.im := by
  change ((t : ℂ) * (z : ℂ) + (y : ℂ)).im = t * z.im
  simp

/-- Invariance of `cayleyKernel` under simultaneous positive affine action on `ℝ` and `ℍ`. -/
theorem cayleyKernel_affine {t : ℝ} (ht : 0 < t) (y x : ℝ) (z : ℍ) :
    cayleyKernel ((t * x + y : ℝ) : ℂ) (affineUHP t ht y z) = cayleyKernel (x : ℂ) z := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [cayleyKernel_apply, cayleyKernel_apply, coe_affineUHP]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul, Complex.conj_ofReal]
  have hnum_eq :
      (t : ℂ) * (x : ℂ) + (y : ℂ) - ((t : ℂ) * (z : ℂ) + (y : ℂ)) =
        (t : ℂ) * ((x : ℂ) - (z : ℂ)) := by ring
  have hden_eq :
      (t : ℂ) * (x : ℂ) + (y : ℂ) - ((t : ℂ) * starRingEnd ℂ (z : ℂ) + (y : ℂ)) =
        (t : ℂ) * ((x : ℂ) - starRingEnd ℂ (z : ℂ)) := by ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ ht_ne]

/-- Invariance of `HasSubhalfMultiplicity` under positive affine transformations of the sample. -/
theorem hasSubhalfMultiplicity_affine_iff {n : ℕ} {t : ℝ} (ht : 0 < t) (y : ℝ)
    (x : Fin n → ℝ) :
    HasSubhalfMultiplicity (fun j : Fin n ↦ t * x j + y) ↔ HasSubhalfMultiplicity x := by
  rw [hasSubhalfMultiplicity_iff, hasSubhalfMultiplicity_iff]
  have ht_ne : t ≠ 0 := ht.ne'
  constructor
  · intro h a
    have hfilt :
        (Finset.univ.filter (fun j : Fin n ↦ x j = a)) =
          Finset.univ.filter (fun j : Fin n ↦ t * x j + y = t * a + y) := by
      ext j
      simp [ht_ne]
    rw [hfilt]
    exact h (t * a + y)
  · intro h b
    have hfilt :
        (Finset.univ.filter (fun j : Fin n ↦ t * x j + y = b)) =
          Finset.univ.filter (fun j : Fin n ↦ x j = (b - y) / t) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        rw [← hj]
        field_simp [ht_ne]
        ring
      · intro hj
        rw [hj]
        field_simp [ht_ne]
        ring
    rw [hfilt]
    exact h ((b - y) / t)

/-- Maximum-likelihood characterization under positive affine transformations: for `t > 0` and
`y ∈ ℝ`, `z` maximizes `cauchyLogLikelihood x` if and only if `t z + y` maximizes
`cauchyLogLikelihood (fun j ↦ t * x j + y)`. -/
theorem forall_cauchyLogLikelihood_affine_le_iff {n : ℕ} {t : ℝ} (ht : 0 < t) (y : ℝ)
    (x : Fin n → ℝ) (z : ℍ) :
    (∀ β : ℍ, cauchyLogLikelihood (fun j ↦ t * x j + y) β ≤
      cauchyLogLikelihood (fun j ↦ t * x j + y) (affineUHP t ht y z)) ↔
      (∀ β : ℍ, cauchyLogLikelihood x β ≤ cauchyLogLikelihood x z) := by
  have ht_ne : t ≠ 0 := ht.ne'
  have hshift : ∀ w : ℍ,
      cauchyLogLikelihood (fun j ↦ t * x j + y) (affineUHP t ht y w) =
        cauchyLogLikelihood x w - (n : ℝ) * Real.log t := by
    intro w
    simp only [cauchyLogLikelihood_apply]
    have hterm : ∀ j : Fin n,
        Real.log (cauchyUHPPDFReal (affineUHP t ht y w) (t * x j + y)) =
          Real.log (cauchyUHPPDFReal w (x j)) - Real.log t := by
      intro j
      rw [cauchyUHPPDFReal_apply, cauchyUHPPDFReal_apply, re_affineUHP, im_affineUHP]
      have hsq : (t * x j + y - (t * w.re + y)) ^ 2 + (t * w.im) ^ 2 =
          t ^ 2 * ((x j - w.re) ^ 2 + w.im ^ 2) := by ring
      rw [hsq]
      have hden_pos : 0 < (x j - w.re) ^ 2 + w.im ^ 2 := by positivity
      have heq :
          Real.pi⁻¹ * (t * w.im) * (t ^ 2 * ((x j - w.re) ^ 2 + w.im ^ 2))⁻¹ =
            (Real.pi⁻¹ * w.im * ((x j - w.re) ^ 2 + w.im ^ 2)⁻¹) / t := by
        field_simp [Real.pi_ne_zero, ht_ne, hden_pos.ne']
      rw [heq, Real.log_div ?_ ht_ne]
      exact (mul_pos (mul_pos (inv_pos.mpr Real.pi_pos) w.im_pos) (inv_pos.mpr hden_pos)).ne'
    simp_rw [hterm]
    simp [Finset.sum_sub_distrib]
  constructor
  · intro h β
    have := h (affineUHP t ht y β)
    rw [hshift β, hshift z] at this
    linarith
  · intro h β
    let w : ℍ := affineUHP t⁻¹ (inv_pos.mpr ht) (-y / t) β
    have hw : affineUHP t ht y w = β := by
      ext
      simp only [coe_affineUHP, w, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_neg]
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
      field_simp [htc]
      ring
    rw [← hw, hshift w, hshift z]
    linarith [h w]

/-- **Affine equivariance of `cauchyMLETuple`**: under `HasSubhalfMultiplicity x`,
`cauchyMLETuple n (fun j ↦ t * x j + y) = affineUHP t ht y (cauchyMLETuple n x)`. -/
theorem cauchyMLETuple_affine {n : ℕ} {t : ℝ} (ht : 0 < t) (y : ℝ) {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) :
    cauchyMLETuple n (fun j ↦ t * x j + y) =
      affineUHP t ht y (cauchyMLETuple n x) := by
  have hx' : HasSubhalfMultiplicity (fun j : Fin n ↦ t * x j + y) :=
    (hasSubhalfMultiplicity_affine_iff ht y x).mpr hx
  symm
  rw [eq_cauchyMLETuple_iff_sum_cayleyKernel_eq_zero hx']
  simp_rw [cayleyKernel_affine ht y _ (cauchyMLETuple n x)]
  exact sum_cayleyKernel_cauchyMLETuple hx

/-- Complex-valued affine equivariance of `cauchyMLETuple`: for `t > 0`, `y ∈ ℝ`, and
`HasSubhalfMultiplicity x`,
`(cauchyMLETuple n (fun j ↦ t * x j + y) : ℂ) = (t : ℂ) * (cauchyMLETuple n x : ℂ) + y`. -/
theorem coe_cauchyMLETuple_affine {n : ℕ} {t : ℝ} (ht : 0 < t) (y : ℝ) {x : Fin n → ℝ}
    (hx : HasSubhalfMultiplicity x) :
    (cauchyMLETuple n (fun j ↦ t * x j + y) : ℂ) =
      (t : ℂ) * (cauchyMLETuple n x : ℂ) + (y : ℂ) := by
  rw [cauchyMLETuple_affine ht y hx, coe_affineUHP]

/-- Under `Z ~ cauchyUHP UpperHalfPlane.I`, `t * Z + y` has law `cauchyUHP ⟨y + t i, _⟩`. -/
theorem hasLaw_affine_cauchyUHP_I {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {Z : Ω → ℝ}
    {t : ℝ} (ht : 0 < t) (y : ℝ) (hZ : HasLaw Z (cauchyUHP UpperHalfPlane.I) Q) :
    HasLaw (fun ω ↦ t * Z ω + y) (cauchyUHP (affineUHP t ht y UpperHalfPlane.I)) Q := by
  have hI : cauchyUHP UpperHalfPlane.I = ProbabilityTheory.cauchyMeasure 0 1 := by
    rw [cauchyUHP_def]
    congr 1
    ext
    rw [coe_cauchyScale]
    exact UpperHalfPlane.I_im
  rw [hI] at hZ
  have haff := TauCeti.Probability.hasLaw_affine_cauchyMeasure (a := y) (b := t) hZ
  have hfun : (fun ω ↦ y + t * Z ω) = (fun ω ↦ t * Z ω + y) := by
    ext ω
    ring
  rw [hfun] at haff
  convert haff using 1
  rw [cauchyUHP_def]
  congr 1
  · rw [re_affineUHP]
    change t * Complex.I.re + y = y + t * 0
    simp
  · ext
    rw [coe_cauchyScale, im_affineUHP]
    change t * Complex.I.im = ‖t‖ * 1
    simp [Real.norm_eq_abs, abs_of_pos ht]

/-- **Law invariance of `cauchyMLE`**: for `n ≥ 3`, if `X` is an i.i.d. sequence with law
`cauchyUHP θ` under `P` and `Z` is an i.i.d. sequence with standard Cauchy law
`cauchyUHP UpperHalfPlane.I` under `Q`, then `((cauchyMLE X n ω : ℂ) - θ.re) / θ.im` under `P`
has the same distribution (`IdentDistrib`) as `(cauchyMLE Z n ω : ℂ)` under `Q`. -/
theorem identDistrib_cauchyMLE_standardized {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Z : ℕ → Ω' → ℝ} {θ : ℍ} {n : ℕ} (hn : 3 ≤ n)
    (hindX : iIndepFun X P) (hlawX : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hindZ : iIndepFun Z Q) (hlawZ : ∀ j, HasLaw (Z j) (cauchyUHP UpperHalfPlane.I) Q) :
    IdentDistrib
      (fun ω ↦ ((cauchyMLE X n ω : ℂ) - (θ.re : ℂ)) / (θ.im : ℂ))
      (fun ω' ↦ (cauchyMLE Z n ω' : ℂ)) P Q := by
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) (hlawX 0).map_eq
    rwa [Measure.map_apply_of_aemeasurable (hlawX 0).aemeasurable MeasurableSet.univ,
      measure_univ, preimage_univ] at h1
  have : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) (hlawZ 0).map_eq
    rwa [Measure.map_apply_of_aemeasurable (hlawZ 0).aemeasurable MeasurableSet.univ,
      measure_univ, preimage_univ] at h1
  let Y : ℕ → Ω' → ℝ := fun j ω' ↦ θ.im * Z j ω' + θ.re
  have hθ_eq : affineUHP θ.im θ.im_pos θ.re UpperHalfPlane.I = θ := by
    ext
    change (θ.im : ℂ) * Complex.I + (θ.re : ℂ) = (θ : ℂ)
    rw [add_comm]
    exact Complex.re_add_im (θ : ℂ)
  have hlawY : ∀ j, HasLaw (Y j) (cauchyUHP θ) Q := by
    intro j
    rw [← hθ_eq]
    exact hasLaw_affine_cauchyUHP_I θ.im_pos θ.re (hlawZ j)
  have hindY : iIndepFun Y Q :=
    hindZ.comp (fun _ ↦ fun z : ℝ ↦ θ.im * z + θ.re) (fun _ ↦ by fun_prop)
  have hX_fin :
      HasLaw (fun ω (j : Fin n) ↦ X j ω) (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) P :=
    (hindX.precomp Fin.val_injective).hasLaw_pi (fun j ↦ hlawX j)
  have hY_fin :
      HasLaw (fun ω' (j : Fin n) ↦ Y j ω') (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) Q :=
    (hindY.precomp Fin.val_injective).hasLaw_pi (fun j ↦ hlawY j)
  have hid_tuples :
      IdentDistrib (fun ω (j : Fin n) ↦ X j ω) (fun ω' (j : Fin n) ↦ Y j ω') P Q :=
    ⟨hX_fin.aemeasurable, hY_fin.aemeasurable, hX_fin.map_eq.trans hY_fin.map_eq.symm⟩
  let Φ : (Fin n → ℝ) → ℂ := fun x ↦ ((cauchyMLETuple n x : ℂ) - (θ.re : ℂ)) / (θ.im : ℂ)
  have hΦ_meas : Measurable Φ := by
    dsimp [Φ]
    exact ((UpperHalfPlane.measurable_coe.comp (measurable_cauchyMLETuple n)).sub
      measurable_const).div measurable_const
  have hid_Φ : IdentDistrib (Φ ∘ fun ω (j : Fin n) ↦ X j ω)
      (Φ ∘ fun ω' (j : Fin n) ↦ Y j ω') P Q :=
    hid_tuples.comp hΦ_meas
  have hae :
      (Φ ∘ fun ω' (j : Fin n) ↦ Y j ω') =ᵐ[Q] fun ω' ↦ (cauchyMLE Z n ω' : ℂ) := by
    filter_upwards [ae_injective_and_hasSubhalfMultiplicity hn hindZ hlawZ] with ω' ⟨_, hmult⟩
    simp only [Function.comp_apply, Φ, Y, cauchyMLE_apply]
    rw [coe_cauchyMLETuple_affine θ.im_pos θ.re hmult]
    have him_ne : (θ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr θ.im_pos.ne'
    field_simp [him_ne]
    ring
  simpa only [Function.comp_def, Φ, cauchyMLE_apply] using
    hid_Φ.trans (IdentDistrib.of_ae_eq hid_Φ.aemeasurable_snd hae)

/-- Pushforward measure formulation of `identDistrib_cauchyMLE_standardized`. -/
theorem map_cauchyMLE_standardized_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Z : ℕ → Ω' → ℝ} {θ : ℍ} {n : ℕ} (hn : 3 ≤ n)
    (hindX : iIndepFun X P) (hlawX : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hindZ : iIndepFun Z Q) (hlawZ : ∀ j, HasLaw (Z j) (cauchyUHP UpperHalfPlane.I) Q) :
    P.map (fun ω ↦ ((cauchyMLE X n ω : ℂ) - (θ.re : ℂ)) / (θ.im : ℂ)) =
      Q.map (fun ω' ↦ (cauchyMLE Z n ω' : ℂ)) :=
  (identDistrib_cauchyMLE_standardized hn hindX hlawX hindZ hlawZ).map_eq

end Papers.arxiv_2104_06112
