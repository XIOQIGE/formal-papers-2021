module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Farah, "Cutoff Phenomenon and
   Limiting Profile of a Random Walk on the Symmetric Group", arXiv:2112.04655 (v1),
   https://arxiv.org/abs/2112.04655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2112_04655.CharlierCharacterSum
public import Papers.arxiv_2112_04655.Defs
public import Papers.arxiv_2112_04655.DiaconisShahshahani
public import Papers.arxiv_2112_04655.FixedShapeAsymptotics
public import Papers.arxiv_2112_04655.TailAndPartitionRatio
public import Papers.arxiv_2112_04655.UpperBoundLemma

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Teyssier's Limiting Profile for Random Transpositions

Formalization of Section 1 Theorem 2 and the limiting-profile assembly of
Section 4 of Ahmed Farah, *Cutoff Phenomenon and Limiting Profile of a Random Walk on the
Symmetric Group* (`arXiv:2112.04655v1`), proved under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main declarations

- Charlier generating function and Poisson total-variation series identity:
  `abs_eval_charlierPoly_one_le`, `summable_pow_div_factorial_mul_charlierPoly_one`,
  `hasSum_pow_div_factorial_mul_charlierPoly_one`, `tsum_pow_div_factorial_mul_charlierPoly_one`,
  `poissonMeasure_real_singleton_sub_eq`, `probTvDist_poissonMeasure_eq_tsum`.
- Cutoff total-variation sequence and **Theorem 2**:
  `cutoffTvDist`, `cutoffTvDist_def`, `cutoffTvDist_zero`, `cutoffTvDist_of_neZero`,
  `teyssier_limiting_profile`, `teyssier_limiting_profile_pnat`,
  `teyssier_limiting_profile_eventually`.
- Limiting-profile properties and joint connection with Theorem 1:
  `limitingProfile_ge_singleton_zero`, `limitingProfile_pos`, `limitingProfile_le_exp`,
  `tendsto_limitingProfile_atTop`, `tendsto_limitingProfile_atBot`.

## Source correspondence

- `main.tex` (`arXiv:2112.04655v1`):
  - Section 1, Theorem 2 and exponential-decay remark:
    `teyssier_limiting_profile`, `teyssier_limiting_profile_pnat`, `limitingProfile_le_exp`,
    `limitingProfile_pos`, `tendsto_limitingProfile_atTop`, `tendsto_limitingProfile_atBot`.
  - Section 4 (assembly of Lemmas 7 and 9 with Charlier polynomial generating function and
    fixed-point Poisson limit): `tsum_pow_div_factorial_mul_charlierPoly_one`,
    `probTvDist_poissonMeasure_eq_tsum`, and the proof of `teyssier_limiting_profile`.

## Formalization notes

None in this module; see `Papers/arxiv_2112_04655/README.md` (`## Formalization Notes`).
-/

public section

open Filter
open scoped BigOperators Nat NNReal Topology

namespace Papers.arxiv_2112_04655

/-! ### 1. Charlier Generating Function and Poisson Total-Variation Series Identity -/

/-- Elementary binomial upper bound on the parameter-$1$ Charlier polynomial at natural numbers:
$|(-1)^j C_j(x; 1)| \le (1 + x)^j$. -/
theorem abs_eval_charlierPoly_one_le (j x : ℕ) :
    |(-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)| ≤ (1 + (x : ℝ)) ^ j := by
  rw [eval_charlierPoly_one_eq_sum]
  calc |∑ r ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * (x.descFactorial r : ℝ)|
      ≤ ∑ r ∈ Finset.range (j + 1),
          |(-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * (x.descFactorial r : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (x.descFactorial r : ℝ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (x : ℝ) ^ r := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.descFactorial_le_pow x r
    _ = (1 + (x : ℝ)) ^ j := by
        rw [add_comm (1 : ℝ) (x : ℝ), add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one, mul_comm]

/-- Absolute summability of the exponential generating series of the parameter-$1$ Charlier
polynomials at every $u \in \mathbb{R}$ and $x \in \mathbb{N}$. -/
theorem summable_pow_div_factorial_mul_charlierPoly_one (u : ℝ) (x : ℕ) :
    Summable fun j : ℕ ↦
      (u ^ j / (j ! : ℝ)) * ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|u| * (1 + (x : ℝ))))
    fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (show (0 : ℝ) ≤ (j ! : ℝ) by positivity)]
  calc |u| ^ j / (j ! : ℝ) * |(-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)|
      ≤ |u| ^ j / (j ! : ℝ) * (1 + (x : ℝ)) ^ j :=
        mul_le_mul_of_nonneg_left (abs_eval_charlierPoly_one_le j x) (by positivity)
    _ = (|u| * (1 + (x : ℝ))) ^ j / (j ! : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]

private lemma hasSum_pow_div_factorial_real (z : ℝ) :
    HasSum (fun m : ℕ ↦ z ^ m / (m ! : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

/-- Exact exponential generating function of the parameter-$1$ Charlier polynomials (`HasSum`
form): for every $u \in \mathbb{R}$ and $x \in \mathbb{N}$,
$$\sum_{j = 0}^\infty \frac{u^j}{j!}\,(-1)^j C_j(x; 1) = e^{-u}(1 + u)^x.$$ -/
theorem hasSum_pow_div_factorial_mul_charlierPoly_one (u : ℝ) (x : ℕ) :
    HasSum
      (fun j : ℕ ↦
        (u ^ j / (j ! : ℝ)) * ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)))
      (Real.exp (-u) * (1 + u) ^ x) := by
  let f : ℕ → ℝ := fun j ↦
    (u ^ j / (j ! : ℝ)) * ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ))
  let term : ℕ → ℕ → ℝ := fun j r ↦
    (u ^ j / (j ! : ℝ)) * ((-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * (x.descFactorial r : ℝ))
  have hinner : ∀ j : ℕ, f j = ∑ r ∈ Finset.range (x + 1), if r ≤ j then term j r else 0 := by
    intro j
    dsimp only [f]
    rw [eval_charlierPoly_one_eq_sum, Finset.mul_sum, ← Finset.sum_filter]
    symm
    refine Finset.sum_subset ?_ fun r hr hnot ↦ ?_
    · intro r hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)
    · have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hxr : x < r := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrj⟩)
      dsimp only [term]
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hxr, Nat.cast_zero, mul_zero, mul_zero]
  have hterm_shift : ∀ r m : ℕ,
      term (r + m) r = ((x.choose r : ℝ) * u ^ r) * ((-u) ^ m / (m ! : ℝ)) := by
    intro r m
    dsimp only [term]
    rw [Nat.add_sub_cancel_left]
    have hch_fac : ((r + m).choose r : ℝ) * (r ! : ℝ) * (m ! : ℝ) = ((r + m)! : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r m)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat
    have hdesc : (x.descFactorial r : ℝ) = (r ! : ℝ) * (x.choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose x r
    have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    have hch_ne : ((r + m).choose r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right r m)).ne'
    have hrmf : ((r + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos (r + m)).ne'
    rw [hdesc, pow_add, show (-u) ^ m = (-1 : ℝ) ^ m * u ^ m by rw [← mul_pow]; simp]
    rw [← hch_fac] at hrmf ⊢
    field_simp [hrf, hmf, hch_ne, hrmf]
  have hpart_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, f j) atTop
      (𝓝 (Real.exp (-u) * (1 + u) ^ x)) := by
    have hlim : Tendsto
        (fun N : ℕ ↦ ∑ r ∈ Finset.range (x + 1),
          ((x.choose r : ℝ) * u ^ r) * ∑ m ∈ Finset.range (N - r), (-u) ^ m / (m ! : ℝ))
        atTop
        (𝓝 (∑ r ∈ Finset.range (x + 1), ((x.choose r : ℝ) * u ^ r) * Real.exp (-u))) := by
      refine tendsto_finsetSum _ fun r _ ↦ ?_
      have hsub : Tendsto (fun N : ℕ ↦ N - r) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + r, fun a ha ↦ by omega⟩
      exact ((hasSum_pow_div_factorial_real (-u)).tendsto_sum_nat.comp hsub).const_mul _
    have hrhs : ∑ r ∈ Finset.range (x + 1), ((x.choose r : ℝ) * u ^ r) * Real.exp (-u) =
        Real.exp (-u) * (1 + u) ^ x := by
      rw [← Finset.sum_mul, mul_comm, add_comm (1 : ℝ) u, add_pow]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one, mul_comm]
    rw [hrhs] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with N hN
    calc ∑ r ∈ Finset.range (x + 1),
            ((x.choose r : ℝ) * u ^ r) * ∑ m ∈ Finset.range (N - r), (-u) ^ m / (m ! : ℝ)
        = ∑ r ∈ Finset.range (x + 1), ∑ m ∈ Finset.range (N - r), term (r + m) r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ (hterm_shift r m).symm
      _ = ∑ r ∈ Finset.range (x + 1), ∑ j ∈ Finset.Ico r N, term j r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrN : r ≤ N := by have := Finset.mem_range.mp hr; omega
          exact (Finset.sum_Ico_eq_sum_range (fun j ↦ term j r) r N).symm
      _ = ∑ r ∈ Finset.range (x + 1), ∑ j ∈ Finset.range N, if r ≤ j then term j r else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, and_comm]
      _ = ∑ j ∈ Finset.range N, ∑ r ∈ Finset.range (x + 1), if r ≤ j then term j r else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range N, f j := Finset.sum_congr rfl fun j _ ↦ (hinner j).symm
  have hsumm := summable_pow_div_factorial_mul_charlierPoly_one u x
  have htsum_eq : ∑' j : ℕ, f j = Real.exp (-u) * (1 + u) ^ x :=
    tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hpart_lim
  simpa only [← htsum_eq] using hsumm.hasSum

/-- Exact exponential generating function of the parameter-$1$ Charlier polynomials (`tsum` form):
$\sum_{j = 0}^\infty \frac{u^j}{j!}\,(-1)^j C_j(x; 1) = e^{-u}(1 + u)^x$. -/
theorem tsum_pow_div_factorial_mul_charlierPoly_one (u : ℝ) (x : ℕ) :
    ∑' j : ℕ,
        (u ^ j / (j ! : ℝ)) * ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)) =
      Real.exp (-u) * (1 + u) ^ x :=
  (hasSum_pow_div_factorial_mul_charlierPoly_one u x).tsum_eq

private lemma summable_charlier_tail (u : ℝ) (x : ℕ) :
    Summable fun j : ℕ ↦
      if j = 0 then 0
      else (u ^ j / (j ! : ℝ)) *
        ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)) := by
  let f : ℕ → ℝ := fun j ↦
    (u ^ j / (j ! : ℝ)) * ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ))
  have hf0 : Summable fun j : ℕ ↦ if j = 0 then f 0 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      have hj0 : j ≠ 0 := fun h ↦ hj (Finset.mem_singleton.mpr h)
      rw [ite_eq_right hj0]
  have hsub : (fun j : ℕ ↦ if j = 0 then 0 else f j) =
      fun j : ℕ ↦ f j - (if j = 0 then f 0 else 0) := by
    funext j; by_cases hj : j = 0 <;> simp [hj]
  rw [hsub]
  exact (summable_pow_div_factorial_mul_charlierPoly_one u x).sub hf0

/-- Exact Poisson density difference identity: for every $u \ge 0$ and $x \in \mathbb{N}$,
$$\mathrm{Poiss}(1 + u)(\{x\}) - \mathrm{Poiss}(1)(\{x\}) =
  \frac{e^{-1}}{x!} \sum_{j = 1}^\infty \frac{u^j}{j!}\,(-1)^j C_j(x; 1).$$ -/
theorem poissonMeasure_real_singleton_sub_eq {u : ℝ} (hu : 0 ≤ u) (x : ℕ) :
    (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + u) (by positivity))).real {x} -
        (ProbabilityTheory.poissonMeasure 1).real {x} =
      (Real.exp (-1) / (x ! : ℝ)) *
        ∑' j : ℕ,
          if j = 0 then 0
          else (u ^ j / (j ! : ℝ)) *
            ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)) := by
  let f : ℕ → ℝ := fun j ↦
    (u ^ j / (j ! : ℝ)) * ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ))
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [eval_charlierPoly_one_eq_sum]
    simp
  have hsplit : ∑' j : ℕ, f j = 1 + ∑' j : ℕ, if j = 0 then 0 else f j := by
    have h0 : Summable fun j : ℕ ↦ if j = 0 then f 0 else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
        have hj0 : j ≠ 0 := fun h ↦ hj (Finset.mem_singleton.mpr h)
        rw [ite_eq_right hj0]
    have hadd : f = fun j ↦ (if j = 0 then f 0 else 0) + (if j = 0 then 0 else f j) := by
      funext j; by_cases hj : j = 0 <;> simp [hj]
    conv_lhs => rw [hadd]
    rw [h0.tsum_add (summable_charlier_tail u x), tsum_ite_eq, hf0]
  have htail : ∑' j : ℕ, (if j = 0 then 0 else f j) = Real.exp (-u) * (1 + u) ^ x - 1 := by
    have hgen := tsum_pow_div_factorial_mul_charlierPoly_one u x
    change ∑' j : ℕ, f j = Real.exp (-u) * (1 + u) ^ x at hgen
    linarith
  rw [ProbabilityTheory.poissonMeasure_real_singleton,
    ProbabilityTheory.poissonMeasure_real_singleton]
  change Real.exp (-(1 + u)) * (1 + u) ^ x / (x ! : ℝ) -
      Real.exp (-1) * (1 : ℝ) ^ x / (x ! : ℝ) =
    (Real.exp (-1) / (x ! : ℝ)) * ∑' j : ℕ, if j = 0 then 0 else f j
  rw [htail, one_pow, mul_one, show -(1 + u) = -1 + -u by ring, Real.exp_add]
  ring

/-- Series representation of the Poisson total variation distance in Theorem 2:
$$\|\mathrm{Poiss}(1 + e^{-2c}) - \mathrm{Poiss}(1)\|_{\mathrm{TV}} =
  \frac{1}{2} \sum_{x = 0}^\infty \left|\frac{e^{-1}}{x!} \sum_{j = 1}^\infty
  \frac{e^{-2cj}}{j!}\,(-1)^j C_j(x; 1)\right|.$$ -/
theorem probTvDist_poissonMeasure_eq_tsum (c : ℝ) :
    ProbabilityTheory.probTvDist
        (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
        (ProbabilityTheory.poissonMeasure 1) =
      (1 / 2 : ℝ) * ∑' x : ℕ,
        |(Real.exp (-1) / (x ! : ℝ)) *
          ∑' j : ℕ,
            if j = 0 then 0
            else ((Real.exp (-2 * c)) ^ j / (j ! : ℝ)) *
              ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ))| := by
  rw [ProbabilityTheory.probTvDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton]
  congr 1
  refine tsum_congr fun x ↦ ?_
  rw [poissonMeasure_real_singleton_sub_eq (Real.exp_pos _).le x]

/-! ### 2. Truncated Charlier Sums and Spectral Approximation for Fixed $M$ -/

private noncomputable def truncCharlier (M : ℕ) (c : ℝ) (x : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 M,
    ((Real.exp (-2 * c)) ^ j / (j ! : ℝ)) *
      ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ))

private noncomputable def fullCharlier (c : ℝ) (x : ℕ) : ℝ :=
  ∑' j : ℕ,
    if j = 0 then 0
    else ((Real.exp (-2 * c)) ^ j / (j ! : ℝ)) *
      ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ))

private lemma abs_truncCharlier_le (M : ℕ) (c : ℝ) (x : ℕ) :
    |truncCharlier M c x| ≤
      Real.exp (Real.exp (-2 * c)) * (Real.exp (Real.exp (-2 * c))) ^ x := by
  set u : ℝ := Real.exp (-2 * c)
  have hu : 0 ≤ u := (Real.exp_pos _).le
  calc |truncCharlier M c x|
      ≤ ∑ j ∈ Finset.Icc 1 M,
          |(u ^ j / (j ! : ℝ)) *
            ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 M, (u * (1 + (x : ℝ))) ^ j / (j ! : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ j / (j ! : ℝ))]
        calc (u ^ j / (j ! : ℝ)) *
              |(-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)|
            ≤ (u ^ j / (j ! : ℝ)) * (1 + (x : ℝ)) ^ j :=
              mul_le_mul_of_nonneg_left (abs_eval_charlierPoly_one_le j x) (by positivity)
          _ = (u * (1 + (x : ℝ))) ^ j / (j ! : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]
    _ ≤ ∑ j ∈ Finset.range (M + 1), (u * (1 + (x : ℝ))) ^ j / (j ! : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
          fun _ _ _ ↦ by positivity
    _ ≤ Real.exp (u * (1 + (x : ℝ))) := Real.sum_le_exp_of_nonneg (by positivity) (M + 1)
    _ = Real.exp u * (Real.exp u) ^ x := by
        rw [mul_add, mul_one, Real.exp_add, ← Real.exp_nat_mul, mul_comm (x : ℝ) u]

private lemma tendsto_truncCharlier (c : ℝ) (x : ℕ) :
    Tendsto (fun M : ℕ ↦ truncCharlier M c x) atTop (𝓝 (fullCharlier c x)) := by
  have hsum : Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.range (M + 1),
        if j = 0 then 0
        else ((Real.exp (-2 * c)) ^ j / (j ! : ℝ)) *
          ((-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ)))
      atTop (𝓝 (fullCharlier c x)) :=
    ((summable_charlier_tail (Real.exp (-2 * c)) x).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  refine hsum.congr fun M ↦ ?_
  have hins : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hins, Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  rw [ite_eq_right hj0]

private lemma tendsto_truncCharlier_profile (c : ℝ) :
    Tendsto
      (fun M : ℕ ↦ (1 / 2 : ℝ) * ∑' x : ℕ, (Real.exp (-1) / (x ! : ℝ)) * |truncCharlier M c x|)
      atTop
      (𝓝 (ProbabilityTheory.probTvDist
        (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
        (ProbabilityTheory.poissonMeasure 1))) := by
  rw [probTvDist_poissonMeasure_eq_tsum c]
  have htarget :
      (∑' x : ℕ, |(Real.exp (-1) / (x ! : ℝ)) * fullCharlier c x|) =
        ∑' x : ℕ, (Real.exp (-1) / (x ! : ℝ)) * |fullCharlier c x| := by
    refine tsum_congr fun x ↦ ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
  dsimp only [fullCharlier] at htarget
  rw [htarget]
  refine Tendsto.const_mul (1 / 2 : ℝ) ?_
  set u : ℝ := Real.exp (-2 * c)
  let bound : ℕ → ℝ := fun x ↦
    (Real.exp (-1) * Real.exp u) * ((Real.exp u) ^ x / (x ! : ℝ))
  have hbound_sum : Summable bound :=
    (Real.summable_pow_div_factorial (Real.exp u)).mul_left (Real.exp (-1) * Real.exp u)
  refine tendsto_tsum_of_dominated_convergence hbound_sum
    (fun x ↦ ((tendsto_truncCharlier c x).abs).const_mul (Real.exp (-1) / (x ! : ℝ)))
    (Eventually.of_forall fun M x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (Real.exp (-1) / (x ! : ℝ)) * |truncCharlier M c x|
      ≤ (Real.exp (-1) / (x ! : ℝ)) * (Real.exp u * (Real.exp u) ^ x) :=
        mul_le_mul_of_nonneg_left (abs_truncCharlier_le M c x) (by positivity)
    _ = bound x := by dsimp only [bound]; ring

private lemma fixedPointCount_le_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.fixedPointCount ≤ n :=
  σ.fixedPointCount_le_card.trans_eq (Fintype.card_fin n)

private lemma tendsto_avg_abs_truncCharlier_fixCount (M : ℕ) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (2 * (n ! : ℝ))) *
          ∑ σ : Equiv.Perm (Fin n), |truncCharlier M c σ.fixedPointCount|)
      atTop
      (𝓝 ((1 / 2 : ℝ) * ∑' x : ℕ, (Real.exp (-1) / (x ! : ℝ)) * |truncCharlier M c x|)) := by
  set u : ℝ := Real.exp (-2 * c)
  let bound : ℕ → ℝ := fun x ↦ Real.exp u * ((Real.exp u) ^ x / (x ! : ℝ))
  have hbound_sum : Summable bound :=
    (Real.summable_pow_div_factorial (Real.exp u)).mul_left (Real.exp u)
  have htsum_lim : Tendsto
      (fun n : ℕ ↦ ∑' x : ℕ,
        (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card : ℝ) /
          (n ! : ℝ)) * |truncCharlier M c x|)
      atTop
      (𝓝 (∑' x : ℕ, (Real.exp (-1) / (x ! : ℝ)) * |truncCharlier M c x|)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum
      (fun x ↦ (tendsto_prob_fixedPointCount x).mul_const |truncCharlier M c x|)
      (Eventually.of_forall fun n x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card : ℝ) /
            (n ! : ℝ)) * |truncCharlier M c x|
        ≤ (1 / (x ! : ℝ)) * (Real.exp u * (Real.exp u) ^ x) :=
          mul_le_mul (prob_fixedPointCount_le_inv_factorial n x) (abs_truncCharlier_le M c x)
            (abs_nonneg _) (by positivity)
      _ = bound x := by dsimp only [bound]; ring
  refine (htsum_lim.const_mul (1 / 2 : ℝ)).congr fun n ↦ ?_
  have hfib : ∑ σ : Equiv.Perm (Fin n), |truncCharlier M c σ.fixedPointCount| =
      ∑ x ∈ Finset.range (n + 1),
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card : ℝ) *
          |truncCharlier M c x| := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount)
      (t := Finset.range (n + 1))
      (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (fixedPointCount_le_fin σ)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x),
            |truncCharlier M c σ.fixedPointCount|
        = ∑ _ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x),
            |truncCharlier M c x| :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have htsum_eq : ∑' x : ℕ,
        (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card : ℝ) /
          (n ! : ℝ)) * |truncCharlier M c x| =
      ∑ x ∈ Finset.range (n + 1),
        (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card : ℝ) /
          (n ! : ℝ)) * |truncCharlier M c x| := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have hgt : n < x := by rw [Finset.mem_range] at hx; omega
    have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _
      exact ne_of_lt ((fixedPointCount_le_fin σ).trans_lt hgt)
    simp [hemp]
  rw [htsum_eq, hfib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_abs_spechtChar_le_factorial {n : ℕ} (lam : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n), |(TauCeti.spechtChar lam σ : ℝ)| ≤ (n ! : ℝ) := by
  let ρ : Representation ℂ (Equiv.Perm (Fin n)) (TauCeti.spechtModuleℂ lam) :=
    (TauCeti.spechtModuleℂ lam).ρ
  have : ρ.IsIrreducible := (FDRep.simple_iff_isIrreducible (TauCeti.spechtModuleℂ lam)).mp
    inferInstance
  have : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hpair := TauCeti.ClassFunction.characterPairing_ofCharacter_self (k := ℂ) ρ
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter, Nat.card_eq_fintype_card] at hpair
  have hnorm : ∀ σ : Equiv.Perm (Fin n), ‖ρ.character σ‖ = |(TauCeti.spechtChar lam σ : ℝ)| := by
    intro σ
    rw [show ρ.character σ = ((TauCeti.spechtChar lam σ : ℤ) : ℂ) from
        TauCeti.character_spechtModuleℂ_intCast lam σ,
      ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ∑ σ : Equiv.Perm (Fin n), |(TauCeti.spechtChar lam σ : ℝ)| ^ 2 = (n ! : ℝ) := by
    have hcard : Fintype.card (Equiv.Perm (Fin n)) = n ! := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [← hcard]
    refine Complex.ofReal_injective ?_
    have hG : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Complex.ofReal_sum, Complex.ofReal_natCast,
      ← mul_inv_cancel_left₀ hG (∑ σ : Equiv.Perm (Fin n), _),
      show (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), ((|(TauCeti.spechtChar lam σ : ℝ)| ^ 2 : ℝ) : ℂ) = 1 from by
        rw [← hpair]
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Representation.conj_char ρ σ, Complex.mul_conj', hnorm σ]
        push_cast
        rfl,
      mul_one]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (f := fun σ : Equiv.Perm (Fin n) ↦ |(TauCeti.spechtChar lam σ : ℝ)|)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hsq, ← sq] at hcs
  have hnn : 0 ≤ ∑ σ : Equiv.Perm (Fin n), |(TauCeti.spechtChar lam σ : ℝ)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hfn : (0 : ℝ) ≤ (n ! : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma rowLen_indiscrete_zero (n : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
  have hcard := YoungDiagram.card_ofPartition (Nat.Partition.indiscrete n)
  have hcol := YoungDiagram.colLen_ofPartition_indiscrete_le_one n
  have hsum := YoungDiagram.card_eq_sum_range_rowLen
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) hcol
  simpa [hcard] using hsum.symm

private lemma attachFirstRow_zero_eq_indiscrete (n : ℕ) (μ : (0 : ℕ).Partition) (hn : 2 * 0 ≤ n) :
    attachFirstRow n μ hn = Nat.Partition.indiscrete n := by
  apply YoungDiagram.ofPartition_injective
  apply YoungDiagram.rowLen_injective
  funext k
  rcases k with _ | k
  · rw [rowLen_ofPartition_attachFirstRow_zero, Nat.sub_zero, rowLen_indiscrete_zero]
  · rw [rowLen_ofPartition_attachFirstRow_succ]
    have hμ0 : (YoungDiagram.ofPartition μ).rowLen k = 0 := by
      have hcard : (YoungDiagram.ofPartition μ).card = 0 := YoungDiagram.card_ofPartition μ
      have hbot : YoungDiagram.ofPartition μ = ⊥ :=
        YoungDiagram.ext (Finset.card_eq_zero.mp hcard)
      rw [hbot]; simp
    have hind0 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen (k + 1) = 0 :=
      YoungDiagram.rowLen_eq_zero_of_colLen_le
        ((YoungDiagram.colLen_ofPartition_indiscrete_le_one n).trans
          (Nat.succ_le_succ (Nat.zero_le _)))
    rw [hμ0, hind0]

private lemma sum_largeFirstRow_erase_indiscrete {n M : ℕ} (hM : 2 * M ≤ n)
    (f : n.Partition → ℝ) :
    ∑ lam ∈ (largeFirstRow n M).erase (Nat.Partition.indiscrete n), f lam =
      ∑ j ∈ Finset.Icc 1 M, ∑ μ : j.Partition,
        if hj : 2 * j ≤ n then f (attachFirstRow n μ hj) else 0 := by
  let Ssig : Finset (Σ j : ℕ, j.Partition) :=
    (Finset.Icc 1 M).sigma fun j ↦ (Finset.univ : Finset j.Partition)
  have hbij : ∑ x ∈ Ssig, (if hj : 2 * x.1 ≤ n then f (attachFirstRow n x.2 hj) else 0) =
      ∑ lam ∈ (largeFirstRow n M).erase (Nat.Partition.indiscrete n), f lam := by
    refine Finset.sum_bij
      (fun x hx ↦ attachFirstRow n x.2 (by
        have := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1).2; omega))
      (fun x hx ↦ by
        have hxI := Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
          (mem_largeFirstRow_iff_exists_attachFirstRow hM).mpr ⟨x.1, hxI.2, x.2, rfl⟩⟩
        have hrow := congrArg (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).rowLen 0) heq
        rw [rowLen_ofPartition_attachFirstRow_zero, rowLen_indiscrete_zero] at hrow
        omega)
      (fun x₁ _ x₂ _ heq ↦ by
        obtain ⟨h1, h2⟩ := attachFirstRow_injective _ _ heq
        rcases x₁ with ⟨j₁, μ₁⟩
        rcases x₂ with ⟨j₂, μ₂⟩
        dsimp only at h1 h2
        subst h1
        exact Sigma.ext rfl (heq_of_eq h2))
      (fun lam hlam ↦ by
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hlam
        obtain ⟨j, hjM, μ, rfl⟩ := (mem_largeFirstRow_iff_exists_attachFirstRow hM).mp hmem
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · exact absurd (attachFirstRow_zero_eq_indiscrete n μ _) hne
          · exact hpos
        exact ⟨⟨j, μ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjM⟩, Finset.mem_univ _⟩,
          rfl⟩)
      (fun x hx ↦ by
        have hx2 : 2 * x.1 ≤ n := by
          have := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1).2; omega
        rw [dite_eq_left hx2])
  rw [← hbij, Finset.sum_sigma]

private lemma truncCharlier_fixCount_eq_sum {n M : ℕ} (hM : 2 * M ≤ n) (c : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    truncCharlier M c σ.fixedPointCount =
      ∑ j ∈ Finset.Icc 1 M, ∑ μ : j.Partition,
        (((Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) / (j ! : ℝ)) *
          Real.exp (-2 * c * (j : ℝ))) *
          if hj : 2 * j ≤ n then (TauCeti.spechtChar (attachFirstRow n μ hj) σ : ℝ) else 0 := by
  dsimp only [truncCharlier]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 * j ≤ n := by have := (Finset.mem_Icc.mp hj).2; omega
  have hexp : (Real.exp (-2 * c)) ^ j = Real.exp (-2 * c * (j : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hchar := sum_finrank_mul_spechtChar_attachFirstRow hj2 σ
  rw [← Equiv.Perm.fixedPointCount_eq_card_filter σ] at hchar
  rw [hexp, ← hchar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [dite_eq_left hj2]
  ring

private noncomputable def truncSpectralAvg (M : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if hn : max 1 (2 * M) ≤ n then
    have : NeZero n := ⟨by omega⟩
    (1 / (2 * (n ! : ℝ))) * ∑ σ : Equiv.Perm (Fin n),
      |∑ lam ∈ (largeFirstRow n M).erase (Nat.Partition.indiscrete n),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
          (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c) *
          (TauCeti.spechtChar lam σ : ℝ)|
  else 0

private lemma tendsto_truncSpectralAvg_sub_truncCharlier (M : ℕ) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        |truncSpectralAvg M c n -
          (1 / (2 * (n ! : ℝ))) *
            ∑ σ : Equiv.Perm (Fin n), (|truncCharlier M c σ.fixedPointCount|)|)
      atTop (𝓝 0) := by
  let αn : (j : ℕ) → j.Partition → ℕ → ℝ := fun j μ n ↦
    if hn : max 1 (2 * j) ≤ n then
      have : NeZero n := ⟨by omega⟩
      (Module.finrank ℂ (TauCeti.spechtModuleℂ (attachFirstRow n μ (by omega))) : ℝ) *
        (TauCeti.randomTranspositionMultiplier (attachFirstRow n μ (by omega)) : ℝ) ^
          (cutoffStep n c)
    else 0
  let αinf : (j : ℕ) → j.Partition → ℝ := fun j μ ↦
    ((Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) / (j ! : ℝ)) * Real.exp (-2 * c * (j : ℝ))
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℝ) *
        ∑ j ∈ Finset.Icc 1 M, ∑ μ : j.Partition, |αn j μ n - αinf j μ|)
      atTop (𝓝 0) := by
    have hinner (j : ℕ) :
        Tendsto (fun n : ℕ ↦ ∑ μ : j.Partition, |αn j μ n - αinf j μ|) atTop (𝓝 0) := by
      have hterm (μ : j.Partition) :
          Tendsto (fun n : ℕ ↦ |αn j μ n - αinf j μ|) atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs] using
          tendsto_iff_norm_sub_tendsto_zero.mp
            (tendsto_finrank_mul_multiplier_pow_attachFirstRow μ c)
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset j.Partition) fun μ _ ↦ hterm μ
    have hsum0 : Tendsto
        (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 M, ∑ μ : j.Partition, |αn j μ n - αinf j μ|)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.Icc 1 M) fun j _ ↦ hinner j
    simpa only [mul_zero] using hsum0.const_mul (1 / 2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop (max 1 (2 * M))] with n hn
  have h2M : 2 * M ≤ n := le_trans (le_max_right 1 (2 * M)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 (2 * M)) hn
  have : NeZero n := ⟨by omega⟩
  have hscale : (0 : ℝ) < 1 / (2 * (n ! : ℝ)) := by positivity
  have hnf_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let diff : Equiv.Perm (Fin n) → ℝ := fun σ ↦
    |∑ lam ∈ (largeFirstRow n M).erase (Nat.Partition.indiscrete n),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) *
          (TauCeti.randomTranspositionMultiplier lam : ℝ) ^ (cutoffStep n c) *
          (TauCeti.spechtChar lam σ : ℝ)| -
      |truncCharlier M c σ.fixedPointCount|
  dsimp only [truncSpectralAvg]
  rw [dite_eq_left hn, ← mul_sub, abs_mul, abs_of_pos hscale, ← Finset.sum_sub_distrib]
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      |diff σ| ≤
        ∑ j ∈ Finset.Icc 1 M, ∑ μ : j.Partition,
          |αn j μ n - αinf j μ| *
            |if hj : 2 * j ≤ n then (TauCeti.spechtChar (attachFirstRow n μ hj) σ : ℝ)
              else 0| := by
    intro σ
    dsimp only [diff]
    rw [sum_largeFirstRow_erase_indiscrete h2M, truncCharlier_fixCount_eq_sum h2M c σ]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj2 : 2 * j ≤ n := by have := (Finset.mem_Icc.mp hj).2; omega
    have hmaxj : max 1 (2 * j) ≤ n := max_le hn1 hj2
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    simp_rw [dite_eq_left hj2]
    dsimp only [αn, αinf]
    rw [dite_eq_left hmaxj, ← sub_mul, abs_mul]
  change (1 / (2 * (n ! : ℝ))) * |∑ σ : Equiv.Perm (Fin n), diff σ| ≤ _
  calc (1 / (2 * (n ! : ℝ))) * |∑ σ : Equiv.Perm (Fin n), diff σ|
      ≤ (1 / (2 * (n ! : ℝ))) * ∑ σ : Equiv.Perm (Fin n), |diff σ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hscale.le
    _ ≤ (1 / (2 * (n ! : ℝ))) * ∑ σ : Equiv.Perm (Fin n),
          ∑ j ∈ Finset.Icc 1 M, ∑ μ : j.Partition,
            |αn j μ n - αinf j μ| *
              |if hj : 2 * j ≤ n then (TauCeti.spechtChar (attachFirstRow n μ hj) σ : ℝ)
                else 0| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hpt σ) hscale.le
    _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 M, ∑ μ : j.Partition,
          |αn j μ n - αinf j μ| *
            ((1 / (n ! : ℝ)) * ∑ σ : Equiv.Perm (Fin n),
              |if hj : 2 * j ≤ n then (TauCeti.spechtChar (attachFirstRow n μ hj) σ : ℝ)
                else 0|) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 M, ∑ μ : j.Partition, |αn j μ n - αinf j μ| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
          Finset.sum_le_sum fun μ _ ↦ ?_) (by norm_num)
        have hj2 : 2 * j ≤ n := by have := (Finset.mem_Icc.mp hj).2; omega
        have hchar : (1 / (n ! : ℝ)) * ∑ σ : Equiv.Perm (Fin n),
            |if hj' : 2 * j ≤ n then (TauCeti.spechtChar (attachFirstRow n μ hj') σ : ℝ)
              else 0| ≤ 1 := by
          simp_rw [dite_eq_left hj2]
          rw [one_div, inv_mul_le_iff₀ hnf_pos, mul_one]
          exact sum_abs_spechtChar_le_factorial (attachFirstRow n μ hj2)
        nlinarith [abs_nonneg (αn j μ n - αinf j μ)]

/-! ### 3. Theorem 2: Teyssier's Limiting Profile -/

/-- Total variation distance $\|P^{\star k(n, c)} - U\|_{\mathrm{TV}}$ of the random
transpositions walk on $\mathfrak{S}_n$ at step $k(n, c) = \lfloor \frac{1}{2} n \log n + c n
\rfloor$ (with value $0$ at the degenerate index $n = 0$). -/
noncomputable def cutoffTvDist (n : ℕ) (c : ℝ) : ℝ :=
  if hn : 1 ≤ n then
    have : NeZero n := ⟨by omega⟩
    ProbabilityTheory.tvDistVec
      (TauCeti.groupConvPow (TauCeti.randomTranspositionDist n) (cutoffStep n c))
      (TauCeti.uniformProb (Equiv.Perm (Fin n)))
  else 0

/-- Unfolding formula for `cutoffTvDist`. -/
theorem cutoffTvDist_def (n : ℕ) (c : ℝ) :
    cutoffTvDist n c =
      if hn : 1 ≤ n then
        have : NeZero n := ⟨by omega⟩
        ProbabilityTheory.tvDistVec
          (TauCeti.groupConvPow (TauCeti.randomTranspositionDist n) (cutoffStep n c))
          (TauCeti.uniformProb (Equiv.Perm (Fin n)))
      else 0 := (rfl)

/-- Value of `cutoffTvDist` at the degenerate index $n = 0$. -/
@[simp]
theorem cutoffTvDist_zero (c : ℝ) : cutoffTvDist 0 c = 0 := by
  simp [cutoffTvDist_def]

/-- Evaluation of `cutoffTvDist` for every positive $n$ (`[NeZero n]`). -/
@[simp]
theorem cutoffTvDist_of_neZero (n : ℕ) [NeZero n] (c : ℝ) :
    cutoffTvDist n c =
      ProbabilityTheory.tvDistVec
        (TauCeti.groupConvPow (TauCeti.randomTranspositionDist n) (cutoffStep n c))
        (TauCeti.uniformProb (Equiv.Perm (Fin n))) := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [cutoffTvDist_def, dite_eq_left hn]

/-- **Theorem 2** (Section 1; Teyssier, 2020): for every $c \in \mathbb{R}$, with
$k(n, c) = \lfloor \frac{1}{2} n \log n + c n \rfloor$, the total variation distance of the
$k(n, c)$-step random-transpositions walk on $\mathfrak{S}_n$ from the uniform distribution
converges as $n \to \infty$ to
$\|\mathrm{Poiss}(1 + e^{-2c}) - \mathrm{Poiss}(1)\|_{\mathrm{TV}}$. -/
theorem teyssier_limiting_profile (c : ℝ) :
    Tendsto (fun n : ℕ ↦ cutoffTvDist n c) atTop
      (𝓝 (ProbabilityTheory.probTvDist
        (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
        (ProbabilityTheory.poissonMeasure 1))) := by
  let L : ℝ := ProbabilityTheory.probTvDist
    (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
    (ProbabilityTheory.poissonMeasure 1)
  let I : ℕ → ℝ := fun M ↦
    (1 / 2 : ℝ) * ∑' x : ℕ, (Real.exp (-1) / (x ! : ℝ)) * |truncCharlier M c x|
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_truncCharlier_profile c) (ε / 4) (by linarith)
  obtain ⟨M₂, n₁, hM₂1, _, htail⟩ := exists_largeFirstRow_tail_sum_le (ε / 2) (by linarith) c
  let M : ℕ := max M₁ M₂
  have hIM : |I M - L| < ε / 4 := by
    simpa only [Real.dist_eq] using hM₁ M (le_max_left M₁ M₂)
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_truncSpectralAvg_sub_truncCharlier M c) (ε / 4) (by linarith)
  obtain ⟨n₃, hn₃⟩ := Metric.tendsto_atTop.mp
    (tendsto_avg_abs_truncCharlier_fixCount M c) (ε / 4) (by linarith)
  refine ⟨max (max 2 (2 * M)) (max n₁ (max n₂ n₃)), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left 2 (2 * M)) (le_max_left _ _)) hn
  have h2M : 2 * M ≤ n := le_trans (le_trans (le_max_right 2 (2 * M)) (le_max_left _ _)) hn
  have hn_n₁ : n₁ ≤ n := le_trans (le_trans (le_max_left n₁ _) (le_max_right _ _)) hn
  have hn_n₂ : n₂ ≤ n :=
    le_trans (le_trans (le_trans (le_max_left n₂ n₃) (le_max_right n₁ _)) (le_max_right _ _)) hn
  have hn_n₃ : n₃ ≤ n :=
    le_trans (le_trans (le_trans (le_max_right n₂ n₃) (le_max_right n₁ _)) (le_max_right _ _)) hn
  have : NeZero n := ⟨by omega⟩
  have hmaxM : max 1 (2 * M) ≤ n := max_le (by omega) h2M
  let E : Finset n.Partition :=
    (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)
  let S : Finset n.Partition := (largeFirstRow n M).erase (Nat.Partition.indiscrete n)
  have hS : S ⊆ E := Finset.erase_subset_erase _ (Finset.subset_univ _)
  have hES : E \ S = E \ largeFirstRow n M := by
    ext lam
    simp only [E, S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, not_and]
    tauto
  let B : ℝ := (1 / (2 * (n ! : ℝ))) * ∑ σ : Equiv.Perm (Fin n),
    |truncCharlier M c σ.fixedPointCount|
  have hmod := modified_upper_bound_lemma_randomTranspositions hn2 (cutoffStep n c) hS
  have hstep1 : |cutoffTvDist n c - truncSpectralAvg M c n| ≤ ε / 4 := by
    rw [cutoffTvDist_of_neZero]
    dsimp only [truncSpectralAvg]
    rw [dite_eq_left hmaxM]
    refine hmod.trans ?_
    rw [hES]
    have hsub : E \ largeFirstRow n M ⊆ E \ largeFirstRow n M₂ :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (largeFirstRow_mono (le_max_right M₁ M₂))
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (htail n hn_n₁)
    linarith
  have hstep2 : |truncSpectralAvg M c n - B| < ε / 4 := by
    have h := hn₂ n hn_n₂
    simpa only [Real.dist_eq, sub_zero, abs_abs, B] using h
  have hstep3 : |B - I M| < ε / 4 := by
    simpa only [Real.dist_eq, B] using hn₃ n hn_n₃
  rw [Real.dist_eq]
  have htri : |cutoffTvDist n c - L| ≤
      |cutoffTvDist n c - truncSpectralAvg M c n| +
        |truncSpectralAvg M c n - B| + |B - I M| + |I M - L| := by
    have h1 := abs_sub_le (cutoffTvDist n c) (truncSpectralAvg M c n) L
    have h2 := abs_sub_le (truncSpectralAvg M c n) B L
    have h3 := abs_sub_le B (I M) L
    linarith
  linarith

/-- **Theorem 2** (`\label{thm:T}`, `ℕ+` formulation without degenerate-index totalization):
for every $c \in \mathbb{R}$, as $n \in \mathbb{N}_+$ tends to $\infty$,
$\|\nu_n^{\star k(n, c)} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}} \to
\|\mathrm{Poiss}(1 + e^{-2c}) - \mathrm{Poiss}(1)\|_{\mathrm{TV}}$. -/
theorem teyssier_limiting_profile_pnat (c : ℝ) :
    Tendsto
      (fun n : ℕ+ ↦
        ProbabilityTheory.tvDistVec
          (TauCeti.groupConvPow (TauCeti.randomTranspositionDist (n : ℕ)) (cutoffStep n c))
          (TauCeti.uniformProb (Equiv.Perm (Fin n))))
      atTop
      (𝓝 (ProbabilityTheory.probTvDist
        (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
        (ProbabilityTheory.poissonMeasure 1))) := by
  have hval : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 1, by omega⟩, fun a ha ↦ le_trans (le_max_left b 1) ha⟩
  refine ((teyssier_limiting_profile c).comp hval).congr fun n ↦ ?_
  exact cutoffTvDist_of_neZero (n : ℕ) c

/-- **Theorem 2** (`\label{thm:T}`, eventual $\varepsilon$-bound on `ℕ` with `[NeZero n]`):
for every $c \in \mathbb{R}$ and $\varepsilon > 0$, eventually for all $n \in \mathbb{N}$
(`NeZero n`), $|\|\nu_n^{\star k(n, c)} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}} -
\|\mathrm{Poiss}(1 + e^{-2c}) - \mathrm{Poiss}(1)\|_{\mathrm{TV}}| < \varepsilon$. -/
theorem teyssier_limiting_profile_eventually (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      |ProbabilityTheory.tvDistVec
          (TauCeti.groupConvPow (TauCeti.randomTranspositionDist n) (cutoffStep n c))
          (TauCeti.uniformProb (Equiv.Perm (Fin n))) -
        ProbabilityTheory.probTvDist
          (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
          (ProbabilityTheory.poissonMeasure 1)| < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (teyssier_limiting_profile c) ε hε
  filter_upwards [eventually_ge_atTop N] with n hn _
  have h := hN n hn
  rw [Real.dist_eq, cutoffTvDist_of_neZero] at h
  exact h

/-! ### 4. Limiting-Profile Properties and Connection with Theorem 1 -/

/-- Explicit singleton-$0$ lower bound on the limiting profile:
$e^{-1} - e^{-(1 + e^{-2c})} \le
\|\mathrm{Poiss}(1 + e^{-2c}) - \mathrm{Poiss}(1)\|_{\mathrm{TV}}$. -/
theorem limitingProfile_ge_singleton_zero (c : ℝ) :
    Real.exp (-1) - Real.exp (-(1 + Real.exp (-2 * c))) ≤
      ProbabilityTheory.probTvDist
        (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
        (ProbabilityTheory.poissonMeasure 1) := by
  have h0 := ProbabilityTheory.abs_measureReal_sub_le_probTvDist
    (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
    (ProbabilityTheory.poissonMeasure 1) (MeasurableSet.singleton 0)
  rw [ProbabilityTheory.poissonMeasure_real_singleton,
    ProbabilityTheory.poissonMeasure_real_singleton] at h0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_mk,
    NNReal.coe_one] at h0
  linarith [neg_le_abs (Real.exp (-(1 + Real.exp (-2 * c))) - Real.exp (-1))]

/-- Strict positivity of the limiting profile for every $c \in \mathbb{R}$. -/
theorem limitingProfile_pos (c : ℝ) :
    0 < ProbabilityTheory.probTvDist
      (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
      (ProbabilityTheory.poissonMeasure 1) := by
  have hlt : Real.exp (-(1 + Real.exp (-2 * c))) < Real.exp (-1) :=
    Real.exp_lt_exp.mpr (by linarith [Real.exp_pos (-2 * c)])
  linarith [limitingProfile_ge_singleton_zero c]

/-- Exponential upper bound on the limiting profile (Section 1 remark connecting Theorem 1 and
Theorem 2): there exists $a > 0$ such that for all $c \in \mathbb{R}$,
$\|\mathrm{Poiss}(1 + e^{-2c}) - \mathrm{Poiss}(1)\|_{\mathrm{TV}} \le a e^{-2c}$. -/
theorem limitingProfile_le_exp :
    ∃ a : ℝ, 0 < a ∧ ∀ c : ℝ,
      ProbabilityTheory.probTvDist
        (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
        (ProbabilityTheory.poissonMeasure 1) ≤ a * Real.exp (-2 * c) := by
  obtain ⟨a, ha, hDS⟩ := diaconis_shahshahani_cutoff_upper_bound
  refine ⟨a, ha, fun c ↦ le_of_tendsto (teyssier_limiting_profile c) ?_⟩
  filter_upwards [eventually_ge_atTop 10] with n hn
  have : NeZero n := ⟨by omega⟩
  rw [cutoffTvDist_of_neZero]
  exact hDS c n hn

/-- Right-tail cutoff limit of the limiting profile:
$\|\mathrm{Poiss}(1 + e^{-2c}) - \mathrm{Poiss}(1)\|_{\mathrm{TV}} \to 0$ as $c \to +\infty$. -/
theorem tendsto_limitingProfile_atTop :
    Tendsto
      (fun c : ℝ ↦
        ProbabilityTheory.probTvDist
          (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
          (ProbabilityTheory.poissonMeasure 1))
      atTop (𝓝 0) := by
  obtain ⟨a, _, hle⟩ := limitingProfile_le_exp
  refine squeeze_zero (fun c ↦ ProbabilityTheory.probTvDist_nonneg _ _) hle ?_
  have hneg : Tendsto (fun c : ℝ ↦ -2 * c) atTop atBot := by
    have h2 : Tendsto (fun c : ℝ ↦ 2 * c) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h2
  have hexp : Tendsto (fun c : ℝ ↦ Real.exp (-2 * c)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa only [mul_zero] using hexp.const_mul a

private lemma poissonMeasure_real_finset_range (r : ℝ≥0) (K : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real ((Finset.range K : Finset ℕ) : Set ℕ) =
      ∑ x ∈ Finset.range K, (ProbabilityTheory.poissonMeasure r).real {x} := by
  have hset : ((Finset.range K : Finset ℕ) : Set ℕ) = ⋃ x ∈ Finset.range K, ({x} : Set ℕ) := by
    ext x; simp
  rw [hset]
  exact MeasureTheory.measureReal_biUnion_finset
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun _ _ ↦ MeasurableSet.singleton _)

/-- Left-tail cutoff limit of the limiting profile:
$\|\mathrm{Poiss}(1 + e^{-2c}) - \mathrm{Poiss}(1)\|_{\mathrm{TV}} \to 1$ as $c \to -\infty$. -/
theorem tendsto_limitingProfile_atBot :
    Tendsto
      (fun c : ℝ ↦
        ProbabilityTheory.probTvDist
          (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
          (ProbabilityTheory.poissonMeasure 1))
      atBot (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpo1 : Tendsto
      (fun K : ℕ ↦ ∑ x ∈ Finset.range K, (ProbabilityTheory.poissonMeasure 1).real {x})
      atTop (𝓝 1) := by
    have h := (ProbabilityTheory.hasSum_one_poissonMeasure 1).tendsto_sum_nat
    refine h.congr fun K ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ProbabilityTheory.poissonMeasure_real_singleton]
  obtain ⟨K, hK⟩ := (hpo1.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1))).exists
  have hlam : Tendsto (fun c : ℝ ↦ 1 + Real.exp (-2 * c)) atBot atTop := by
    have hpos : Tendsto (fun c : ℝ ↦ -2 * c) atBot atTop := by
      have h2 : Tendsto (fun c : ℝ ↦ 2 * c) atBot atBot :=
        tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2)
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atBot_atTop.comp h2
    exact tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp hpos)
  have hA_zero : Tendsto
      (fun c : ℝ ↦
        (ProbabilityTheory.poissonMeasure
          (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity))).real
          ((Finset.range K : Finset ℕ) : Set ℕ))
      atBot (𝓝 0) := by
    have hterm_c (x : ℕ) : Tendsto
        (fun c : ℝ ↦
          (ProbabilityTheory.poissonMeasure
            (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity))).real {x})
        atBot (𝓝 0) := by
      have hterm : Tendsto (fun y : ℝ ↦ (y ^ x * Real.exp (-y)) / (x ! : ℝ)) atTop (𝓝 0) := by
        simpa only [zero_div] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero x).div_const (x ! : ℝ)
      refine (hterm.comp hlam).congr fun c ↦ ?_
      rw [Function.comp_apply, ProbabilityTheory.poissonMeasure_real_singleton]
      simp only [NNReal.coe_mk]
      ring
    have hsum_lim : Tendsto
        (fun c : ℝ ↦ ∑ x ∈ Finset.range K,
          (ProbabilityTheory.poissonMeasure
            (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity))).real {x})
        atBot (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.range K) fun x _ ↦ hterm_c x
    refine hsum_lim.congr fun c ↦ (poissonMeasure_real_finset_range _ K).symm
  filter_upwards [hA_zero.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))]
    with c hA_small
  have hle1 : ProbabilityTheory.probTvDist
      (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
      (ProbabilityTheory.poissonMeasure 1) ≤ 1 :=
    ProbabilityTheory.probTvDist_le_one _ _
  have hlow : (ProbabilityTheory.poissonMeasure 1).real ((Finset.range K : Finset ℕ) : Set ℕ) -
      (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity))).real
        ((Finset.range K : Finset ℕ) : Set ℕ) ≤
      ProbabilityTheory.probTvDist
        (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
        (ProbabilityTheory.poissonMeasure 1) := by
    have habs := ProbabilityTheory.abs_measureReal_sub_le_probTvDist
      (ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity)))
      (ProbabilityTheory.poissonMeasure 1) (Finset.measurableSet (Finset.range K))
    linarith [neg_le_abs
      ((ProbabilityTheory.poissonMeasure (NNReal.mk (1 + Real.exp (-2 * c)) (by positivity))).real
        ((Finset.range K : Finset ℕ) : Set ℕ) -
        (ProbabilityTheory.poissonMeasure 1).real ((Finset.range K : Finset ℕ) : Set ℕ))]
  rw [poissonMeasure_real_finset_range 1 K] at hlow
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2112_04655
