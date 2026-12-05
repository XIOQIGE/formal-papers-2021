module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Vu, Sara Migliorini, Ahmed Eldawy,
   Alberto Belussi, "Spatial Data Generators", arXiv:2107.08297,
   https://arxiv.org/abs/2107.08297. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Probability.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2107_08297.Defs
public import Papers.arxiv_2107_08297.Distributions
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal and Gaussian Point Generators (`arXiv:2107.08297`)

This module formalizes Section 2.2 (Diagonal distribution, Algorithm 2 `algo:diagonal`,
`main.tex:369-387`) and Section 2.3 (Gaussian distribution, Equation (5), `main.tex:392-398`)
from Tin Vu, Sara Migliorini, Ahmed Eldawy, and Alberto Belussi, *Spatial Data Generators*
(`arXiv:2107.08297`, `main.tex`).

## Main definitions

* `Papers.arxiv_2107_08297.diagonalLine`: the diagonal line `{(x, y) ∈ ℝ^2 | x = y}`.
* `Papers.arxiv_2107_08297.diagonalFromOffset`: orthogonal offset construction
  `(c + d / √2, c - d / √2)` (`main.tex:381-382`).
* `Papers.arxiv_2107_08297.genPntDiagonal`: Algorithm 2 (`algo:diagonal`, `main.tex:374-387`).
* `Papers.arxiv_2107_08297.genPntGaussian`: Section 2.3 Gaussian generator
  `(N(0.5, 0.1), N(0.5, 0.1))` (`main.tex:396-398`).

## Main results

* `Papers.arxiv_2107_08297.diagonalFromOffset_orthogonal`, `diagonalFromOffset_euclidDist_eq`,
  `diagonalFromOffset_min_dist_to_diagonal`: `(c, c)` is the exact orthogonal projection of
  `(c + d / √2, c - d / √2)` onto the diagonal `x = y`, at exact Euclidean distance `|d|`
  (`main.tex:372`).
* `Papers.arxiv_2107_08297.gaussianReal_abs_sub_ge_le` and `gaussianReal_Icc_five_sigma`:
  symmetric Gaussian Chernoff tail bound `≤ 2 exp(-t^2 / 2)` and `5σ` concentration `> 0.9999`.
* `Papers.arxiv_2107_08297.diagonal_offset_mem_buffer_prob`: `N(0, buf / 5)` lies in
  `[-buf, buf]` with probability `> 9999 / 10000 > 99 / 100` (`main.tex:372`).
* `Papers.arxiv_2107_08297.genPntGaussian_law`, `gaussian2D_mem_unitSquareSet_prob`,
  `gaussian_coord_Icc_optimal`, and `gaussianND_mem_unitCubeSet_prob`: exact bivariate Gaussian
  law, optimality of `[0, 1]` via `CslibFrontier`, `> 9998 / 10000 > 99 / 100` probability of
  landing in `[0, 1]^2`, and `d`-dimensional hypercube containment (`main.tex:394`).
-/

public section

namespace Papers.arxiv_2107_08297

open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Gaussian Chernoff Tail Bound and `5σ` Concentration -/

/-- Two-sided Gaussian Chernoff tail bound: for `X ~ N(μ, σ^2)` with `σ > 0` and `t ≥ 0`,
`P(|X - μ| ≥ t * σ) ≤ 2 * exp (-t^2 / 2)`. -/
theorem gaussianReal_abs_sub_ge_le (μ : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real {x | t * σ ≤ |x - μ|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  set v : NNReal := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hupper : (gaussianReal 0 v).real {x | t * σ ≤ x} ≤ Real.exp (-t ^ 2 / 2) := by
    have hlam : 0 ≤ t / σ := div_nonneg ht (le_of_lt hσ)
    have hint : Integrable (fun x : ℝ ↦ Real.exp ((t / σ) * id x)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal (t / σ)
    have hch := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t * σ) hlam hint
    have hmgf : mgf id (gaussianReal 0 v) (t / σ) = Real.exp ((σ ^ 2 : ℝ) * (t / σ) ^ 2 / 2) := by
      rw [mgf_id_gaussianReal]
      simp [v]
    rw [hmgf, ← Real.exp_add] at hch
    have hexp : -(t / σ) * (t * σ) + σ ^ 2 * (t / σ) ^ 2 / 2 = -t ^ 2 / 2 := by
      field_simp [ne_of_gt hσ]
      ring
    rwa [hexp] at hch
  have hlower : (gaussianReal 0 v).real {x | t * σ ≤ -x} ≤ Real.exp (-t ^ 2 / 2) := by
    have hneg : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v :=
      gaussianReal_zero_map_neg v
    have hmeas : MeasurableSet {x : ℝ | t * σ ≤ x} := measurableSet_Ici
    have heq : (gaussianReal 0 v).real {x | t * σ ≤ -x} =
        (gaussianReal 0 v).real {x | t * σ ≤ x} := by
      rw [measureReal_def, measureReal_def]
      conv_rhs => rw [← hneg, Measure.map_apply measurable_neg hmeas]
      rfl
    rw [heq]
    exact hupper
  have hzero : (gaussianReal 0 v).real {x | t * σ ≤ |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
    have hsub : {x : ℝ | t * σ ≤ |x|} ⊆ {x : ℝ | t * σ ≤ x} ∪ {x : ℝ | t * σ ≤ -x} := by
      intro x hx
      rcases le_or_gt 0 x with h0 | h0
      · exact Or.inl (by simpa [abs_of_nonneg h0] using hx)
      · exact Or.inr (by simpa [abs_of_neg h0] using hx)
    have hle1 : (gaussianReal 0 v).real {x | t * σ ≤ |x|} ≤
        (gaussianReal 0 v).real ({x | t * σ ≤ x} ∪ {x | t * σ ≤ -x}) :=
      measureReal_mono hsub
    have hle2 : (gaussianReal 0 v).real ({x | t * σ ≤ x} ∪ {x | t * σ ≤ -x}) ≤
        (gaussianReal 0 v).real {x | t * σ ≤ x} + (gaussianReal 0 v).real {x | t * σ ≤ -x} :=
      measureReal_union_le _ _
    linarith
  have hshift : (gaussianReal 0 v).map (· + μ) = gaussianReal μ v := by
    simpa using gaussianReal_map_add_const (μ := 0) (v := v) μ
  have hmeasAbs : MeasurableSet {x : ℝ | t * σ ≤ |x - μ|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hEqShift : (gaussianReal μ v).real {x | t * σ ≤ |x - μ|} =
      (gaussianReal 0 v).real {x | t * σ ≤ |x|} := by
    rw [measureReal_def, measureReal_def, ← hshift,
      Measure.map_apply (measurable_add_const μ) hmeasAbs]
    congr 2
    ext x
    simp
  rw [hEqShift]
  exact hzero

/-- Interval concentration bound for `N(μ, σ^2)`: for `σ > 0` and `t ≥ 0`,
`P(X ∈ [μ - t * σ, μ + t * σ]) ≥ 1 - 2 * exp (-t^2 / 2)`. -/
theorem gaussianReal_Icc_ge_one_sub_two_exp (μ : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤
      (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real
        (Set.Icc (μ - t * σ) (μ + t * σ)) := by
  set P := gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have htσ : 0 ≤ t * σ := mul_nonneg ht (le_of_lt hσ)
  have hcompl : (Set.Icc (μ - t * σ) (μ + t * σ))ᶜ ⊆ {x : ℝ | t * σ ≤ |x - μ|} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    simp only [Set.mem_ofPred_eq]
    rcases hx with hlt | hgt
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hle : P.real (Set.Icc (μ - t * σ) (μ + t * σ))ᶜ ≤ 2 * Real.exp (-t ^ 2 / 2) :=
    (measureReal_mono hcompl).trans (gaussianReal_abs_sub_ge_le μ hσ ht)
  have hcompEq : P.real (Set.Icc (μ - t * σ) (μ + t * σ))ᶜ =
      1 - P.real (Set.Icc (μ - t * σ) (μ + t * σ)) := by
    rw [probReal_compl_eq_one_sub measurableSet_Icc]
  linarith

private lemma two_mul_exp_neg_twentyfive_div_two_lt :
    2 * Real.exp (-(5 : ℝ) ^ 2 / 2) < 1 / 10000 := by
  have hstep : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hpow : (3 / 2 : ℝ) ^ 25 ≤ Real.exp (25 / 2) := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hstep 25
    rw [← Real.exp_nat_mul] at h1
    have harg : (25 : ℕ) * (1 / 2 : ℝ) = 25 / 2 := by norm_num
    rwa [harg] at h1
  have hgt : (20000 : ℝ) < Real.exp (25 / 2) := by
    have hnum : (20000 : ℝ) < (3 / 2 : ℝ) ^ 25 := by norm_num
    linarith [hpow, hnum]
  have hexp_eq : Real.exp (-(5 : ℝ) ^ 2 / 2) = (Real.exp (25 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    norm_num
  rw [hexp_eq]
  have hpos : 0 < Real.exp (25 / 2) := Real.exp_pos _
  rw [show 2 * (Real.exp (25 / 2))⁻¹ = 2 / Real.exp (25 / 2) by ring,
    div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 10000)]
  linarith [hgt]

/-- Five-sigma Gaussian concentration (`main.tex:372, 394`): for any `μ : ℝ` and `σ > 0`,
`N(μ, σ^2)` places probability strictly greater than `9999 / 10000` (hence `> 99 / 100`)
inside `[μ - 5σ, μ + 5σ]`. -/
theorem gaussianReal_Icc_five_sigma (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (9999 / 10000 : ℝ) <
      (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real
        (Set.Icc (μ - 5 * σ) (μ + 5 * σ)) := by
  have hbd := gaussianReal_Icc_ge_one_sub_two_exp μ hσ (by norm_num : (0 : ℝ) ≤ 5)
  linarith [two_mul_exp_neg_twentyfive_div_two_lt]

/-! ### Section 2.2: Diagonal Distribution (`algo:diagonal`) -/

/-- The diagonal line `{(x, y) ∈ ℝ^2 | x = y}` (`main.tex:371`). -/
def diagonalLine : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 = p.2}

/-- Membership characterization for `diagonalLine`. -/
theorem mem_diagonalLine_iff (p : ℝ × ℝ) : p ∈ diagonalLine ↔ p.1 = p.2 := by
  rfl

/-- Orthogonal offset point `(c + d / √2, c - d / √2)` from Algorithm 2 (`algo:diagonal`,
`main.tex:381-382`). -/
noncomputable def diagonalFromOffset (c d : ℝ) : ℝ × ℝ :=
  (c + d / Real.sqrt 2, c - d / Real.sqrt 2)

/-- First coordinate of `diagonalFromOffset`. -/
theorem diagonalFromOffset_fst (c d : ℝ) :
    (diagonalFromOffset c d).1 = c + d / Real.sqrt 2 := by rfl

/-- Second coordinate of `diagonalFromOffset`. -/
theorem diagonalFromOffset_snd (c d : ℝ) :
    (diagonalFromOffset c d).2 = c - d / Real.sqrt 2 := by rfl

/-- The coordinate average of `diagonalFromOffset c d` recovers `c`. -/
theorem diagonalFromOffset_avg (c d : ℝ) :
    ((diagonalFromOffset c d).1 + (diagonalFromOffset c d).2) / 2 = c := by
  rw [diagonalFromOffset_fst, diagonalFromOffset_snd]
  ring

/-- The displacement vector `(x - c, y - c)` of `diagonalFromOffset c d` is orthogonal to the
diagonal direction `(1, 1)` (`main.tex:372`). -/
theorem diagonalFromOffset_orthogonal (c d : ℝ) :
    ((diagonalFromOffset c d).1 - c) * 1 + ((diagonalFromOffset c d).2 - c) * 1 = 0 := by
  rw [diagonalFromOffset_fst, diagonalFromOffset_snd]
  ring

/-- Squared Euclidean distance from `diagonalFromOffset c d` to `(c, c)` equals `d^2`
(`main.tex:372`). -/
theorem diagonalFromOffset_dist_sq (c d : ℝ) :
    ((diagonalFromOffset c d).1 - c) ^ 2 + ((diagonalFromOffset c d).2 - c) ^ 2 = d ^ 2 := by
  rw [diagonalFromOffset_fst, diagonalFromOffset_snd]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    (c + d / Real.sqrt 2 - c) ^ 2 + (c - d / Real.sqrt 2 - c) ^ 2
      = 2 * (d ^ 2 / Real.sqrt 2 ^ 2) := by ring
    _ = d ^ 2 := by rw [hsq]; ring

/-- Exact Euclidean distance from `diagonalFromOffset c d` to `(c, c)` is `|d|` (`main.tex:372`). -/
theorem diagonalFromOffset_euclidDist_eq (c d : ℝ) :
    Real.sqrt (((diagonalFromOffset c d).1 - c) ^ 2 + ((diagonalFromOffset c d).2 - c) ^ 2) =
      |d| := by
  rw [diagonalFromOffset_dist_sq, Real.sqrt_sq_eq_abs]

/-- Optimality of the orthogonal projection: for every point `(t, t)` on `diagonalLine`, the
Euclidean distance from `diagonalFromOffset c d` to `(t, t)` is at least `|d|`, proving that
`|d|` is the exact distance to the diagonal line `x = y` (`main.tex:372`). -/
theorem diagonalFromOffset_min_dist_to_diagonal (c d t : ℝ) :
    |d| ≤
      Real.sqrt (((diagonalFromOffset c d).1 - t) ^ 2 + ((diagonalFromOffset c d).2 - t) ^ 2) := by
  have hpyth :
      ((diagonalFromOffset c d).1 - t) ^ 2 + ((diagonalFromOffset c d).2 - t) ^ 2 =
        d ^ 2 + 2 * (c - t) ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [diagonalFromOffset_fst, diagonalFromOffset_snd]
    calc
      (c + d / Real.sqrt 2 - t) ^ 2 + (c - d / Real.sqrt 2 - t) ^ 2
        = 2 * (d ^ 2 / Real.sqrt 2 ^ 2) + 2 * (c - t) ^ 2 := by ring
      _ = d ^ 2 + 2 * (c - t) ^ 2 := by rw [hsq]; ring
  rw [hpyth, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c - t)])

/-- Algorithm 2 (`GenPNT_dia`, `algo:diagonal`, `main.tex:374-387`): given `perc, buf` and
independent uniform draws `uBern, uC, uN1, uN2`, returns `(c, c)` when `Bernoulli(perc) = 1`
and `diagonalFromOffset c (N(0, buf / 5))` otherwise. -/
noncomputable def genPntDiagonal (perc buf uBern uC uN1 uN2 : ℝ) : ℝ × ℝ :=
  if bernoulliSample perc uBern = 1 then
    (uniformSample 0 1 uC, uniformSample 0 1 uC)
  else
    diagonalFromOffset (uniformSample 0 1 uC) (boxMullerSin 0 (buf / 5) uN1 uN2)

/-- On the `Bernoulli(perc) = 1` branch (`uBern < perc`), Algorithm 2 outputs a point on
`diagonalLine ∩ unitSquareSet` whenever `uC ∈ [0, 1]` (`main.tex:376-377`). -/
theorem genPntDiagonal_on_line_of_lt {perc buf uBern uC uN1 uN2 : ℝ}
    (hbern : uBern < perc) (huC : uC ∈ Set.Icc (0 : ℝ) 1) :
    genPntDiagonal perc buf uBern uC uN1 uN2 ∈ diagonalLine ∩ unitSquareSet := by
  have h1 : bernoulliSample perc uBern = 1 := bernoulliSample_of_lt hbern
  simp only [genPntDiagonal, h1, ↓reduceIte, uniformSample_zero_one, Set.mem_inter_iff,
    mem_diagonalLine_iff, mem_unitSquareSet_iff]
  exact ⟨trivial, huC.1, huC.2, huC.1, huC.2⟩

/-- Probability that Algorithm 2 selects the on-diagonal branch equals `perc` (`main.tex:372`). -/
theorem diagonal_onLine_branch_prob {perc : ℝ} (hp0 : 0 ≤ perc) (hp1 : perc ≤ 1) :
    (uniformMeasure 0 1).real {u | bernoulliSample perc u = 1} = perc := by
  have hset : {u : ℝ | bernoulliSample perc u = 1} = bernoulliSample perc ⁻¹' {(1 : ℕ)} := rfl
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_bernoulliSample perc)
    (measurableSet_singleton 1), map_bernoulliSample_uniformMeasure hp0 hp1,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl (by simp),
    ENNReal.coe_toReal]
  rfl

/-- Section 2.2 buffer-containment claim (`main.tex:372`): for any `buf > 0`, the Box–Muller
offset `d = N(0, buf / 5)` falls in `[-buf, +buf]` with probability strictly greater than
`9999 / 10000` (and hence `> 99 / 100`). -/
theorem diagonal_offset_mem_buffer_prob {buf : ℝ} (hbuf : 0 < buf) :
    (9999 / 10000 : ℝ) <
      ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).real
        {p : ℝ × ℝ | boxMullerSin 0 (buf / 5) p.1 p.2 ∈ Set.Icc (-buf) buf} := by
  have hlaw := boxMullerSin_law 0 (buf / 5)
  have hset : {p : ℝ × ℝ | boxMullerSin 0 (buf / 5) p.1 p.2 ∈ Set.Icc (-buf) buf} =
      (fun p : ℝ × ℝ ↦ boxMullerSin 0 (buf / 5) p.1 p.2) ⁻¹' Set.Icc (-buf) buf := rfl
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_boxMullerSin 0 (buf / 5))
    measurableSet_Icc, hlaw, ← measureReal_def]
  have hIcc : Set.Icc (-buf) buf = Set.Icc (0 - 5 * (buf / 5)) (0 + 5 * (buf / 5)) := by
    congr 1 <;> ring
  rw [hIcc]
  exact gaussianReal_Icc_five_sigma 0 (by positivity)

/-! ### Section 2.3: Gaussian Point Generator (`GenPNT_Gaussian`) -/

/-- The Gaussian point generator `GenPNT_Gaussian = (N(0.5, 0.1), N(0.5, 0.1))` (Section 2.3,
Equation (5), `main.tex:392-398`). -/
noncomputable def genPntGaussian (u₁ u₂ u₃ u₄ : ℝ) : ℝ × ℝ :=
  (boxMullerSin (1 / 2) (1 / 10) u₁ u₂, boxMullerSin (1 / 2) (1 / 10) u₃ u₄)

/-- Variance parameter `0.1^2 = 1 / 100` for each coordinate of the Gaussian generator. -/
noncomputable def gaussianCoordVar : NNReal :=
  NNReal.mk ((1 / 10 : ℝ) ^ 2) (sq_nonneg _)

/-- Exact 2D product law of `genPntGaussian` under four independent `Uniform(0, 1)` draws
(`main.tex:394-398`). -/
theorem genPntGaussian_law :
    (((uniformMeasure 0 1).prod (uniformMeasure 0 1)).prod
      ((uniformMeasure 0 1).prod (uniformMeasure 0 1))).map
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ genPntGaussian q.1.1 q.1.2 q.2.1 q.2.2) =
      (gaussianReal (1 / 2) gaussianCoordVar).prod (gaussianReal (1 / 2) gaussianCoordVar) := by
  have hprod : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ genPntGaussian q.1.1 q.1.2 q.2.1 q.2.2) =
      Prod.map (fun p : ℝ × ℝ ↦ boxMullerSin (1 / 2) (1 / 10) p.1 p.2)
        (fun p : ℝ × ℝ ↦ boxMullerSin (1 / 2) (1 / 10) p.1 p.2) := by
    ext q <;> rfl
  rw [hprod, ← Measure.map_prod_map _ _ (measurable_boxMullerSin _ _)
    (measurable_boxMullerSin _ _), boxMullerSin_law]
  rfl

/-- Each 1D coordinate `x ~ N(0.5, 0.1)` of the Gaussian generator falls in `[0, 1]` with
probability strictly greater than `9999 / 10000` (`main.tex:394`). -/
theorem gaussian_coord_mem_unitInterval_prob :
    (9999 / 10000 : ℝ) < (gaussianReal (1 / 2) gaussianCoordVar).real (Set.Icc 0 1) := by
  have hIcc : Set.Icc (0 : ℝ) 1 =
      Set.Icc (1 / 2 - 5 * (1 / 10 : ℝ)) (1 / 2 + 5 * (1 / 10 : ℝ)) := by
    congr 1 <;> norm_num
  rw [hIcc]
  exact gaussianReal_Icc_five_sigma (1 / 2) (by norm_num)

/-- Centering optimality via `CslibFrontier.Foundations.Probability.Gaussian.Real`: among all
unit-length intervals `[c - 1/2, c + 1/2]`, `[0, 1]` maximizes the 1D Gaussian coordinate
probability (`main.tex:393-394`). -/
theorem gaussian_coord_Icc_optimal (c : ℝ) :
    gaussianReal (1 / 2) gaussianCoordVar (Set.Icc (c - 1 / 2) (c + 1 / 2)) ≤
      gaussianReal (1 / 2) gaussianCoordVar (Set.Icc 0 1) := by
  have h := gaussianReal_Icc_le (1 / 2) gaussianCoordVar c (1 / 2)
  have h0 : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rwa [h0, h1] at h

/-- Section 2.3 unit-square containment claim (`main.tex:394`): a point `(x, y)` generated by
`GenPNT_Gaussian` falls inside `[0, 1]^2` with probability strictly greater than `9998 / 10000`
(and hence `> 99 / 100`). -/
theorem gaussian2D_mem_unitSquareSet_prob :
    (9998 / 10000 : ℝ) <
      ((gaussianReal (1 / 2) gaussianCoordVar).prod
        (gaussianReal (1 / 2) gaussianCoordVar)).real unitSquareSet := by
  rw [unitSquareSet_eq_prod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def]
  have h1 := gaussian_coord_mem_unitInterval_prob
  nlinarith

/-- General `d`-dimensional extension of Section 2.3 (`main.tex:394`): `d` independent
`N(0.5, 0.1)` coordinates land in `[0, 1]^d` with probability at least `(9999 / 10000)^d`. -/
theorem gaussianND_mem_unitCubeSet_prob (d : ℕ) :
    (9999 / 10000 : ℝ) ^ d ≤
      (Measure.pi (fun _ : Fin d ↦ gaussianReal (1 / 2) gaussianCoordVar)).real
        (unitCubeSet d) := by
  have hcube : unitCubeSet d = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    rw [mem_unitCubeSet_iff, Set.mem_univ_pi]
    simp only [Set.mem_Icc]
  have hpi : (Measure.pi (fun _ : Fin d ↦ gaussianReal (1 / 2) gaussianCoordVar))
      (unitCubeSet d) =
      ∏ _i : Fin d, gaussianReal (1 / 2) gaussianCoordVar (Set.Icc 0 1) := by
    rw [hcube]
    exact Measure.pi_pi (fun _ : Fin d ↦ gaussianReal (1 / 2) gaussianCoordVar)
      (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
  rw [measureReal_def, hpi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← measureReal_def]
  exact pow_le_pow_left₀ (by norm_num) (le_of_lt gaussian_coord_mem_unitInterval_prob) d

end Papers.arxiv_2107_08297
