module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banafsheh Behzad, Bhavana Bheem, Daniela
   Elizondo, Deyana Marsh, Susan Martonosi, "Prevalence and Propagation of Fake News",
   arXiv:2106.09586 (v1), https://arxiv.org/abs/2106.09586, DOI:
   https://doi.org/10.1080/2330443X.2023.2190368. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sharing Probability Model for Political News Propagation

This module formalizes the continuous-parameter sharing probability model of Behzad, Bheem,
Elizondo, Marsh, and Martonosi (`arXiv:2106.09586v1`), together with its feasible bias-truth
region and population-averaged sharing probability over discrete reader belief distributions.

## Main declarations

- `Papers.arxiv_2106_09586.sharingProb`: single-reader sharing probability `p(b, t, B)`
  modeled via `Real.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`).
- `Papers.arxiv_2106_09586.sharingProb_pos`, `Papers.arxiv_2106_09586.sharingProb_lt_one`:
  probability-range bounds in `(0, 1)` for `0 < fₗ, fᵣ ≤ 1`.
- `Papers.arxiv_2106_09586.sharingProb_le_of_abs_sub_le`,
  `Papers.arxiv_2106_09586.sharingProb_strictMono_truth`: monotonicity with respect to
  bias-belief alignment `|b - B|` and truthfulness `t`.
- `Papers.arxiv_2106_09586.sharingProb_strictConvexOn_truth`,
  `Papers.arxiv_2106_09586.sharingProb_strictConcaveOn_truth`,
  `Papers.arxiv_2106_09586.sharingProb_not_concaveOn_truth_unitInterval`: second-derivative
  convexity/concavity inflection analysis in `t` around `(b - B) ^ 2` and disproof of global
  concavity on `[0, 1]` whenever `b ≠ B`.
- `Papers.arxiv_2106_09586.feasibleRegion`: feasible article parameter region
  `|b| + t ≤ 1`, `b ∈ [-1, 1]`, `t ∈ [0, 1]`.
- `Papers.arxiv_2106_09586.popSharingProb`: population sharing rate averaged over a discrete
  reader belief distribution `μ : PMF ℝ`, with probability bounds and strict monotonicity in `t`.

## Source correspondence

Formalizes Section 2 (`FakeNews_arXiv.tex:81–121`, Equation (1) at
`FakeNews_arXiv.tex:97–103`), the feasible region from Section 3 (`FakeNews_arXiv.tex:134–144`),
and the population sharing function from Section 3.2 (`FakeNews_arXiv.tex:173–179`, Equation (2))
of `FakeNews_arXiv.tex` (`arXiv:2106.09586v1`).

## Formalization Notes

In Section 2 (`FakeNews_arXiv.tex:92`), Assumption 2 posits diminishing marginal increases
(concavity) in sharing rate as `t` increases, whereas Equation (1) (`FakeNews_arXiv.tex:97–103`)
is strictly convex on `(-∞, (b - B) ^ 2]` and strictly concave only on `[(b - B) ^ 2, ∞)`. Global
concavity on `[0, 1]` therefore fails whenever `b ≠ B` (formalized in
`Papers.arxiv_2106_09586.sharingProb_not_concaveOn_truth_unitInterval`). Also
`FakeNews_arXiv.tex:98` prints `p(b_t, t_i, B_j)` on the left-hand side for `p(b_i, t_i, B_j)`.
Additionally, the positivity and probability-scaling conditions `0 < fₗ, fᵣ ≤ 1` and `0 < kₗ, kᵣ`
left implicit in `FakeNews_arXiv.tex:89–103` are stated explicitly as theorem hypotheses.
-/

public section

namespace Papers.arxiv_2106_09586

open scoped BigOperators ENNReal

section ProbabilityModel

/-- Single-reader sharing probability `p(b, t, B)` of an article with bias `b` and truthfulness
`t` by a reader with political belief `B`, with left/right scale factors `fₗ, fᵣ` and decay
rates `kₗ, kᵣ` (Equation (1), `FakeNews_arXiv.tex:97–103`, of `arXiv:2106.09586v1`). -/
noncomputable def sharingProb (fₗ fᵣ kₗ kᵣ b t B : ℝ) : ℝ :=
  if B < 0 then fₗ * Real.sigmoid (kₗ * (t - (b - B) ^ 2))
  else fᵣ * Real.sigmoid (kᵣ * (t - (b - B) ^ 2))

/-- Unfolding formula for `sharingProb`. -/
lemma sharingProb_def (fₗ fᵣ kₗ kᵣ b t B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B =
      if B < 0 then fₗ * Real.sigmoid (kₗ * (t - (b - B) ^ 2))
      else fᵣ * Real.sigmoid (kᵣ * (t - (b - B) ^ 2)) := by
  unfold sharingProb
  rfl

/-- Evaluation of `sharingProb` for left-political reader belief `B < 0`. -/
@[simp]
lemma sharingProb_of_neg {fₗ fᵣ kₗ kᵣ b t B : ℝ} (hB : B < 0) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B = fₗ * Real.sigmoid (kₗ * (t - (b - B) ^ 2)) := by
  rw [sharingProb_def, ite_eq_left_iff]
  exact fun h ↦ absurd hB h

/-- Evaluation of `sharingProb` for non-negative reader belief `0 ≤ B`. -/
@[simp]
lemma sharingProb_of_nonneg {fₗ fᵣ kₗ kᵣ b t B : ℝ} (hB : 0 ≤ B) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B = fᵣ * Real.sigmoid (kᵣ * (t - (b - B) ^ 2)) := by
  rw [sharingProb_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_lt.mpr hB)

/-- Explicit exponential-fraction representation of `sharingProb` for `B < 0`. -/
lemma sharingProb_eq_div_of_neg {fₗ fᵣ kₗ kᵣ b t B : ℝ} (hB : B < 0) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B = fₗ / (1 + Real.exp (-kₗ * (t - (b - B) ^ 2))) := by
  rw [sharingProb_of_neg hB, Real.sigmoid_def, div_eq_mul_inv, neg_mul]

/-- Explicit exponential-fraction representation of `sharingProb` for `0 ≤ B`. -/
lemma sharingProb_eq_div_of_nonneg {fₗ fᵣ kₗ kᵣ b t B : ℝ} (hB : 0 ≤ B) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B = fᵣ / (1 + Real.exp (-kᵣ * (t - (b - B) ^ 2))) := by
  rw [sharingProb_of_nonneg hB, Real.sigmoid_def, div_eq_mul_inv, neg_mul]

/-- Reflection symmetry of `sharingProb` when left and right model parameters coincide. -/
lemma sharingProb_symm (f k b t B : ℝ) :
    sharingProb f f k k (-b) t (-B) = sharingProb f f k k b t B := by
  rcases lt_trichotomy B 0 with hB | rfl | hB
  · rw [sharingProb_of_neg hB, sharingProb_of_nonneg (neg_nonneg.mpr hB.le)]
    have hsq : (-b - -B) ^ 2 = (b - B) ^ 2 := by ring
    rw [hsq]
  · simp
  · rw [sharingProb_of_nonneg hB.le, sharingProb_of_neg (neg_lt_zero.mpr hB)]
    have hsq : (-b - -B) ^ 2 = (b - B) ^ 2 := by ring
    rw [hsq]

private noncomputable def branchF (fₗ fᵣ B : ℝ) : ℝ :=
  if B < 0 then fₗ else fᵣ

private noncomputable def branchK (kₗ kᵣ B : ℝ) : ℝ :=
  if B < 0 then kₗ else kᵣ

private lemma sharingProb_eq_branch (fₗ fᵣ kₗ kᵣ b t B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B =
      branchF fₗ fᵣ B * Real.sigmoid (branchK kₗ kᵣ B * (t - (b - B) ^ 2)) := by
  by_cases hB : B < 0 <;> simp [sharingProb, branchF, branchK, hB]

private lemma branchF_pos {fₗ fᵣ : ℝ} (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (B : ℝ) :
    0 < branchF fₗ fᵣ B := by
  by_cases hB : B < 0 <;> simp [branchF, hB, hfₗ, hfᵣ]

private lemma branchF_nonneg {fₗ fᵣ : ℝ} (hfₗ : 0 ≤ fₗ) (hfᵣ : 0 ≤ fᵣ) (B : ℝ) :
    0 ≤ branchF fₗ fᵣ B := by
  by_cases hB : B < 0 <;> simp [branchF, hB, hfₗ, hfᵣ]

private lemma branchF_le_one {fₗ fᵣ : ℝ} (hfₗ : fₗ ≤ 1) (hfᵣ : fᵣ ≤ 1) (B : ℝ) :
    branchF fₗ fᵣ B ≤ 1 := by
  by_cases hB : B < 0 <;> simp [branchF, hB, hfₗ, hfᵣ]

private lemma branchK_pos {kₗ kᵣ : ℝ} (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (B : ℝ) :
    0 < branchK kₗ kᵣ B := by
  by_cases hB : B < 0 <;> simp [branchK, hB, hkₗ, hkᵣ]

private lemma branchK_nonneg {kₗ kᵣ : ℝ} (hkₗ : 0 ≤ kₗ) (hkᵣ : 0 ≤ kᵣ) (B : ℝ) :
    0 ≤ branchK kₗ kᵣ B := by
  by_cases hB : B < 0 <;> simp [branchK, hB, hkₗ, hkᵣ]

/-- Sharing probability is strictly positive when `0 < fₗ` and `0 < fᵣ`. -/
theorem sharingProb_pos {fₗ fᵣ : ℝ} (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (kₗ kᵣ b t B : ℝ) :
    0 < sharingProb fₗ fᵣ kₗ kᵣ b t B := by
  rw [sharingProb_eq_branch]
  exact mul_pos (branchF_pos hfₗ hfᵣ B) (Real.sigmoid_pos _)

/-- Sharing probability is nonnegative when `0 ≤ fₗ` and `0 ≤ fᵣ`. -/
theorem sharingProb_nonneg {fₗ fᵣ : ℝ} (hfₗ : 0 ≤ fₗ) (hfᵣ : 0 ≤ fᵣ) (kₗ kᵣ b t B : ℝ) :
    0 ≤ sharingProb fₗ fᵣ kₗ kᵣ b t B := by
  rw [sharingProb_eq_branch]
  exact mul_nonneg (branchF_nonneg hfₗ hfᵣ B) (Real.sigmoid_nonneg _)

/-- Sharing probability is strictly less than `1` whenever `fₗ ≤ 1` and `fᵣ ≤ 1`. -/
theorem sharingProb_lt_one {fₗ fᵣ : ℝ} (hfₗ : fₗ ≤ 1) (hfᵣ : fᵣ ≤ 1) (kₗ kᵣ b t B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B < 1 := by
  rw [sharingProb_eq_branch]
  have hF : branchF fₗ fᵣ B ≤ 1 := branchF_le_one hfₗ hfᵣ B
  have hsig_pos : 0 < Real.sigmoid (branchK kₗ kᵣ B * (t - (b - B) ^ 2)) :=
    Real.sigmoid_pos _
  have hsig_lt : Real.sigmoid (branchK kₗ kᵣ B * (t - (b - B) ^ 2)) < 1 :=
    Real.sigmoid_lt_one _
  rcases le_or_gt (branchF fₗ fᵣ B) 0 with hF0 | hF0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hF0 hsig_pos.le) zero_lt_one
  · calc
      branchF fₗ fᵣ B * Real.sigmoid (branchK kₗ kᵣ B * (t - (b - B) ^ 2))
          < branchF fₗ fᵣ B * 1 := mul_lt_mul_of_pos_left hsig_lt hF0
      _ ≤ 1 := by simpa using hF

/-- Sharing probability is at most `1` whenever `fₗ ≤ 1` and `fᵣ ≤ 1`. -/
theorem sharingProb_le_one {fₗ fᵣ : ℝ} (hfₗ : fₗ ≤ 1) (hfᵣ : fᵣ ≤ 1) (kₗ kᵣ b t B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B ≤ 1 :=
  (sharingProb_lt_one hfₗ hfᵣ kₗ kᵣ b t B).le

/-- Universal magnitude bound `|sharingProb fₗ fᵣ kₗ kᵣ b t B| ≤ max |fₗ| |fᵣ|`. -/
lemma sharingProb_abs_le_max (fₗ fᵣ kₗ kᵣ b t B : ℝ) :
    |sharingProb fₗ fᵣ kₗ kᵣ b t B| ≤ max |fₗ| |fᵣ| := by
  rw [sharingProb_eq_branch, abs_mul]
  have hsig_abs : |Real.sigmoid (branchK kₗ kᵣ B * (t - (b - B) ^ 2))| ≤ 1 := by
    rw [abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact Real.sigmoid_le_one _
  have hF : |branchF fₗ fᵣ B| ≤ max |fₗ| |fᵣ| := by
    by_cases hB : B < 0
    · simp [branchF, hB]
    · simp [branchF, hB]
  calc
    |branchF fₗ fᵣ B| * |Real.sigmoid (branchK kₗ kᵣ B * (t - (b - B) ^ 2))|
        ≤ |branchF fₗ fᵣ B| * 1 := mul_le_mul_of_nonneg_left hsig_abs (abs_nonneg _)
    _ ≤ max |fₗ| |fᵣ| := by simpa using hF

/-- For a fixed reader belief `B` and positive parameters, comparing `sharingProb` reduces to
comparing `t - (b - B) ^ 2`. -/
theorem sharingProb_le_iff_le_quad {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (b₁ t₁ b₂ t₂ B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b₁ t₁ B ≤ sharingProb fₗ fᵣ kₗ kᵣ b₂ t₂ B ↔
      t₁ - (b₁ - B) ^ 2 ≤ t₂ - (b₂ - B) ^ 2 := by
  rw [sharingProb_eq_branch, sharingProb_eq_branch,
    mul_le_mul_iff_right₀ (branchF_pos hfₗ hfᵣ B), Real.sigmoid_le_iff,
    mul_le_mul_iff_right₀ (branchK_pos hkₗ hkᵣ B)]

/-- Strict comparison of `sharingProb` for a fixed reader belief `B` reduces to strict comparison
of `t - (b - B) ^ 2`. -/
theorem sharingProb_lt_iff_lt_quad {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (b₁ t₁ b₂ t₂ B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b₁ t₁ B < sharingProb fₗ fᵣ kₗ kᵣ b₂ t₂ B ↔
      t₁ - (b₁ - B) ^ 2 < t₂ - (b₂ - B) ^ 2 := by
  rw [sharingProb_eq_branch, sharingProb_eq_branch,
    mul_lt_mul_iff_right₀ (branchF_pos hfₗ hfᵣ B), Real.sigmoid_lt_iff,
    mul_lt_mul_iff_right₀ (branchK_pos hkₗ hkᵣ B)]

/-- Equality of `sharingProb` for a fixed reader belief `B` reduces to equality of
`t - (b - B) ^ 2`. -/
theorem sharingProb_eq_iff_eq_quad {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (b₁ t₁ b₂ t₂ B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b₁ t₁ B = sharingProb fₗ fᵣ kₗ kᵣ b₂ t₂ B ↔
      t₁ - (b₁ - B) ^ 2 = t₂ - (b₂ - B) ^ 2 := by
  rw [sharingProb_eq_branch, sharingProb_eq_branch,
    mul_right_inj' (branchF_pos hfₗ hfᵣ B).ne', Real.sigmoid_inj,
    mul_right_inj' (branchK_pos hkₗ hkᵣ B).ne']

/-- Model Assumption 1: sharing probability increases as the bias-belief distance `|b - B|`
decreases, for fixed reader belief `B`. -/
theorem sharingProb_le_of_abs_sub_le {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 ≤ fₗ) (hfᵣ : 0 ≤ fᵣ) (hkₗ : 0 ≤ kₗ) (hkᵣ : 0 ≤ kᵣ)
    {b₁ b₂ t B : ℝ} (hdist : |b₁ - B| ≤ |b₂ - B|) :
    sharingProb fₗ fᵣ kₗ kᵣ b₂ t B ≤ sharingProb fₗ fᵣ kₗ kᵣ b₁ t B := by
  rw [sharingProb_eq_branch, sharingProb_eq_branch]
  refine mul_le_mul_of_nonneg_left ?_ (branchF_nonneg hfₗ hfᵣ B)
  refine Real.sigmoid_le (mul_le_mul_of_nonneg_left ?_ (branchK_nonneg hkₗ hkᵣ B))
  have hsq : (b₁ - B) ^ 2 ≤ (b₂ - B) ^ 2 := by
    rw [← sq_abs (b₁ - B), ← sq_abs (b₂ - B)]
    exact sq_le_sq' (by linarith [abs_nonneg (b₁ - B)]) hdist
  linarith

/-- Strict version of Model Assumption 1 for fixed `B` and positive parameters. -/
theorem sharingProb_lt_of_abs_sub_lt {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b₁ b₂ t B : ℝ} (hdist : |b₁ - B| < |b₂ - B|) :
    sharingProb fₗ fᵣ kₗ kᵣ b₂ t B < sharingProb fₗ fᵣ kₗ kᵣ b₁ t B := by
  rw [sharingProb_lt_iff_lt_quad hfₗ hfᵣ hkₗ hkᵣ]
  have hsq : (b₁ - B) ^ 2 < (b₂ - B) ^ 2 := by
    rw [← sq_abs (b₁ - B), ← sq_abs (b₂ - B)]
    exact pow_lt_pow_left₀ hdist (abs_nonneg _) (by decide)
  linarith

/-- Symmetric Assumption 1 comparison across distinct beliefs `B₁, B₂` when `fₗ = fᵣ` and
`kₗ = kᵣ`. -/
theorem sharingProb_le_of_abs_sub_le_symm {f k : ℝ} (hf : 0 ≤ f) (hk : 0 ≤ k)
    {b₁ b₂ t B₁ B₂ : ℝ} (hdist : |b₁ - B₁| ≤ |b₂ - B₂|) :
    sharingProb f f k k b₂ t B₂ ≤ sharingProb f f k k b₁ t B₁ := by
  have h1 : sharingProb f f k k b₁ t B₁ = f * Real.sigmoid (k * (t - (b₁ - B₁) ^ 2)) := by
    by_cases h : B₁ < 0
    · simp [h]
    · simp [not_lt.mp h]
  have h2 : sharingProb f f k k b₂ t B₂ = f * Real.sigmoid (k * (t - (b₂ - B₂) ^ 2)) := by
    by_cases h : B₂ < 0
    · simp [h]
    · simp [not_lt.mp h]
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (Real.sigmoid_le (mul_le_mul_of_nonneg_left ?_ hk)) hf
  have hsq : (b₁ - B₁) ^ 2 ≤ (b₂ - B₂) ^ 2 := by
    rw [← sq_abs (b₁ - B₁), ← sq_abs (b₂ - B₂)]
    exact sq_le_sq' (by linarith [abs_nonneg (b₁ - B₁)]) hdist
  linarith

/-- Strict symmetric Assumption 1 comparison across beliefs `B₁, B₂` when `fₗ = fᵣ` and
`kₗ = kᵣ`. -/
theorem sharingProb_lt_of_abs_sub_lt_symm {f k : ℝ} (hf : 0 < f) (hk : 0 < k)
    {b₁ b₂ t B₁ B₂ : ℝ} (hdist : |b₁ - B₁| < |b₂ - B₂|) :
    sharingProb f f k k b₂ t B₂ < sharingProb f f k k b₁ t B₁ := by
  have h1 : sharingProb f f k k b₁ t B₁ = f * Real.sigmoid (k * (t - (b₁ - B₁) ^ 2)) := by
    by_cases h : B₁ < 0
    · simp [h]
    · simp [not_lt.mp h]
  have h2 : sharingProb f f k k b₂ t B₂ = f * Real.sigmoid (k * (t - (b₂ - B₂) ^ 2)) := by
    by_cases h : B₂ < 0
    · simp [h]
    · simp [not_lt.mp h]
  rw [h1, h2, mul_lt_mul_iff_right₀ hf, Real.sigmoid_lt_iff, mul_lt_mul_iff_right₀ hk]
  have hsq : (b₁ - B₁) ^ 2 < (b₂ - B₂) ^ 2 := by
    rw [← sq_abs (b₁ - B₁), ← sq_abs (b₂ - B₂)]
    exact pow_lt_pow_left₀ hdist (abs_nonneg _) (by decide)
  linarith

/-- Model Assumption 2 (monotonicity): sharing probability is strictly increasing in article
truthfulness `t` whenever parameters are positive. -/
theorem sharingProb_strictMono_truth {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (b B : ℝ) :
    StrictMono (fun t ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B) := by
  intro t₁ t₂ ht
  rw [sharingProb_lt_iff_lt_quad hfₗ hfᵣ hkₗ hkᵣ]
  linarith

private lemma hasDerivAt_sigmoid_affine (k c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sigmoid (k * (s - c)))
      (Real.sigmoid (k * (t - c)) * (1 - Real.sigmoid (k * (t - c))) * k) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * (s - c)) k t := by
    simpa using (((hasDerivAt_id t).sub_const c).const_mul k)
  exact HasDerivAt.comp (h₂ := Real.sigmoid) t (Real.hasDerivAt_sigmoid (k * (t - c))) hlin

private lemma deriv_sigmoid_affine (f k c : ℝ) :
    deriv (fun t : ℝ ↦ f * Real.sigmoid (k * (t - c))) =
      fun t : ℝ ↦ f * k * (Real.sigmoid (k * (t - c)) * (1 - Real.sigmoid (k * (t - c)))) := by
  ext t
  have hsig : HasDerivAt (fun s : ℝ ↦ f * Real.sigmoid (k * (s - c)))
      (f * (Real.sigmoid (k * (t - c)) * (1 - Real.sigmoid (k * (t - c))) * k)) t :=
    (hasDerivAt_sigmoid_affine k c t).const_mul f
  rw [hsig.deriv]
  ring

private lemma hasDerivAt_deriv_sigmoid_affine (f k c t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ f * Real.sigmoid (k * (s - c))))
      (f * k ^ 2 * (Real.sigmoid (k * (t - c)) * (1 - Real.sigmoid (k * (t - c))) *
        (1 - 2 * Real.sigmoid (k * (t - c))))) t := by
  rw [deriv_sigmoid_affine]
  have hcomp := hasDerivAt_sigmoid_affine k c t
  have hprod : HasDerivAt
      (fun s : ℝ ↦ f * k * (Real.sigmoid (k * (s - c)) * (1 - Real.sigmoid (k * (s - c)))))
      (f * k * ((Real.sigmoid (k * (t - c)) * (1 - Real.sigmoid (k * (t - c))) * k) *
        (1 - Real.sigmoid (k * (t - c))) +
        Real.sigmoid (k * (t - c)) *
          (-(Real.sigmoid (k * (t - c)) * (1 - Real.sigmoid (k * (t - c))) * k)))) t :=
    (hcomp.mul (hcomp.const_sub 1)).const_mul (f * k)
  convert hprod using 1
  ring

private lemma strictConvexOn_sigmoid_affine {f k c : ℝ} (hf : 0 < f) (hk : 0 < k) :
    StrictConvexOn ℝ (Set.Iic c) (fun t : ℝ ↦ f * Real.sigmoid (k * (t - c))) := by
  refine strictConvexOn_of_deriv2_pos (convex_Iic c) ?_ ?_
  · exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).continuousOn
  · intro t ht
    rw [interior_Iic] at ht
    have hlt0 : k * (t - c) < 0 := mul_neg_of_pos_of_neg hk (sub_neg.mpr ht)
    have hsig_pos : 0 < Real.sigmoid (k * (t - c)) := Real.sigmoid_pos _
    have hsig_half : Real.sigmoid (k * (t - c)) < 1 / 2 := by
      rw [one_div, ← Real.sigmoid_zero]
      exact Real.sigmoid_strictMono hlt0
    have h2 : deriv^[2] (fun s : ℝ ↦ f * Real.sigmoid (k * (s - c))) t =
        f * k ^ 2 * (Real.sigmoid (k * (t - c)) * (1 - Real.sigmoid (k * (t - c))) *
          (1 - 2 * Real.sigmoid (k * (t - c)))) :=
      (hasDerivAt_deriv_sigmoid_affine f k c t).deriv
    rw [h2]
    have h1 : 0 < 1 - Real.sigmoid (k * (t - c)) := sub_pos.mpr (Real.sigmoid_lt_one _)
    have h3 : 0 < 1 - 2 * Real.sigmoid (k * (t - c)) := by linarith
    positivity

private lemma strictConcaveOn_sigmoid_affine {f k c : ℝ} (hf : 0 < f) (hk : 0 < k) :
    StrictConcaveOn ℝ (Set.Ici c) (fun t : ℝ ↦ f * Real.sigmoid (k * (t - c))) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici c) ?_ ?_
  · exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    have hgt0 : 0 < k * (t - c) := mul_pos hk (sub_pos.mpr ht)
    have hsig_pos : 0 < Real.sigmoid (k * (t - c)) := Real.sigmoid_pos _
    have hsig_half : 1 / 2 < Real.sigmoid (k * (t - c)) := by
      rw [one_div, ← Real.sigmoid_zero]
      exact Real.sigmoid_strictMono hgt0
    have h2 : deriv^[2] (fun s : ℝ ↦ f * Real.sigmoid (k * (s - c))) t =
        f * k ^ 2 * (Real.sigmoid (k * (t - c)) * (1 - Real.sigmoid (k * (t - c))) *
          (1 - 2 * Real.sigmoid (k * (t - c)))) :=
      (hasDerivAt_deriv_sigmoid_affine f k c t).deriv
    rw [h2]
    have h1 : 0 < 1 - Real.sigmoid (k * (t - c)) := sub_pos.mpr (Real.sigmoid_lt_one _)
    have h3 : 1 - 2 * Real.sigmoid (k * (t - c)) < 0 := by linarith
    have hfk : 0 < f * k ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg hfk (mul_neg_of_pos_of_neg (mul_pos hsig_pos h1) h3)

/-- Convexity regime of `sharingProb` in truthfulness `t`: for `t ≤ (b - B) ^ 2`, sharing
probability is strictly convex (marginal increases grow with `t`). -/
theorem sharingProb_strictConvexOn_truth {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (b B : ℝ) :
    StrictConvexOn ℝ (Set.Iic ((b - B) ^ 2)) (fun t ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B) := by
  have hfun : (fun t ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B) =
      fun t ↦ branchF fₗ fᵣ B * Real.sigmoid (branchK kₗ kᵣ B * (t - (b - B) ^ 2)) := by
    ext t
    exact sharingProb_eq_branch fₗ fᵣ kₗ kᵣ b t B
  rw [hfun]
  exact strictConvexOn_sigmoid_affine (branchF_pos hfₗ hfᵣ B) (branchK_pos hkₗ hkᵣ B)

/-- Concavity regime of `sharingProb` in truthfulness `t`: for `t ≥ (b - B) ^ 2`, sharing
probability is strictly concave (diminishing marginal increases hold on `[(b - B) ^ 2, ∞)`). -/
theorem sharingProb_strictConcaveOn_truth {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (b B : ℝ) :
    StrictConcaveOn ℝ (Set.Ici ((b - B) ^ 2)) (fun t ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B) := by
  have hfun : (fun t ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B) =
      fun t ↦ branchF fₗ fᵣ B * Real.sigmoid (branchK kₗ kᵣ B * (t - (b - B) ^ 2)) := by
    ext t
    exact sharingProb_eq_branch fₗ fᵣ kₗ kᵣ b t B
  rw [hfun]
  exact strictConcaveOn_sigmoid_affine (branchF_pos hfₗ hfᵣ B) (branchK_pos hkₗ hkᵣ B)

/-- Counterexample for Section 2 Assumption 2 (`FakeNews_arXiv.tex:92–103`): whenever `b ≠ B` and
parameters are positive, `t ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B` fails to be concave on `[0, 1]`. -/
theorem sharingProb_not_concaveOn_truth_unitInterval {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b B : ℝ} (hneq : b ≠ B) :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B) := by
  intro hconc
  let c : ℝ := min 1 ((b - B) ^ 2)
  have hsq_pos : 0 < (b - B) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)
  have hc_pos : 0 < c := lt_min zero_lt_one hsq_pos
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le_sq : c ≤ (b - B) ^ 2 := min_le_right _ _
  have h0_iic : (0 : ℝ) ∈ Set.Iic ((b - B) ^ 2) := hsq_pos.le
  have hc_iic : c ∈ Set.Iic ((b - B) ^ 2) := hc_le_sq
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc_icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc_pos.le, hc_le1⟩
  have hconv := sharingProb_strictConvexOn_truth hfₗ hfᵣ hkₗ hkᵣ b B
  have hlt := @hconv.2 0 h0_iic c hc_iic hc_pos.ne (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hle := @hconc.2 0 h0_icc c hc_icc (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Feasible `(b, t)` region for the constrained optimization problems of Section 3:
`|b| + t ≤ 1`, `-1 ≤ b ≤ 1`, and `0 ≤ t ≤ 1`. -/
def feasibleRegion : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | |x.1| + x.2 ≤ 1 ∧ x.1 ∈ Set.Icc (-1) 1 ∧ x.2 ∈ Set.Icc 0 1}

/-- Membership characterization for `feasibleRegion`. -/
@[simp]
lemma mem_feasibleRegion_iff (b t : ℝ) :
    (b, t) ∈ feasibleRegion ↔ |b| + t ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 := by
  unfold feasibleRegion
  simp [Set.mem_Icc, and_assoc]

/-- Simplified membership characterization for `feasibleRegion`: `|b| + t ≤ 1` and `0 ≤ t`
already imply `b ∈ [-1, 1]` and `t ≤ 1`. -/
lemma mem_feasibleRegion_iff_nonneg (b t : ℝ) :
    (b, t) ∈ feasibleRegion ↔ |b| + t ≤ 1 ∧ 0 ≤ t := by
  rw [mem_feasibleRegion_iff]
  constructor
  · rintro ⟨hbt, _, _, ht0, _⟩
    exact ⟨hbt, ht0⟩
  · rintro ⟨hbt, ht0⟩
    have hbabs : |b| ≤ 1 := by linarith
    have hb1 : -1 ≤ b ∧ b ≤ 1 := abs_le.mp hbabs
    have ht1 : t ≤ 1 := by linarith [abs_nonneg b]
    exact ⟨hbt, hb1.1, hb1.2, ht0, ht1⟩

end ProbabilityModel

section PopulationModel

/-- Expected sharing rate `p(b, t) = ∑' B, (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B` over a
discrete distribution `μ : PMF ℝ` of reader political beliefs (Equation (2),
`FakeNews_arXiv.tex:176–179`). -/
noncomputable def popSharingProb (fₗ fᵣ kₗ kᵣ b t : ℝ) (μ : PMF ℝ) : ℝ :=
  ∑' B : ℝ, (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B

/-- Unfolding formula for `popSharingProb`. -/
lemma popSharingProb_def (fₗ fᵣ kₗ kᵣ b t : ℝ) (μ : PMF ℝ) :
    popSharingProb fₗ fᵣ kₗ kᵣ b t μ =
      ∑' B : ℝ, (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B := by
  unfold popSharingProb
  rfl

/-- Real-valued probability weights `(μ B).toReal` of any `PMF α` have sum `1`. -/
private lemma hasSum_pmf_toReal_one {α : Type*} (μ : PMF α) :
    HasSum (fun a : α ↦ (μ a).toReal) 1 := by
  have h_lift : HasSum (fun a : α ↦ (μ a).toNNReal) 1 := by
    rw [← ENNReal.hasSum_coe]
    simpa [ENNReal.coe_toNNReal (μ.apply_ne_top _)] using μ.hasSum_coe_one
  exact NNReal.hasSum_coe.mpr h_lift

/-- Real-valued probability weights `(μ B).toReal` of any `PMF α` are summable. -/
private lemma summable_pmf_toReal {α : Type*} (μ : PMF α) :
    Summable (fun a : α ↦ (μ a).toReal) :=
  (hasSum_pmf_toReal_one μ).summable

/-- The summand `(μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B` is unconditionally summable. -/
lemma summable_pmf_mul_sharingProb (fₗ fᵣ kₗ kᵣ b t : ℝ) (μ : PMF ℝ) :
    Summable (fun B : ℝ ↦ (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B) := by
  let M : ℝ := max |fₗ| |fᵣ|
  refine Summable.of_norm_bounded ((summable_pmf_toReal μ).mul_left M) fun B ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm M]
  exact mul_le_mul_of_nonneg_left (sharingProb_abs_le_max fₗ fᵣ kₗ kᵣ b t B)
    ENNReal.toReal_nonneg

/-- Finite-sum form of `popSharingProb` when `μ.support ⊆ s` for a finite set `s : Finset ℝ`. -/
theorem popSharingProb_eq_sum_finset (fₗ fᵣ kₗ kᵣ b t : ℝ) (μ : PMF ℝ)
    {s : Finset ℝ} (hs : μ.support ⊆ s) :
    popSharingProb fₗ fᵣ kₗ kᵣ b t μ =
      ∑ B ∈ s, (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B := by
  rw [popSharingProb_def]
  refine tsum_eq_sum fun B hB ↦ ?_
  have hzero : μ B = 0 := by
    rw [μ.apply_eq_zero_iff]
    exact fun hmem ↦ hB (hs hmem)
  simp [hzero]

/-- Population sharing probability on a Dirac point-mass reader belief `PMF.pure B₀` equals the
single-reader sharing probability at `B₀`. -/
@[simp]
theorem popSharingProb_pure (fₗ fᵣ kₗ kᵣ b t B₀ : ℝ) :
    popSharingProb fₗ fᵣ kₗ kᵣ b t (PMF.pure B₀) = sharingProb fₗ fᵣ kₗ kᵣ b t B₀ := by
  rw [popSharingProb_eq_sum_finset fₗ fᵣ kₗ kᵣ b t (PMF.pure B₀) (s := {B₀})]
  · simp
  · simp [PMF.support_pure]

/-- Population sharing probability is strictly positive when `0 < fₗ` and `0 < fᵣ`. -/
theorem popSharingProb_pos {fₗ fᵣ : ℝ} (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ)
    (kₗ kᵣ b t : ℝ) (μ : PMF ℝ) :
    0 < popSharingProb fₗ fᵣ kₗ kᵣ b t μ := by
  classical
  obtain ⟨B₀, hB₀⟩ := μ.support_nonempty
  have hwt_pos : 0 < (μ B₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff B₀).mp hB₀) (μ.apply_ne_top B₀)
  have hterm_pos : 0 < (μ B₀).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B₀ :=
    mul_pos hwt_pos (sharingProb_pos hfₗ hfᵣ kₗ kᵣ b t B₀)
  have hnonneg : ∀ B : ℝ, 0 ≤ (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B := fun B ↦
    mul_nonneg ENNReal.toReal_nonneg (sharingProb_nonneg hfₗ.le hfᵣ.le kₗ kᵣ b t B)
  have hle : (μ B₀).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B₀ ≤
      ∑' B : ℝ, (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B :=
    (summable_pmf_mul_sharingProb fₗ fᵣ kₗ kᵣ b t μ).le_tsum B₀ fun B _ ↦ hnonneg B
  rw [popSharingProb_def]
  exact lt_of_lt_of_le hterm_pos hle

/-- Population sharing probability is nonnegative when `0 ≤ fₗ` and `0 ≤ fᵣ`. -/
theorem popSharingProb_nonneg {fₗ fᵣ : ℝ} (hfₗ : 0 ≤ fₗ) (hfᵣ : 0 ≤ fᵣ)
    (kₗ kᵣ b t : ℝ) (μ : PMF ℝ) :
    0 ≤ popSharingProb fₗ fᵣ kₗ kᵣ b t μ := by
  rw [popSharingProb_def]
  exact tsum_nonneg fun B ↦
    mul_nonneg ENNReal.toReal_nonneg (sharingProb_nonneg hfₗ hfᵣ kₗ kᵣ b t B)

/-- Population sharing probability is strictly less than `1` whenever `fₗ ≤ 1` and `fᵣ ≤ 1`. -/
theorem popSharingProb_lt_one {fₗ fᵣ : ℝ} (hfₗ : fₗ ≤ 1) (hfᵣ : fᵣ ≤ 1)
    (kₗ kᵣ b t : ℝ) (μ : PMF ℝ) :
    popSharingProb fₗ fᵣ kₗ kᵣ b t μ < 1 := by
  classical
  obtain ⟨B₀, hB₀⟩ := μ.support_nonempty
  have hwt_pos : 0 < (μ B₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff B₀).mp hB₀) (μ.apply_ne_top B₀)
  have hlt_B₀ : (μ B₀).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B₀ < (μ B₀).toReal := by
    simpa using mul_lt_mul_of_pos_left (sharingProb_lt_one hfₗ hfᵣ kₗ kᵣ b t B₀) hwt_pos
  have hle : ∀ B : ℝ, (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B ≤ (μ B).toReal := fun B ↦ by
    simpa using mul_le_mul_of_nonneg_left
      (sharingProb_le_one hfₗ hfᵣ kₗ kᵣ b t B) ENNReal.toReal_nonneg
  have htsum : (∑' B : ℝ, (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t B) <
      ∑' B : ℝ, (μ B).toReal :=
    (summable_pmf_mul_sharingProb fₗ fᵣ kₗ kᵣ b t μ).tsum_lt_tsum hle hlt_B₀
      (summable_pmf_toReal μ)
  rw [(hasSum_pmf_toReal_one μ).tsum_eq] at htsum
  rw [popSharingProb_def]
  exact htsum

/-- Population sharing probability is at most `1` whenever `fₗ ≤ 1` and `fᵣ ≤ 1`. -/
theorem popSharingProb_le_one {fₗ fᵣ : ℝ} (hfₗ : fₗ ≤ 1) (hfᵣ : fᵣ ≤ 1)
    (kₗ kᵣ b t : ℝ) (μ : PMF ℝ) :
    popSharingProb fₗ fᵣ kₗ kᵣ b t μ ≤ 1 :=
  (popSharingProb_lt_one hfₗ hfᵣ kₗ kᵣ b t μ).le

/-- Strict monotonicity of `popSharingProb` in truthfulness `t` for every discrete reader
distribution `μ : PMF ℝ` and positive parameters (Section 3.2). -/
theorem popSharingProb_strictMono_truth {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (b : ℝ) (μ : PMF ℝ) :
    StrictMono (fun t ↦ popSharingProb fₗ fᵣ kₗ kᵣ b t μ) := by
  classical
  intro t₁ t₂ ht
  obtain ⟨B₀, hB₀⟩ := μ.support_nonempty
  have hwt_pos : 0 < (μ B₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff B₀).mp hB₀) (μ.apply_ne_top B₀)
  have hmono : ∀ B : ℝ, (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t₁ B ≤
      (μ B).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t₂ B := fun B ↦
    mul_le_mul_of_nonneg_left
      ((sharingProb_strictMono_truth hfₗ hfᵣ hkₗ hkᵣ b B).monotone ht.le)
      ENNReal.toReal_nonneg
  have hlt_B₀ : (μ B₀).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t₁ B₀ <
      (μ B₀).toReal * sharingProb fₗ fᵣ kₗ kᵣ b t₂ B₀ :=
    mul_lt_mul_of_pos_left
      (sharingProb_strictMono_truth hfₗ hfᵣ hkₗ hkᵣ b B₀ ht) hwt_pos
  dsimp only
  rw [popSharingProb_def, popSharingProb_def]
  exact (summable_pmf_mul_sharingProb fₗ fᵣ kₗ kᵣ b t₁ μ).tsum_lt_tsum hmono hlt_B₀
    (summable_pmf_mul_sharingProb fₗ fᵣ kₗ kᵣ b t₂ μ)

end PopulationModel

end Papers.arxiv_2106_09586
