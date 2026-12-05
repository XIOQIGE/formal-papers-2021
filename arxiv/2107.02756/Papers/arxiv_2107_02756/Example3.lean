module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Narkuziyev, U. A. Rozikov,
   "Classification in chains of three-dimensional real evolution algebras", arXiv:2107.02756,
   https://arxiv.org/abs/2107.02756. Original paper copyright (c) 2021 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02756.Chain3

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example 3: A Chain `E₃^{[s,t]}` Realizing All Twelve Algebras `E₁, …, E₁₂`

Formalization of Example 3 from Section 2.3 of `arXiv:2107.02756`: explicit piecewise parameter
functions `η, ϑ, κ, φ₁, φ₂ : ℝ → ℝ` satisfying `η(s) + φ₁(s) ϑ(s) + φ₂(s) κ(s) ≠ 0` for all
`s ≥ 0`, together with the complete time-domain classification across all nine cases (Cases 1–9)
and a witness theorem showing that every algebra `E₁, …, E₁₂` appears as `E₃^{[s,t]}` for some
`0 ≤ s ≤ t`.

## Main declarations

- **Parameter functions**: `Papers.arxiv_2107_02756.example3Eta`,
  `example3Vartheta`, `example3Kappa`, `example3Phi1`, `example3Phi2`,
  `example3_denom_ne_zero`, `example3_isChain`.
- **Classification by case (Cases 1–9)**:
  `example3_case1`, `example3_case2`, `example3_case3`, `example3_case4`,
  `example3_case5`, `example3_case6`, `example3_case7`, `example3_case8`,
  `example3_case9`.
- **Realization of all twelve algebras**: `example3_contains_all_E1_to_E12`.

## Source correspondence

- `NR-FlowAlg.tex` (`arXiv:2107.02756`, Section 2.3):
  - Example 3 (Cases 1–9): `example3_case1` through `example3_case9`,
    `example3_denom_ne_zero`, `example3_isChain`, `example3_contains_all_E1_to_E12`
    (where `5,7` in the TeX source denotes `57 / 10 = 5.7`, and `1\`` is a typographical backtick
    for `1`).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2107_02756

open EvolutionAlgebra

/-! ### 1. Parameter functions of Example 3 -/

/-- Parameter function `η(t)` equal to `t + 1` on `(-∞, 6)` and `0` on `[6, ∞)`. -/
noncomputable def example3Eta (t : ℝ) : ℝ :=
  if t < 6 then t + 1 else 0

theorem example3Eta_def (t : ℝ) : example3Eta t = if t < 6 then t + 1 else 0 := rfl

/-- Piecewise parameter function `ϑ(t)` used in the explicit `E₃^{[s,t]}` realization. -/
noncomputable def example3Vartheta (t : ℝ) : ℝ :=
  if t < 2 then (t + 1) / Real.sqrt 2
  else if t < 3 then Real.sqrt ((t - 1) ^ 2 + 4)
  else if t < 6 then 0
  else t - 2

theorem example3Vartheta_def (t : ℝ) :
    example3Vartheta t =
      if t < 2 then (t + 1) / Real.sqrt 2
      else if t < 3 then Real.sqrt ((t - 1) ^ 2 + 4)
      else if t < 6 then 0
      else t - 2 := rfl

/-- Piecewise parameter function `κ(t)` used in the explicit `E₃^{[s,t]}` realization. -/
noncomputable def example3Kappa (t : ℝ) : ℝ :=
  if t < 1 then 0
  else if t < 6 then t - 3
  else 0

theorem example3Kappa_def (t : ℝ) :
    example3Kappa t =
      if t < 1 then 0
      else if t < 6 then t - 3
      else 0 := rfl

/-- Piecewise parameter function `φ₁(s)` (with breakpoint `57 / 10 = 5.7`). -/
noncomputable def example3Phi1 (s : ℝ) : ℝ :=
  if s < 3 then -2
  else if s ≤ 5 then 0
  else s - 57 / 10

theorem example3Phi1_def (s : ℝ) :
    example3Phi1 s =
      if s < 3 then -2
      else if s ≤ 5 then 0
      else s - 57 / 10 := rfl

/-- Piecewise parameter function `φ₂(s)` used in the explicit `E₃^{[s,t]}` realization. -/
noncomputable def example3Phi2 (s : ℝ) : ℝ :=
  if s < 1 then -1
  else if s < 2 then 0
  else if s < 3 then 1
  else s - 4

theorem example3Phi2_def (s : ℝ) :
    example3Phi2 s =
      if s < 1 then -1
      else if s < 2 then 0
      else if s < 3 then 1
      else s - 4 := rfl

/-! ### 2. Non-vanishing denominator and Chapman–Kolmogorov property -/

private theorem sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The denominator `η(s) + φ₁(s) ϑ(s) + φ₂(s) κ(s)` is nonzero for all `s ≥ 0`. -/
theorem example3_denom_ne_zero {s : ℝ} (hs : 0 ≤ s) :
    example3Eta s + example3Phi1 s * example3Vartheta s +
      example3Phi2 s * example3Kappa s ≠ 0 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases h1 : s < 1
  · have h2 : s < 2 := by linarith
    have h3 : s < 3 := by linarith
    have h6 : s < 6 := by linarith
    simp only [example3Eta, example3Phi1, example3Vartheta, example3Phi2, example3Kappa,
      h1, h2, h3, h6, ↓reduceIte]
    have hval : s + 1 + -2 * ((s + 1) / Real.sqrt 2) + -1 * 0 =
        (s + 1) * (1 - Real.sqrt 2) := by
      have h2div : 2 / Real.sqrt 2 = Real.sqrt 2 := by
        field_simp [ne_of_gt hsqrt2_pos]; linarith
      calc s + 1 + -2 * ((s + 1) / Real.sqrt 2) + -1 * 0
          = (s + 1) * (1 - 2 / Real.sqrt 2) := by ring
        _ = (s + 1) * (1 - Real.sqrt 2) := by rw [h2div]
    rw [hval]
    exact mul_ne_zero (by linarith) (by linarith [sqrt_two_gt_one])
  · by_cases h2 : s < 2
    · have h3 : s < 3 := by linarith
      have h6 : s < 6 := by linarith
      simp only [example3Eta, example3Phi1, example3Vartheta, example3Phi2, example3Kappa,
        h1, h2, h3, h6, ↓reduceIte]
      have hval : s + 1 + -2 * ((s + 1) / Real.sqrt 2) + 0 * (s - 3) =
          (s + 1) * (1 - Real.sqrt 2) := by
        have h2div : 2 / Real.sqrt 2 = Real.sqrt 2 := by
          field_simp [ne_of_gt hsqrt2_pos]; linarith
        calc s + 1 + -2 * ((s + 1) / Real.sqrt 2) + 0 * (s - 3)
            = (s + 1) * (1 - 2 / Real.sqrt 2) := by ring
          _ = (s + 1) * (1 - Real.sqrt 2) := by rw [h2div]
      rw [hval]
      exact mul_ne_zero (by linarith) (by linarith [sqrt_two_gt_one])
    · by_cases h3 : s < 3
      · have h6 : s < 6 := by linarith
        simp only [example3Eta, example3Phi1, example3Vartheta, example3Phi2, example3Kappa,
          h1, h2, h3, h6, ↓reduceIte]
        have hrad : (s - 1) ^ 2 < (s - 1) ^ 2 + 4 := by linarith
        have hlt : s - 1 < Real.sqrt ((s - 1) ^ 2 + 4) := by
          have hs1 : 0 ≤ s - 1 := by linarith
          calc s - 1 = Real.sqrt ((s - 1) ^ 2) := (Real.sqrt_sq hs1).symm
            _ < Real.sqrt ((s - 1) ^ 2 + 4) := Real.sqrt_lt_sqrt (sq_nonneg _) hrad
        linarith
      · by_cases h5 : s ≤ 5
        · have h6 : s < 6 := by linarith
          simp only [example3Eta, example3Phi1, example3Vartheta, example3Phi2, example3Kappa,
            h1, h2, h3, h5, h6, ↓reduceIte]
          nlinarith [sq_nonneg (s - 3)]
        · by_cases h6 : s < 6
          · simp only [example3Eta, example3Phi1, example3Vartheta, example3Phi2,
              example3Kappa, h1, h2, h3, h5, h6, ↓reduceIte]
            nlinarith [sq_nonneg (s - 3)]
          · simp only [example3Eta, example3Phi1, example3Vartheta, example3Phi2,
              example3Kappa, h1, h2, h3, h5, h6, ↓reduceIte]
            have hge6 : 6 ≤ s := not_lt.mp h6
            nlinarith

/-- The piecewise `E₃^{[s,t]}` parameter functions define a valid chain of evolution algebras
satisfying the Chapman–Kolmogorov equation on `0 ≤ s < τ < t`. -/
theorem example3_isChain :
    IsChainOfEvolutionAlgebras
      (matrixChain3 example3Eta example3Vartheta example3Kappa example3Phi1 example3Phi2) :=
  isChainOfEvolutionAlgebras_matrixChain3 fun _ hx ↦ example3_denom_ne_zero hx

/-! ### 3. Square-evaluation helpers for `example3Vartheta` -/

private theorem example3Vartheta_sq_lt2 {t : ℝ} (ht : t < 2) :
    example3Vartheta t ^ 2 = (t + 1) ^ 2 / 2 := by
  simp only [example3Vartheta, ht, ↓reduceIte, div_pow]
  rw [Real.sq_sqrt (by norm_num)]

private theorem example3Vartheta_sq_2_3 {t : ℝ} (ht2 : 2 ≤ t) (ht3 : t < 3) :
    example3Vartheta t ^ 2 = (t - 1) ^ 2 + 4 := by
  have hn2 : ¬ t < 2 := not_lt.mpr ht2
  simp only [example3Vartheta, hn2, ht3, ↓reduceIte]
  exact Real.sq_sqrt (by positivity)

private theorem example3_eval_ge6 {t : ℝ} (ht6 : 6 ≤ t) :
    example3Eta t = 0 ∧ example3Vartheta t = t - 2 ∧ example3Kappa t = 0 := by
  have hn1 : ¬ t < 1 := by linarith
  have hn2 : ¬ t < 2 := by linarith
  have hn3 : ¬ t < 3 := by linarith
  have hn6 : ¬ t < 6 := not_lt.mpr ht6
  exact ⟨by simp [example3Eta, hn6],
    by simp [example3Vartheta, hn2, hn3, hn6],
    by simp [example3Kappa, hn1, hn6]⟩

private theorem example3_eval_3_6 {t : ℝ} (ht3 : 3 ≤ t) (ht6 : t < 6) :
    example3Eta t = t + 1 ∧ example3Vartheta t = 0 ∧ example3Kappa t = t - 3 := by
  have hn1 : ¬ t < 1 := by linarith
  have hn2 : ¬ t < 2 := by linarith
  have hn3 : ¬ t < 3 := not_lt.mpr ht3
  exact ⟨by simp [example3Eta, ht6],
    by simp [example3Vartheta, hn2, hn3, ht6],
    by simp [example3Kappa, hn1, ht6]⟩

private theorem example3Phi2_of_ge3 {s : ℝ} (hs3 : 3 ≤ s) : example3Phi2 s = s - 4 := by
  have hn1 : ¬ s < 1 := by linarith
  have hn2 : ¬ s < 2 := by linarith
  have hn3 : ¬ s < 3 := not_lt.mpr hs3
  simp [example3Phi2, hn1, hn2, hn3]

/-! ### 4. Complete classification of Example 3 (Cases 1–9) -/

/-- Abbreviated algebra type of the explicit `E₃^{[s,t]}` realization at time `(s, t)`. -/
abbrev algExample3 (s t : ℝ) : Type :=
  algChain3 example3Eta example3Vartheta example3Kappa example3Phi1 example3Phi2 s t

/-- Time-domain classification of `algExample3 s t` for `0 ≤ s < 1`:
`E₃` on `[0, 1)`, `E₈` on `[1, 3)`, `E₉` on `[3, 6)`, and `E₈` on `[6, ∞)`. -/
theorem example3_case1 {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ((0 ≤ t ∧ t < 1) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE3)) ∧
    ((1 ≤ t ∧ t < 3) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE8)) ∧
    ((3 ≤ t ∧ t < 6) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE9)) ∧
    (6 ≤ t → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE8)) := by
  have hd := example3_denom_ne_zero hs0
  have hφ1 : example3Phi1 s = -2 := by
    have hs3 : s < 3 := by linarith
    simp [example3Phi1, hs3]
  have hφ2 : example3Phi2 s = -1 := by simp [example3Phi2, hs1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨ht0, ht1⟩
    have ht2 : t < 2 := by linarith
    have ht6 : t < 6 := by linarith
    have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
    have hκ : example3Kappa t = 0 := by simp [example3Kappa, ht1]
    have hϑ_sq := example3Vartheta_sq_lt2 ht2
    have hϑ_ne : example3Vartheta t ≠ 0 := by
      intro h0; rw [h0] at hϑ_sq; nlinarith
    apply algChain3_equiv_E3_partI hd (by rw [hη]; linarith)
    · rw [hη, hφ1, hφ2, hκ, hϑ_sq]; ring
    · left
      refine ⟨hκ, ?_, by rw [hφ2]; norm_num⟩
      rw [hφ1, hφ2]
      exact mul_ne_zero (by norm_num) hϑ_ne
  · rintro ⟨ht1, ht3⟩
    have hn1 : ¬ t < 1 := not_lt.mpr ht1
    have ht6 : t < 6 := by linarith
    have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
    have hκ : example3Kappa t = t - 3 := by simp [example3Kappa, hn1, ht6]
    by_cases ht2 : t < 2
    · have hϑ_sq := example3Vartheta_sq_lt2 ht2
      have hS0 : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 = 0 := by
        rw [hη, hφ1, hϑ_sq]; ring
      have hq : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
          example3Phi2 s * example3Kappa t ^ 2 ≠ 0 := by
        rw [hS0, hφ2, hκ]; nlinarith
      exact algChain3_equiv_E8_partII hd (by rw [hη]; linarith) hq
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by rw [hφ1]; norm_num, by rw [hφ2]; norm_num, hS0⟩)))))
    · have ht2' : 2 ≤ t := not_lt.mp ht2
      have hϑ_sq := example3Vartheta_sq_2_3 ht2' ht3
      have hSneg : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 < 0 := by
        rw [hη, hφ1, hϑ_sq]; nlinarith
      have hq : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
          example3Phi2 s * example3Kappa t ^ 2 ≠ 0 := by
        rw [hη, hφ1, hφ2, hϑ_sq, hκ]; nlinarith
      exact algChain3_equiv_E8_partII hd (by rw [hη]; linarith) hq
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by rw [hφ1]; norm_num, by rw [hφ2]; norm_num, hSneg⟩)))))
  · rintro ⟨ht3, ht6⟩
    obtain ⟨hη, hϑ, hκ⟩ := example3_eval_3_6 ht3 ht6
    have hSpos : 0 < example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 := by
      rw [hη, hϑ]; nlinarith
    have hqpos : 0 < example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
        example3Phi2 s * example3Kappa t ^ 2 := by
      rw [hη, hϑ, hφ2, hκ]; nlinarith
    exact algChain3_equiv_E9_partII hd (by rw [hη]; linarith) (ne_of_gt hqpos)
      (Or.inr (Or.inr ⟨by rw [hφ1]; norm_num, by rw [hφ2]; norm_num, hSpos, hqpos⟩))
  · intro ht6
    obtain ⟨hη, hϑ, _⟩ := example3_eval_ge6 ht6
    exact algChain3_equiv_E8_partIII hd hη (by rw [hϑ]; linarith)
      (Or.inl ⟨by rw [hφ1]; norm_num, by rw [hφ2]; norm_num⟩)

/-- Time-domain classification of `algExample3 s t` for `1 ≤ s < 2`:
`E₁` on `[1, 2)` and `E₆` on `[2, ∞)`. -/
theorem example3_case2 {s t : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ((1 ≤ t ∧ t < 2) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE1)) ∧
    (2 ≤ t → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE6)) := by
  have hd := example3_denom_ne_zero (by linarith : 0 ≤ s)
  have hφ1 : example3Phi1 s = -2 := by simp [example3Phi1, (by linarith : s < 3)]
  have hφ2 : example3Phi2 s = 0 := by
    have hn1 : ¬ s < 1 := not_lt.mpr hs1
    simp [example3Phi2, hn1, hs2]
  refine ⟨?_, ?_⟩
  · rintro ⟨ht1, ht2⟩
    have hn1 : ¬ t < 1 := not_lt.mpr ht1
    have ht6 : t < 6 := by linarith
    have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
    have hκ : example3Kappa t = t - 3 := by simp [example3Kappa, hn1, ht6]
    have hϑ_sq := example3Vartheta_sq_lt2 ht2
    have hϑ_ne : example3Vartheta t ≠ 0 := by
      intro h0; rw [h0] at hϑ_sq; nlinarith
    apply algChain3_equiv_E1 hd (by rw [hη]; linarith)
    · rw [hη, hφ1, hφ2, hϑ_sq]; ring
    · left
      refine ⟨hφ2, ?_⟩
      rw [hφ1, hκ]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hϑ_ne) (by linarith)
  · intro ht2
    have hn2 : ¬ t < 2 := not_lt.mpr ht2
    by_cases ht3 : t < 3
    · have ht6 : t < 6 := by linarith
      have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
      have hϑ_sq := example3Vartheta_sq_2_3 ht2 ht3
      have hq : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
          example3Phi2 s * example3Kappa t ^ 2 ≠ 0 := by
        rw [hη, hφ1, hφ2, hϑ_sq]; nlinarith
      exact algChain3_equiv_E6_partII hd hq
        (Or.inr ⟨hφ2, by rw [hφ1]; norm_num⟩)
    · by_cases ht6 : t < 6
      · obtain ⟨hη, hϑ, _⟩ := example3_eval_3_6 (not_lt.mp ht3) ht6
        have hq : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
            example3Phi2 s * example3Kappa t ^ 2 ≠ 0 := by
          rw [hη, hϑ, hφ2]; nlinarith
        exact algChain3_equiv_E6_partII hd hq
          (Or.inr ⟨hφ2, by rw [hφ1]; norm_num⟩)
      · obtain ⟨hη, hϑ, _⟩ := example3_eval_ge6 (not_lt.mp ht6)
        exact algChain3_equiv_E6_partIII hd hη (by rw [hϑ]; linarith)
          (Or.inl ⟨hφ2, by rw [hφ1]; norm_num⟩)

/-- Time-domain classification of `algExample3 s t` for `2 ≤ s < 3`:
`E₂` on `[2, 3)`, `E₈` on `[3, 6)`, and `E₉` on `[6, ∞)`. -/
theorem example3_case3 {s t : ℝ} (hs2 : 2 ≤ s) (hs3 : s < 3) :
    ((2 ≤ t ∧ t < 3) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE2)) ∧
    ((3 ≤ t ∧ t < 6) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE8)) ∧
    (6 ≤ t → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE9)) := by
  have hd := example3_denom_ne_zero (by linarith : 0 ≤ s)
  have hφ1 : example3Phi1 s = -2 := by simp [example3Phi1, hs3]
  have hφ2 : example3Phi2 s = 1 := by
    have hn1 : ¬ s < 1 := by linarith
    have hn2 : ¬ s < 2 := not_lt.mpr hs2
    simp [example3Phi2, hn1, hn2, hs3]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ht2, ht3⟩
    have hn1 : ¬ t < 1 := by linarith
    have ht6 : t < 6 := by linarith
    have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
    have hκ : example3Kappa t = t - 3 := by simp [example3Kappa, hn1, ht6]
    have hϑ_sq := example3Vartheta_sq_2_3 ht2 ht3
    have hϑ_ne : example3Vartheta t ≠ 0 := by
      intro h0; rw [h0] at hϑ_sq; nlinarith
    apply algChain3_equiv_E2_partI hd (by rw [hη]; linarith)
    · rw [hη, hφ1, hφ2, hϑ_sq, hκ]; ring
    · right; right
      rw [hφ1, hφ2, hκ]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hϑ_ne) (by linarith)
  · rintro ⟨ht3, ht6⟩
    obtain ⟨hη, hϑ, hκ⟩ := example3_eval_3_6 ht3 ht6
    have hSpos : 0 < example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 := by
      rw [hη, hϑ]; nlinarith
    have hq : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
        example3Phi2 s * example3Kappa t ^ 2 ≠ 0 := by
      rw [hη, hϑ, hφ2, hκ]; nlinarith
    exact algChain3_equiv_E8_partII hd (by rw [hη]; linarith) hq
      (Or.inr (Or.inr (Or.inl ⟨by rw [hφ1]; norm_num, by rw [hφ2]; norm_num, hSpos⟩)))
  · intro ht6
    obtain ⟨hη, hϑ, hκ⟩ := example3_eval_ge6 ht6
    apply algChain3_equiv_E9_partIII hd hη (by rw [hϑ]; linarith)
    · rw [hφ1, hφ2, hϑ, hκ]; nlinarith
    · rw [hφ1, hφ2]; norm_num

/-- Time-domain classification of `algExample3 s t` for `3 ≤ s < 4`:
`E₆` on `[3, 6)` and `E₁₂` on `[6, ∞)`. -/
theorem example3_case4 {s t : ℝ} (hs3 : 3 ≤ s) (hs4 : s < 4) :
    ((3 ≤ t ∧ t < 6) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE6)) ∧
    (6 ≤ t → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE12)) := by
  have hd := example3_denom_ne_zero (by linarith : 0 ≤ s)
  have hφ1 : example3Phi1 s = 0 := by
    have hn3 : ¬ s < 3 := not_lt.mpr hs3
    have hs5 : s ≤ 5 := by linarith
    simp [example3Phi1, hn3, hs5]
  have hφ2 : example3Phi2 s = s - 4 := example3Phi2_of_ge3 hs3
  refine ⟨?_, ?_⟩
  · rintro ⟨ht3, ht6⟩
    obtain ⟨hη, _, hκ⟩ := example3_eval_3_6 ht3 ht6
    have hq : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
        example3Phi2 s * example3Kappa t ^ 2 ≠ 0 := by
      rw [hη, hφ1, hφ2, hκ]
      -- `(t+1)^2 + (s-4)*(t-3)^2 >= (t+1)^2 - (t-3)^2 = 8*(t-1) > 0` for `s ≥ 3` and `3 ≤ t < 6`.
      nlinarith [sq_nonneg (t - 3)]
    exact algChain3_equiv_E6_partII hd hq
      (Or.inl ⟨hφ1, by rw [hφ2]; linarith⟩)
  · intro ht6
    obtain ⟨hη, hϑ, hκ⟩ := example3_eval_ge6 ht6
    exact algChain3_equiv_E12_partIII hd hη (by rw [hϑ]; linarith) hφ1 hκ (by rw [hφ2]; linarith)

/-- Time-domain classification of `algExample3 4 t` (`s = 4`):
`E₄` on `[4, 6)` and `E₁₀` on `[6, ∞)`. -/
theorem example3_case5 {t : ℝ} :
    ((4 ≤ t ∧ t < 6) → Nonempty (algExample3 4 t ≃ₙₐ[ℝ] algE4)) ∧
    (6 ≤ t → Nonempty (algExample3 4 t ≃ₙₐ[ℝ] algE10)) := by
  have hd := example3_denom_ne_zero (by norm_num : (0 : ℝ) ≤ 4)
  have hφ1 : example3Phi1 4 = 0 := by norm_num [example3Phi1]
  have hφ2 : example3Phi2 4 = 0 := by norm_num [example3Phi2]
  refine ⟨?_, ?_⟩
  · rintro ⟨ht4, ht6⟩
    have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
    exact algChain3_equiv_E4 hd (by rw [hη]; linarith) hφ1 hφ2
  · intro ht6
    obtain ⟨hη, hϑ, _⟩ := example3_eval_ge6 ht6
    exact algChain3_equiv_E10_partIII hd hη (by rw [hϑ]; linarith) hφ1 hφ2

/-- Time-domain classification of `algExample3 s t` for `4 < s ≤ 5`:
`E₅` on `(4, 6)` and `E₁₁` on `[6, ∞)`. -/
theorem example3_case6 {s t : ℝ} (hs4 : 4 < s) (hs5 : s ≤ 5) :
    ((4 < t ∧ t < 6) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE5)) ∧
    (6 ≤ t → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE11)) := by
  have hd := example3_denom_ne_zero (by linarith : 0 ≤ s)
  have hφ1 : example3Phi1 s = 0 := by
    have hn3 : ¬ s < 3 := by linarith
    simp [example3Phi1, hn3, hs5]
  have hφ2 : example3Phi2 s = s - 4 := example3Phi2_of_ge3 (by linarith)
  refine ⟨?_, ?_⟩
  · rintro ⟨ht4, ht6⟩
    have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
    have hq : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
        example3Phi2 s * example3Kappa t ^ 2 ≠ 0 := by
      rw [hη, hφ1, hφ2]
      nlinarith [sq_nonneg (example3Kappa t)]
    exact algChain3_equiv_E5_partII hd hq
      (Or.inl ⟨hφ1, by rw [hφ2]; linarith⟩)
  · intro ht6
    obtain ⟨hη, hϑ, hκ⟩ := example3_eval_ge6 ht6
    exact algChain3_equiv_E11_partIII hd hη (by rw [hϑ]; linarith) hφ1 hκ (by rw [hφ2]; linarith)

/-- Time-domain classification of `algExample3 s t` for `5 < s < 5.7`:
`E₈` on `(5, 6)` and `E₉` on `[6, ∞)`. -/
theorem example3_case7 {s t : ℝ} (hs5 : 5 < s) (hs57 : s < 57 / 10) :
    ((5 < t ∧ t < 6) → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE8)) ∧
    (6 ≤ t → Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE9)) := by
  have hd := example3_denom_ne_zero (by linarith : 0 ≤ s)
  have hφ1 : example3Phi1 s = s - 57 / 10 := by
    have hn3 : ¬ s < 3 := by linarith
    have hn5 : ¬ s ≤ 5 := not_le.mpr hs5
    simp [example3Phi1, hn3, hn5]
  have hφ2 : example3Phi2 s = s - 4 := example3Phi2_of_ge3 (by linarith)
  refine ⟨?_, ?_⟩
  · rintro ⟨ht5, ht6⟩
    obtain ⟨hη, hϑ, _⟩ := example3_eval_3_6 (by linarith) ht6
    have hSpos : 0 < example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 := by
      rw [hη, hϑ]; nlinarith
    have hq : example3Eta t ^ 2 + example3Phi1 s * example3Vartheta t ^ 2 +
        example3Phi2 s * example3Kappa t ^ 2 ≠ 0 := by
      rw [hη, hϑ, hφ2]; nlinarith [sq_nonneg (example3Kappa t)]
    exact algChain3_equiv_E8_partII hd (by rw [hη]; linarith) hq
      (Or.inr (Or.inr (Or.inl ⟨by rw [hφ1]; linarith, by rw [hφ2]; linarith, hSpos⟩)))
  · intro ht6
    obtain ⟨hη, hϑ, hκ⟩ := example3_eval_ge6 ht6
    apply algChain3_equiv_E9_partIII hd hη (by rw [hϑ]; linarith)
    · rw [hφ1, hϑ, hκ]
      have ht2pos : 0 < (t - 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
      have hm : (s - 57 / 10) * (t - 2) ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) ht2pos
      linarith
    · rw [hφ1, hφ2]; nlinarith

/-- Time-domain classification of `algExample3 (57 / 10) t` (`s = 5.7`):
`E₅` on `[5.7, 6)` and `E₁₁` on `[6, ∞)`. -/
theorem example3_case8 {t : ℝ} :
    ((57 / 10 ≤ t ∧ t < 6) → Nonempty (algExample3 (57 / 10) t ≃ₙₐ[ℝ] algE5)) ∧
    (6 ≤ t → Nonempty (algExample3 (57 / 10) t ≃ₙₐ[ℝ] algE11)) := by
  have hd := example3_denom_ne_zero (by norm_num : (0 : ℝ) ≤ 57 / 10)
  have hφ1 : example3Phi1 (57 / 10) = 0 := by norm_num [example3Phi1]
  have hφ2 : example3Phi2 (57 / 10) = 17 / 10 := by norm_num [example3Phi2]
  refine ⟨?_, ?_⟩
  · rintro ⟨ht57, ht6⟩
    have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
    have hq : example3Eta t ^ 2 + example3Phi1 (57 / 10) * example3Vartheta t ^ 2 +
        example3Phi2 (57 / 10) * example3Kappa t ^ 2 ≠ 0 := by
      rw [hη, hφ1, hφ2]; nlinarith [sq_nonneg (example3Kappa t)]
    exact algChain3_equiv_E5_partII hd hq
      (Or.inl ⟨hφ1, by rw [hφ2]; norm_num⟩)
  · intro ht6
    obtain ⟨hη, hϑ, hκ⟩ := example3_eval_ge6 ht6
    exact algChain3_equiv_E11_partIII hd hη (by rw [hϑ]; linarith) hφ1 hκ (by rw [hφ2]; norm_num)

/-- Time-domain classification of `algExample3 s t` for `s > 5.7` and `t > 5.7`: `E₇`. -/
theorem example3_case9 {s t : ℝ} (hs : 57 / 10 < s) (ht : 57 / 10 < t) :
    Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE7) := by
  have hd := example3_denom_ne_zero (by linarith : 0 ≤ s)
  have hφ1 : example3Phi1 s = s - 57 / 10 := by
    have hn3 : ¬ s < 3 := by linarith
    have hn5 : ¬ s ≤ 5 := by linarith
    simp [example3Phi1, hn3, hn5]
  have hφ2 : example3Phi2 s = s - 4 := example3Phi2_of_ge3 (by linarith)
  by_cases ht6 : t < 6
  · have hη : example3Eta t = t + 1 := by simp [example3Eta, ht6]
    exact algChain3_equiv_E7_partII hd (by rw [hη]; linarith)
      (by rw [hφ1]; linarith) (by rw [hφ2]; linarith)
  · have hn2 : ¬ t < 2 := by linarith
    have hn3 : ¬ t < 3 := by linarith
    have hη : example3Eta t = 0 := by simp [example3Eta, ht6]
    have hϑ : example3Vartheta t = t - 2 := by simp [example3Vartheta, hn2, hn3, ht6]
    exact algChain3_equiv_E7_partIII hd hη (by rw [hϑ]; linarith)
      (by rw [hφ1]; linarith) (by rw [hφ2]; linarith)

/-- The single chain `algExample3 s t` realizes every evolution algebra `E₁, E₂, …, E₁₂` at
concrete times `0 ≤ s ≤ t`. -/
theorem example3_contains_all_E1_to_E12 :
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE1)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE2)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE3)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE4)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE5)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE6)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE7)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE8)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE9)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE10)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE11)) ∧
    (∃ s t, 0 ≤ s ∧ s ≤ t ∧ Nonempty (algExample3 s t ≃ₙₐ[ℝ] algE12)) := by
  refine ⟨
    ⟨1, 1, by norm_num, by norm_num,
      (example3_case2 (by norm_num) (by norm_num)).1 ⟨by norm_num, by norm_num⟩⟩,
    ⟨2, 2, by norm_num, by norm_num,
      (example3_case3 (by norm_num) (by norm_num)).1 ⟨by norm_num, by norm_num⟩⟩,
    ⟨0, 0, by norm_num, by norm_num,
      (example3_case1 (by norm_num) (by norm_num)).1 ⟨by norm_num, by norm_num⟩⟩,
    ⟨4, 4, by norm_num, by norm_num, example3_case5.1 ⟨by norm_num, by norm_num⟩⟩,
    ⟨5, 5, by norm_num, by norm_num,
      (example3_case6 (by norm_num) (by norm_num)).1 ⟨by norm_num, by norm_num⟩⟩,
    ⟨3, 3, by norm_num, by norm_num,
      (example3_case4 (by norm_num) (by norm_num)).1 ⟨by norm_num, by norm_num⟩⟩,
    ⟨6, 6, by norm_num, by norm_num, example3_case9 (by norm_num) (by norm_num)⟩,
    ⟨0, 1, by norm_num, by norm_num,
      (example3_case1 (by norm_num) (by norm_num)).2.1 ⟨by norm_num, by norm_num⟩⟩,
    ⟨0, 3, by norm_num, by norm_num,
      (example3_case1 (by norm_num) (by norm_num)).2.2.1 ⟨by norm_num, by norm_num⟩⟩,
    ⟨4, 6, by norm_num, by norm_num, example3_case5.2 (by norm_num)⟩,
    ⟨5, 6, by norm_num, by norm_num,
      (example3_case6 (by norm_num) (by norm_num)).2 (by norm_num)⟩,
    ⟨3, 6, by norm_num, by norm_num,
      (example3_case4 (by norm_num) (by norm_num)).2 (by norm_num)⟩⟩

end Papers.arxiv_2107_02756
