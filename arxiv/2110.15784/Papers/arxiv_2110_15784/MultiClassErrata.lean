module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Raj, Francis Bach, "Convergence of
   Uncertainty Sampling for Active Learning", arXiv:2110.15784 (v1),
   https://arxiv.org/abs/2110.15784. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15784.StreamEngine
public import Papers.arxiv_2110_15784.BinaryWitnesses
public import Papers.arxiv_2110_15784.MultiClassSeparable
public import Papers.arxiv_2110_15784.MultiClassNoisy
public import Papers.arxiv_2110_15784.BinaryAndCoreErrata

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Multi-Class Compiled-Source Discrepancy Counterexamples

This module establishes compiling counterexamples on genuine `MultiClassWeight 3 (EuclideanSpace ℝ
(Fin 2))` and `Measure.infinitePi` (`streamMeasure`) carriers under all standing paper assumptions
for the multi-class compiled-source discrepancies in Sections 3.2 and 3.3 and Appendix D of Raj and
Bach (2021), *Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`).

## Main declarations

- `Papers.arxiv_2110_15784.erratum_sec3_2_eq382_contradiction`: impossibility of the symmetric
  all-pairs margin condition `Eq. (10)` (`main_arxiv.tex` `L382`) for `k ≥ 2` and `0 < ρStar`.
- `Papers.arxiv_2110_15784.erratum_sec3_2_c2_eq429_counterexample`: counterexample to the
  `1 / μ`-omitted lower bound `c₂ = (ρStar - 1) / (1 + μ)` in `main_arxiv.tex` `L429`.
- `Papers.arxiv_2110_15784.erratum_sec3_2_thm2_eq431_438_439_counterexample`: counterexample to
  the `1 / μ`-omitted convergence and mistake bounds of `main_arxiv.tex` `L431, L438-439` for
  every step size `0 ≤ γ ≤ min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))`.
- `Papers.arxiv_2110_15784.erratum_sec3_3_eq456_wrong_weight_counterexample`: counterexample
  showing `Eq. (18)` (`main_arxiv.tex` `L456`) using `y*(θ, x, y)` instead of `y*(θStar, x, y)`
  holds with `η = 0` even when `θStar` fails the margin condition everywhere.
- `Papers.arxiv_2110_15784.erratum_sec3_3_lemma4_multi_counterexample`: counterexample to
  `Lemma 4` (`lem:noisy_inter_multi`, `appendix.tex` `L346-347`).
- `Papers.arxiv_2110_15784.erratum_sec3_3_thm4_eq433_counterexample`: counterexample to the
  noise-floor-free bound of `Theorem 4` Part 1 (`main_arxiv.tex` `L488` and `appendix.tex`
  `Eq. (62)` at `L433`).
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section Sec32MultiClassErrata

/-- Impossibility of the symmetric all-pairs multi-class margin condition
`∀ i j : Fin k, i ≠ j → ρStar ≤ ⟪θStar i - θStar j, x⟫_ℝ` whenever `2 ≤ k` and `0 < ρStar`
by swapping `i` and `j`. -/
theorem erratum_sec3_2_eq382_contradiction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) {ρStar : ℝ} (hρ : 0 < ρStar)
    (θStar : MultiClassWeight k E) (x : E) :
    ¬ (∀ i j : Fin k, i ≠ j → ρStar ≤ ⟪θStar i - θStar j, x⟫_ℝ) := by
  intro h
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩ hne
  have h10 := h ⟨1, by omega⟩ ⟨0, by omega⟩ hne.symm
  have hsum : ⟪θStar ⟨0, by omega⟩ - θStar ⟨1, by omega⟩, x⟫_ℝ +
      ⟪θStar ⟨1, by omega⟩ - θStar ⟨0, by omega⟩, x⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_left]
    ring
  linarith

/-- Counterexample showing that `1 / μ` cannot be omitted from
`c₂ = min (1 / μ) ((ρStar - 1) / (1 + μ))` in the multi-class sampling lower bound: with
`k = 3, μ = 2, ρStar = 3, x = e20, y = 0`, `θStar = !₂[3 • e20, 0, 0]`, and
`θ = !₂[(-10) • e20, 0, (-20) • e20]`, the sharp lower bound `1 / 2 ≤ 13 / 21` holds whereas
`(ρStar - 1) / (1 + μ) = 2 / 3 > 13 / 21` fails. -/
theorem erratum_sec3_2_c2_eq429_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let k : ℕ := 3
    have hk : 2 ≤ k := by decide
    let μ : ℝ := 2
    let ρStar : ℝ := 3
    let x : E := e20
    let y : Fin k := 0
    let θStar : MultiClassWeight k E := WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0]
    let θ : MultiClassWeight k E := WithLp.toLp 2 ![(-10 : ℝ) • e20, 0, (-20 : ℝ) • e20]
    let lhs := multiClassSamplingProb hk μ θ x *
      (ρStar - ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ)
    ρStar ≤ ⟪θStar, multiClassDelta x y (multiClassCompetitor hk θStar x y)⟫_ℝ ∧
      ⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ ≤ 1 ∧
      min (1 / μ) ((ρStar - 1) / (1 + μ)) ≤ lhs ∧
      lhs = 13 / 21 ∧
      lhs < (ρStar - 1) / (1 + μ) := by
  intro E k hk μ ρStar x y θStar θ lhs
  have hcompStar : multiClassCompetitor hk θStar x y = 1 := by
    rw [multiClassCompetitor_def, argmaxFin_eq_iff]
    refine ⟨Finset.mem_erase_of_ne_of_mem (by decide) (Finset.mem_univ _),
      Finset.sup'_le _ _ fun z hz => ?_, fun z hz hlt => ?_⟩
    · have hzne : z ≠ 0 := Finset.ne_of_mem_erase hz
      fin_cases z
      · simp at hzne
      · exact le_rfl
      · simp [θStar, x]
    · have hzne : z ≠ 0 := Finset.ne_of_mem_erase hz
      fin_cases z
      · simp at hzne
      · exact absurd hlt (lt_irrefl _)
      · simp [Fin.lt_def, k] at hlt
  have hcompθ : multiClassCompetitor hk θ x y = 1 := by
    have hne := multiClassCompetitor_ne hk θ x y
    have hmax := le_inner_multiClassCompetitor hk θ x (by decide : (1 : Fin 3) ≠ y)
    generalize hc : multiClassCompetitor hk θ x y = c at hne hmax ⊢
    fin_cases c
    · simp [y] at hne
    · rfl
    · change ⟪θ 1, x⟫_ℝ ≤ ⟪θ 2, x⟫_ℝ at hmax
      simp [E, θ, x, inner_smul_left, norm_e20] at hmax
      linarith
  have htop : multiClassTopClass θ x = 1 := by
    have hmax := le_inner_multiClassTopClass θ x 1
    generalize multiClassTopClass θ x = t at hmax ⊢
    fin_cases t
    · change ⟪θ 1, x⟫_ℝ ≤ ⟪θ 0, x⟫_ℝ at hmax
      simp [E, θ, x, inner_smul_left, norm_e20] at hmax
      linarith
    · rfl
    · change ⟪θ 1, x⟫_ℝ ≤ ⟪θ 2, x⟫_ℝ at hmax
      simp [E, θ, x, inner_smul_left, norm_e20] at hmax
      linarith
  have hsec : multiClassSecondClass hk θ x = 0 := by
    have hne := multiClassSecondClass_ne hk θ x
    rw [htop] at hne
    have hmax := le_inner_multiClassSecondClass hk θ x (z := 0) (by rw [htop]; decide)
    generalize multiClassSecondClass hk θ x = s at hne hmax ⊢
    fin_cases s
    · rfl
    · simp at hne
    · change ⟪θ 0, x⟫_ℝ ≤ ⟪θ 2, x⟫_ℝ at hmax
      simp [E, θ, x, inner_smul_left, norm_e20] at hmax
      linarith
  have hlhs : lhs = 13 / 21 := by
    dsimp only [lhs]
    rw [multiClassSamplingProb_def, htop, hsec, inner_multiClassDelta, hcompθ]
    simp [E, θ, x, y, μ, ρStar, inner_smul_left, norm_e20]
    norm_num
  refine ⟨?_, ?_, ?_, hlhs, ?_⟩
  · rw [inner_multiClassDelta, hcompStar]
    simp [E, θStar, x, y, ρStar, inner_smul_left, norm_e20]
  · rw [inner_multiClassDelta, hcompθ]
    simp [E, θ, x, y, inner_smul_left, norm_e20]
    norm_num
  · rw [hlhs]
    norm_num [μ, ρStar]
  · rw [hlhs]
    norm_num [μ, ρStar]

private lemma thm2_ce_score_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u θ₁ : MultiClassWeight 3 E) (x₀ : E) (hx₀ : ‖x₀‖ = 1)
    (hθ₁_0 : ⟪θ₁ 0, x₀⟫_ℝ = -10000)
    (hθ₁_1 : ⟪θ₁ 1, x₀⟫_ℝ = 10000)
    (hθ₁_2 : ⟪θ₁ 2, x₀⟫_ℝ = -30000)
    (hu : ‖u - θ₁‖ ≤ 4000) :
    (-14000 ≤ ⟪u 0, x₀⟫_ℝ ∧ ⟪u 0, x₀⟫_ℝ ≤ -6000) ∧
      (6000 ≤ ⟪u 1, x₀⟫_ℝ ∧ ⟪u 1, x₀⟫_ℝ ≤ 14000) ∧
      (⟪u 2, x₀⟫_ℝ ≤ -26000) := by
  have hcoord : ∀ j : Fin 3, |⟪u j, x₀⟫_ℝ - ⟪θ₁ j, x₀⟫_ℝ| ≤ 4000 := fun j => by
    have hsq : ‖u j - θ₁ j‖ ^ 2 ≤ ‖u - θ₁‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (‖(u - θ₁) i‖)) (Finset.mem_univ j)
    have hnormj : ‖u j - θ₁ j‖ ≤ 4000 :=
      le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq) hu
    calc |⟪u j, x₀⟫_ℝ - ⟪θ₁ j, x₀⟫_ℝ|
        = |⟪u j - θ₁ j, x₀⟫_ℝ| := by rw [inner_sub_left]
      _ ≤ ‖u j - θ₁ j‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
      _ ≤ 4000 * 1 := by rw [hx₀]; exact mul_le_mul_of_nonneg_right hnormj zero_le_one
      _ = 4000 := mul_one 4000
  have h0 := abs_le.mp (hcoord 0)
  have h1 := abs_le.mp (hcoord 1)
  have h2 := abs_le.mp (hcoord 2)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

private lemma thm2_ce_local_properties {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hk : 2 ≤ 3) (u θ₁ : MultiClassWeight 3 E) (x₀ : E) (hx₀ : ‖x₀‖ = 1)
    (hθ₁_0 : ⟪θ₁ 0, x₀⟫_ℝ = -10000)
    (hθ₁_1 : ⟪θ₁ 1, x₀⟫_ℝ = 10000)
    (hθ₁_2 : ⟪θ₁ 2, x₀⟫_ℝ = -30000)
    (hu : ‖u - θ₁‖ ≤ 4000) :
    multiClassTopClass u x₀ = 1 ∧
      multiClassSecondClass hk u x₀ = 0 ∧
      multiClassCompetitor hk u x₀ 0 = 1 ∧
      multiClassSamplingProb hk 10000 u x₀ ≤ 1 / 120000000 ∧
      ⟪u 0, x₀⟫_ℝ - ⟪u (multiClassTopClass u x₀), x₀⟫_ℝ < 0 ∧
      ⟪u, multiClassDelta x₀ 0 (multiClassCompetitor hk u x₀ 0)⟫_ℝ ≤ 0 ∧
      12000 ≤ multiClassHingeLoss hk x₀ 0 u := by
  obtain ⟨⟨hu0_lo, hu0_hi⟩, ⟨hu1_lo, hu1_hi⟩, hu2_hi⟩ :=
    thm2_ce_score_bounds u θ₁ x₀ hx₀ hθ₁_0 hθ₁_1 hθ₁_2 hu
  have htop : multiClassTopClass u x₀ = 1 := by
    have hmax := le_inner_multiClassTopClass u x₀ 1
    generalize ht : multiClassTopClass u x₀ = t at hmax ⊢
    fin_cases t
    · change ⟪u 1, x₀⟫_ℝ ≤ ⟪u 0, x₀⟫_ℝ at hmax; linarith
    · rfl
    · change ⟪u 1, x₀⟫_ℝ ≤ ⟪u 2, x₀⟫_ℝ at hmax; linarith
  have hsec : multiClassSecondClass hk u x₀ = 0 := by
    have hne := multiClassSecondClass_ne hk u x₀
    rw [htop] at hne
    have hmax := le_inner_multiClassSecondClass hk u x₀ (z := 0) (by rw [htop]; decide)
    generalize hs : multiClassSecondClass hk u x₀ = s at hne hmax ⊢
    fin_cases s
    · rfl
    · simp at hne
    · change ⟪u 0, x₀⟫_ℝ ≤ ⟪u 2, x₀⟫_ℝ at hmax; linarith
  have hcomp : multiClassCompetitor hk u x₀ 0 = 1 := by
    have hne := multiClassCompetitor_ne hk u x₀ 0
    have hmax := le_inner_multiClassCompetitor hk u x₀ (by decide : (1 : Fin 3) ≠ 0)
    generalize hc : multiClassCompetitor hk u x₀ 0 = c at hne hmax ⊢
    fin_cases c
    · simp at hne
    · rfl
    · change ⟪u 1, x₀⟫_ℝ ≤ ⟪u 2, x₀⟫_ℝ at hmax; linarith
  have hprob : multiClassSamplingProb hk 10000 u x₀ ≤ 1 / 120000000 := by
    rw [multiClassSamplingProb_def, htop, hsec]
    have hgap : (12000 : ℝ) ≤ |⟪u 1, x₀⟫_ℝ - ⟪u 0, x₀⟫_ℝ| := by
      have hsub : 12000 ≤ ⟪u 1, x₀⟫_ℝ - ⟪u 0, x₀⟫_ℝ := by linarith
      exact le_trans hsub (le_abs_self _)
    have hden : (120000000 : ℝ) ≤ 1 + 10000 * |⟪u 1, x₀⟫_ℝ - ⟪u 0, x₀⟫_ℝ| := by linarith
    exact one_div_le_one_div_of_le (by positivity) hden
  have hloss : (12000 : ℝ) ≤ multiClassHingeLoss hk x₀ 0 u := by
    rw [multiClassHingeLoss_def, inner_multiClassDelta, hcomp]
    exact le_trans (by linarith) (le_max_right 0 _)
  refine ⟨htop, hsec, hcomp, hprob, ?_, ?_, hloss⟩
  · rw [htop]; linarith
  · rw [inner_multiClassDelta, hcomp]; linarith

private lemma averagedIterate_sub_norm_le {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (θ : ℕ → Ω → H) (θ₁ : H) (m : ℕ) (hm : 0 < m) (ω : Ω)
    {C : ℝ} (hC : ∀ t < m, ‖θ t ω - θ₁‖ ≤ C) :
    ‖averagedIterate θ m ω - θ₁‖ ≤ C := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiff : (1 / (m : ℝ)) • ∑ t ∈ Finset.range m, (θ t ω - θ₁) =
      averagedIterate θ m ω - θ₁ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ m θ₁, smul_smul, one_div_mul_cancel hm_pos.ne', one_smul,
      averagedIterate_apply]
  rw [← hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ t ∈ Finset.range m, (θ t ω - θ₁)‖ ≤ (m : ℝ) * C := by
    calc ‖∑ t ∈ Finset.range m, (θ t ω - θ₁)‖
        ≤ ∑ t ∈ Finset.range m, ‖θ t ω - θ₁‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.range m, C := Finset.sum_le_sum fun t ht => hC t (Finset.mem_range.mp ht)
      _ = (m : ℝ) * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (1 / (m : ℝ)) * ‖∑ t ∈ Finset.range m, (θ t ω - θ₁)‖
      ≤ (1 / (m : ℝ)) * ((m : ℝ) * C) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C := by field_simp

/-- Counterexample showing that omitting `1 / μ` from `c₂ = min (1 / μ) ((ρStar - 1) / (1 + μ))`
falsifies the separable multi-class convergence and mistake bounds: with `k = 3, μ = 10000,
ρStar = 10001, R = 2, B = 40000`, `n = 2400000000000000`, and ANY admissible step size
`0 ≤ γ ≤ min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * (1 + B * R))`, the `(ρStar - 1)/(1 + μ)`
bound is `< 1 / 4` whereas the true misclassification probabilities are at least `3 / 4` and the
expected hinge loss is at least `9000`. -/
theorem erratum_sec3_2_thm2_eq431_438_439_counterexample
    (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ_le : γ ≤ min (1 / (10000 : ℝ)) (((10001 : ℝ) - 1) / (1 + 10000)) /
      ((2 : ℝ) ^ 2 * (1 + 40000 * 2))) :
    let E := EuclideanSpace ℝ (Fin 2)
    let k : ℕ := 3
    have hk : 2 ≤ k := by decide
    let xAtom : Fin 1 → E := ![e20]
    let yAtom : Fin 1 → Fin 3 := ![0]
    let pAtom : PMF (Fin 1) := PMF.pure 0
    let P := streamMeasure pAtom
    let μ : ℝ := 10000
    let ρStar : ℝ := 10001
    let R : ℝ := 2
    let B : ℝ := 40000
    let θ₁ : MultiClassWeight k E :=
      WithLp.toLp 2 ![(-10000 : ℝ) • e20, (10000 : ℝ) • e20, (-30000 : ℝ) • e20]
    let θStar : MultiClassWeight k E := WithLp.toLp 2 ![(10001 : ℝ) • e20, 0, 0]
    let z := streamZ (multiClassProjectedActiveStep hk B γ)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom
    let θ := multiClassProjectedActiveIterate hk B γ θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) z
    let n : ℕ := 2400000000000000
    let θBar := averagedIterate θ n
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    let claimedRHS : ℝ := (R ^ 2 * (1 + B * R) * (1 + μ) ^ 2 * ‖θ₁ - θStar‖ ^ 2) /
      (n * (ρStar - 1) ^ 2)
    ‖θ₁‖ ≤ B ∧
      ‖θStar‖ ≤ B ∧
      (∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R) ∧
      (∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ) ∧
      claimedRHS < 1 / 4 ∧
      (3 : ℝ) / 4 ≤ P.real {ω | ⟪θBar ω (yTest ω), xTest ω⟫_ℝ -
        ⟪θBar ω (multiClassTopClass (θBar ω) (xTest ω)), xTest ω⟫_ℝ < 0} ∧
      (3 : ℝ) / 4 ≤ P.real {ω | ⟪θBar ω, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk (θBar ω) (xTest ω) (yTest ω))⟫_ℝ ≤ 0} ∧
      9000 ≤ ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P := by
  intro E k hk xAtom yAtom pAtom P μ ρStar R B θ₁ θStar z θ n θBar xTest yTest claimedRHS
  have hθ₁_B : ‖θ₁‖ ≤ B := by
    have hsq : ‖θ₁‖ ^ 2 ≤ B ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [E, θ₁, B, norm_smul]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg θ₁) (by norm_num [B])).mp hsq
  have hθStar_B : ‖θStar‖ ≤ B := by
    have hsq : ‖θStar‖ ^ 2 ≤ B ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [E, θStar, B, norm_smul]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg θStar) (by norm_num [B])).mp hsq
  have hR_ae : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R :=
    ae_of_all P fun ω i j hij => by
      have hx_e20 : xTest ω = e20 := by
        have hidx : (ω none).1 = 0 := Fin.eq_zero (ω none).1
        rw [show xTest ω = xAtom (ω none).1 from streamTestX_apply xAtom ω, hidx]
        rfl
      have hsq : ‖multiClassDelta (xTest ω) i j‖ ^ 2 ≤ R ^ 2 := by
        rw [hx_e20, norm_multiClassDelta_sq, norm_e20]
        simp [hij]
        norm_num [R]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num [R])).mp hsq
  have hSep_ae : ∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ := ae_of_all P fun ω => by
    have hidx : (ω none).1 = 0 := Fin.eq_zero (ω none).1
    have hx_e20 : xTest ω = e20 := by
      rw [show xTest ω = xAtom (ω none).1 from streamTestX_apply xAtom ω, hidx]; rfl
    have hy_0 : yTest ω = 0 := by
      rw [show yTest ω = yAtom (ω none).1 from streamTestY_apply yAtom ω, hidx]; rfl
    rw [hx_e20, hy_0, inner_multiClassDelta]
    have hne := multiClassCompetitor_ne hk θStar e20 0
    generalize hc : multiClassCompetitor hk θStar e20 0 = c at hne
    fin_cases c
    · simp at hne
    · simp [E, θStar, ρStar, inner_smul_left]
    · simp [E, θStar, ρStar, inner_smul_left]
  have hrhs_lt : claimedRHS < 1 / 4 := by
    have h0 : θ₁ 0 - θStar 0 = (-20001 : ℝ) • e20 := by
      simp [θ₁, θStar]
      module
    have h1 : θ₁ 1 - θStar 1 = (10000 : ℝ) • e20 := by simp [θ₁, θStar]
    have h2 : θ₁ 2 - θStar 2 = (-30000 : ℝ) • e20 := by simp [θ₁, θStar]
    have hdiff_sq : ‖θ₁ - θStar‖ ^ 2 = 1400040001 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      change ‖θ₁ 0 - θStar 0‖ ^ 2 + ‖θ₁ 1 - θStar 1‖ ^ 2 + ‖θ₁ 2 - θStar 2‖ ^ 2 = 1400040001
      rw [h0, h1, h2]
      simp [E, norm_smul]
      norm_num
    simp only [claimedRHS, R, B, μ, ρStar, n, hdiff_sq]
    norm_num
  have hmin : min (1 / (10000 : ℝ)) (((10001 : ℝ) - 1) / (1 + 10000)) = 1 / 10000 := by
    norm_num
  have hγ_step : γ ≤ (1 / 10000) / ((2 : ℝ) ^ 2 * (1 + 40000 * 2)) :=
    hγ_le.trans_eq (by rw [hmin])
  let b : ℕ → StreamSpace 1 → ℝ := fun s ω =>
    if (ω (some (s, true))).2 ≤ 1 / 120000000 then 1 else 0
  let Sb : ℕ → StreamSpace 1 → ℝ := fun t ω => ∑ s ∈ Finset.range t, b s ω
  have hb_meas : ∀ s, Measurable (b s) := fun s =>
    Measurable.ite (measurableSet_le (measurable_snd.comp (measurable_pi_apply _)) measurable_const)
      measurable_const measurable_const
  have hb_int : ∀ s, Integrable (b s) P := fun s => by
    refine Integrable.of_bound (hb_meas s).aestronglyMeasurable 1 (ae_of_all P fun ω => ?_)
    dsimp [b]
    split_ifs <;> norm_num
  have hb_expect : ∀ s, ∫ ω, b s ω ∂P = 1 / 120000000 := fun s =>
    integral_streamMeasure_coin_indicator_le pAtom (some (s, true))
      (by norm_num) (by norm_num)
  have hSb_meas : Measurable (Sb n) := Finset.measurable_sum (Finset.range n) fun s _ => hb_meas s
  have hSb_int : Integrable (Sb n) P := integrable_finsetSum (Finset.range n) fun s _ => hb_int s
  have hSb_expect : ∫ ω, Sb n ω ∂P = 20000000 := by
    dsimp only [Sb]
    rw [integral_finsetSum (Finset.range n) fun s _ => hb_int s]
    have hsum : ∑ s ∈ Finset.range n, ∫ ω, b s ω ∂P =
        ∑ _s ∈ Finset.range n, (1 / 120000000 : ℝ) :=
      Finset.sum_congr rfl fun s _ => hb_expect s
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num [n]
  let Bad : Set (StreamSpace 1) := {ω | (80000000 : ℝ) ≤ Sb n ω}
  have hBad_meas : MeasurableSet Bad := measurableSet_le measurable_const hSb_meas
  have hBad_prob : P.real Bad ≤ 1 / 4 := by
    have hpt : ∀ ω, (80000000 : ℝ) * Bad.indicator (fun _ => (1 : ℝ)) ω ≤ Sb n ω := fun ω => by
      by_cases hω : ω ∈ Bad
      · simp only [Set.indicator_of_mem hω, mul_one]
        exact hω
      · simp only [Set.indicator_of_notMem hω, mul_zero]
        exact Finset.sum_nonneg fun s _ => by dsimp [b]; split_ifs <;> norm_num
    have hint_le : (80000000 : ℝ) * P.real Bad ≤ ∫ ω, Sb n ω ∂P := by
      have h1 := integral_mono
        ((integrable_const (1 : ℝ)).indicator hBad_meas |>.const_mul 80000000) hSb_int hpt
      rw [integral_const_mul, show Bad.indicator (fun _ => (1 : ℝ)) = Bad.indicator 1 from rfl,
        integral_indicator_one hBad_meas] at h1
      exact h1
    linarith
  let Good : Set (StreamSpace 1) := {ω | Sb n ω < 80000000}
  have hGood_compl : Good = Badᶜ := by
    ext ω
    simp [Good, Bad]
  have hGood_meas : MeasurableSet Good := hGood_compl ▸ hBad_meas.compl
  have hGood_prob : (3 : ℝ) / 4 ≤ P.real Good := by
    have hsum : P.real Bad + P.real Badᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hBad_meas]
      simp [measureReal_def, measure_univ]
    rw [hGood_compl]
    linarith
  have hθ₁_0 : ⟪θ₁ 0, e20⟫_ℝ = -10000 := by simp [E, θ₁, inner_smul_left]
  have hθ₁_1 : ⟪θ₁ 1, e20⟫_ℝ = 10000 := by simp [E, θ₁, inner_smul_left]
  have hθ₁_2 : ⟪θ₁ 2, e20⟫_ℝ = -30000 := by simp [E, θ₁, inner_smul_left]
  have hDrift : ∀ (ω : StreamSpace 1) (t : ℕ), Sb t ω ≤ 80000000 →
      ‖θ t ω - θ₁‖ ≤ Sb t ω / 20000 := by
    intro ω t
    induction t with
    | zero =>
      intro _
      dsimp only [θ, Sb]
      rw [multiClassProjectedActiveIterate_zero, sub_self, norm_zero, Finset.sum_range_zero,
        zero_div]
    | succ t ih =>
      intro ht1
      have hbt_nn : 0 ≤ b t ω := by dsimp [b]; split_ifs <;> norm_num
      have ht_le_t1 : Sb t ω ≤ Sb (t + 1) ω := by
        dsimp only [Sb]
        rw [Finset.sum_range_succ]
        linarith
      have ht_bound : Sb t ω ≤ 80000000 := le_trans ht_le_t1 ht1
      have hθt_θ₁ : ‖θ t ω - θ₁‖ ≤ Sb t ω / 20000 := ih ht_bound
      have hθt_4000 : ‖θ t ω - θ₁‖ ≤ 4000 := by linarith
      have hθt_B : ‖θ t ω‖ ≤ B :=
        norm_multiClassProjectedActiveIterate_le hk γ hθ₁_B _ _ z t ω
      have hx_e20 : streamSampleX xAtom t ω = e20 := by
        have hidx : (ω (some (t, false))).1 = 0 := Fin.eq_zero (ω (some (t, false))).1
        rw [streamSampleX_apply, hidx]
        rfl
      have hy_0 : streamSampleY yAtom t ω = 0 := by
        have hidx : (ω (some (t, false))).1 = 0 := Fin.eq_zero (ω (some (t, false))).1
        rw [streamSampleY_apply, hidx]
        rfl
      obtain ⟨_, _, _, hprob_le, _, _, _⟩ := thm2_ce_local_properties hk (θ t ω) θ₁ e20 norm_e20
        hθ₁_0 hθ₁_1 hθ₁_2 hθt_4000
      have hSb_succ : Sb (t + 1) ω = Sb t ω + b t ω := by
        dsimp only [Sb]
        rw [Finset.sum_range_succ]
      by_cases hcoin : (ω (some (t, true))).2 ≤ 1 / 120000000
      · have hb1 : b t ω = 1 := by dsimp only [b]; split_ifs; rfl
        have hδ_le : ∀ i j : Fin 3, i ≠ j → ‖multiClassDelta e20 i j‖ ≤ R := fun i j hij => by
          have hsq : ‖multiClassDelta e20 i j‖ ^ 2 ≤ R ^ 2 := by
            rw [norm_multiClassDelta_sq, norm_e20]
            simp [hij]
            norm_num [R]
          exact (sq_le_sq₀ (norm_nonneg _) (by norm_num [R])).mp hsq
        have hloss_le : multiClassHingeLoss hk e20 0 (θ t ω) ≤ 1 + B * R :=
          multiClassHingeLoss_le_one_add_mul hk 0 hθt_B hδ_le
        have hstep_norm :
            ‖multiClassActiveStep hk γ (θ t ω) e20 0 (z t ω) - θ t ω‖ ≤ 1 / 20000 := by
          rw [multiClassActiveStep_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hz01 : z t ω = 0 ∨ z t ω = 1 := streamZ_bin _ _ _ _ _ t ω
          have hz_abs : |z t ω| ≤ 1 := by
            rcases hz01 with hz0 | hz1
            · norm_num [hz0]
            · norm_num [hz1]
          have hne_c : (0 : Fin 3) ≠ multiClassCompetitor hk (θ t ω) e20 0 :=
            (multiClassCompetitor_ne hk (θ t ω) e20 0).symm
          have hδc := hδ_le 0 _ hne_c
          have hℓ_nn := multiClassHingeLoss_nonneg hk e20 0 (θ t ω)
          have hmul1 : |γ * z t ω * multiClassHingeLoss hk e20 0 (θ t ω)| ≤
              γ * (1 + B * R) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hγ0, abs_of_nonneg hℓ_nn]
            have hgz : γ * |z t ω| ≤ γ := mul_le_of_le_one_right hγ0 hz_abs
            exact mul_le_mul hgz hloss_le hℓ_nn hγ0
          have hmul2 : |γ * z t ω * multiClassHingeLoss hk e20 0 (θ t ω)| *
              ‖multiClassDelta e20 0 (multiClassCompetitor hk (θ t ω) e20 0)‖ ≤
              (γ * (1 + B * R)) * R :=
            mul_le_mul hmul1 hδc (norm_nonneg _) (by positivity)
          have hR_le : (γ * (1 + B * R)) * R ≤ 1 / 20000 := by
            have h1 : γ * (1 + B * R) * R ≤
                ((1 / 10000) / ((2 : ℝ) ^ 2 * (1 + 40000 * 2))) * (1 + B * R) * R :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hγ_step (by positivity : (0 : ℝ) ≤ 1 + B * R))
                (by norm_num [R])
            calc γ * (1 + B * R) * R
                ≤ ((1 / 10000) / ((2 : ℝ) ^ 2 * (1 + 40000 * 2))) * (1 + B * R) * R := h1
              _ = 1 / 20000 := by norm_num [B, R]
          exact le_trans hmul2 hR_le
        have hproj_sub : ‖θ (t + 1) ω - θ t ω‖ ≤ 1 / 20000 := by
          dsimp only [θ]
          rw [multiClassProjectedActiveIterate_succ, multiClassProjectedActiveStep_def,
            hx_e20, hy_0]
          exact le_trans (norm_metricProj_closedBall_sub_le _ hθt_B) hstep_norm
        calc ‖θ (t + 1) ω - θ₁‖
            = ‖(θ (t + 1) ω - θ t ω) + (θ t ω - θ₁)‖ := by abel_nf
          _ ≤ ‖θ (t + 1) ω - θ t ω‖ + ‖θ t ω - θ₁‖ := norm_add_le _ _
          _ ≤ 1 / 20000 + Sb t ω / 20000 := add_le_add hproj_sub hθt_θ₁
          _ = Sb (t + 1) ω / 20000 := by rw [hSb_succ, hb1]; ring
      · have hb0 : b t ω = 0 := by dsimp only [b]; split_ifs; rfl
        have hz0 : z t ω = 0 := by
          dsimp only [z]
          rw [streamZ_def]
          have hθ_iter : streamIter (multiClassProjectedActiveStep hk B γ)
              (multiClassSamplingProb hk μ) θ₁ xAtom yAtom t ω = θ t ω := by
            dsimp only [θ]
            rw [stream_mc_proj_eq]
          rw [hθ_iter, hx_e20]
          have hgt : ¬ (ω (some (t, true))).2 ≤
              multiClassSamplingProb hk μ (θ t ω) e20 := by
            have hlt : 1 / 120000000 < (ω (some (t, true))).2 := lt_of_not_ge hcoin
            dsimp only [μ]
            linarith
          simp [hgt]
        have hstep_eq : θ (t + 1) ω = θ t ω := by
          dsimp only [θ]
          rw [multiClassProjectedActiveIterate_succ, multiClassProjectedActiveStep_def,
            hx_e20, hy_0, hz0, multiClassActiveStep_def]
          simp only [mul_zero, zero_mul, zero_smul, add_zero]
          have hB0 : (0 : ℝ) ≤ B := by norm_num [B]
          have hball : ‖multiClassProjectedActiveIterate hk B γ θ₁
              (streamSampleX xAtom) (streamSampleY yAtom) z t ω‖ ≤ B := hθt_B
          rw [metricProj_closedBall_eq hB0]
          simp [hball]
        rw [hstep_eq, hSb_succ, hb0, add_zero]
        exact hθt_θ₁
  have hGood_props : ∀ ω ∈ Good,
      (⟪θBar ω (yTest ω), xTest ω⟫_ℝ -
        ⟪θBar ω (multiClassTopClass (θBar ω) (xTest ω)), xTest ω⟫_ℝ < 0) ∧
      (⟪θBar ω, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk (θBar ω) (xTest ω) (yTest ω))⟫_ℝ ≤ 0) ∧
      12000 ≤ multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) := by
    intro ω hω
    have hSb_n : Sb n ω ≤ 80000000 := le_of_lt hω
    have hθBar_diff : ‖θBar ω - θ₁‖ ≤ 4000 := by
      refine averagedIterate_sub_norm_le θ θ₁ n (by norm_num [n]) ω fun t ht => ?_
      have hS_le : Sb t ω ≤ Sb n ω := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ht.le) (fun s _ _ => by dsimp [b]; split_ifs <;> norm_num)
      exact le_trans (hDrift ω t (le_trans hS_le hSb_n)) (by linarith)
    have hidx : (ω none).1 = 0 := Fin.eq_zero (ω none).1
    have hx_e20 : xTest ω = e20 := by
      rw [show xTest ω = xAtom (ω none).1 from streamTestX_apply xAtom ω, hidx]; rfl
    have hy_0 : yTest ω = 0 := by
      rw [show yTest ω = yAtom (ω none).1 from streamTestY_apply yAtom ω, hidx]; rfl
    rw [hx_e20, hy_0]
    obtain ⟨_, _, _, _, htop_lt, hcomp_le, hloss_ge⟩ := thm2_ce_local_properties hk (θBar ω) θ₁
      e20 norm_e20 hθ₁_0 hθ₁_1 hθ₁_2 hθBar_diff
    exact ⟨htop_lt, hcomp_le, hloss_ge⟩
  have hTop_prob : (3 : ℝ) / 4 ≤ P.real {ω | ⟪θBar ω (yTest ω), xTest ω⟫_ℝ -
      ⟪θBar ω (multiClassTopClass (θBar ω) (xTest ω)), xTest ω⟫_ℝ < 0} :=
    le_trans hGood_prob (measureReal_mono fun ω hω => (hGood_props ω hω).1)
  have hComp_prob : (3 : ℝ) / 4 ≤ P.real {ω | ⟪θBar ω, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk (θBar ω) (xTest ω) (yTest ω))⟫_ℝ ≤ 0} :=
    le_trans hGood_prob (measureReal_mono fun ω hω => (hGood_props ω hω).2.1)
  have hLoss_int : 9000 ≤ ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P := by
    have hstep_meas : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ =>
        multiClassProjectedActiveStep hk B γ q.1 q.2.1 q.2.2.1 q.2.2.2) :=
      measurable_multiClassProjectedActiveStep hk B γ
    have hprob_meas : Measurable (fun q : MultiClassWeight k E × E =>
        multiClassSamplingProb hk μ q.1 q.2) :=
      measurable_multiClassSamplingProb_prod hk (by norm_num [μ])
    have hx_meas : ∀ t, Measurable (streamSampleX xAtom t) := measurable_streamSampleX xAtom
    have hy_meas : ∀ t, Measurable (streamSampleY yAtom t) := measurable_streamSampleY yAtom
    have hz_meas : ∀ t, Measurable (z t) :=
      measurable_streamZ (multiClassProjectedActiveStep hk B γ) hstep_meas
        (multiClassSamplingProb hk μ) hprob_meas θ₁ xAtom yAtom
    have hθ_meas : ∀ t, Measurable (θ t) :=
      measurable_multiClassProjectedActiveIterate hk B γ θ₁
        (streamSampleX xAtom) (streamSampleY yAtom) z hx_meas hy_meas hz_meas
    have hθ_norm : ∀ t ω, ‖θ t ω‖ ≤ B :=
      norm_multiClassProjectedActiveIterate_le hk γ hθ₁_B _ _ z
    have hθBar_meas : Measurable θBar := measurable_averagedIterate θ n hθ_meas
    have hθBar_norm : ∀ ω, ‖θBar ω‖ ≤ B :=
      norm_averagedIterate_multiClass_le (by norm_num [B]) θ hθ_norm n
    have hInt_loss :
        Integrable (fun ω => multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω)) P :=
      integrable_multiClassHingeLoss_comp P hk (measurable_streamTestX xAtom)
        (measurable_streamTestY yAtom) hθBar_meas hθBar_norm hR_ae
    have hpt : ∀ ω, (12000 : ℝ) * Good.indicator (fun _ => (1 : ℝ)) ω ≤
        multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) := fun ω => by
      by_cases hω : ω ∈ Good
      · simp only [Set.indicator_of_mem hω, mul_one]
        exact (hGood_props ω hω).2.2
      · simp only [Set.indicator_of_notMem hω, mul_zero]
        exact multiClassHingeLoss_nonneg hk _ _ _
    have hint_le : (12000 : ℝ) * P.real Good ≤
        ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P := by
      have h1 := integral_mono
        ((integrable_const (1 : ℝ)).indicator hGood_meas |>.const_mul 12000) hInt_loss hpt
      rw [integral_const_mul, show Good.indicator (fun _ => (1 : ℝ)) = Good.indicator 1 from rfl,
        integral_indicator_one hGood_meas] at h1
      exact h1
    linarith
  exact ⟨hθ₁_B, hθStar_B, hR_ae, hSep_ae, hrhs_lt, hTop_prob, hComp_prob, hLoss_int⟩

end Sec32MultiClassErrata

section Sec33MultiClassErrata

/-- Counterexample showing that evaluating the competitor `multiClassCompetitor hk θ x y` at the
iterate `θ` rather than `θStar` inside the multi-class margin-noise probability allows `η = 0`
even when `θStar` fails the true `ρStar`-margin condition deterministically (`P.real = 1`). -/
theorem erratum_sec3_3_eq456_wrong_weight_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let k : ℕ := 3
    have hk : 2 ≤ k := by decide
    let xAtom : Fin 1 → E := ![e20]
    let yAtom : Fin 1 → Fin 3 := ![0]
    let pAtom : PMF (Fin 1) := PMF.pure 0
    let P := streamMeasure pAtom
    let ρStar : ℝ := 2
    let θStar : MultiClassWeight k E := WithLp.toLp 2 ![(3 : ℝ) • e20, (5 : ℝ) • e20, 0]
    let θ : MultiClassWeight k E := WithLp.toLp 2 ![0, 0, (10 : ℝ) • e20]
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    P.real {ω | ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θ (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} = 0 ∧
      P.real {ω | ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} = 1 := by
  intro E k hk xAtom yAtom pAtom P ρStar θStar θ xTest yTest
  have hcompθ : multiClassCompetitor hk θ e20 0 = 2 := by
    have hne := multiClassCompetitor_ne hk θ e20 0
    have hmax := le_inner_multiClassCompetitor hk θ e20 (by decide : (2 : Fin 3) ≠ 0)
    generalize hc : multiClassCompetitor hk θ e20 0 = c at hne hmax ⊢
    fin_cases c
    · simp at hne
    · simp [E, θ, inner_smul_left] at hmax; linarith
    · rfl
  have hcompStar : multiClassCompetitor hk θStar e20 0 = 1 := by
    have hne := multiClassCompetitor_ne hk θStar e20 0
    have hmax := le_inner_multiClassCompetitor hk θStar e20 (by decide : (1 : Fin 3) ≠ 0)
    generalize hc : multiClassCompetitor hk θStar e20 0 = c at hne hmax ⊢
    fin_cases c
    · simp at hne
    · rfl
    · simp [E, θStar, inner_smul_left] at hmax; linarith
  have hset0 : {ω : StreamSpace 1 | ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θ (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} = ∅ := by
    ext ω
    have hidx : (ω none).1 = 0 := Fin.eq_zero (ω none).1
    have hx : xTest ω = e20 := by
      rw [show xTest ω = xAtom (ω none).1 from streamTestX_apply xAtom ω, hidx]; rfl
    have hy : yTest ω = 0 := by
      rw [show yTest ω = yAtom (ω none).1 from streamTestY_apply yAtom ω, hidx]; rfl
    simp [hx, hy, inner_multiClassDelta, hcompθ]
    simp [E, θStar, ρStar, inner_smul_left]
    norm_num
  have hset1 : {ω : StreamSpace 1 | ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} = Set.univ := by
    ext ω
    have hidx : (ω none).1 = 0 := Fin.eq_zero (ω none).1
    have hx : xTest ω = e20 := by
      rw [show xTest ω = xAtom (ω none).1 from streamTestX_apply xAtom ω, hidx]; rfl
    have hy : yTest ω = 0 := by
      rw [show yTest ω = yAtom (ω none).1 from streamTestY_apply yAtom ω, hidx]; rfl
    simp [hx, hy, inner_multiClassDelta, hcompStar]
    simp [E, θStar, ρStar, inner_smul_left]
    norm_num
  constructor
  · rw [hset0, measureReal_empty]
  · rw [hset1, measureReal_def, measure_univ, ENNReal.toReal_one]

private lemma mc_e20_delta_norm_le_two {pAtom : PMF (Fin 2)} :
    ∀ᵐ ω ∂streamMeasure pAtom, ∀ i j : Fin 3, i ≠ j →
      ‖multiClassDelta (streamTestX (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ω) i j‖ ≤
        (2 : ℝ) :=
  ae_of_all _ fun ω i j hij => by
    have hx_e20 : streamTestX (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ω = e20 := by
      simp only [streamTestX_apply]
      generalize (ω none).1 = idx
      fin_cases idx <;> rfl
    have hsq : ‖multiClassDelta
        (streamTestX (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ω) i j‖ ^ 2 ≤
        (2 : ℝ) ^ 2 := by
      rw [hx_e20, norm_multiClassDelta_sq, norm_e20]
      simp [hij]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma mc_thetaStar_3e20_norm :
    ‖(WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0] :
      MultiClassWeight 3 (EuclideanSpace ℝ (Fin 2)))‖ = 3 := by
  have hsq : ‖(WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0] :
      MultiClassWeight 3 (EuclideanSpace ℝ (Fin 2)))‖ ^ 2 = 3 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [norm_smul]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma mc_thetaStar_3e20_comp0 :
    multiClassCompetitor (by decide : 2 ≤ 3)
      (WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0] :
        MultiClassWeight 3 (EuclideanSpace ℝ (Fin 2))) e20 0 = 1 := by
  rw [multiClassCompetitor_def, argmaxFin_eq_iff]
  refine ⟨Finset.mem_erase_of_ne_of_mem (by decide) (Finset.mem_univ _),
    Finset.sup'_le _ _ fun z hz => ?_, fun z hz hlt => ?_⟩
  · have hzne : z ≠ 0 := Finset.ne_of_mem_erase hz
    fin_cases z
    · simp at hzne
    · exact le_rfl
    · simp
  · have hzne : z ≠ 0 := Finset.ne_of_mem_erase hz
    fin_cases z
    · simp at hzne
    · exact absurd hlt (lt_irrefl _)
    · simp [Fin.lt_def] at hlt

private lemma mc_thetaStar_3e20_comp1 :
    multiClassCompetitor (by decide : 2 ≤ 3)
      (WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0] :
        MultiClassWeight 3 (EuclideanSpace ℝ (Fin 2))) e20 1 = 0 := by
  let θS : MultiClassWeight 3 (EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0]
  have hne := multiClassCompetitor_ne (by decide : 2 ≤ 3) θS e20 1
  have hmax := le_inner_multiClassCompetitor (by decide : 2 ≤ 3) θS e20
    (by decide : (0 : Fin 3) ≠ 1)
  generalize hc : multiClassCompetitor (by decide : 2 ≤ 3) θS e20 1 = c at hne hmax ⊢
  fin_cases c
  · rfl
  · simp at hne
  · change ⟪θS 0, e20⟫_ℝ ≤ ⟪θS 2, e20⟫_ℝ at hmax
    simp [θS, inner_smul_left] at hmax
    linarith

private lemma mc_e20_noise_le_1_30 (pAtom : PMF (Fin 2))
    (hp : ∀ i : Fin 2, (pAtom i).toReal = (![29 / 30, 1 / 30] : Fin 2 → ℝ) i) :
    let hk : 2 ≤ 3 := by decide
    let xAtom : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e20, e20]
    let yAtom : Fin 2 → Fin 3 := ![0, 1]
    let θStar : MultiClassWeight 3 (EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0]
    (streamMeasure pAtom).real {ω | ⟪θStar, multiClassDelta (streamTestX xAtom ω)
      (streamTestY yAtom ω)
      (multiClassCompetitor hk θStar (streamTestX xAtom ω) (streamTestY yAtom ω))⟫_ℝ ≤ 2} ≤
      1 / 30 := by
  intro hk xAtom yAtom θStar
  have hset :
      {ω : StreamSpace 2 | ⟪θStar, multiClassDelta (streamTestX xAtom ω)
          (streamTestY yAtom ω)
          (multiClassCompetitor hk θStar (streamTestX xAtom ω)
            (streamTestY yAtom ω))⟫_ℝ ≤ 2} =
        {ω | ⟪θStar, multiClassDelta (xAtom (ω none).1) (yAtom (ω none).1)
          (multiClassCompetitor hk θStar (xAtom (ω none).1)
            (yAtom (ω none).1))⟫_ℝ ≤ 2} := by
    ext ω
    simp [streamTestX_apply, streamTestY_apply]
  have hnot0 : (0 : Fin 2) ∉ {i : Fin 2 | ⟪θStar, multiClassDelta (xAtom i) (yAtom i)
      (multiClassCompetitor hk θStar (xAtom i) (yAtom i))⟫_ℝ ≤ 2} := by
    simp only [Set.mem_ofPred_eq, not_le, inner_multiClassDelta, xAtom, yAtom,
      Matrix.cons_val_zero]
    rw [show θStar = WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0] from rfl, mc_thetaStar_3e20_comp0]
    simp [inner_smul_left]
    norm_num
  have hmem1 : (1 : Fin 2) ∈ {i : Fin 2 | ⟪θStar, multiClassDelta (xAtom i) (yAtom i)
      (multiClassCompetitor hk θStar (xAtom i) (yAtom i))⟫_ℝ ≤ 2} := by
    simp only [Set.mem_ofPred_eq, inner_multiClassDelta, xAtom, yAtom,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show θStar = WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0] from rfl, mc_thetaStar_3e20_comp1]
    simp [inner_smul_left]
    norm_num
  rw [hset, streamMeasure_real_test pAtom (fun i : Fin 2 =>
      ⟪θStar, multiClassDelta (xAtom i) (yAtom i)
        (multiClassCompetitor hk θStar (xAtom i) (yAtom i))⟫_ℝ ≤ 2),
    Fin.sum_univ_two, Set.indicator_of_notMem hnot0, Set.indicator_of_mem hmem1, hp 1]
  norm_num

/-- Counterexample showing that pulling `η` outside the multi-class one-step drift fails without an
additive floor: with `P{⟪θStar, δ(y, y*(θStar, x, y))⟫ ≤ ρStar} ≤ η`, `η = 1 / 30 < 1 / 15`,
and `θ₁ = θStar`, closed-ball projected SGD at step size `γ = 1 / 112` yields
`E‖θ_1 - θStar‖^2 = 1 / 47040 > 0 > -(1 / 3360)`. -/
theorem erratum_sec3_3_lemma4_multi_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let k : ℕ := 3
    have hk : 2 ≤ k := by decide
    let xAtom : Fin 2 → E := ![e20, e20]
    let yAtom : Fin 2 → Fin 3 := ![0, 1]
    let q : Fin 2 → ℝ := ![29 / 30, 1 / 30]
    let pAtom := pmf_mk_fin q (fun i => by fin_cases i <;> norm_num [q])
      (by simp [q, Fin.sum_univ_two]; norm_num)
    let P := streamMeasure pAtom
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 2
    let B : ℝ := 3
    let η : ℝ := 1 / 30
    let γ : ℝ := 1 / 112
    let θStar : MultiClassWeight k E := WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0]
    let θ₁ : MultiClassWeight k E := θStar
    let x := streamSampleX xAtom
    let y := streamSampleY yAtom
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    let z := streamZ (multiClassProjectedActiveStep hk B γ)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom
    let θ := multiClassProjectedActiveIterate hk B γ θ₁ x y z
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let claimedRHS : ℝ :=
      ∫ ω, ‖θ 0 ω - θStar‖ ^ 2 ∂P -
        2 * γ * (1 - η) * c₂ * ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θ 0 ω) ∂P +
        2 * γ * η * (1 + R * ‖θStar‖) *
          ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θ 0 ω) ∂P +
        γ ^ 2 * (1 + B * R) * R ^ 2 *
          ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θ 0 ω) ∂P
    (∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R) ∧
      ‖θStar‖ ≤ B ∧
      ‖θ₁‖ ≤ B ∧
      P.real {ω | ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η ∧
      η < c₂ / (1 + c₂ + R * ‖θStar‖) ∧
      ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P = 1 / 47040 ∧
      claimedRHS = -(1 / 3360) ∧
      claimedRHS < ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P := by
  intro E k hk xAtom yAtom q pAtom P μ ρStar R B η γ θStar θ₁ x y xTest yTest z θ c₂ claimedRHS
  have hR_ae : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R :=
    mc_e20_delta_norm_le_two
  have hθStar_norm : ‖θStar‖ = 3 := mc_thetaStar_3e20_norm
  have hθStar_B : ‖θStar‖ ≤ B := by norm_num [hθStar_norm, B]
  have hθ₁_B : ‖θ₁‖ ≤ B := hθStar_B
  have hcomp0 : multiClassCompetitor hk θStar e20 0 = 1 := mc_thetaStar_3e20_comp0
  have hcomp1 : multiClassCompetitor hk θStar e20 1 = 0 := mc_thetaStar_3e20_comp1
  have hNoise : P.real {ω | ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η :=
    mc_e20_noise_le_1_30 pAtom fun i => pmf_mk_fin_toReal q _ _ i
  have hc₂_eq : c₂ = 1 / 2 := by norm_num [c₂, μ, ρStar]
  have hη_lt : η < c₂ / (1 + c₂ + R * ‖θStar‖) := by
    rw [hc₂_eq, hθStar_norm]
    norm_num [η, R]
  have htop : multiClassTopClass θStar e20 = 0 := by
    have hmax := le_inner_multiClassTopClass θStar e20 0
    generalize ht : multiClassTopClass θStar e20 = t at hmax ⊢
    fin_cases t
    · rfl
    · change ⟪θStar 0, e20⟫_ℝ ≤ ⟪θStar 1, e20⟫_ℝ at hmax
      simp [E, θStar, inner_smul_left] at hmax
      linarith
    · change ⟪θStar 0, e20⟫_ℝ ≤ ⟪θStar 2, e20⟫_ℝ at hmax
      simp [E, θStar, inner_smul_left] at hmax
      linarith
  have hsec : multiClassSecondClass hk θStar e20 = 1 := by
    rw [multiClassSecondClass_eq_competitor, htop]
    exact hcomp0
  have hprob : multiClassSamplingProb hk μ θStar e20 = 1 / 4 := by
    rw [multiClassSamplingProb_def, htop, hsec]
    simp [E, θStar, μ, inner_smul_left]
    norm_num
  have hloss0 : multiClassHingeLoss hk e20 0 θStar = 0 := by
    rw [multiClassHingeLoss_eq_zero_of_le]
    rw [inner_multiClassDelta, hcomp0]
    simp [E, θStar, inner_smul_left]
  have hloss1 : multiClassHingeLoss hk e20 1 θStar = 4 := by
    rw [multiClassHingeLoss_eq_of_le]
    · rw [inner_multiClassDelta, hcomp1]
      simp [E, θStar, inner_smul_left]
      norm_num
    · rw [inner_multiClassDelta, hcomp1]
      simp [E, θStar, inner_smul_left]
      norm_num
  have hdist : ∀ ω : StreamSpace 2,
      ‖θ 1 ω - θStar‖ ^ 2 =
        if (ω (some (0, true))).2 ≤ (fun _ : Fin 2 => (1 / 4 : ℝ)) (ω (some (0, false))).1 then
          (![(0 : ℝ), 1 / 392] : Fin 2 → ℝ) (ω (some (0, false))).1
        else 0 := by
    intro ω
    dsimp only [θ]
    rw [multiClassProjectedActiveIterate_succ, multiClassProjectedActiveIterate_zero,
      multiClassProjectedActiveStep_def, multiClassActiveStep_def]
    have hx_e20 : x 0 ω = e20 := by
      simp only [x, streamSampleX_apply]
      generalize (ω (some (0, false))).1 = idx
      fin_cases idx <;> rfl
    have hz_eq : z 0 ω = if (ω (some (0, true))).2 ≤ 1 / 4 then (1 : ℝ) else 0 := by
      dsimp only [z]
      rw [streamZ_def, streamIter_zero, streamSampleX_apply]
      have hx_a : xAtom (ω (some (0, false))).1 = e20 := by
        generalize (ω (some (0, false))).1 = idx
        fin_cases idx <;> rfl
      rw [hx_a, show (θ₁ : MultiClassWeight k E) = θStar from rfl, hprob]
    rw [hx_e20, hz_eq]
    split_ifs with hcoin
    · generalize hidx : (ω (some (0, false))).1 = idx
      fin_cases idx
      · have hy0 : y 0 ω = 0 := by simp [y, streamSampleY_apply, hidx, yAtom]
        rw [hy0]
        have hstep0 : θ₁ + (γ * 1 * multiClassHingeLoss hk e20 0 θ₁) •
            multiClassDelta e20 0 (multiClassCompetitor hk θ₁ e20 0) = θStar := by
          rw [show (θ₁ : MultiClassWeight k E) = θStar from rfl, hloss0]
          simp
        rw [hstep0, metricProj_closedBall_eq (by norm_num [B])]
        simp [hθStar_B]
      · have hy1 : y 0 ω = 1 := by simp [y, streamSampleY_apply, hidx, yAtom]
        rw [hy1]
        let u₁ : MultiClassWeight k E := θStar + (1 / 28 : ℝ) • multiClassDelta e20 1 0
        have hstep1 : θ₁ + (γ * 1 * multiClassHingeLoss hk e20 1 θ₁) •
            multiClassDelta e20 1 (multiClassCompetitor hk θ₁ e20 1) = u₁ := by
          rw [show (θ₁ : MultiClassWeight k E) = θStar from rfl, hcomp1, hloss1]
          simp only [u₁, γ]
          norm_num
        have hu₁_B : ‖u₁‖ ≤ B := by
          have hu0 : u₁ 0 = (83 / 28 : ℝ) • e20 := by
            simp only [u₁, θStar, PiLp.add_apply, PiLp.smul_apply, multiClassDelta_apply]
            change (3 : ℝ) • e20 + (1 / 28 : ℝ) • (0 - e20) = (83 / 28 : ℝ) • e20
            module
          have hu1 : u₁ 1 = (1 / 28 : ℝ) • e20 := by
            simp only [u₁, θStar, PiLp.add_apply, PiLp.smul_apply, multiClassDelta_apply]
            change 0 + (1 / 28 : ℝ) • (e20 - 0) = (1 / 28 : ℝ) • e20
            module
          have hu2 : u₁ 2 = 0 := by
            simp only [u₁, θStar, PiLp.add_apply, PiLp.smul_apply, multiClassDelta_apply]
            change 0 + (1 / 28 : ℝ) • ((0 : E) - 0) = 0
            simp
          have hsq : ‖u₁‖ ^ 2 ≤ B ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hu0, hu1, hu2]
            simp [E, norm_smul, B]
            norm_num
          exact (sq_le_sq₀ (norm_nonneg u₁) (by norm_num [B])).mp hsq
        rw [hstep1, metricProj_closedBall_eq (by norm_num [B])]
        simp only [hu₁_B, ↓reduceIte]
        have hdiff : u₁ - θStar = (1 / 28 : ℝ) • multiClassDelta e20 1 0 := by
          dsimp only [u₁]
          abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
          norm_multiClassDelta_sq, norm_e20]
        simp
        norm_num
    · have hstep0 : θ₁ + (γ * 0 * multiClassHingeLoss hk e20 (y 0 ω) θ₁) •
          multiClassDelta e20 (y 0 ω) (multiClassCompetitor hk θ₁ e20 (y 0 ω)) = θStar := by
        simp [θ₁]
      rw [hstep0, metricProj_closedBall_eq (by norm_num [B])]
      simp [hθStar_B]
  have hθ1_eq : ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P = 1 / 47040 := by
    simp_rw [hdist]
    dsimp only [P]
    rw [integral_streamMeasure_atom_coin pAtom (some (0, false)) (some (0, true)) (by decide)
        ![(0 : ℝ), 1 / 392] (fun _ => 1 / 4) (fun _ => ⟨by norm_num, by norm_num⟩),
      Fin.sum_univ_two, pmf_mk_fin_toReal, pmf_mk_fin_toReal]
    norm_num [q]
  have hloss_θStar : ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) θStar ∂P = 2 / 15 := by
    have hfn : (fun ω : StreamSpace 2 => multiClassHingeLoss hk (xTest ω) (yTest ω) θStar) =
        fun ω => multiClassHingeLoss hk (xAtom (ω none).1) (yAtom (ω none).1) θStar := by
      ext ω
      simp [xTest, yTest]
    dsimp only [P]
    rw [hfn, streamMeasure_integral_test pAtom
        (fun i => multiClassHingeLoss hk (xAtom i) (yAtom i) θStar),
      Fin.sum_univ_two, pmf_mk_fin_toReal, pmf_mk_fin_toReal]
    simp only [q, xAtom, yAtom, Matrix.cons_val_zero, Matrix.cons_val_one, hloss0, hloss1]
    norm_num
  have hrhs_eq : claimedRHS = -(1 / 3360) := by
    have h0 : (θ 0 : StreamSpace 2 → MultiClassWeight k E) = fun _ => θStar := by
      ext ω i j
      simp [θ, θ₁]
    dsimp only [claimedRHS]
    rw [h0]
    simp [sub_self, norm_zero, hloss_θStar, hc₂_eq, hθStar_norm, γ, η, R, B]
    norm_num
  exact ⟨hR_ae, hθStar_B, hθ₁_B, hNoise, hη_lt, hθ1_eq, hrhs_eq, by linarith⟩

/-- Counterexample showing that a noise-floor-free `O(1 / n)` convergence bound cannot hold in the
small-noise multi-class regime: with `η = 1 / 30 < 1 / 15 = c₂ / (1 + c₂ + R * ‖θStar‖)`,
`θ₁ = 0`, `θStar = !₂[3 • e20, 0, 0]`, and `n = 70000`, the pure `O(1 / n)` term is
`4032 / 70000 < 1 / 15`, whereas the true expected hinge loss is at least `2 * η = 1 / 15`. -/
theorem erratum_sec3_3_thm4_eq433_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let k : ℕ := 3
    have hk : 2 ≤ k := by decide
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 2
    let B : ℝ := 3
    let η : ℝ := 1 / 30
    let xAtom : Fin 2 → E := ![e20, e20]
    let yAtom : Fin 2 → Fin 3 := ![0, 1]
    let q : Fin 2 → ℝ := ![29 / 30, 1 / 30]
    let pAtom := pmf_mk_fin q (fun i => by fin_cases i <;> norm_num [q])
      (by simp [q, Fin.sum_univ_two]; norm_num)
    let P := streamMeasure pAtom
    let θ₁ : MultiClassWeight k E := 0
    let θStar : MultiClassWeight k E := WithLp.toLp 2 ![(3 : ℝ) • e20, 0, 0]
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let γ : ℝ := ((1 - η) * c₂ - η * (1 + R * ‖θStar‖)) / (R ^ 2 * (1 + B * R))
    let z := streamZ (multiClassProjectedActiveStep hk B γ)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom
    let θ := multiClassProjectedActiveIterate hk B γ θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) z
    let θBar := averagedIterate θ 70000
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    let n : ℕ := 70000
    let rhs : ℝ := (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
      (((1 - η) * c₂ - η * (1 + R * ‖θStar‖)) ^ 2 * n)
    (∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R) ∧
      ‖θStar‖ ≤ B ∧
      ‖θ₁‖ ≤ B ∧
      P.real {ω | ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η ∧
      η < c₂ / (1 + c₂ + R * ‖θStar‖) ∧
      0 < γ ∧
      rhs = 4032 / 70000 ∧
      rhs < 1 / 15 ∧
      1 / 15 ≤ ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P ∧
      rhs < ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P := by
  intro E k hk μ ρStar R B η xAtom yAtom q pAtom P θ₁ θStar c₂ γ z θ θBar
    xTest yTest n rhs
  have hR_ae : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R :=
    mc_e20_delta_norm_le_two
  have hθStar_norm : ‖θStar‖ = 3 := mc_thetaStar_3e20_norm
  have hθStar_B : ‖θStar‖ ≤ B := by norm_num [hθStar_norm, B]
  have hθ₁_B : ‖θ₁‖ ≤ B := by simp [θ₁, B]
  have hNoise : P.real {ω | ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ η :=
    mc_e20_noise_le_1_30 pAtom fun i => pmf_mk_fin_toReal q _ _ i
  have hc₂_eq : c₂ = 1 / 2 := by norm_num [c₂, μ, ρStar]
  have hη_lt : η < c₂ / (1 + c₂ + R * ‖θStar‖) := by
    rw [hc₂_eq, hθStar_norm]
    norm_num [η, R]
  have hγ_eq : γ = 1 / 112 := by
    dsimp only [γ]
    rw [hc₂_eq, hθStar_norm]
    norm_num [η, R, B]
  have hγ_pos : 0 < γ := by norm_num [hγ_eq]
  have hrhs_eq : rhs = 4032 / 70000 := by
    have hdiff : ‖θ₁ - θStar‖ ^ 2 = 9 := by
      simp [θ₁, hθStar_norm]
      norm_num
    dsimp only [rhs]
    rw [hc₂_eq, hθStar_norm, hdiff]
    norm_num [R, B, η, n]
  have hrhs_lt : rhs < 1 / 15 := by
    rw [hrhs_eq]
    norm_num
  have hlower : (1 : ℝ) / 15 ≤ ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P := by
    have hθ_eq : θ = streamIter (multiClassProjectedActiveStep hk B γ)
        (multiClassSamplingProb hk μ) θ₁ xAtom yAtom :=
      stream_mc_proj_eq hk B γ θ₁ xAtom yAtom μ
    have hstep_meas : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ =>
        multiClassProjectedActiveStep hk B γ q.1 q.2.1 q.2.2.1 q.2.2.2) :=
      measurable_multiClassProjectedActiveStep hk B γ
    have hprob_meas : Measurable (fun q : MultiClassWeight k E × E =>
        multiClassSamplingProb hk μ q.1 q.2) :=
      measurable_multiClassSamplingProb_prod hk (by norm_num [μ])
    have hx_meas : ∀ t, Measurable (streamSampleX xAtom t) := measurable_streamSampleX xAtom
    have hy_meas : ∀ t, Measurable (streamSampleY yAtom t) := measurable_streamSampleY yAtom
    have hz_meas : ∀ t, Measurable (z t) :=
      measurable_streamZ (multiClassProjectedActiveStep hk B γ) hstep_meas
        (multiClassSamplingProb hk μ) hprob_meas θ₁ xAtom yAtom
    have hθ_meas : ∀ t, Measurable (θ t) :=
      measurable_multiClassProjectedActiveIterate hk B γ θ₁
        (streamSampleX xAtom) (streamSampleY yAtom) z hx_meas hy_meas hz_meas
    have hθBar_meas : Measurable θBar := measurable_averagedIterate θ 70000 hθ_meas
    have hInd : θBar ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)) := by
      dsimp only [θBar]
      rw [hθ_eq]
      exact indepFun_averagedIterate_streamIter_test pAtom
        (multiClassProjectedActiveStep hk B γ) hstep_meas
        (multiClassSamplingProb hk μ) hprob_meas θ₁ xAtom yAtom 70000
    have hθ_norm : ∀ t ω, ‖θ t ω‖ ≤ B :=
      norm_multiClassProjectedActiveIterate_le hk γ hθ₁_B _ _ z
    have hθBar_norm : ∀ ω, ‖θBar ω‖ ≤ B :=
      norm_averagedIterate_multiClass_le (by norm_num [B]) θ hθ_norm 70000
    have hF_int :
        Integrable (fun ω => multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω)) P :=
      integrable_multiClassHingeLoss_comp P hk (measurable_streamTestX xAtom)
        (measurable_streamTestY yAtom) hθBar_meas hθBar_norm hR_ae
    have hFu_int : ∀ u ∈ (Set.univ : Set (MultiClassWeight k E)),
        Integrable (fun ω => multiClassHingeLoss hk (xTest ω) (yTest ω) u) P := fun u _ =>
      integrable_multiClassHingeLoss_comp P hk (measurable_streamTestX xAtom)
        (measurable_streamTestY yAtom) measurable_const
        (fun _ => le_max_left ‖u‖ B) mc_e20_delta_norm_le_two
    have hF_meas : Measurable (fun q : MultiClassWeight k E × E × Fin k =>
        multiClassHingeLoss hk q.2.1 q.2.2 q.1) :=
      (measurable_multiClassHingeLoss hk).comp
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
    have hc : ∀ u ∈ (Set.univ : Set (MultiClassWeight k E)),
        (1 : ℝ) / 15 ≤ ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) u ∂P := by
      intro u _
      have hfn : (fun ω : StreamSpace 2 => multiClassHingeLoss hk (xTest ω) (yTest ω) u) =
          fun ω => multiClassHingeLoss hk (xAtom (ω none).1) (yAtom (ω none).1) u := by
        ext ω
        simp [xTest, yTest]
      dsimp only [P]
      rw [hfn, streamMeasure_integral_test pAtom
          (fun i => multiClassHingeLoss hk (xAtom i) (yAtom i) u),
        Fin.sum_univ_two, pmf_mk_fin_toReal, pmf_mk_fin_toReal]
      simp only [q, xAtom, yAtom, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1_le : ⟪u 1, e20⟫_ℝ ≤ ⟪u (multiClassCompetitor hk u e20 0), e20⟫_ℝ :=
        le_inner_multiClassCompetitor hk u e20 (by decide : (1 : Fin 3) ≠ 0)
      have h0_le : ⟪u 0, e20⟫_ℝ ≤ ⟪u (multiClassCompetitor hk u e20 1), e20⟫_ℝ :=
        le_inner_multiClassCompetitor hk u e20 (by decide : (0 : Fin 3) ≠ 1)
      have hl0_ge : 1 - (⟪u 0, e20⟫_ℝ - ⟪u 1, e20⟫_ℝ) ≤ multiClassHingeLoss hk e20 0 u := by
        rw [multiClassHingeLoss_def, inner_multiClassDelta]
        exact le_trans (by linarith) (le_max_right 0 _)
      have hl1_ge : 1 + (⟪u 0, e20⟫_ℝ - ⟪u 1, e20⟫_ℝ) ≤ multiClassHingeLoss hk e20 1 u := by
        rw [multiClassHingeLoss_def, inner_multiClassDelta]
        exact le_trans (by linarith) (le_max_right 0 _)
      have hnn0 : 0 ≤ multiClassHingeLoss hk e20 0 u := multiClassHingeLoss_nonneg hk e20 0 u
      have hnn1 : 0 ≤ multiClassHingeLoss hk e20 1 u := multiClassHingeLoss_nonneg hk e20 1 u
      linarith
    exact le_integral_of_indep P θBar (fun ω => (xTest ω, yTest ω)) hθBar_meas
      ((measurable_streamTestX xAtom).prodMk (measurable_streamTestY yAtom)) hInd
      Set.univ MeasurableSet.univ (ae_of_all P fun _ => Set.mem_univ _)
      (fun u q => multiClassHingeLoss hk q.1 q.2 u) hF_meas hF_int hFu_int hc
  exact ⟨hR_ae, hθStar_B, hθ₁_B, hNoise, hη_lt, hγ_pos, hrhs_eq, hrhs_lt, hlower,
    lt_of_lt_of_le hrhs_lt hlower⟩

end Sec33MultiClassErrata

end Papers.arxiv_2110_15784
