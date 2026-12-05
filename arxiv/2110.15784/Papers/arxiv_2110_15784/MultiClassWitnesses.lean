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

/-!
# Multi-Class Active-Learning Joint Witnesses

This module constructs non-degenerate `d = 2`, `k = 3` `Measure.infinitePi` joint non-vacuity
witnesses for both linearly separable (`Theorem 2` under Appendix and half-step learning rates,
mistake bounds, `#_n`) and inseparable/noisy (`Theorem 4` small-noise and large-noise regimes,
mistake bounds, `#_n`) multi-class uncertainty-sampling theorems of Raj and Bach (2021),
*Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`).

## Main declarations

- `Papers.arxiv_2110_15784.multiClass_separable_joint_witness`:
  non-degenerate `d = 2`, `k = 3` joint witness instantiating all multi-class separable
  theorems and `#_n`.
- `Papers.arxiv_2110_15784.multiClass_noisy_joint_witness`:
  non-degenerate `d = 2`, `k = 3` joint witness instantiating all multi-class noisy theorems
  (both small-noise and large-noise regimes) and `#_n`.
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section MultiClassJointWitnesses

/-- Non-degenerate `d = 2`, `k = 3` joint witness instantiating
`multiClass_separable_convergence`, `multiClass_separable_convergence_half_step`,
`multiClass_separable_mistake_bound`, `multiClass_separable_competitor_mistake_bound`, and
`sum_integral_z_eq_integral_multiClassExpectedQueryCount`. -/
theorem multiClass_separable_joint_witness (n : ℕ) (hn : 0 < n) :
    let E := EuclideanSpace ℝ (Fin 2)
    let k : ℕ := 3
    have hk : 2 ≤ k := by decide
    let xAtom : Fin 3 → E := ![e20, e21, -e20]
    let yAtom : Fin 3 → Fin 3 := ![0, 1, 2]
    let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let pAtom := pmf_mk_fin q (fun i => by fin_cases i <;> norm_num [q])
      (by simp [q, Fin.sum_univ_three]; norm_num)
    let P := streamMeasure pAtom
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let B : ℝ := 4
    let R : ℝ := 2
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let γ : ℝ := c₂ / (R ^ 2 * (1 + B * R))
    let γHalf : ℝ := c₂ / (2 * R ^ 2 * (1 + B * R))
    let θ₁ : MultiClassWeight k E := WithLp.toLp 2 ![e20, 0, 0]
    let θStar : MultiClassWeight k E :=
      WithLp.toLp 2 ![(2 : ℝ) • e20, (2 : ℝ) • e21, (-2 : ℝ) • e20]
    let x := streamSampleX xAtom
    let y := streamSampleY yAtom
    let z := streamZ (multiClassProjectedActiveStep hk B γ)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom
    let θ := multiClassProjectedActiveIterate hk B γ θ₁ x y z
    let θBar := averagedIterate θ n
    let zHalf := streamZ (multiClassProjectedActiveStep hk B γHalf)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom
    let θHalf := multiClassProjectedActiveIterate hk B γHalf θ₁ x y zHalf
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    (0 < R ∧ θ₁ ≠ 0 ∧ θ₁ ≠ θStar ∧
      multiClassSamplingProb hk μ θ₁ (xAtom 0) = 1 / 2) ∧
    (∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (θBar ω) ∂P ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n)) ∧
    (∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (averagedIterate θHalf n ω) ∂P ≤
      (4 / 3) * ((R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n))) ∧
    (P.real {ω | ⟪θBar ω (yTest ω), xTest ω⟫_ℝ -
        ⟪θBar ω (multiClassTopClass (θBar ω) (xTest ω)), xTest ω⟫_ℝ < 0} ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n)) ∧
    (P.real {ω | ⟪θBar ω, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk (θBar ω) (xTest ω) (yTest ω))⟫_ℝ ≤ 0} ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n)) ∧
    (∫ ω, (∑ t ∈ Finset.range n, z t ω) ∂P =
      ∫ ω, multiClassExpectedQueryCount hk μ θ x n ω ∂P) := by
  intro E k hk xAtom yAtom q pAtom P μ ρStar B R c₂ γ γHalf θ₁ θStar x y z θ θBar
    zHalf θHalf xTest yTest
  have hμ : 0 < μ := by norm_num [μ]
  have hρ : 1 < ρStar := by norm_num [ρStar]
  have hθ₁ : ‖θ₁‖ ≤ B := by
    have hsq : ‖θ₁‖ ^ 2 ≤ B ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [E, θ₁, B]
    exact (sq_le_sq₀ (norm_nonneg θ₁) (by norm_num [B])).mp hsq
  have hθStar : ‖θStar‖ ≤ B := by
    have hsq : ‖θStar‖ ^ 2 ≤ B ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [E, θStar, B, norm_smul]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg θStar) (by norm_num [B])).mp hsq
  have hx : ∀ t, Measurable (x t) := measurable_streamSampleX xAtom
  have hy : ∀ t, Measurable (y t) := measurable_streamSampleY yAtom
  have hxTest : Measurable xTest := measurable_streamTestX xAtom
  have hyTest : Measurable yTest := measurable_streamTestY yAtom
  have hprob_meas : Measurable (fun p : MultiClassWeight k E × E =>
      multiClassSamplingProb hk μ p.1 p.2) :=
    measurable_multiClassSamplingProb_prod hk hμ.le
  have hstep_meas : Measurable (fun p : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassProjectedActiveStep hk B γ p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_multiClassProjectedActiveStep hk B γ
  have hstepH_meas : Measurable (fun p : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassProjectedActiveStep hk B γHalf p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_multiClassProjectedActiveStep hk B γHalf
  have hz : ∀ t, Measurable (z t) :=
    measurable_streamZ (multiClassProjectedActiveStep hk B γ) hstep_meas
      (multiClassSamplingProb hk μ) hprob_meas θ₁ xAtom yAtom
  have hzHalf : ∀ t, Measurable (zHalf t) :=
    measurable_streamZ (multiClassProjectedActiveStep hk B γHalf) hstepH_meas
      (multiClassSamplingProb hk μ) hprob_meas θ₁ xAtom yAtom
  have hR : ∀ᵐ ω ∂P, ∀ i j : Fin k, i ≠ j → ‖multiClassDelta (xTest ω) i j‖ ≤ R :=
    ae_of_all P fun ω i j hij => by
      have hsq : ‖multiClassDelta (xTest ω) i j‖ ^ 2 = 2 * ‖xTest ω‖ ^ 2 := by
        rw [norm_multiClassDelta_sq]
        simp [hij]
      have hxnorm : ‖xTest ω‖ = 1 := by
        simp only [xTest, streamTestX_apply]
        generalize (ω none).1 = idx
        fin_cases idx <;> simp [E, xAtom]
      rw [hxnorm] at hsq
      have hle : ‖multiClassDelta (xTest ω) i j‖ ^ 2 ≤ R ^ 2 := by
        rw [hsq]
        norm_num [R]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num [R])).mp hle
  have hSep : ∀ᵐ ω ∂P, ρStar ≤ ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
      (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ := ae_of_all P fun ω => by
    have hne : multiClassCompetitor hk θStar (xTest ω) (yTest ω) ≠ yTest ω :=
      multiClassCompetitor_ne hk θStar (xTest ω) (yTest ω)
    rw [inner_multiClassDelta]
    simp only [xTest, yTest, streamTestX_apply, streamTestY_apply] at hne ⊢
    generalize (ω none).1 = idx at hne ⊢
    fin_cases idx
    · dsimp [xAtom, yAtom] at hne ⊢
      generalize multiClassCompetitor hk θStar e20 0 = c at hne ⊢
      fin_cases c
      · exact absurd rfl hne
      · simp [E, θStar, ρStar, inner_smul_left]
      · simp [E, θStar, ρStar, inner_smul_left]
    · dsimp [xAtom, yAtom] at hne ⊢
      generalize multiClassCompetitor hk θStar e21 1 = c at hne ⊢
      fin_cases c
      · simp [E, θStar, ρStar, inner_smul_left]
      · exact absurd rfl hne
      · simp [E, θStar, ρStar, inner_smul_left]
    · dsimp [xAtom, yAtom] at hne ⊢
      generalize multiClassCompetitor hk θStar (-e20) 2 = c at hne ⊢
      fin_cases c
      · simp [E, θStar, ρStar, inner_smul_left, inner_neg_right]
      · simp [E, θStar, ρStar, inner_smul_left, inner_neg_right]
      · exact absurd rfl hne
  have hθ_eq : θ = streamIter (multiClassProjectedActiveStep hk B γ)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom :=
    stream_mc_proj_eq hk B γ θ₁ xAtom yAtom μ
  have hθH_eq : θHalf = streamIter (multiClassProjectedActiveStep hk B γHalf)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom :=
    stream_mc_proj_eq hk B γHalf θ₁ xAtom yAtom μ
  have hz_cond : ∀ t,
      P[z t | MeasurableSpace.comap (fun ω => (x t ω, y t ω, θ t ω)) inferInstance] =ᵐ[P]
        fun ω => multiClassSamplingProb hk μ (θ t ω) (x t ω) := by
    intro t
    have h := condExp_streamZ_multiClass hk pAtom _ hstep_meas hμ.le θ₁ xAtom yAtom t
    rwa [← hθ_eq] at h
  have hInd_step : ∀ t, θ t ⟂ᵢ[P] fun ω => (x t ω, y t ω) := by
    intro t
    have h := indepFun_streamIter_step pAtom _ hstep_meas _ hprob_meas θ₁ xAtom yAtom t
    rwa [← hθ_eq] at h
  have hInd_test : ∀ t, θ t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω) := by
    intro t
    have h := indepFun_streamIter_test pAtom _ hstep_meas _ hprob_meas θ₁ xAtom yAtom t
    rwa [← hθ_eq] at h
  have hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P :=
    identDistrib_streamSample pAtom xAtom yAtom
  have hconv := multiClass_separable_convergence P hk hμ hρ θ₁ θStar hθ₁ hθStar
    x y z xTest yTest hx hy hz hxTest hyTest hR hSep n hn
    (fun t => ae_of_all P fun ω => streamZ_bin _ _ _ _ _ t ω)
    hz_cond hInd_step hInd_test hIdent
  have hhalf := multiClass_separable_convergence_half_step P hk hμ hρ θ₁ θStar hθ₁ hθStar
    x y zHalf xTest yTest hx hy hzHalf hxTest hyTest hR hSep n hn
    (fun t => ae_of_all P fun ω => streamZ_bin _ _ _ _ _ t ω)
    (fun t => by
      have h := condExp_streamZ_multiClass hk pAtom _ hstepH_meas hμ.le θ₁ xAtom yAtom t
      rwa [← hθH_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_step pAtom _ hstepH_meas _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθH_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_test pAtom _ hstepH_meas _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθH_eq] at h)
    hIdent
  have hmistake := multiClass_separable_mistake_bound P hk hμ hρ θ₁ θStar hθ₁ hθStar
    x y z xTest yTest hx hy hz hxTest hyTest hR hSep n hn
    (fun t => ae_of_all P fun ω => streamZ_bin _ _ _ _ _ t ω)
    hz_cond hInd_step hInd_test hIdent
  have hcompMistake := multiClass_separable_competitor_mistake_bound P hk hμ hρ θ₁ θStar
    hθ₁ hθStar x y z xTest yTest hx hy hz hxTest hyTest hR hSep n hn
    (fun t => ae_of_all P fun ω => streamZ_bin _ _ _ _ _ t ω)
    hz_cond hInd_step hInd_test hIdent
  have hθ_meas : ∀ t, Measurable (θ t) :=
    measurable_multiClassProjectedActiveIterate hk B γ θ₁ x y z hx hy hz
  have hquery := sum_integral_z_eq_integral_multiClassExpectedQueryCount P hk hμ.le θ x y z
    hθ_meas hx hy hz (fun t => ae_of_all P fun ω => streamZ_bin _ _ _ _ _ t ω) n
    (fun t _ => hz_cond t)
  refine ⟨⟨by norm_num [R], ?_, ?_, ?_⟩, hconv, hhalf, hmistake, hcompMistake, hquery⟩
  · intro h0
    have hval := congr_arg (fun v : MultiClassWeight k E => (v 0) 0) h0
    simp [E, θ₁] at hval
  · intro heq
    have hval := congr_arg (fun v : MultiClassWeight k E => (v 0) 0) heq
    simp [E, θ₁, θStar] at hval
  · have htop : multiClassTopClass θ₁ (xAtom 0) = 0 := by
      have hmax := le_inner_multiClassTopClass θ₁ (xAtom 0) 0
      generalize ht : multiClassTopClass θ₁ (xAtom 0) = t at hmax ⊢
      fin_cases t
      · rfl
      · simp [E, θ₁, xAtom] at hmax; linarith
      · simp [E, θ₁, xAtom] at hmax; linarith
    have hne : multiClassSecondClass hk θ₁ (xAtom 0) ≠ 0 := by
      have hne0 := multiClassSecondClass_ne hk θ₁ (xAtom 0)
      rwa [htop] at hne0
    rw [multiClassSamplingProb_def, htop]
    generalize hs : multiClassSecondClass hk θ₁ (xAtom 0) = s at hne ⊢
    fin_cases s
    · simp at hne
    · simp [E, θ₁, xAtom, μ]; norm_num
    · simp [E, θ₁, xAtom, μ]; norm_num

/-- Non-degenerate `d = 2`, `k = 3` joint witness instantiating `multiClass_noisy_one_step_bound`,
`multiClass_noisy_convergence_all_eta`, `multiClass_noisy_convergence_small_eta_step`,
`multiClass_noisy_convergence_large_eta`, `multiClass_noisy_mistake_bound`,
`multiClass_noisy_competitor_mistake_bound`, and
`sum_integral_z_eq_integral_multiClassExpectedQueryCount` across both small-noise (`η = 1 / 30`)
and large-noise (`η = 1 / 2`) regimes. -/
theorem multiClass_noisy_joint_witness (n : ℕ) (hn : 0 < n) :
    let E := EuclideanSpace ℝ (Fin 2)
    let k : ℕ := 3
    have hk : 2 ≤ k := by decide
    let xAtom : Fin 4 → E := ![e20, e21, -e20, e20]
    let yAtom : Fin 4 → Fin 3 := ![0, 1, 2, 1]
    let θ₁ : MultiClassWeight k E := WithLp.toLp 2 ![e20, 0, 0]
    let θStar : MultiClassWeight k E :=
      WithLp.toLp 2 ![(3 : ℝ) • e20, (3 : ℝ) • e21, (-3 : ℝ) • e20]
    let B : ℝ := 6
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 2
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let ηSmall : ℝ := 1 / 30
    let qSmall : Fin 4 → ℝ :=
      ![(1 - ηSmall) / 3, (1 - ηSmall) / 3, (1 - ηSmall) / 3, ηSmall]
    let pSmall := pmf_mk_fin qSmall (fun i => by fin_cases i <;> norm_num [qSmall, ηSmall])
      (by simp [qSmall, Fin.sum_univ_four, ηSmall]; norm_num)
    let PSmall := streamMeasure pSmall
    let γSmall : ℝ :=
      ((1 - ηSmall) * c₂ - ηSmall * (1 + R * ‖θStar‖)) / (R ^ 2 * (1 + B * R))
    let zSmall := streamZ (multiClassProjectedActiveStep hk B γSmall)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom
    let θSmall := multiClassProjectedActiveIterate hk B γSmall θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) zSmall
    let ηLarge : ℝ := 1 / 2
    let qLarge : Fin 4 → ℝ :=
      ![(1 - ηLarge) / 3, (1 - ηLarge) / 3, (1 - ηLarge) / 3, ηLarge]
    let pLarge := pmf_mk_fin qLarge (fun i => by fin_cases i <;> norm_num [qLarge, ηLarge])
      (by simp [qLarge, Fin.sum_univ_four, ηLarge]; norm_num)
    let PLarge := streamMeasure pLarge
    let γLarge : ℝ := (1 - ηLarge) * c₂ / (R ^ 2 * (1 + B * R))
    let zLarge := streamZ (multiClassProjectedActiveStep hk B γLarge)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom
    let θLarge := multiClassProjectedActiveIterate hk B γLarge θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) zLarge
    let γAll : ℝ := c₂ / (R ^ 2 * (1 + B * R))
    let zAll := streamZ (multiClassProjectedActiveStep hk B γAll)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom
    let θAll := multiClassProjectedActiveIterate hk B γAll θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) zAll
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    (ηSmall < c₂ / (1 + c₂ + R * ‖θStar‖) ∧
      c₂ / (1 + c₂ + R * ‖θStar‖) ≤ ηLarge ∧ ηLarge < 1) ∧
    (∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (averagedIterate θSmall n ω) ∂PSmall ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
        (((1 - ηSmall) * c₂ - ηSmall * (1 + R * ‖θStar‖)) ^ 2 * n) +
      (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / c₂) * ηSmall) ∧
    (∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) (averagedIterate θLarge n ω) ∂PLarge ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) /
        ((1 - ηLarge) ^ 2 * c₂ ^ 2 * n) +
      (2 * (1 + R * ‖θStar‖) * (1 + B * R) / ((1 - ηLarge) * c₂)) * ηLarge) ∧
    (PSmall.real {ω | ⟪averagedIterate θAll n ω (yTest ω), xTest ω⟫_ℝ -
        ⟪averagedIterate θAll n ω
          (multiClassTopClass (averagedIterate θAll n ω) (xTest ω)), xTest ω⟫_ℝ < 0} ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) +
      (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / c₂) * ηSmall) ∧
    (PSmall.real {ω | ⟪averagedIterate θAll n ω, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk (averagedIterate θAll n ω) (xTest ω) (yTest ω))⟫_ℝ ≤ 0} ≤
      (R ^ 2 * (1 + B * R) * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) +
      (2 * (c₂ + (1 + R * ‖θStar‖)) * (1 + B * R) / c₂) * ηSmall) ∧
    (∫ ω, (∑ t ∈ Finset.range n, zSmall t ω) ∂PSmall =
      ∫ ω, multiClassExpectedQueryCount hk μ θSmall (streamSampleX xAtom) n ω ∂PSmall) := by
  intro E k hk xAtom yAtom θ₁ θStar B μ ρStar R c₂
    ηSmall qSmall pSmall PSmall γSmall zSmall θSmall
    ηLarge qLarge pLarge PLarge γLarge zLarge θLarge
    γAll zAll θAll xTest yTest
  have hμ : 0 < μ := by norm_num [μ]
  have hρ : 1 < ρStar := by norm_num [ρStar]
  have hθ₁ : ‖θ₁‖ ≤ B := by
    have hsq : ‖θ₁‖ ^ 2 ≤ B ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [E, θ₁, B]
    exact (sq_le_sq₀ (norm_nonneg θ₁) (by norm_num [B])).mp hsq
  have hθStar : ‖θStar‖ ≤ B := by
    have hsq : ‖θStar‖ ^ 2 ≤ B ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [E, θStar, B, norm_smul]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg θStar) (by norm_num [B])).mp hsq
  have hθStar_norm_le : ‖θStar‖ ≤ 6 := hθStar
  have hc₂_eq : c₂ = 1 / 2 := by norm_num [c₂, μ, ρStar]
  have hηSmall_lt : ηSmall < c₂ / (1 + c₂ + R * ‖θStar‖) := by
    have hden : 1 + c₂ + R * ‖θStar‖ ≤ 13.5 := by
      rw [hc₂_eq]
      dsimp only [R]
      linarith
    have hden_pos : 0 < 1 + c₂ + R * ‖θStar‖ := by positivity
    have hlow : (1 : ℝ) / 27 ≤ c₂ / (1 + c₂ + R * ‖θStar‖) := by
      rw [hc₂_eq] at hden_pos ⊢
      rw [le_div_iff₀ hden_pos]
      linarith
    exact lt_of_lt_of_le (by norm_num [ηSmall]) hlow
  have hηLarge_ge : c₂ / (1 + c₂ + R * ‖θStar‖) ≤ ηLarge := by
    have hden_ge : (3 : ℝ) / 2 ≤ 1 + c₂ + R * ‖θStar‖ := by
      rw [hc₂_eq]
      have hnn := mul_nonneg (by norm_num [R] : (0 : ℝ) ≤ R) (norm_nonneg θStar)
      linarith
    have hup : c₂ / (1 + c₂ + R * ‖θStar‖) ≤ 1 / 3 := by
      rw [hc₂_eq, div_le_iff₀ (by linarith)]
      linarith
    exact le_trans hup (by norm_num [ηLarge])
  have hηLarge_lt : ηLarge < 1 := by norm_num [ηLarge]
  have hx : ∀ t, Measurable (streamSampleX xAtom t) := measurable_streamSampleX xAtom
  have hy : ∀ t, Measurable (streamSampleY yAtom t) := measurable_streamSampleY yAtom
  have hxTest : Measurable xTest := measurable_streamTestX xAtom
  have hyTest : Measurable yTest := measurable_streamTestY yAtom
  have hprob_meas : Measurable (fun p : MultiClassWeight k E × E =>
      multiClassSamplingProb hk μ p.1 p.2) :=
    measurable_multiClassSamplingProb_prod hk hμ.le
  have hR_fn : ∀ i : Fin 4, ∀ a b : Fin k, a ≠ b → ‖multiClassDelta (xAtom i) a b‖ ≤ R := by
    intro i a b hab
    have hsq : ‖multiClassDelta (xAtom i) a b‖ ^ 2 = 2 * ‖xAtom i‖ ^ 2 := by
      rw [norm_multiClassDelta_sq]
      simp [hab]
    have hxn : ‖xAtom i‖ = 1 := by fin_cases i <;> simp [E, xAtom]
    rw [hxn] at hsq
    have hle : ‖multiClassDelta (xAtom i) a b‖ ^ 2 ≤ R ^ 2 := by
      rw [hsq]
      norm_num [R]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num [R])).mp hle
  have hRs : ∀ᵐ ω ∂PSmall, ∀ a b : Fin k, a ≠ b → ‖multiClassDelta (xTest ω) a b‖ ≤ R :=
    ae_of_all PSmall fun ω => by simpa [xTest, streamTestX_apply] using hR_fn (ω none).1
  have hRl : ∀ᵐ ω ∂PLarge, ∀ a b : Fin k, a ≠ b → ‖multiClassDelta (xTest ω) a b‖ ≤ R :=
    ae_of_all PLarge fun ω => by simpa [xTest, streamTestX_apply] using hR_fn (ω none).1
  have hMarginAtom : ∀ i : Fin 4,
      (⟪θStar, multiClassDelta (xAtom i) (yAtom i)
        (multiClassCompetitor hk θStar (xAtom i) (yAtom i))⟫_ℝ ≤ ρStar) ↔ i = 3 := by
    intro i
    have hne : multiClassCompetitor hk θStar (xAtom i) (yAtom i) ≠ yAtom i :=
      multiClassCompetitor_ne hk θStar (xAtom i) (yAtom i)
    rw [inner_multiClassDelta]
    fin_cases i
    · dsimp [xAtom, yAtom] at hne ⊢
      generalize multiClassCompetitor hk θStar e20 0 = c at hne ⊢
      fin_cases c
      · simp at hne
      · simp [E, θStar, ρStar, inner_smul_left]; norm_num
      · simp [E, θStar, ρStar, inner_smul_left]; norm_num
    · dsimp [xAtom, yAtom] at hne ⊢
      generalize multiClassCompetitor hk θStar e21 1 = c at hne ⊢
      fin_cases c
      · simp [E, θStar, ρStar, inner_smul_left]; norm_num
      · simp at hne
      · simp [E, θStar, ρStar, inner_smul_left]; norm_num
    · dsimp [xAtom, yAtom] at hne ⊢
      generalize multiClassCompetitor hk θStar (-e20) 2 = c at hne ⊢
      fin_cases c
      · simp [E, θStar, ρStar, inner_smul_left, inner_neg_right]; norm_num
      · simp [E, θStar, ρStar, inner_smul_left, inner_neg_right]; norm_num
      · exact absurd (by decide) hne
    · have hy3 : yAtom 3 = 1 := rfl
      have hx3 : xAtom 3 = e20 := rfl
      change (⟪θStar (yAtom 3), xAtom 3⟫_ℝ -
          ⟪θStar (multiClassCompetitor hk θStar (xAtom 3) (yAtom 3)), xAtom 3⟫_ℝ ≤ ρStar) ↔
        (3 : Fin 4) = 3
      rw [hy3, hx3]
      have hcomp0 : multiClassCompetitor hk θStar e20 1 = 0 := by
        rw [multiClassCompetitor_def, argmaxFin_eq_iff]
        refine ⟨Finset.mem_erase_of_ne_of_mem (by decide) (Finset.mem_univ _),
          Finset.sup'_le _ _ fun z hz => ?_, fun z _ hlt => absurd hlt (Fin.not_lt_zero z)⟩
        have hzne : z ≠ 1 := Finset.ne_of_mem_erase hz
        fin_cases z
        · exact le_rfl
        · simp at hzne
        · simp [E, θStar, inner_smul_left]
      rw [hcomp0]
      simp [E, θStar, inner_smul_left, ρStar]
      norm_num
  have hnot0 : (0 : Fin 4) ∉ {j : Fin 4 | j = 3} := by decide
  have hnot1 : (1 : Fin 4) ∉ {j : Fin 4 | j = 3} := by decide
  have hnot2 : (2 : Fin 4) ∉ {j : Fin 4 | j = 3} := by decide
  have hmem3 : (3 : Fin 4) ∈ {j : Fin 4 | j = 3} := rfl
  have hNoise_s : PSmall.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ ηSmall := by
    have hset : {ω : StreamSpace 4 |
        ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
          (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} =
        {ω | ⟪θStar, multiClassDelta (xAtom (ω none).1) (yAtom (ω none).1)
          (multiClassCompetitor hk θStar (xAtom (ω none).1) (yAtom (ω none).1))⟫_ℝ ≤
          ρStar} := by
      ext ω
      simp [xTest, yTest]
    dsimp only [PSmall]
    rw [hset, streamMeasure_real_test pSmall (fun i =>
      ⟪θStar, multiClassDelta (xAtom i) (yAtom i)
        (multiClassCompetitor hk θStar (xAtom i) (yAtom i))⟫_ℝ ≤ ρStar)]
    simp_rw [hMarginAtom]
    rw [Fin.sum_univ_four, Set.indicator_of_notMem hnot0, Set.indicator_of_notMem hnot1,
      Set.indicator_of_notMem hnot2, Set.indicator_of_mem hmem3, pmf_mk_fin_toReal]
    norm_num [qSmall, ηSmall]
  have hNoise_l : PLarge.real {ω |
      ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
        (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} ≤ ηLarge := by
    have hset : {ω : StreamSpace 4 |
        ⟪θStar, multiClassDelta (xTest ω) (yTest ω)
          (multiClassCompetitor hk θStar (xTest ω) (yTest ω))⟫_ℝ ≤ ρStar} =
        {ω | ⟪θStar, multiClassDelta (xAtom (ω none).1) (yAtom (ω none).1)
          (multiClassCompetitor hk θStar (xAtom (ω none).1) (yAtom (ω none).1))⟫_ℝ ≤
          ρStar} := by
      ext ω
      simp [xTest, yTest]
    dsimp only [PLarge]
    rw [hset, streamMeasure_real_test pLarge (fun i =>
      ⟪θStar, multiClassDelta (xAtom i) (yAtom i)
        (multiClassCompetitor hk θStar (xAtom i) (yAtom i))⟫_ℝ ≤ ρStar)]
    simp_rw [hMarginAtom]
    rw [Fin.sum_univ_four, Set.indicator_of_notMem hnot0, Set.indicator_of_notMem hnot1,
      Set.indicator_of_notMem hnot2, Set.indicator_of_mem hmem3, pmf_mk_fin_toReal]
    norm_num [qLarge, ηLarge]
  have hstep_s : Measurable (fun p : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassProjectedActiveStep hk B γSmall p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_multiClassProjectedActiveStep hk B γSmall
  have hstep_l : Measurable (fun p : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassProjectedActiveStep hk B γLarge p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_multiClassProjectedActiveStep hk B γLarge
  have hstep_a : Measurable (fun p : MultiClassWeight k E × E × Fin k × ℝ =>
      multiClassProjectedActiveStep hk B γAll p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_multiClassProjectedActiveStep hk B γAll
  have hθs_eq : θSmall = streamIter (multiClassProjectedActiveStep hk B γSmall)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom :=
    stream_mc_proj_eq hk B γSmall θ₁ xAtom yAtom μ
  have hθl_eq : θLarge = streamIter (multiClassProjectedActiveStep hk B γLarge)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom :=
    stream_mc_proj_eq hk B γLarge θ₁ xAtom yAtom μ
  have hθa_eq : θAll = streamIter (multiClassProjectedActiveStep hk B γAll)
      (multiClassSamplingProb hk μ) θ₁ xAtom yAtom :=
    stream_mc_proj_eq hk B γAll θ₁ xAtom yAtom μ
  have hIdent_s := identDistrib_streamSample pSmall xAtom yAtom
  have hIdent_l := identDistrib_streamSample pLarge xAtom yAtom
  have hz_cond_s : ∀ t, PSmall[zSmall t | MeasurableSpace.comap
      (fun ω => (streamSampleX xAtom t ω, streamSampleY yAtom t ω, θSmall t ω))
      inferInstance] =ᵐ[PSmall]
      fun ω => multiClassSamplingProb hk μ (θSmall t ω) (streamSampleX xAtom t ω) := by
    intro t
    have h := condExp_streamZ_multiClass hk pSmall _ hstep_s hμ.le θ₁ xAtom yAtom t
    rwa [← hθs_eq] at h
  have hsmall := multiClass_noisy_convergence_small_eta_step PSmall hk hμ hρ
    θ₁ θStar hθ₁ hθStar hηSmall_lt (streamSampleX xAtom) (streamSampleY yAtom) zSmall xTest yTest
    hx hy
    (measurable_streamZ _ hstep_s _ hprob_meas θ₁ xAtom yAtom)
    hxTest hyTest hRs hNoise_s n hn
    (fun t => ae_of_all PSmall fun ω => streamZ_bin _ _ _ _ _ t ω)
    hz_cond_s
    (fun t => by
      have h := indepFun_streamIter_step pSmall _ hstep_s _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθs_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_test pSmall _ hstep_s _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθs_eq] at h)
    hIdent_s
  have hlarge := multiClass_noisy_convergence_large_eta PLarge hk hμ hρ
    θ₁ θStar hθ₁ hθStar hηLarge_ge hηLarge_lt (streamSampleX xAtom) (streamSampleY yAtom) zLarge
    xTest yTest hx hy
    (measurable_streamZ _ hstep_l _ hprob_meas θ₁ xAtom yAtom)
    hxTest hyTest hRl hNoise_l n hn
    (fun t => ae_of_all PLarge fun ω => streamZ_bin _ _ _ _ _ t ω)
    (fun t => by
      have h := condExp_streamZ_multiClass hk pLarge _ hstep_l hμ.le θ₁ xAtom yAtom t
      rwa [← hθl_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_step pLarge _ hstep_l _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθl_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_test pLarge _ hstep_l _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθl_eq] at h)
    hIdent_l
  have hmistake := multiClass_noisy_mistake_bound PSmall hk hμ hρ
    θ₁ θStar hθ₁ hθStar (streamSampleX xAtom) (streamSampleY yAtom) zAll xTest yTest
    hx hy
    (measurable_streamZ _ hstep_a _ hprob_meas θ₁ xAtom yAtom)
    hxTest hyTest hRs hNoise_s n hn
    (fun t => ae_of_all PSmall fun ω => streamZ_bin _ _ _ _ _ t ω)
    (fun t => by
      have h := condExp_streamZ_multiClass hk pSmall _ hstep_a hμ.le θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_step pSmall _ hstep_a _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_test pSmall _ hstep_a _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    hIdent_s
  have hcompMistake := multiClass_noisy_competitor_mistake_bound PSmall hk hμ hρ
    θ₁ θStar hθ₁ hθStar (streamSampleX xAtom) (streamSampleY yAtom) zAll
    xTest yTest hx hy
    (measurable_streamZ _ hstep_a _ hprob_meas θ₁ xAtom yAtom)
    hxTest hyTest hRs hNoise_s n hn
    (fun t => ae_of_all PSmall fun ω => streamZ_bin _ _ _ _ _ t ω)
    (fun t => by
      have h := condExp_streamZ_multiClass hk pSmall _ hstep_a hμ.le θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_step pSmall _ hstep_a _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_test pSmall _ hstep_a _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    hIdent_s
  have hθs_meas : ∀ t, Measurable (θSmall t) :=
    measurable_multiClassProjectedActiveIterate hk B γSmall θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) zSmall hx hy
      (measurable_streamZ _ hstep_s _ hprob_meas θ₁ xAtom yAtom)
  have hquery := sum_integral_z_eq_integral_multiClassExpectedQueryCount PSmall hk hμ.le θSmall
    (streamSampleX xAtom) (streamSampleY yAtom) zSmall hθs_meas hx hy
    (measurable_streamZ _ hstep_s _ hprob_meas θ₁ xAtom yAtom)
    (fun t => ae_of_all PSmall fun ω => streamZ_bin _ _ _ _ _ t ω) n
    (fun t _ => hz_cond_s t)
  exact ⟨⟨hηSmall_lt, hηLarge_ge, hηLarge_lt⟩, hsmall, hlarge, hmistake, hcompMistake, hquery⟩

end MultiClassJointWitnesses

end Papers.arxiv_2110_15784
