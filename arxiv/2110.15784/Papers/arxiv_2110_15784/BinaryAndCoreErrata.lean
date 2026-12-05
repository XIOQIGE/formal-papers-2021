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
public import Papers.arxiv_2110_15784.BinarySeparable
public import Papers.arxiv_2110_15784.BinaryNoisy
public import Papers.arxiv_2110_15784.MultiClassLossAndSampling

/-!
# Binary and Core Compiled-Source Discrepancy Counterexamples

This module establishes compiling counterexamples on genuine `EuclideanSpace ℝ (Fin 2)` and
`Measure.infinitePi` (`streamMeasure`) carriers under all standing paper assumptions for the
compiled-source discrepancies in Sections 2.2, 3, 3.1, and 3.3 (binary) and Appendix C of
Raj and Bach (2021), *Convergence of Uncertainty Sampling for Active Learning*
(`arXiv:2110.15784v1`).

## Main declarations

- `Papers.arxiv_2110_15784.le_integral_of_indep`: Fubini lower-bound helper lifting a uniform
  expectation lower bound across independent random variables.
- `Papers.arxiv_2110_15784.erratum_sec2_2_non_strict_top_class_counterexample`: counterexample to
  `main_arxiv.tex` Section 2.2 `L259-263` (`L260-261`) using non-strict `≤ 0` with
  `z* = multiClassTopClass θ x`.
- `Papers.arxiv_2110_15784.erratum_sec3_alg_self_referential_average`: fixed-point collapse of
  the literal self-referential update in `Algorithm 1` (`L281`) and `Algorithm 2` (`L309`) vs.
  `averagedIterate`.
- `Papers.arxiv_2110_15784.erratum_sec3_1_thm1_unaveraged_counterexample`: counterexample to
  the unaveraged `θ_t` bound displayed in `Theorem 1` (`Eq. (5)`, `main_arxiv.tex` `L360`,
  `appendix.tex` `Eqs. (20), (26)`) at both `t = 0` and `t = 1`.
- `Papers.arxiv_2110_15784.erratum_sec3_3_lemma3_bin_counterexample`: counterexample to
  `Lemma 3` (`lem:noisy_inter_bin`, `appendix.tex` `L224-227`) for both unprojected and projected
  SGD.
- `Papers.arxiv_2110_15784.erratum_sec3_3_thm3_eq469_counterexample`: counterexample to the
  noise-floor-free bound of `Theorem 3` Part 1 (`main_arxiv.tex` `L469`, `appendix.tex`
  `Eqs. (49), (51)`).
- `Papers.arxiv_2110_15784.erratum_sec3_3_plus_typo_bin`: counterexample to the `+` typos in the
  binary noisy thresholds (`main_arxiv.tex` `L473` and `appendix.tex` `L280, L285, L300-301, L313`).
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section StreamAverageHelpers

/-- Fubini lower-bound helper lifting a uniform lower bound `c ≤ ∫ ω, F u (W ω) ∂P` over `u ∈ S`
to `c ≤ ∫ ω, F (θ ω) (W ω) ∂P` when `θ` and `W` are independent. -/
theorem le_integral_of_indep
    {H Ω Sample : Type*} [MeasurableSpace H] [MeasurableSpace Ω] [MeasurableSpace Sample]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → H) (W : Ω → Sample)
    (hθ : Measurable θ) (hW : Measurable W) (hInd : θ ⟂ᵢ[P] W)
    (S : Set H) (hS_meas : MeasurableSet S) (hθS : ∀ᵐ ω ∂P, θ ω ∈ S)
    (F : H → Sample → ℝ) (hF_meas : Measurable (fun q : H × Sample => F q.1 q.2))
    (hF_int : Integrable (fun ω => F (θ ω) (W ω)) P)
    (hFu_int : ∀ u ∈ S, Integrable (fun ω => F u (W ω)) P)
    {c : ℝ} (hc : ∀ u ∈ S, c ≤ ∫ ω, F u (W ω) ∂P) :
    c ≤ ∫ ω, F (θ ω) (W ω) ∂P := by
  have h := integral_indep_le P θ W hθ hW hInd S hS_meas hθS
    (fun u s => -F u s) (fun _ _ => (0 : ℝ))
    hF_meas.neg measurable_const hF_int.neg (integrable_zero _ _ P)
    (fun u hu => ⟨(hFu_int u hu).neg, integrable_zero _ _ P⟩)
    (C := -c) (A := 0) (err := 0) (fun u hu => by
      rw [integral_neg]
      simp only [integral_zero, mul_zero, sub_zero, add_zero]
      linarith [hc u hu])
  rw [integral_neg] at h
  simp only [integral_zero, mul_zero, sub_zero, add_zero] at h
  linarith

end StreamAverageHelpers

section Sec2AndSec3Errata

/-- Counterexample showing that non-strict `≤ 0` against `z* = multiClassTopClass θ x` can fail
the surrogate hinge-loss bound: even a zero-loss correctly classified predictor (`y = 0 = z*`)
satisfies `⟪θ y, x⟫ - ⟪θ z*, x⟫ = 0 ≤ 0` deterministically, giving
`P.real = 1 > 0 = E[ℓ̂] = E[ℓ̂^2]`. -/
theorem erratum_sec2_2_non_strict_top_class_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let k : ℕ := 3
    have hk : 2 ≤ k := by decide
    let xAtom : Fin 1 → E := ![e20]
    let yAtom : Fin 1 → Fin 3 := ![0]
    let pAtom : PMF (Fin 1) := PMF.pure 0
    let P := streamMeasure pAtom
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    let θ : MultiClassWeight k E := WithLp.toLp 2 ![(2 : ℝ) • e20, 0, 0]
    P.real {ω | ⟪θ (yTest ω), xTest ω⟫_ℝ -
        ⟪θ (multiClassTopClass θ (xTest ω)), xTest ω⟫_ℝ ≤ 0} = 1 ∧
      ∫ ω, multiClassHingeLoss hk (xTest ω) (yTest ω) θ ∂P = 0 ∧
      ∫ ω, (multiClassHingeLoss hk (xTest ω) (yTest ω) θ) ^ 2 ∂P = 0 := by
  intro E k hk xAtom yAtom pAtom P xTest yTest θ
  have htop : multiClassTopClass θ e20 = 0 := by
    have hmax := le_inner_multiClassTopClass θ e20 0
    generalize ht : multiClassTopClass θ e20 = t at hmax ⊢
    fin_cases t
    · rfl
    · simp [E, θ, inner_smul_left] at hmax; linarith
    · simp [E, θ, inner_smul_left] at hmax; linarith
  have hcomp : multiClassCompetitor hk θ e20 0 = 1 ∨
      multiClassCompetitor hk θ e20 0 = 2 := by
    have hne := multiClassCompetitor_ne hk θ e20 0
    generalize hc : multiClassCompetitor hk θ e20 0 = c at hne
    fin_cases c
    · simp at hne
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hloss0 : multiClassHingeLoss hk e20 0 θ = 0 := by
    rw [multiClassHingeLoss_def, inner_multiClassDelta]
    rcases hcomp with h1 | h2
    · rw [h1]; simp [E, θ, inner_smul_left]
    · rw [h2]; simp [E, θ, inner_smul_left]
  have hset : {ω : StreamSpace 1 | ⟪θ (yTest ω), xTest ω⟫_ℝ -
      ⟪θ (multiClassTopClass θ (xTest ω)), xTest ω⟫_ℝ ≤ 0} = Set.univ := by
    ext ω
    have hidx : (ω none).1 = 0 := Fin.eq_zero (ω none).1
    have hx : xTest ω = e20 := by
      rw [show xTest ω = xAtom (ω none).1 from streamTestX_apply xAtom ω, hidx]
      rfl
    have hy : yTest ω = 0 := by
      rw [show yTest ω = yAtom (ω none).1 from streamTestY_apply yAtom ω, hidx]
      rfl
    simp [hx, hy, htop]
  refine ⟨?_, ?_, ?_⟩
  · rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
  · have hfn : (fun ω : StreamSpace 1 => multiClassHingeLoss hk (xTest ω) (yTest ω) θ) =
        fun ω => multiClassHingeLoss hk (xAtom (ω none).1) (yAtom (ω none).1) θ := by
      ext ω
      simp [xTest, yTest]
    rw [hfn, streamMeasure_integral_test pAtom
        (fun i => multiClassHingeLoss hk (xAtom i) (yAtom i) θ), Fin.sum_univ_one]
    simp [xAtom, yAtom, hloss0]
  · have hfn : (fun ω : StreamSpace 1 => (multiClassHingeLoss hk (xTest ω) (yTest ω) θ) ^ 2) =
        fun ω => (multiClassHingeLoss hk (xAtom (ω none).1) (yAtom (ω none).1) θ) ^ 2 := by
      ext ω
      simp [xTest, yTest]
    rw [hfn, streamMeasure_integral_test pAtom
        (fun i => (multiClassHingeLoss hk (xAtom i) (yAtom i) θ) ^ 2), Fin.sum_univ_one]
    simp [xAtom, yAtom, hloss0]

/-- Literally solving the self-referential update
`θBar' = (1 - 1 / (t + 1)) • θBar' + (1 / (t + 1)) • θ'` forces `θBar' = θ'` identically,
disagreeing with the Cesàro average `averagedIterate`. -/
theorem erratum_sec3_alg_self_referential_average :
    (∀ (t : ℕ) (θ' θBar' : EuclideanSpace ℝ (Fin 2)),
      θBar' = (1 - 1 / ((t + 1 : ℕ) : ℝ)) • θBar' +
          (1 / ((t + 1 : ℕ) : ℝ)) • θ' ↔
        θBar' = θ') ∧
      (let θ : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t _ => if t = 0 then 0 else e20
       θ 1 () ≠ averagedIterate θ 2 ()) := by
  constructor
  · intro t θ' θBar'
    constructor
    · intro h
      have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
      have hdiff : (1 / ((t + 1 : ℕ) : ℝ)) • (θBar' - θ') = 0 := by
        calc (1 / ((t + 1 : ℕ) : ℝ)) • (θBar' - θ')
            = θBar' - ((1 - 1 / ((t + 1 : ℕ) : ℝ)) • θBar' +
                (1 / ((t + 1 : ℕ) : ℝ)) • θ') := by
              rw [smul_sub, sub_smul, one_smul]
              abel
          _ = 0 := sub_eq_zero.mpr h
      rcases smul_eq_zero.mp hdiff with hc | hv
      · exact absurd hc (one_div_ne_zero hpos.ne')
      · exact sub_eq_zero.mp hv
    · rintro rfl
      rw [← add_smul]
      simp
  · dsimp only
    intro heq
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    simp [averagedIterate_apply, Finset.sum_range_succ] at hval

end Sec2AndSec3Errata

section Sec31Errata

private lemma fin2_e20_xTest_norm_le {pAtom : PMF (Fin 2)}
    (xAtom : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hx : ∀ i, ‖xAtom i‖ ≤ 1) :
    ∀ᵐ ω ∂streamMeasure pAtom, ‖streamTestX xAtom ω‖ ≤ 1 :=
  ae_of_all _ fun ω => by
    rw [streamTestX_apply]
    exact hx _

private lemma fin2_yTest_bin_ae {pAtom : PMF (Fin 2)} (yAtom : Fin 2 → ℝ)
    (hy : ∀ i, yAtom i = 1 ∨ yAtom i = -1) :
    ∀ᵐ ω ∂streamMeasure pAtom, streamTestY yAtom ω = 1 ∨ streamTestY yAtom ω = -1 :=
  ae_of_all _ fun ω => by
    rw [streamTestY_apply]
    exact hy _

private lemma fin2_e20_noise_eq_1_14 (pAtom : PMF (Fin 2))
    (hp : ∀ i : Fin 2, (pAtom i).toReal = (![13 / 14, 1 / 14] : Fin 2 → ℝ) i) :
    (streamMeasure pAtom).real
      {ω | streamTestY (![1, -1] : Fin 2 → ℝ) ω *
        ⟪(3 : ℝ) • e20, streamTestX (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ω⟫_ℝ ≤ 2} ≤
      1 / 14 := by
  have hset :
      {ω : StreamSpace 2 | streamTestY (![1, -1] : Fin 2 → ℝ) ω *
          ⟪(3 : ℝ) • e20, streamTestX (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ω⟫_ℝ ≤ 2} =
        {ω | (![1, -1] : Fin 2 → ℝ) (ω none).1 *
          ⟪(3 : ℝ) • e20, (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ω none).1⟫_ℝ ≤ 2} := by
    ext ω
    simp [streamTestX_apply, streamTestY_apply]
  have hnot0 : (0 : Fin 2) ∉ {i : Fin 2 | (![1, -1] : Fin 2 → ℝ) i *
      ⟪(3 : ℝ) • e20, (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i⟫_ℝ ≤ 2} := by
    simp [inner_smul_left]
    norm_num
  have hmem1 : (1 : Fin 2) ∈ {i : Fin 2 | (![1, -1] : Fin 2 → ℝ) i *
      ⟪(3 : ℝ) • e20, (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i⟫_ℝ ≤ 2} := by
    simp [inner_smul_left]
    norm_num
  rw [hset, streamMeasure_real_test pAtom (fun i : Fin 2 => (![1, -1] : Fin 2 → ℝ) i *
      ⟪(3 : ℝ) • e20, (![e20, e20] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i⟫_ℝ ≤ 2),
    Fin.sum_univ_two, Set.indicator_of_notMem hnot0, Set.indicator_of_mem hmem1, hp 1]
  norm_num

/-- Counterexample showing that replacing the Cesàro averaged iterate by the unaveraged iterate
`θ t` fails the separable binary convergence bound: with `μ = 1, ρStar = 2, R = 1, γ = 1 / 2,
θ₁ = 0, θStar = 2 • e20 + 2 • e21`, and `n = 50`, the bound RHS is `16 / 25`, while both the
initial iterate (`t = 0`, expected hinge loss `1 > 16 / 25`) and the first updated iterate
(`t = 1`, expected hinge loss `≥ 3 / 4 > 16 / 25`) exceed it. -/
theorem erratum_sec3_1_thm1_unaveraged_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 1
    let xAtom : Fin 2 → E := ![e20, e21]
    let yAtom : Fin 2 → ℝ := ![1, 1]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let pAtom := pmf_mk_fin q (fun i => by fin_cases i <;> norm_num [q])
      (by norm_num [q, Fin.sum_univ_two])
    let P := streamMeasure pAtom
    let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
    let θ₁ : E := 0
    let θStar : E := (2 : ℝ) • e20 + (2 : ℝ) • e21
    let z := streamZ (binaryActiveStep γ) (binarySamplingProb μ) θ₁ xAtom yAtom
    let θ := binaryActiveIterate γ θ₁ (streamSampleX xAtom) (streamSampleY yAtom) z
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    let n : ℕ := 50
    let rhs : ℝ := (R ^ 2 * max 1 (1 / μ) * ‖θ₁ - θStar‖ ^ 2) /
      (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n)
    (∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R) ∧
      (∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1) ∧
      (∀ᵐ ω ∂P, ρStar ≤ yTest ω * ⟪θStar, xTest ω⟫_ℝ) ∧
      rhs = 16 / 25 ∧
      rhs < ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θ 0 ω) ∂P ∧
      rhs < ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θ 1 ω) ∂P := by
  intro E μ ρStar R xAtom yAtom q pAtom P γ θ₁ θStar z θ xTest yTest n rhs
  have hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R :=
    fin2_e20_xTest_norm_le xAtom fun i => by fin_cases i <;> simp [E, xAtom]
  have hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1 :=
    fin2_yTest_bin_ae yAtom fun i => by fin_cases i <;> simp [yAtom]
  have hSep : ∀ᵐ ω ∂P, ρStar ≤ yTest ω * ⟪θStar, xTest ω⟫_ℝ := ae_of_all P fun ω => by
    simp only [xTest, yTest, streamTestX_apply, streamTestY_apply]
    generalize (ω none).1 = idx
    fin_cases idx <;> simp [E, xAtom, yAtom, θStar, ρStar, inner_add_left, inner_smul_left]
  have hrhs : rhs = 16 / 25 := by
    have hnorm : ‖θ₁ - θStar‖ ^ 2 = 8 := by
      have hlin : θ₁ - θStar = (-2 : ℝ) • e20 + (-2 : ℝ) • e21 := by
        simp only [θ₁, θStar, zero_sub, neg_add, neg_smul]
      rw [hlin, norm_lincomb_2d]
      norm_num
    have hc1 : max (1 : ℝ) (1 / μ) = 1 := by norm_num [μ]
    have hc2 : min (1 / μ) ((ρStar - 1) / (1 + μ)) = 1 / 2 := by norm_num [μ, ρStar]
    simp only [rhs, R, hc1, hc2, hnorm, n]
    norm_num
  have ht0 : ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θ 0 ω) ∂P = 1 := by
    have h0 : ∀ ω, binaryHingeLoss (xTest ω) (yTest ω) (θ 0 ω) = 1 := fun ω => by
      have hy : yTest ω = 1 := by
        simp only [yTest, streamTestY_apply]
        generalize (ω none).1 = idx
        fin_cases idx <;> rfl
      dsimp only [θ]
      rw [binaryHingeLoss_def, binaryActiveIterate_zero]
      simp [θ₁, hy]
    simp [h0]
  have ht1 : (3 : ℝ) / 4 ≤ ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θ 1 ω) ∂P := by
    have hγ : γ = 1 / 2 := by norm_num [γ, μ, ρStar, R]
    have hθ_eq : θ = streamIter (binaryActiveStep γ) (binarySamplingProb μ) θ₁ xAtom yAtom :=
      stream_binary_active_eq γ θ₁ xAtom yAtom μ
    have hθ1_meas : Measurable (θ 1) := by
      rw [hθ_eq]
      exact measurable_streamIter _ (continuous_binaryActiveStep γ).measurable _
        (measurable_binarySamplingProb (by norm_num [μ])) θ₁ xAtom yAtom 1
    have hInd1 : θ 1 ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)) := by
      rw [hθ_eq]
      exact indepFun_streamIter_test pAtom _ (continuous_binaryActiveStep γ).measurable _
        (measurable_binarySamplingProb (by norm_num [μ])) θ₁ xAtom yAtom 1
    have hθ1_vals : ∀ ω, θ 1 ω = 0 ∨ θ 1 ω = (1 / 2 : ℝ) • e20 ∨ θ 1 ω = (1 / 2 : ℝ) • e21 := by
      intro ω
      dsimp only [θ]
      rw [binaryActiveIterate_succ, binaryActiveIterate_zero, binaryActiveStep_def]
      have hzbin : z 0 ω = 0 ∨ z 0 ω = 1 := streamZ_bin _ _ _ _ _ 0 ω
      have hy0 : streamSampleY yAtom 0 ω = 1 := by
        simp only [streamSampleY_apply]
        generalize (ω (some (0, false))).1 = idx
        fin_cases idx <;> rfl
      have hx0 : streamSampleX xAtom 0 ω = e20 ∨ streamSampleX xAtom 0 ω = e21 := by
        simp only [streamSampleX_apply]
        generalize (ω (some (0, false))).1 = idx
        fin_cases idx
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hzbin with hz0 | hz1
      · left; simp [θ₁, hz0]
      · rcases hx0 with hx | hx
        · right; left; rw [hy0, hz1, hx]; simp [θ₁, hγ, binaryHingeLoss_def]
        · right; right; rw [hy0, hz1, hx]; simp [θ₁, hγ, binaryHingeLoss_def]
    have hθ1_bound : ∀ ω, ‖θ 1 ω‖ ≤ 1 := fun ω => by
      rcases hθ1_vals ω with h0 | h1 | h2
      · simp [h0]
      · simp [E, h1, norm_smul]; norm_num
      · simp [E, h2, norm_smul]; norm_num
    let S : Set E := {0, (1 / 2 : ℝ) • e20, (1 / 2 : ℝ) • e21}
    have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
    have hθ1_S : ∀ᵐ ω ∂P, θ 1 ω ∈ S := ae_of_all P fun ω => by
      simpa [S] using hθ1_vals ω
    let F : E → E × ℝ → ℝ := fun u q => binaryHingeLoss q.1 q.2 u
    have hF_meas : Measurable (fun p : E × E × ℝ => F p.1 p.2) := measurable_binaryHingeLoss_swap
    have hWTest : Measurable (fun ω : StreamSpace 2 => (xTest ω, yTest ω)) :=
      (measurable_streamTestX xAtom).prodMk (measurable_streamTestY yAtom)
    have hF_int_P : Integrable (fun ω => F (θ 1 ω) (xTest ω, yTest ω)) P :=
      integrable_binaryHinge_of_bound P hθ1_meas (measurable_streamTestX xAtom)
        (measurable_streamTestY yAtom) (ae_of_all P hθ1_bound) hxTest_bound hyTest_bin
    have hFu_int : ∀ u ∈ S, Integrable (fun ω => F u (xTest ω, yTest ω)) P := fun u _ =>
      integrable_binaryHinge_of_bound P measurable_const (measurable_streamTestX xAtom)
        (measurable_streamTestY yAtom) (ae_of_all P fun _ => le_rfl) hxTest_bound hyTest_bin
    have hc : ∀ u ∈ S, (3 : ℝ) / 4 ≤ ∫ ω, F u (xTest ω, yTest ω) ∂P := by
      intro u hu
      have hfn : (fun ω : StreamSpace 2 => F u (xTest ω, yTest ω)) =
          fun ω => binaryHingeLoss (xAtom (ω none).1) (yAtom (ω none).1) u := by
        ext ω
        simp [F, xTest, yTest]
      rw [hfn, streamMeasure_integral_test pAtom
          (fun i => binaryHingeLoss (xAtom i) (yAtom i) u),
        Fin.sum_univ_two, pmf_mk_fin_toReal, pmf_mk_fin_toReal]
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simp [E, q, xAtom, yAtom, binaryHingeLoss_def]
        norm_num
      · simp [E, q, xAtom, yAtom, binaryHingeLoss_def, inner_smul_left]
        norm_num
      · simp [E, q, xAtom, yAtom, binaryHingeLoss_def, inner_smul_left]
        norm_num
    exact le_integral_of_indep P (θ 1) (fun ω => (xTest ω, yTest ω)) hθ1_meas hWTest hInd1
      S hS_meas hθ1_S F hF_meas hF_int_P hFu_int hc
  exact ⟨hxTest_bound, hyTest_bin, hSep, hrhs, by linarith, by linarith⟩

end Sec31Errata

section Sec33BinaryErrata

/-- Counterexample showing that pulling the marginal noise rate `η` outside the conditional
one-step drift without an additive floor fails under label noise: with
`P{y ⟪θStar, x⟫ ≤ ρStar} ≤ η`, `η = 1 / 14 < 1 / 7`, and `θ₁ = θStar`, both unprojected and
closed-ball projected active SGD satisfy `E‖θ_1 - θStar‖^2 = 1 / 56 > 0 > -(1 / 56)`. -/
theorem erratum_sec3_3_lemma3_bin_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let xAtom : Fin 2 → E := ![e20, e20]
    let yAtom : Fin 2 → ℝ := ![1, -1]
    let q : Fin 2 → ℝ := ![13 / 14, 1 / 14]
    let pAtom := pmf_mk_fin q (fun i => by fin_cases i <;> norm_num [q])
      (by simp [q, Fin.sum_univ_two]; norm_num)
    let P := streamMeasure pAtom
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 1
    let B : ℝ := 3
    let η : ℝ := 1 / 14
    let γ : ℝ := 1 / 4
    let θStar : E := (3 : ℝ) • e20
    let θ₁ : E := θStar
    let x := streamSampleX xAtom
    let y := streamSampleY yAtom
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    let zUnproj := streamZ (binaryActiveStep γ) (binarySamplingProb μ) θ₁ xAtom yAtom
    let θUnproj := binaryActiveIterate γ θ₁ x y zUnproj
    let zProj := streamZ (binaryProjectedActiveStep B γ) (binarySamplingProb μ) θ₁ xAtom yAtom
    let θProj := binaryProjectedActiveIterate B γ θ₁ x y zProj
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let claimedRHS (θ₀ : StreamSpace 2 → E) : ℝ :=
      ∫ ω, ‖θ₀ ω - θStar‖ ^ 2 ∂P -
        2 * γ * (1 - η) * c₂ * ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θ₀ ω) ∂P +
        2 * γ * η * M_noise * ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θ₀ ω) ∂P +
        γ ^ 2 * R ^ 2 * c₁ * ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θ₀ ω) ∂P
    (∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R) ∧
      (∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1) ∧
      ‖θStar‖ ≤ B ∧
      ‖θ₁‖ ≤ B ∧
      P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η ∧
      η < c₂ / (M_noise + c₂) ∧
      ∫ ω, ‖θUnproj 1 ω - θStar‖ ^ 2 ∂P = 1 / 56 ∧
      ∫ ω, ‖θProj 1 ω - θStar‖ ^ 2 ∂P = 1 / 56 ∧
      claimedRHS (θUnproj 0) = -(1 / 56) ∧
      claimedRHS (θProj 0) = -(1 / 56) ∧
      claimedRHS (θUnproj 0) < ∫ ω, ‖θUnproj 1 ω - θStar‖ ^ 2 ∂P ∧
      claimedRHS (θProj 0) < ∫ ω, ‖θProj 1 ω - θStar‖ ^ 2 ∂P := by
  intro E xAtom yAtom q pAtom P μ ρStar R B η γ θStar θ₁ x y xTest yTest
    zUnproj θUnproj zProj θProj c₁ c₂ M_noise claimedRHS
  have hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R :=
    fin2_e20_xTest_norm_le xAtom fun i => by fin_cases i <;> simp [E, xAtom]
  have hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1 :=
    fin2_yTest_bin_ae yAtom fun i => by fin_cases i <;> simp [yAtom]
  have hθStar_norm : ‖θStar‖ = 3 := by
    simp [E, θStar, norm_smul]
  have hθStar_B : ‖θStar‖ ≤ B := by norm_num [hθStar_norm, B]
  have hθ₁_B : ‖θ₁‖ ≤ B := hθStar_B
  have hNoise : P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η :=
    fin2_e20_noise_eq_1_14 pAtom fun i => pmf_mk_fin_toReal q _ _ i
  have hc₁_eq : c₁ = 1 := by norm_num [c₁, μ]
  have hc₂_eq : c₂ = 1 / 2 := by norm_num [c₂, μ, ρStar]
  have hM_eq : M_noise = 3 := by
    simp [M_noise, R, hθStar_norm, μ]
    norm_num
  have hη_lt : η < c₂ / (M_noise + c₂) := by
    rw [hc₂_eq, hM_eq]
    norm_num [η]
  have hprob : binarySamplingProb μ θStar e20 = 1 / 4 := by
    simp [E, binarySamplingProb_def, μ, θStar, inner_smul_left]
    norm_num
  have hdist_unproj : ∀ ω : StreamSpace 2,
      ‖θUnproj 1 ω - θStar‖ ^ 2 =
        if (ω (some (0, true))).2 ≤ (fun _ : Fin 2 => (1 / 4 : ℝ)) (ω (some (0, false))).1 then
          (![(0 : ℝ), 1] : Fin 2 → ℝ) (ω (some (0, false))).1
        else 0 := by
    intro ω
    dsimp only [θUnproj]
    rw [binaryActiveIterate_succ, binaryActiveIterate_zero, binaryActiveStep_def]
    have hz_eq : zUnproj 0 ω = if (ω (some (0, true))).2 ≤ 1 / 4 then (1 : ℝ) else 0 := by
      dsimp only [zUnproj]
      rw [streamZ_def, streamIter_zero, streamSampleX_apply]
      have hx_e20 : xAtom (ω (some (0, false))).1 = e20 := by
        generalize (ω (some (0, false))).1 = idx
        fin_cases idx <;> rfl
      rw [hx_e20, show (θ₁ : E) = θStar from rfl, hprob]
    have hx_e20 : x 0 ω = e20 := by
      simp only [x, streamSampleX_apply]
      generalize (ω (some (0, false))).1 = idx
      fin_cases idx <;> rfl
    rw [hz_eq, hx_e20]
    split_ifs with hcoin
    · generalize hidx : (ω (some (0, false))).1 = idx
      fin_cases idx
      · have hy0 : y 0 ω = 1 := by simp [y, streamSampleY_apply, hidx, yAtom]
        have hloss0 : binaryHingeLoss e20 1 θStar = 0 := by
          rw [binaryHingeLoss_eq_zero_of_le]
          simp [θStar, inner_smul_left]
        simp [θ₁, hy0, hloss0]
      · have hy1 : y 0 ω = -1 := by simp [y, streamSampleY_apply, hidx, yAtom]
        have hloss1 : binaryHingeLoss e20 (-1) θStar = 4 := by
          rw [binaryHingeLoss_eq_of_le]
          · simp [θStar, inner_smul_left]; norm_num
          · simp [θStar, inner_smul_left]; norm_num
        have hstep : θ₁ + (γ * 1 * y 0 ω * binaryHingeLoss e20 (y 0 ω) θ₁) • e20 - θStar =
            (-1 : ℝ) • e20 := by
          rw [show (θ₁ : E) = θStar from rfl, hy1, hloss1]
          norm_num [γ]
        rw [hstep, norm_smul, norm_neg, norm_one, norm_e20]
        norm_num
    · simp [θ₁]
  have hdist_proj : ∀ ω : StreamSpace 2,
      ‖θProj 1 ω - θStar‖ ^ 2 =
        if (ω (some (0, true))).2 ≤ (fun _ : Fin 2 => (1 / 4 : ℝ)) (ω (some (0, false))).1 then
          (![(0 : ℝ), 1] : Fin 2 → ℝ) (ω (some (0, false))).1
        else 0 := by
    intro ω
    dsimp only [θProj]
    rw [binaryProjectedActiveIterate_succ, binaryProjectedActiveIterate_zero,
      binaryProjectedActiveStep_def, binaryActiveStep_def]
    have hz_eq : zProj 0 ω = if (ω (some (0, true))).2 ≤ 1 / 4 then (1 : ℝ) else 0 := by
      dsimp only [zProj]
      rw [streamZ_def, streamIter_zero, streamSampleX_apply]
      have hx_e20 : xAtom (ω (some (0, false))).1 = e20 := by
        generalize (ω (some (0, false))).1 = idx
        fin_cases idx <;> rfl
      rw [hx_e20, show (θ₁ : E) = θStar from rfl, hprob]
    have hx_e20 : x 0 ω = e20 := by
      simp only [x, streamSampleX_apply]
      generalize (ω (some (0, false))).1 = idx
      fin_cases idx <;> rfl
    rw [hz_eq, hx_e20]
    split_ifs with hcoin
    · generalize hidx : (ω (some (0, false))).1 = idx
      fin_cases idx
      · have hy0 : y 0 ω = 1 := by simp [y, streamSampleY_apply, hidx, yAtom]
        have hloss0 : binaryHingeLoss e20 1 θStar = 0 := by
          rw [binaryHingeLoss_eq_zero_of_le]
          simp [θStar, inner_smul_left]
        have hstep0 : θ₁ + (γ * 1 * y 0 ω * binaryHingeLoss e20 (y 0 ω) θ₁) • e20 = θStar := by
          simp [θ₁, hy0, hloss0]
        rw [hstep0, metricProj_closedBall_eq (by norm_num [B])]
        simp [hθStar_B]
      · have hy1 : y 0 ω = -1 := by simp [y, streamSampleY_apply, hidx, yAtom]
        have hloss1 : binaryHingeLoss e20 (-1) θStar = 4 := by
          rw [binaryHingeLoss_eq_of_le]
          · simp [θStar, inner_smul_left]; norm_num
          · simp [θStar, inner_smul_left]; norm_num
        have hstep1 : θ₁ + (γ * 1 * y 0 ω * binaryHingeLoss e20 (y 0 ω) θ₁) • e20 =
            (2 : ℝ) • e20 := by
          rw [show (θ₁ : E) = θStar from rfl, hy1, hloss1]
          simp [θStar, γ]
          module
        have hball : ‖(2 : ℝ) • e20‖ ≤ B := by
          simp [norm_smul, B]
          norm_num
        rw [hstep1, metricProj_closedBall_eq (by norm_num [B])]
        simp only [hball, ↓reduceIte]
        have hdiff : (2 : ℝ) • e20 - θStar = (-1 : ℝ) • e20 := by
          simp [θStar]
          module
        rw [hdiff, norm_smul, norm_neg, norm_one, norm_e20]
        norm_num
    · have hstep0 : θ₁ + (γ * 0 * y 0 ω * binaryHingeLoss e20 (y 0 ω) θ₁) • e20 = θStar := by
        simp [θ₁]
      rw [hstep0, metricProj_closedBall_eq (by norm_num [B])]
      simp [hθStar_B]
  have hatom : ∫ ω : StreamSpace 2,
      (if (ω (some (0, true))).2 ≤ (fun _ : Fin 2 => (1 / 4 : ℝ)) (ω (some (0, false))).1 then
        (![(0 : ℝ), 1] : Fin 2 → ℝ) (ω (some (0, false))).1
      else 0) ∂P = 1 / 56 := by
    dsimp only [P]
    rw [integral_streamMeasure_atom_coin pAtom (some (0, false)) (some (0, true)) (by decide)
        ![(0 : ℝ), 1] (fun _ => 1 / 4) (fun _ => ⟨by norm_num, by norm_num⟩),
      Fin.sum_univ_two, pmf_mk_fin_toReal, pmf_mk_fin_toReal]
    norm_num [q]
  have hunproj_eq : ∫ ω, ‖θUnproj 1 ω - θStar‖ ^ 2 ∂P = 1 / 56 := by
    simp_rw [hdist_unproj]
    exact hatom
  have hproj_eq : ∫ ω, ‖θProj 1 ω - θStar‖ ^ 2 ∂P = 1 / 56 := by
    simp_rw [hdist_proj]
    exact hatom
  have hloss_θStar : ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) θStar ∂P = 2 / 7 := by
    have hfn : (fun ω : StreamSpace 2 => binaryHingeLoss (xTest ω) (yTest ω) θStar) =
        fun ω => binaryHingeLoss (xAtom (ω none).1) (yAtom (ω none).1) θStar := by
      ext ω
      simp [xTest, yTest]
    dsimp only [P]
    rw [hfn, streamMeasure_integral_test pAtom
        (fun i => binaryHingeLoss (xAtom i) (yAtom i) θStar),
      Fin.sum_univ_two, pmf_mk_fin_toReal, pmf_mk_fin_toReal]
    have hl0 : binaryHingeLoss (xAtom 0) (yAtom 0) θStar = 0 := by
      rw [binaryHingeLoss_eq_zero_of_le]
      simp [E, xAtom, yAtom, θStar, inner_smul_left]
    have hl1 : binaryHingeLoss (xAtom 1) (yAtom 1) θStar = 4 := by
      rw [binaryHingeLoss_eq_of_le]
      · simp [E, xAtom, yAtom, θStar, inner_smul_left]; norm_num
      · simp [E, xAtom, yAtom, θStar, inner_smul_left]; norm_num
    rw [hl0, hl1]
    norm_num [q]
  have hrhs_unproj : claimedRHS (θUnproj 0) = -(1 / 56) := by
    have h0 : (θUnproj 0 : StreamSpace 2 → E) = fun _ => θStar := by
      ext ω i
      simp [θUnproj, θ₁]
    rw [h0]
    simp [claimedRHS, sub_self, norm_zero, hloss_θStar, hc₁_eq, hc₂_eq, hM_eq, γ, η, R]
    norm_num
  have hrhs_proj : claimedRHS (θProj 0) = -(1 / 56) := by
    have h0 : (θProj 0 : StreamSpace 2 → E) = fun _ => θStar := by
      ext ω i
      simp [θProj, θ₁]
    rw [h0]
    simp [claimedRHS, sub_self, norm_zero, hloss_θStar, hc₁_eq, hc₂_eq, hM_eq, γ, η, R]
    norm_num
  exact ⟨hxTest_bound, hyTest_bin, hθStar_B, hθ₁_B, hNoise, hη_lt,
    hunproj_eq, hproj_eq, hrhs_unproj, hrhs_proj, by linarith, by linarith⟩

/-- Counterexample showing that a noise-floor-free `O(1 / n)` convergence bound cannot hold in the
small-noise binary regime: with `η = 1 / 14 < 1 / 7 = c₂ / (M_noise + c₂)`, `θ₁ = 0`,
`θStar = 3 • e20`, and `n = 1100`, the pure `O(1 / n)` term is `144 / 1100 < 1 / 7`, whereas the
true expected hinge loss of the Cesàro averaged iterate is at least `2 * η = 1 / 7`. -/
theorem erratum_sec3_3_thm3_eq469_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 1
    let η : ℝ := 1 / 14
    let θ₁ : E := 0
    let θStar : E := (3 : ℝ) • e20
    let xAtom : Fin 2 → E := ![e20, e20]
    let yAtom : Fin 2 → ℝ := ![1, -1]
    let q : Fin 2 → ℝ := ![13 / 14, 1 / 14]
    let pAtom := pmf_mk_fin q (fun i => by fin_cases i <;> norm_num [q])
      (by simp [q, Fin.sum_univ_two]; norm_num)
    let P := streamMeasure pAtom
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let γ : ℝ := ((1 - η) * c₂ - η * M_noise) / (R ^ 2 * c₁)
    let z := streamZ (binaryActiveStep γ) (binarySamplingProb μ) θ₁ xAtom yAtom
    let θ := binaryActiveIterate γ θ₁ (streamSampleX xAtom) (streamSampleY yAtom) z
    let θBar := averagedIterate θ 1100
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    let n : ℕ := 1100
    let rhs : ℝ := (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (((1 - η) * c₂ - η * M_noise) ^ 2 * n)
    (∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R) ∧
      (∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1) ∧
      P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η ∧
      η < c₂ / (M_noise + c₂) ∧
      0 < γ ∧
      rhs = 144 / 1100 ∧
      rhs < 1 / 7 ∧
      1 / 7 ≤ ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θBar ω) ∂P ∧
      rhs < ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θBar ω) ∂P := by
  intro E μ ρStar R η θ₁ θStar xAtom yAtom q pAtom P c₁ c₂ M_noise γ z θ θBar
    xTest yTest n rhs
  have hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R :=
    fin2_e20_xTest_norm_le xAtom fun i => by fin_cases i <;> simp [E, xAtom]
  have hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1 :=
    fin2_yTest_bin_ae yAtom fun i => by fin_cases i <;> simp [yAtom]
  have hθStar_norm : ‖θStar‖ = 3 := by
    simp [E, θStar, norm_smul]
  have hNoise : P.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ η :=
    fin2_e20_noise_eq_1_14 pAtom fun i => pmf_mk_fin_toReal q _ _ i
  have hc₁_eq : c₁ = 1 := by norm_num [c₁, μ]
  have hc₂_eq : c₂ = 1 / 2 := by norm_num [c₂, μ, ρStar]
  have hM_eq : M_noise = 3 := by
    simp [M_noise, R, hθStar_norm, μ]
    norm_num
  have hη_lt : η < c₂ / (M_noise + c₂) := by
    rw [hc₂_eq, hM_eq]
    norm_num [η]
  have hγ_eq : γ = 1 / 4 := by
    dsimp only [γ]
    rw [hc₁_eq, hc₂_eq, hM_eq]
    norm_num [R, η]
  have hγ_pos : 0 < γ := by norm_num [hγ_eq]
  have hrhs_eq : rhs = 144 / 1100 := by
    have hdiff : ‖θ₁ - θStar‖ = 3 := by
      simp [θ₁, hθStar_norm]
    simp [rhs, R, hc₁_eq, hc₂_eq, hM_eq, hdiff, η, n]
    norm_num
  have hrhs_lt : rhs < 1 / 7 := by
    rw [hrhs_eq]
    norm_num
  have hlower : (1 : ℝ) / 7 ≤ ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θBar ω) ∂P := by
    have hθ_eq : θ = streamIter (binaryActiveStep γ) (binarySamplingProb μ) θ₁ xAtom yAtom :=
      stream_binary_active_eq γ θ₁ xAtom yAtom μ
    have hstep_meas : Measurable (fun p : E × E × ℝ × ℝ =>
        binaryActiveStep γ p.1 p.2.1 p.2.2.1 p.2.2.2) :=
      (continuous_binaryActiveStep γ).measurable
    have hprob_meas : Measurable (fun p : E × E => binarySamplingProb μ p.1 p.2) :=
      measurable_binarySamplingProb (by norm_num [μ])
    have hx_meas : ∀ t, Measurable (streamSampleX xAtom t) := measurable_streamSampleX xAtom
    have hy_meas : ∀ t, Measurable (streamSampleY yAtom t) := measurable_streamSampleY yAtom
    have hz_meas : ∀ t, Measurable (z t) :=
      measurable_streamZ (binaryActiveStep γ) hstep_meas (binarySamplingProb μ) hprob_meas
        θ₁ xAtom yAtom
    have hθ_meas : ∀ t, Measurable (θ t) :=
      measurable_binaryActiveIterate γ θ₁ (streamSampleX xAtom) (streamSampleY yAtom) z
        hx_meas hy_meas hz_meas
    have hθBar_meas : Measurable θBar := measurable_averagedIterate θ 1100 hθ_meas
    have hInd : θBar ⟂ᵢ[P] (fun ω => (xTest ω, yTest ω)) := by
      dsimp only [θBar]
      rw [hθ_eq]
      exact indepFun_averagedIterate_streamIter_test pAtom (binaryActiveStep γ) hstep_meas
        (binarySamplingProb μ) hprob_meas θ₁ xAtom yAtom 1100
    have hx_bound_t : ∀ t, ∀ᵐ ω ∂P, ‖streamSampleX xAtom t ω‖ ≤ R := fun t =>
      ae_of_all P fun ω => by
        simp only [streamSampleX_apply]
        generalize (ω (some (t, false))).1 = idx
        fin_cases idx <;> simp [E, xAtom, R]
    have hy_bin_t : ∀ t, ∀ᵐ ω ∂P, streamSampleY yAtom t ω = 1 ∨ streamSampleY yAtom t ω = -1 :=
      fun t => ae_of_all P fun ω => by
        simp only [streamSampleY_apply]
        generalize (ω (some (t, false))).1 = idx
        fin_cases idx <;> simp [yAtom]
    have hz_bin_t : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1 := fun t => ae_of_all P fun ω =>
      streamZ_bin _ _ _ _ _ t ω
    have hθ_bound : ∀ t, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂P, ‖θ t ω‖ ≤ M :=
      norm_binaryActiveIterate_ae_bound P γ θ₁ _ _ z hx_bound_t hy_bin_t hz_bin_t
    have hF_int : Integrable (fun ω => binaryHingeLoss (xTest ω) (yTest ω) (θBar ω)) P :=
      integrable_binaryHinge_averagedIterate P θ hθ_meas hθ_bound xTest yTest
        (measurable_streamTestX xAtom) (measurable_streamTestY yAtom) hxTest_bound hyTest_bin 1100
    have hFu_int : ∀ u ∈ (Set.univ : Set E),
        Integrable (fun ω => binaryHingeLoss (xTest ω) (yTest ω) u) P := fun u _ =>
      integrable_binaryHinge_of_bound P measurable_const (measurable_streamTestX xAtom)
        (measurable_streamTestY yAtom) (ae_of_all P fun _ => le_rfl) hxTest_bound hyTest_bin
    have hc : ∀ u ∈ (Set.univ : Set E),
        (1 : ℝ) / 7 ≤ ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) u ∂P := by
      intro u _
      have hfn : (fun ω : StreamSpace 2 => binaryHingeLoss (xTest ω) (yTest ω) u) =
          fun ω => binaryHingeLoss (xAtom (ω none).1) (yAtom (ω none).1) u := by
        ext ω
        simp [xTest, yTest]
      dsimp only [P]
      rw [hfn, streamMeasure_integral_test pAtom
          (fun i => binaryHingeLoss (xAtom i) (yAtom i) u),
        Fin.sum_univ_two, pmf_mk_fin_toReal, pmf_mk_fin_toReal]
      simp only [q, xAtom, yAtom, Matrix.cons_val_zero, Matrix.cons_val_one, binaryHingeLoss_def,
        one_mul, neg_mul, sub_neg_eq_add]
      have h1 : 1 - ⟪u, e20⟫_ℝ ≤ max 0 (1 - ⟪u, e20⟫_ℝ) := le_max_right _ _
      have h2 : 1 + ⟪u, e20⟫_ℝ ≤ max 0 (1 + ⟪u, e20⟫_ℝ) := le_max_right _ _
      have hnn1 : 0 ≤ max (0 : ℝ) (1 - ⟪u, e20⟫_ℝ) := le_max_left _ _
      have hnn2 : 0 ≤ max (0 : ℝ) (1 + ⟪u, e20⟫_ℝ) := le_max_left _ _
      linarith
    exact le_integral_of_indep P θBar (fun ω => (xTest ω, yTest ω)) hθBar_meas
      ((measurable_streamTestX xAtom).prodMk (measurable_streamTestY yAtom)) hInd
      Set.univ MeasurableSet.univ (ae_of_all P fun _ => Set.mem_univ _)
      (fun u q => binaryHingeLoss q.1 q.2 u) measurable_binaryHingeLoss_swap
      hF_int hFu_int hc
  exact ⟨hxTest_bound, hyTest_bin, hNoise, hη_lt, hγ_pos, hrhs_eq, hrhs_lt, hlower,
    lt_of_lt_of_le hrhs_lt hlower⟩

/-- Counterexample showing that replacing `,` by `+` inside `min` and `max` corrupts binary
noise-regime thresholds:
1. At `η = 1 / 5`, `(1 - η) * c₂ = 2 / 5 < 3 / 5 = η * M_noise` (`Γ < 0`) even though
   `η < (1 / μ + (ρStar - 1) / (1 + μ)) / ((R * normθStar + ...) + ...) = 3 / 13`.
2. At `η' = 1 / 8`, both `η' < c₂ / (M_noise + c₂) = 1 / 7` and
   `c₂ / (M_noise + (1 / μ + (ρStar - 1) / (1 + μ))) = 1 / 9 ≤ η'` hold simultaneously. -/
theorem erratum_sec3_3_plus_typo_bin :
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 1
    let normθStar : ℝ := 3
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max (R * normθStar) ((1 + R * normθStar) / (1 + μ))
    let ηApp : ℝ := 1 / 5
    let ηMain : ℝ := 1 / 8
    let appPlusTypoThreshold : ℝ :=
      (1 / μ + (ρStar - 1) / (1 + μ)) /
        ((R * normθStar + (1 + R * normθStar) / (1 + μ)) + (1 / μ + (ρStar - 1) / (1 + μ)))
    let mainPart2PlusTypoThreshold : ℝ :=
      c₂ / (M_noise + (1 / μ + (ρStar - 1) / (1 + μ)))
    (ηApp < appPlusTypoThreshold ∧ (1 - ηApp) * c₂ < ηApp * M_noise) ∧
      (ηMain < c₂ / (M_noise + c₂) ∧ mainPart2PlusTypoThreshold ≤ ηMain) := by
  norm_num

end Sec33BinaryErrata

end Papers.arxiv_2110_15784
