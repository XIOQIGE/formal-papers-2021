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
public import Papers.arxiv_2110_15784.BinaryNoisy
public import Papers.arxiv_2110_15784.BinarySeparable

/-!
# 2D Euclidean Primitives and Binary Active-Learning Joint Witnesses

This module defines canonical 2D Euclidean basis vectors, finite probability mass functions, stream
iterate bridge lemmas, and non-degenerate `d = 2` `Measure.infinitePi` joint non-vacuity witnesses
for both linearly separable (`Theorem 1`, mistake bound, `#_n`) and inseparable/noisy (`Theorem 3`
small-noise and large-noise regimes, mistake bound, `#_n`) binary uncertainty-sampling theorems of
Raj and Bach (2021), *Convergence of Uncertainty Sampling for Active Learning*
(`arXiv:2110.15784v1`).

## Main declarations

- `Papers.arxiv_2110_15784.e20`, `Papers.arxiv_2110_15784.e21`,
  `Papers.arxiv_2110_15784.norm_lincomb_2d`, `Papers.arxiv_2110_15784.pmf_mk_fin`:
  2D Euclidean orthonormal basis and finite PMF constructor.
- `Papers.arxiv_2110_15784.stream_binary_active_eq`,
  `Papers.arxiv_2110_15784.stream_binary_proj_eq`,
  `Papers.arxiv_2110_15784.stream_mc_proj_eq`: identifications between recursive active
  iterates driven by `streamZ` and `streamIter`.
- `Papers.arxiv_2110_15784.binary_separable_joint_witness`:
  non-degenerate `d = 2` joint witness instantiating all binary separable theorems and `#_n`.
- `Papers.arxiv_2110_15784.binary_noisy_joint_witness`:
  non-degenerate `d = 2` joint witness instantiating all binary noisy theorems (both small-noise
  and large-noise regimes) and `#_n`.
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section Euclidean2DHelpers

/-- Standard basis vector `e₀` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e20 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)

/-- Standard basis vector `e₁` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e21 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0)

/-- Coordinate evaluation of `e20`. -/
@[simp]
theorem e20_apply (i : Fin 2) : e20 i = if i = 0 then 1 else 0 := by
  unfold e20
  rfl

/-- Coordinate evaluation of `e21`. -/
@[simp]
theorem e21_apply (i : Fin 2) : e21 i = if i = 1 then 1 else 0 := by
  unfold e21
  rfl

/-- Unit inner product `⟪e20, e20⟫_ℝ = 1`. -/
theorem inner_e20_e20 : ⟪e20, e20⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Unit inner product `⟪e21, e21⟫_ℝ = 1`. -/
theorem inner_e21_e21 : ⟪e21, e21⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Orthogonality `⟪e20, e21⟫_ℝ = 0`. -/
@[simp]
theorem inner_e20_e21 : ⟪e20, e21⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Orthogonality `⟪e21, e20⟫_ℝ = 0`. -/
@[simp]
theorem inner_e21_e20 : ⟪e21, e20⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Unit norm `‖e20‖ = 1`. -/
@[simp]
theorem norm_e20 : ‖e20‖ = 1 := by
  have hsq : ‖e20‖ ^ 2 = 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  exact (sq_eq_sq₀ (norm_nonneg e20) zero_le_one).mp hsq

/-- Unit norm `‖e21‖ = 1`. -/
@[simp]
theorem norm_e21 : ‖e21‖ = 1 := by
  have hsq : ‖e21‖ ^ 2 = 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  exact (sq_eq_sq₀ (norm_nonneg e21) zero_le_one).mp hsq

/-- Euclidean squared-norm formula for `a • e20 + b • e21`. -/
theorem norm_lincomb_2d (a b : ℝ) : ‖a • e20 + b • e21‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp

/-- Construct a `PMF (Fin m)` from nonnegative weights summing to `1`. -/
noncomputable def pmf_mk_fin {m : ℕ} (q : Fin m → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i : Fin m, q i = 1) : PMF (Fin m) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (q i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i), hsum, ENNReal.ofReal_one])

/-- Probability mass evaluation of `pmf_mk_fin`. -/
@[simp]
theorem pmf_mk_fin_toReal {m : ℕ} (q : Fin m → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i : Fin m, q i = 1) (i : Fin m) :
    (pmf_mk_fin q hq hsum i).toReal = q i := by
  simp [pmf_mk_fin, ENNReal.toReal_ofReal (hq i)]

/-- Identification of `binaryActiveIterate` driven by `streamZ` with `streamIter`. -/
theorem stream_binary_active_eq {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (θ₁ : E) (xAtom : Fin m → E) (yAtom : Fin m → ℝ) (μ : ℝ) :
    let prob := binarySamplingProb (E := E) μ
    binaryActiveIterate γ θ₁ (streamSampleX xAtom) (streamSampleY yAtom)
      (streamZ (binaryActiveStep γ) prob θ₁ xAtom yAtom) =
      streamIter (binaryActiveStep γ) prob θ₁ xAtom yAtom := by
  intro prob
  funext t ω
  induction t with
  | zero => rw [binaryActiveIterate_zero, streamIter_zero]
  | succ t ih => rw [binaryActiveIterate_succ, streamIter_succ, ih]

/-- Identification of `binaryProjectedActiveIterate` driven by `streamZ` with `streamIter`. -/
theorem stream_binary_proj_eq {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B γ : ℝ) (θ₁ : E) (xAtom : Fin m → E) (yAtom : Fin m → ℝ) (μ : ℝ) :
    let prob := binarySamplingProb (E := E) μ
    binaryProjectedActiveIterate B γ θ₁ (streamSampleX xAtom) (streamSampleY yAtom)
      (streamZ (binaryProjectedActiveStep B γ) prob θ₁ xAtom yAtom) =
      streamIter (binaryProjectedActiveStep B γ) prob θ₁ xAtom yAtom := by
  intro prob
  funext t ω
  induction t with
  | zero => rw [binaryProjectedActiveIterate_zero, streamIter_zero]
  | succ t ih => rw [binaryProjectedActiveIterate_succ, streamIter_succ, ih]

/-- Identification of `multiClassProjectedActiveIterate` driven by `streamZ` with
`streamIter`. -/
theorem stream_mc_proj_eq {m k : ℕ} (hk : 2 ≤ k) [NeZero k] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B γ : ℝ) (θ₁ : MultiClassWeight k E) (xAtom : Fin m → E) (yAtom : Fin m → Fin k) (μ : ℝ) :
    let prob := multiClassSamplingProb (E := E) hk μ
    multiClassProjectedActiveIterate hk B γ θ₁ (streamSampleX xAtom) (streamSampleY yAtom)
      (streamZ (multiClassProjectedActiveStep hk B γ) prob θ₁ xAtom yAtom) =
      streamIter (multiClassProjectedActiveStep hk B γ) prob θ₁ xAtom yAtom := by
  intro prob
  funext t ω
  induction t with
  | zero => rw [multiClassProjectedActiveIterate_zero, streamIter_zero]
  | succ t ih => rw [multiClassProjectedActiveIterate_succ, streamIter_succ, ih]

end Euclidean2DHelpers

section BinaryJointWitnesses

/-- Non-degenerate `d = 2` joint witness instantiating `binary_separable_convergence`,
`binary_separable_mistake_bound`, and `sum_integral_z_eq_integral_binaryExpectedQueryCount`,
together with spanning features, strictly sub-unit sampling probability, and positive initial
loss. -/
theorem binary_separable_joint_witness (n : ℕ) (hn : 0 < n) :
    let E := EuclideanSpace ℝ (Fin 2)
    let xAtom : Fin 2 → E := ![e20, e21]
    let yAtom : Fin 2 → ℝ := ![1, -1]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let pAtom := pmf_mk_fin q (fun i => by fin_cases i <;> norm_num [q])
      (by simp [q, Fin.sum_univ_two]; norm_num)
    let P := streamMeasure pAtom
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 1
    let γ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ)) / (R ^ 2 * max 1 (1 / μ))
    let θ₁ : E := e20
    let θStar : E := (2 : ℝ) • e20 - (2 : ℝ) • e21
    let x := streamSampleX xAtom
    let y := streamSampleY yAtom
    let z := streamZ (binaryActiveStep γ) (binarySamplingProb μ) θ₁ xAtom yAtom
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    let θ := binaryActiveIterate γ θ₁ x y z
    let θBar := averagedIterate θ n
    (0 < R ∧ θ₁ ≠ 0 ∧ θ₁ ≠ θStar ∧
      binarySamplingProb μ θ₁ (xAtom 0) = 1 / 2 ∧
      0 < ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) θ₁ ∂P) ∧
    (∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (θBar ω) ∂P ≤
      (R ^ 2 * max 1 (1 / μ) * ‖θ₁ - θStar‖ ^ 2) /
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n)) ∧
    (P.real {ω | yTest ω * ⟪θBar ω, xTest ω⟫_ℝ ≤ 0} ≤
      (R ^ 2 * max 1 (1 / μ) * ‖θ₁ - θStar‖ ^ 2) /
        (min (1 / μ) ((ρStar - 1) / (1 + μ)) ^ 2 * n)) ∧
    (∫ ω, (∑ t ∈ Finset.range n, z t ω) ∂P =
      ∫ ω, binaryExpectedQueryCount μ θ x n ω ∂P) := by
  intro E xAtom yAtom q pAtom P μ ρStar R γ θ₁ θStar x y z xTest yTest θ θBar
  have hμ : 0 < μ := by norm_num [μ]
  have hρ : 1 < ρStar := by norm_num [ρStar]
  have hx : ∀ t, Measurable (x t) := measurable_streamSampleX xAtom
  have hy : ∀ t, Measurable (y t) := measurable_streamSampleY yAtom
  have hstep_meas : Measurable (fun p : E × E × ℝ × ℝ =>
      binaryActiveStep γ p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (continuous_binaryActiveStep γ).measurable
  have hprob_meas : Measurable (fun p : E × E => binarySamplingProb μ p.1 p.2) :=
    measurable_binarySamplingProb hμ.le
  have hz : ∀ t, Measurable (z t) :=
    measurable_streamZ (binaryActiveStep γ) hstep_meas (binarySamplingProb μ) hprob_meas
      θ₁ xAtom yAtom
  have hxTest : Measurable xTest := measurable_streamTestX xAtom
  have hyTest : Measurable yTest := measurable_streamTestY yAtom
  have hxTest_bound : ∀ᵐ ω ∂P, ‖xTest ω‖ ≤ R := ae_of_all P fun ω => by
    simp only [xTest, streamTestX_apply]
    generalize (ω none).1 = idx
    fin_cases idx <;> simp [E, xAtom, R]
  have hyTest_bin : ∀ᵐ ω ∂P, yTest ω = 1 ∨ yTest ω = -1 := ae_of_all P fun ω => by
    simp only [yTest, streamTestY_apply]
    generalize (ω none).1 = idx
    fin_cases idx <;> simp [yAtom]
  have hSep : ∀ᵐ ω ∂P, ρStar ≤ yTest ω * ⟪θStar, xTest ω⟫_ℝ := ae_of_all P fun ω => by
    simp only [xTest, yTest, streamTestX_apply, streamTestY_apply]
    generalize (ω none).1 = idx
    fin_cases idx <;> simp [E, xAtom, yAtom, θStar, ρStar, inner_sub_left, inner_smul_left]
  have hz_bin : ∀ t, ∀ᵐ ω ∂P, z t ω = 0 ∨ z t ω = 1 := fun t => ae_of_all P fun ω =>
    streamZ_bin (binaryActiveStep γ) (binarySamplingProb μ) θ₁ xAtom yAtom t ω
  have hθ_eq : θ = streamIter (binaryActiveStep γ) (binarySamplingProb μ) θ₁ xAtom yAtom :=
    stream_binary_active_eq γ θ₁ xAtom yAtom μ
  have hz_cond : ∀ t,
      P[z t | MeasurableSpace.comap (fun ω => (θ t ω, x t ω, y t ω)) inferInstance] =ᵐ[P]
        fun ω => binarySamplingProb μ (θ t ω) (x t ω) := by
    intro t
    rw [hθ_eq]
    exact condExp_streamZ_binary pAtom (binaryActiveStep γ) hstep_meas hμ.le θ₁ xAtom yAtom t
  have hInd_step : ∀ t, θ t ⟂ᵢ[P] fun ω => (x t ω, y t ω) := by
    intro t
    rw [hθ_eq]
    exact indepFun_streamIter_step pAtom (binaryActiveStep γ) hstep_meas (binarySamplingProb μ)
      hprob_meas θ₁ xAtom yAtom t
  have hInd_test : ∀ t, θ t ⟂ᵢ[P] fun ω => (xTest ω, yTest ω) := by
    intro t
    rw [hθ_eq]
    exact indepFun_streamIter_test pAtom (binaryActiveStep γ) hstep_meas (binarySamplingProb μ)
      hprob_meas θ₁ xAtom yAtom t
  have hIdent : ∀ t, IdentDistrib (fun ω => (x t ω, y t ω)) (fun ω => (xTest ω, yTest ω)) P P :=
    identDistrib_streamSample pAtom xAtom yAtom
  have hconv := binary_separable_convergence P hμ hρ θ₁ θStar x y z xTest yTest
    hx hy hz hxTest hyTest hxTest_bound hyTest_bin hSep hz_bin hz_cond hInd_step hInd_test
    hIdent hn
  have hmistake := binary_separable_mistake_bound P hμ hρ θ₁ θStar x y z xTest yTest
    hx hy hz hxTest hyTest hxTest_bound hyTest_bin hSep hz_bin hz_cond hInd_step hInd_test
    hIdent hn
  have hθ_meas : ∀ t, Measurable (θ t) :=
    measurable_binaryActiveIterate γ θ₁ x y z hx hy hz
  have hquery := sum_integral_z_eq_integral_binaryExpectedQueryCount P hμ.le θ x y z
    hθ_meas hx hy hz hz_bin n (fun t _ => hz_cond t)
  refine ⟨⟨by norm_num [R], ?_, ?_, ?_, ?_⟩, hconv, hmistake, hquery⟩
  · intro h0
    have hval := congr_arg (fun v : E => v 0) h0
    simp [E, θ₁] at hval
  · intro heq
    have hval := congr_arg (fun v : E => v 0) heq
    simp [θ₁, θStar] at hval
  · simp [E, binarySamplingProb_def, μ, θ₁, xAtom]
    norm_num
  · have hint : ∫ ω, binaryHingeLoss (xTest ω) (yTest ω) θ₁ ∂P =
        ∑ i : Fin 2, (pAtom i).toReal * binaryHingeLoss (xAtom i) (yAtom i) θ₁ := by
      have hfn : (fun ω : StreamSpace 2 => binaryHingeLoss (xTest ω) (yTest ω) θ₁) =
          fun ω => binaryHingeLoss (xAtom (ω none).1) (yAtom (ω none).1) θ₁ := by
        ext ω
        simp [xTest, yTest]
      rw [hfn]
      exact streamMeasure_integral_test pAtom (fun i => binaryHingeLoss (xAtom i) (yAtom i) θ₁)
    rw [hint, Fin.sum_univ_two, pmf_mk_fin_toReal, pmf_mk_fin_toReal]
    simp [E, q, xAtom, yAtom, θ₁, binaryHingeLoss_def]

/-- Non-degenerate `d = 2` joint witness instantiating `binary_noisy_convergence_small_eta_step`,
`binary_noisy_convergence_large_eta`, `binary_noisy_mistake_bound`, and
`sum_integral_z_eq_integral_binaryExpectedQueryCount` across both small-noise (`η = 1 / 20`)
and large-noise (`η = 1 / 5`) regimes. -/
theorem binary_noisy_joint_witness (n : ℕ) (hn : 0 < n) :
    let E := EuclideanSpace ℝ (Fin 2)
    let xAtom : Fin 3 → E := ![e20, e21, e20]
    let yAtom : Fin 3 → ℝ := ![1, -1, -1]
    let θ₁ : E := e20
    let θStar : E := (3 : ℝ) • e20 - (4 : ℝ) • e21
    let B : ℝ := 5
    let μ : ℝ := 1
    let ρStar : ℝ := 2
    let R : ℝ := 1
    let c₁ : ℝ := max 1 (1 / μ)
    let c₂ : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
    let M_noise : ℝ := max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖)
    let ηSmall : ℝ := 1 / 20
    let qSmall : Fin 3 → ℝ := ![(1 - ηSmall) / 2, (1 - ηSmall) / 2, ηSmall]
    let pSmall := pmf_mk_fin qSmall (fun i => by fin_cases i <;> norm_num [qSmall, ηSmall])
      (by simp [qSmall, Fin.sum_univ_three, ηSmall])
    let PSmall := streamMeasure pSmall
    let γSmall : ℝ := ((1 - ηSmall) * c₂ - ηSmall * M_noise) / (R ^ 2 * c₁)
    let zSmall := streamZ (binaryProjectedActiveStep B γSmall) (binarySamplingProb μ) θ₁
      xAtom yAtom
    let θSmall := binaryProjectedActiveIterate B γSmall θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) zSmall
    let ηLarge : ℝ := 1 / 5
    let qLarge : Fin 3 → ℝ := ![(1 - ηLarge) / 2, (1 - ηLarge) / 2, ηLarge]
    let pLarge := pmf_mk_fin qLarge (fun i => by fin_cases i <;> norm_num [qLarge, ηLarge])
      (by simp [qLarge, Fin.sum_univ_three, ηLarge])
    let PLarge := streamMeasure pLarge
    let γLarge : ℝ := (1 - ηLarge) * c₂ / (R ^ 2 * c₁)
    let zLarge := streamZ (binaryProjectedActiveStep B γLarge) (binarySamplingProb μ) θ₁
      xAtom yAtom
    let θLarge := binaryProjectedActiveIterate B γLarge θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) zLarge
    let γAll : ℝ := c₂ / (R ^ 2 * c₁)
    let zAll := streamZ (binaryProjectedActiveStep B γAll) (binarySamplingProb μ) θ₁
      xAtom yAtom
    let θAll := binaryProjectedActiveIterate B γAll θ₁
      (streamSampleX xAtom) (streamSampleY yAtom) zAll
    let xTest := streamTestX xAtom
    let yTest := streamTestY yAtom
    (‖θStar‖ = B ∧ ηSmall < c₂ / (M_noise + c₂) ∧
      c₂ / (M_noise + c₂) ≤ ηLarge ∧ ηLarge < 1) ∧
    (∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (averagedIterate θSmall n ω) ∂PSmall ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (((1 - ηSmall) * c₂ - ηSmall * M_noise) ^ 2 * n) +
        (2 * (c₂ + M_noise) * (1 + B * R) / c₂) * ηSmall) ∧
    (∫ ω, binaryHingeLoss (xTest ω) (yTest ω) (averagedIterate θLarge n ω) ∂PLarge ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / ((1 - ηLarge) ^ 2 * c₂ ^ 2 * n) +
        (2 * (1 + B * R) * M_noise / ((1 - ηLarge) * c₂)) * ηLarge) ∧
    (PSmall.real {ω | yTest ω * ⟪averagedIterate θAll n ω, xTest ω⟫_ℝ ≤ 0} ≤
      (R ^ 2 * c₁ * ‖θ₁ - θStar‖ ^ 2) / (c₂ ^ 2 * n) +
        (2 * (c₂ + M_noise) * (1 + B * R) / c₂) * ηSmall) ∧
    (∫ ω, (∑ t ∈ Finset.range n, zSmall t ω) ∂PSmall =
      ∫ ω, binaryExpectedQueryCount μ θSmall (streamSampleX xAtom) n ω ∂PSmall) := by
  intro E xAtom yAtom θ₁ θStar B μ ρStar R c₁ c₂ M_noise
    ηSmall qSmall pSmall PSmall γSmall zSmall θSmall
    ηLarge qLarge pLarge PLarge γLarge zLarge θLarge
    γAll zAll θAll xTest yTest
  have hμ : 0 < μ := by norm_num [μ]
  have hρ : 1 < ρStar := by norm_num [ρStar]
  have hθ₁ : ‖θ₁‖ ≤ B := by simp [E, θ₁, B]
  have hθStar_eq : ‖θStar‖ = B := by
    have hsq : ‖θStar‖ ^ 2 = B ^ 2 := by
      have hlin : θStar = (3 : ℝ) • e20 + (-4 : ℝ) • e21 := by
        simp [θStar, sub_eq_add_neg, neg_smul]
      rw [hlin, norm_lincomb_2d]
      norm_num [B]
    exact (sq_eq_sq₀ (norm_nonneg θStar) (by norm_num [B])).mp hsq
  have hθStar : ‖θStar‖ ≤ B := le_of_eq hθStar_eq
  have hc₂_eq : c₂ = 1 / 2 := by norm_num [c₂, μ, ρStar]
  have hM_eq : M_noise = 5 := by
    simp [M_noise, R, hθStar_eq, B, μ]
    norm_num
  have hthresh : c₂ / (M_noise + c₂) = 1 / 11 := by
    rw [hc₂_eq, hM_eq]
    norm_num
  have hηSmall_lt : ηSmall < c₂ / (M_noise + c₂) := by
    rw [hthresh]
    norm_num [ηSmall]
  have hηLarge_ge : c₂ / (M_noise + c₂) ≤ ηLarge := by
    rw [hthresh]
    norm_num [ηLarge]
  have hηLarge_lt : ηLarge < 1 := by norm_num [ηLarge]
  have hx : ∀ t, Measurable (streamSampleX xAtom t) := measurable_streamSampleX xAtom
  have hy : ∀ t, Measurable (streamSampleY yAtom t) := measurable_streamSampleY yAtom
  have hxTest : Measurable xTest := measurable_streamTestX xAtom
  have hyTest : Measurable yTest := measurable_streamTestY yAtom
  have hprob_meas : Measurable (fun p : E × E => binarySamplingProb μ p.1 p.2) :=
    measurable_binarySamplingProb hμ.le
  have hBad0 : (0 : Fin 3) ∉ {i : Fin 3 | yAtom i * ⟪θStar, xAtom i⟫_ℝ ≤ ρStar} := by
    simp [E, xAtom, yAtom, θStar, ρStar, inner_sub_left, inner_smul_left]
    norm_num
  have hBad1 : (1 : Fin 3) ∉ {i : Fin 3 | yAtom i * ⟪θStar, xAtom i⟫_ℝ ≤ ρStar} := by
    simp [E, xAtom, yAtom, θStar, ρStar, inner_sub_left, inner_smul_left]
    norm_num
  have hBad2 : (2 : Fin 3) ∈ {i : Fin 3 | yAtom i * ⟪θStar, xAtom i⟫_ℝ ≤ ρStar} := by
    simp [E, xAtom, yAtom, θStar, ρStar, inner_sub_left, inner_smul_left]
    norm_num
  have hNoise_small : PSmall.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ ηSmall := by
    have hset : {ω : StreamSpace 3 | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} =
        {ω | yAtom (ω none).1 * ⟪θStar, xAtom (ω none).1⟫_ℝ ≤ ρStar} := by
      ext ω
      simp [xTest, yTest]
    dsimp only [PSmall]
    rw [hset, streamMeasure_real_test pSmall (fun i => yAtom i * ⟪θStar, xAtom i⟫_ℝ ≤ ρStar),
      Fin.sum_univ_three, Set.indicator_of_notMem hBad0, Set.indicator_of_notMem hBad1,
      Set.indicator_of_mem hBad2, pmf_mk_fin_toReal]
    norm_num [qSmall, ηSmall]
  have hNoise_large : PLarge.real {ω | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} ≤ ηLarge := by
    have hset : {ω : StreamSpace 3 | yTest ω * ⟪θStar, xTest ω⟫_ℝ ≤ ρStar} =
        {ω | yAtom (ω none).1 * ⟪θStar, xAtom (ω none).1⟫_ℝ ≤ ρStar} := by
      ext ω
      simp [xTest, yTest]
    dsimp only [PLarge]
    rw [hset, streamMeasure_real_test pLarge (fun i => yAtom i * ⟪θStar, xAtom i⟫_ℝ ≤ ρStar),
      Fin.sum_univ_three, Set.indicator_of_notMem hBad0, Set.indicator_of_notMem hBad1,
      Set.indicator_of_mem hBad2, pmf_mk_fin_toReal]
    norm_num [qLarge, ηLarge]
  have hxBound_s : ∀ᵐ ω ∂PSmall, ‖xTest ω‖ ≤ R := ae_of_all PSmall fun ω => by
    simp only [xTest, streamTestX_apply]
    generalize (ω none).1 = idx
    fin_cases idx <;> simp [E, xAtom, R]
  have hyBin_s : ∀ᵐ ω ∂PSmall, yTest ω = 1 ∨ yTest ω = -1 := ae_of_all PSmall fun ω => by
    simp only [yTest, streamTestY_apply]
    generalize (ω none).1 = idx
    fin_cases idx <;> simp [yAtom]
  have hxBound_l : ∀ᵐ ω ∂PLarge, ‖xTest ω‖ ≤ R := ae_of_all PLarge fun ω => by
    simp only [xTest, streamTestX_apply]
    generalize (ω none).1 = idx
    fin_cases idx <;> simp [E, xAtom, R]
  have hyBin_l : ∀ᵐ ω ∂PLarge, yTest ω = 1 ∨ yTest ω = -1 := ae_of_all PLarge fun ω => by
    simp only [yTest, streamTestY_apply]
    generalize (ω none).1 = idx
    fin_cases idx <;> simp [yAtom]
  have hIdent_s : ∀ t, IdentDistrib (fun ω => (streamSampleX xAtom t ω, streamSampleY yAtom t ω))
      (fun ω => (xTest ω, yTest ω)) PSmall PSmall :=
    identDistrib_streamSample pSmall xAtom yAtom
  have hIdent_l : ∀ t, IdentDistrib (fun ω => (streamSampleX xAtom t ω, streamSampleY yAtom t ω))
      (fun ω => (xTest ω, yTest ω)) PLarge PLarge :=
    identDistrib_streamSample pLarge xAtom yAtom
  have hstep_s_meas : Measurable (fun p : E × E × ℝ × ℝ =>
      binaryProjectedActiveStep B γSmall p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_binaryProjectedActiveStep B γSmall
  have hstep_l_meas : Measurable (fun p : E × E × ℝ × ℝ =>
      binaryProjectedActiveStep B γLarge p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_binaryProjectedActiveStep B γLarge
  have hstep_a_meas : Measurable (fun p : E × E × ℝ × ℝ =>
      binaryProjectedActiveStep B γAll p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_binaryProjectedActiveStep B γAll
  have hθs_eq : θSmall =
      streamIter (binaryProjectedActiveStep B γSmall) (binarySamplingProb μ) θ₁ xAtom yAtom :=
    stream_binary_proj_eq B γSmall θ₁ xAtom yAtom μ
  have hθl_eq : θLarge =
      streamIter (binaryProjectedActiveStep B γLarge) (binarySamplingProb μ) θ₁ xAtom yAtom :=
    stream_binary_proj_eq B γLarge θ₁ xAtom yAtom μ
  have hθa_eq : θAll =
      streamIter (binaryProjectedActiveStep B γAll) (binarySamplingProb μ) θ₁ xAtom yAtom :=
    stream_binary_proj_eq B γAll θ₁ xAtom yAtom μ
  have hz_cond_s : ∀ t,
      PSmall[zSmall t | MeasurableSpace.comap
        (fun ω => (θSmall t ω, streamSampleX xAtom t ω, streamSampleY yAtom t ω))
        inferInstance] =ᵐ[PSmall]
        fun ω => binarySamplingProb μ (θSmall t ω) (streamSampleX xAtom t ω) := by
    intro t
    rw [hθs_eq]
    exact condExp_streamZ_binary pSmall (binaryProjectedActiveStep B γSmall) hstep_s_meas
      hμ.le θ₁ xAtom yAtom t
  have hsmall := binary_noisy_convergence_small_eta_step PSmall hμ hρ hθ₁ hθStar
    (streamSampleX xAtom) (streamSampleY yAtom) zSmall xTest yTest
    hx hy
    (measurable_streamZ (binaryProjectedActiveStep B γSmall) hstep_s_meas
      (binarySamplingProb μ) hprob_meas θ₁ xAtom yAtom)
    hxTest hyTest hxBound_s hyBin_s hNoise_small hηSmall_lt
    (fun t => ae_of_all PSmall fun ω => streamZ_bin _ _ _ _ _ t ω)
    hz_cond_s
    (fun t => by
      have h := indepFun_streamIter_step pSmall _ hstep_s_meas _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθs_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_test pSmall _ hstep_s_meas _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθs_eq] at h)
    hIdent_s hn
  have hlarge := binary_noisy_convergence_large_eta PLarge hμ hρ hθ₁ hθStar
    (streamSampleX xAtom) (streamSampleY yAtom) zLarge xTest yTest
    hx hy
    (measurable_streamZ (binaryProjectedActiveStep B γLarge) hstep_l_meas
      (binarySamplingProb μ) hprob_meas θ₁ xAtom yAtom)
    hxTest hyTest hxBound_l hyBin_l hNoise_large hηLarge_ge hηLarge_lt
    (fun t => ae_of_all PLarge fun ω => streamZ_bin _ _ _ _ _ t ω)
    (fun t => by
      have h := condExp_streamZ_binary pLarge _ hstep_l_meas hμ.le θ₁ xAtom yAtom t
      rwa [← hθl_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_step pLarge _ hstep_l_meas _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθl_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_test pLarge _ hstep_l_meas _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθl_eq] at h)
    hIdent_l hn
  have hmistake := binary_noisy_mistake_bound PSmall hμ hρ hθ₁ hθStar
    (streamSampleX xAtom) (streamSampleY yAtom) zAll xTest yTest
    hx hy
    (measurable_streamZ (binaryProjectedActiveStep B γAll) hstep_a_meas
      (binarySamplingProb μ) hprob_meas θ₁ xAtom yAtom)
    hxTest hyTest hxBound_s hyBin_s hNoise_small
    (fun t => ae_of_all PSmall fun ω => streamZ_bin _ _ _ _ _ t ω)
    (fun t => by
      have h := condExp_streamZ_binary pSmall _ hstep_a_meas hμ.le θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_step pSmall _ hstep_a_meas _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    (fun t => by
      have h := indepFun_streamIter_test pSmall _ hstep_a_meas _ hprob_meas θ₁ xAtom yAtom t
      rwa [← hθa_eq] at h)
    hIdent_s hn
  have hθs_meas : ∀ t, Measurable (θSmall t) :=
    measurable_binaryProjectedActiveIterate B γSmall θ₁ (streamSampleX xAtom)
      (streamSampleY yAtom) zSmall hx hy
      (measurable_streamZ (binaryProjectedActiveStep B γSmall) hstep_s_meas
        (binarySamplingProb μ) hprob_meas θ₁ xAtom yAtom)
  have hquery := sum_integral_z_eq_integral_binaryExpectedQueryCount PSmall hμ.le θSmall
    (streamSampleX xAtom) (streamSampleY yAtom) zSmall hθs_meas hx hy
    (measurable_streamZ (binaryProjectedActiveStep B γSmall) hstep_s_meas
      (binarySamplingProb μ) hprob_meas θ₁ xAtom yAtom)
    (fun t => ae_of_all PSmall fun ω => streamZ_bin _ _ _ _ _ t ω)
    n (fun t _ => hz_cond_s t)
  exact ⟨⟨hθStar_eq, hηSmall_lt, hηLarge_ge, hηLarge_lt⟩, hsmall, hlarge, hmistake, hquery⟩

end BinaryJointWitnesses

end Papers.arxiv_2110_15784
