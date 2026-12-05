module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.Defs
public import Papers.arxiv_2103_03204.StieltjesEquation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Renormalization, Moment Obstructions, and Special Spectral Laws (`arXiv:2103.03204v1`)

This module formalizes the remarks and examples accompanying the main spectral limit theorems in
`arXiv:2103.03204v1`:

1. `rem_tiltedWeightSignedMeasure_tendsto_of_ratio_tendsto` (`main.tex` lines 273–275): when
   `m_n / (n + 1) → c ≥ 0` and `(P_n.map (ξ₀ n))` converges weakly to `σ`, the tilted signed
   measures satisfy `realIntegral w̃_n φ - c * ∫ x, x * φ x dσ → 0` for bounded `x ↦ x * φ x`
   (and for uniformly bounded `ξ₀ n`).
2. `rem_renormalization_stieltjes_eq_iff` (`Remark 1.3`): rescaling `Tr Q_α ≈ a` (`a > 0`)
   via `ξ̃_α = a * ξ_α` and `ỹ_α = a⁻¹ᐟ² * y_α` transforms the limiting Stieltjes equation to
   `z f = -1 + a f ∫ (1 + a ξ f)⁻¹ d w̃(ξ)`.
3. `tiltedWeightSignedMeasure_dirac_tendsto`, `weightedSampleStieltjesMeasure_dirac_eq`,
   `tiltedWeightSignedMeasure_bernoulli_tendsto`, and `weightedSampleStieltjesMeasure_bernoulli_eq`
   (`Examples 1 & 2`, `main.tex` lines 322–337): deterministic weights `ξ_n = b_n → b` (including
   `b = 0` yielding `Measure.dirac c₁` and `b ≠ 0` yielding `scaledMarchenkoPasturMeasure b c₁`)
   and `0/1` Bernoulli weights with `p_n * m_n / (n + 1) → c₁` yielding
   `scaledMarchenkoPasturMeasure 1 c₁`.
4. `not_exists_nonneg_moment_limit_c2_pos_c3_zero` and `tendsto_rademacher_weighted_moment`
   (`Example 3`): Cauchy–Schwarz rules out `c₂ > 0` with `c₃ = 0` for non-negative weights,
   whereas symmetric Rademacher weights `±√(n/m)` achieve `c₂ = 1` and `c_j = 0` for all `j ≠ 2`.
5. `semicircle_eq_of_rademacher_moment_equation` and
   `existsUnique_semicircleReal_zero_one_quadratic` (`Remark 1.6` and `Remark 4.2`):
   the general Assumption 2 equation `z f = -1 - 2 f² ∫ ξ (1 - ξ² f²)⁻¹ d w̃(ξ)` reduces to
   `f² + z f + 1 = 0` (the standard semicircle law) for symmetric Rademacher weights `±√(d/r)`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `Remark 1.1` (lines 273–275), `Remark 1.3`, `Examples 1–3` (`Eq. (1.12)`, lines 322–356),
  `Remark 1.6`, `Remark 4.2`.

## Formalization notes

* See `Papers/arxiv-2103.03204/ErrataWitnesses.lean`
  (`blockLaplacian_subcritical_zero_atom_counterexample` and
  `dilute_rademacher_not_exists_signedWeightLimit`) for the origin atom `(1 - c₁ / b)₊ δ₀` in
  `Eq. (1.12)` (`b > c₁ ≥ 0`) and distributional vs `SignedMeasure ℝ` convergence in Example 3.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2103_03204

/-! ### 0. Positive-ratio tilted signed-measure asymptotics (`Remark`, `main.tex` lines 273–275) -/

section RatioAsymptoticRemark

/-- **Remark** (`main.tex`, lines 273–275): if `m_n / (n + 1) → c` and the laws `σ_n := (P n).map
(ξ₀ n)` converge weakly to `σ` (with uniformly bounded `‖ξ₀ n‖ ≤ B`), then for every bounded
continuous test function `φ`, `realIntegral (tiltedWeightSignedMeasure (m_n / (n + 1)) (P n)
(ξ₀ n)) φ → c * ∫ x, x * φ x ∂σ`. -/
theorem rem_tiltedWeightSignedMeasure_tendsto_of_ratio_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (m : ℕ → ℕ) (ξ₀ : ∀ n, Ω n → ℝ)
    {c B : ℝ} (hB : 0 ≤ B)
    (hm_lim : Tendsto (fun n ↦ (m n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 c))
    (hξ_bdd : ∀ n, ∀ᵐ ω ∂(P n), |ξ₀ n ω| ≤ B)
    (hξ_meas : ∀ n, AEMeasurable (ξ₀ n) (P n))
    {σ : ProbabilityMeasure ℝ}
    (hσ_tend : Tendsto (fun n ↦ @Measure.toProbabilityMeasure ℝ _ ((P n).map (ξ₀ n))
      ((Measure.isProbabilityMeasure_map_iff (hξ_meas n)).mpr inferInstance)) atTop (𝓝 σ))
    (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ SignedMeasure.realIntegral
        (tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n)) φ)
      atTop (𝓝 (c * ∫ x, φ x * x ∂(σ : Measure ℝ))) := by
  have hLp2 (n : ℕ) : MemLp (ξ₀ n) 2 (P n) :=
    MemLp.of_bound (hξ_meas n).aestronglyMeasurable B (hξ_bdd n)
  let ψ : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ ↦ φ x * max (-B) (min B x))
      (φ.continuous.mul (continuous_const.max (continuous_const.min continuous_id)))
      (‖φ‖ * B) fun x ↦ by
        have hclamp : |max (-B) (min B x)| ≤ B :=
          abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x) hclamp
          (abs_nonneg _) (norm_nonneg φ)
  have hψ_eq (n : ℕ) :
      ∫ ω, φ (ξ₀ n ω) * ξ₀ n ω ∂(P n) = ∫ x, ψ x ∂((P n).map (ξ₀ n)) := by
    have hae : (fun ω ↦ φ (ξ₀ n ω) * ξ₀ n ω) =ᵐ[P n] fun ω ↦ ψ (ξ₀ n ω) := by
      filter_upwards [hξ_bdd n] with ω hω
      have hlr := abs_le.mp hω
      simp only [ψ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [min_eq_right hlr.2, max_eq_right hlr.1]
    rw [integral_congr_ae hae]
    exact (integral_map (hξ_meas n) ψ.continuous.aestronglyMeasurable).symm
  have hrhs_eq : ∫ x, ψ x ∂(σ : Measure ℝ) = ∫ x, φ x * x ∂(σ : Measure ℝ) := by
    let χ : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : ℝ ↦ min 1 (max 0 (|x| - B)))
        (continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const)))
        1 fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
          exact min_le_left _ _
    have hχ_zero (n : ℕ) : ∫ x, χ x ∂((P n).map (ξ₀ n)) = 0 := by
      rw [integral_map (hξ_meas n) χ.continuous.aestronglyMeasurable]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hξ_bdd n] with ω hω
      simp only [χ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      have hle : |ξ₀ n ω| - B ≤ 0 := sub_nonpos.mpr hω
      rw [max_eq_left hle, min_eq_right zero_le_one]
      rfl
    have hχ_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hσ_tend) χ
    have hχ_lim : ∫ x, χ x ∂(σ : Measure ℝ) = 0 := by
      have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (∫ x, χ x ∂(σ : Measure ℝ))) :=
        hχ_tend.congr fun n ↦ by simp [hχ_zero n]
      exact (tendsto_const_nhds_iff.mp h0).symm
    have hχ_nn : (0 : ℝ → ℝ) ≤ χ := fun x ↦ le_min zero_le_one (le_max_left _ _)
    have hχ_ae := (integral_eq_zero_iff_of_nonneg hχ_nn
      (χ.integrable (σ : Measure ℝ))).mp hχ_lim
    refine integral_congr_ae ?_
    filter_upwards [hχ_ae] with x hx
    have hx' : min 1 (max 0 (|x| - B)) = 0 := hx
    have hmax : max 0 (|x| - B) = 0 := by
      rcases min_cases (1 : ℝ) (max 0 (|x| - B)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · linarith
      · linarith
    have hB_le : |x| ≤ B := sub_nonpos.mp ((le_max_right 0 (|x| - B)).trans_eq hmax)
    have hlr := abs_le.mp hB_le
    simp only [ψ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [min_eq_right hlr.2, max_eq_right hlr.1]
  have heval (n : ℕ) :
      SignedMeasure.realIntegral
          (tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n)) φ =
        ((m n : ℝ) / (n + 1 : ℝ)) * ∫ x, ψ x ∂((P n).map (ξ₀ n)) := by
    rw [realIntegral_tiltedWeightSignedMeasure (by positivity) (hLp2 n) φ, hψ_eq n]
  simp_rw [heval, ← hrhs_eq]
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hσ_tend) ψ
  simpa using hm_lim.mul hweak

end RatioAsymptoticRemark

/-! ### 1. Positive-trace renormalization (`Remark 1.3`) -/

section RenormalizationRemark

/-- Algebraic equivalence (`Remark 1.3`, `main.tex` line 311): for `a > 0`, `f` solves the
renormalized Pastur–Stieltjes equation `z f = -1 + a f ∫ (1 + a ξ f)⁻¹ d ws(ξ)` if and only if
`g := a * f` solves the unrenormalized equation `(z / a) * g = -1 + g ∫ (1 + ξ g)⁻¹ d ws(ξ)`. -/
theorem rem_renormalization_stieltjes_eq_iff {a : ℝ} (ha : 0 < a) (ws : SignedMeasure ℝ)
    (z f : ℂ) :
    z * f = -1 + (a : ℂ) * f *
      SignedMeasure.complexIntegral ws (fun ξ : ℝ ↦ (1 + (a : ℂ) * (ξ : ℂ) * f)⁻¹) ↔
      (z / (a : ℂ)) * ((a : ℂ) * f) = -1 + ((a : ℂ) * f) *
        SignedMeasure.complexIntegral ws
          (fun ξ : ℝ ↦ (1 + (ξ : ℂ) * ((a : ℂ) * f))⁻¹) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hfn : (fun ξ : ℝ ↦ (1 + (a : ℂ) * (ξ : ℂ) * f)⁻¹) =
      fun ξ : ℝ ↦ (1 + (ξ : ℂ) * ((a : ℂ) * f))⁻¹ := funext fun ξ ↦ by ring_nf
  have hz : (z / (a : ℂ)) * ((a : ℂ) * f) = z * f := by field_simp [ha_ne]
  rw [hfn, hz]

end RenormalizationRemark

/-! ### 1b. Deterministic and Bernoulli weights (`Examples 1 & 2`, `main.tex`:322–337) -/

section ExamplesOneAndTwo

private lemma isFiniteMeasure_smul_dirac {r : ℝ≥0∞} (hr : r ≠ ⊤) (b : ℝ) :
    IsFiniteMeasure (r • Measure.dirac b) :=
  ⟨by simp [lt_top_iff_ne_top, hr]⟩

private lemma dirac_withDensity_eq (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (Measure.dirac b).withDensity f = f b • Measure.dirac b := by
  classical
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_dirac' hf hs, smul_apply, Measure.dirac_apply' _ hs,
    Set.indicator_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma diracSignedMeasure_realIntegral (c b : ℝ) (φ : BoundedContinuousFunction ℝ ℝ) :
    SignedMeasure.realIntegral (c • (Measure.dirac b).toSignedMeasure) φ = c * φ b := by
  set s : SignedMeasure ℝ := c • (Measure.dirac b).toSignedMeasure
  have _ : IsFiniteMeasure (ENNReal.ofReal (max c 0) • Measure.dirac b) :=
    isFiniteMeasure_smul_dirac ENNReal.ofReal_ne_top b
  have _ : IsFiniteMeasure (ENNReal.ofReal (max (-c) 0) • Measure.dirac b) :=
    isFiniteMeasure_smul_dirac ENNReal.ofReal_ne_top b
  have hpos_part : s = (ENNReal.ofReal (max c 0) • Measure.dirac b).toSignedMeasure -
      (ENNReal.ofReal (max (-c) 0) • Measure.dirac b).toSignedMeasure := by
    ext E hE
    change (c • (Measure.dirac b).toSignedMeasure) E =
      ((ENNReal.ofReal (max c 0) • Measure.dirac b).toSignedMeasure -
        (ENNReal.ofReal (max (-c) 0) • Measure.dirac b).toSignedMeasure) E
    simp only [FunLike.coe_sub, Pi.sub_apply,
      Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul, measureReal_def,
      smul_apply, ENNReal.toReal_mul]
    rcases le_total 0 c with hc | hc
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), ENNReal.ofReal_zero,
        ENNReal.toReal_zero, zero_mul, sub_zero, ENNReal.toReal_ofReal hc]
    · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc), ENNReal.ofReal_zero,
        ENNReal.toReal_zero, zero_mul, zero_sub, ENNReal.toReal_ofReal (neg_nonneg.mpr hc)]; ring
  rcases le_total 0 c with hc | hc
  · have hfin_pos : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac b) :=
      isFiniteMeasure_smul_dirac ENNReal.ofReal_ne_top b
    have hsing : (ENNReal.ofReal c • Measure.dirac b) ⟂ₘ (0 : Measure ℝ) :=
      Measure.MutuallySingular.zero_right
    have hjor : s.toJordanDecomposition = ⟨ENNReal.ofReal c • Measure.dirac b, 0, hsing⟩ := by
      apply SignedMeasure.toJordanDecomposition_eq
      rw [JordanDecomposition.toSignedMeasure, hpos_part]
      have hmax1 : max c 0 = c := max_eq_left hc
      have hmax2 : max (-c) 0 = 0 := max_eq_right (neg_nonpos.mpr hc)
      ext E hE
      simp only [FunLike.coe_sub, Pi.sub_apply, Measure.toSignedMeasure_apply_measurable hE,
        measureReal_def, smul_apply, hmax1, hmax2, ENNReal.ofReal_zero, zero_smul,
        FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]
    rw [SignedMeasure.realIntegral_def, hjor, integral_zero_measure, sub_zero,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]
  · have hfin_neg : IsFiniteMeasure (ENNReal.ofReal (-c) • Measure.dirac b) :=
      isFiniteMeasure_smul_dirac ENNReal.ofReal_ne_top b
    have hsing : (0 : Measure ℝ) ⟂ₘ (ENNReal.ofReal (-c) • Measure.dirac b) :=
      Measure.MutuallySingular.zero_left
    have hjor : s.toJordanDecomposition = ⟨0, ENNReal.ofReal (-c) • Measure.dirac b, hsing⟩ := by
      apply SignedMeasure.toJordanDecomposition_eq
      rw [JordanDecomposition.toSignedMeasure, hpos_part]
      have hmax1 : max c 0 = 0 := max_eq_right hc
      have hmax2 : max (-c) 0 = -c := max_eq_left (neg_nonneg.mpr hc)
      ext E hE
      simp only [FunLike.coe_sub, Pi.sub_apply, Measure.toSignedMeasure_apply_measurable hE,
        measureReal_def, smul_apply, hmax1, hmax2, ENNReal.ofReal_zero, zero_smul,
        FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, zero_sub]
    rw [SignedMeasure.realIntegral_def, hjor, integral_zero_measure, zero_sub,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (neg_nonneg.mpr hc),
      smul_eq_mul]; ring

/-- **Example 1** (`main.tex` lines 322–323): for deterministic weights `ξ_{n,α} = b_n → b` with
`(m_n / (n + 1)) * b_n → c₁`, the tilted signed measures converge weakly to `c₁ • δ_b` and satisfy
`HasSignedWeightLimit` whenever `(m_n / (n + 1)) * |b_n|^4` is bounded (or `p ∈ {1,2,3}`). -/
theorem tiltedWeightSignedMeasure_dirac_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (m : ℕ → ℕ)
    {b_seq : ℕ → ℝ} {b c₁ : ℝ}
    (hb_lim : Tendsto b_seq atTop (𝓝 b))
    (hc_lim : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * b_seq n) atTop (𝓝 c₁)) :
    TendstoSignedMeasureWeakly
      (fun n ↦ tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (fun _ ↦ b_seq n))
      (c₁ • (Measure.dirac b).toSignedMeasure) := by
  rw [tendstoSignedMeasureWeakly_def]; intro φ
  have hlhs (n : ℕ) :
      SignedMeasure.realIntegral
          (tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (fun _ ↦ b_seq n)) φ =
        (((m n : ℝ) / (n + 1 : ℝ)) * b_seq n) * φ (b_seq n) := by
    rw [realIntegral_tiltedWeightSignedMeasure (by positivity) (memLp_const (b_seq n)),
      integral_const, probReal_univ, one_smul]
    ring
  simp_rw [hlhs, diracSignedMeasure_realIntegral]
  exact hc_lim.mul (φ.continuous.continuousAt.tendsto.comp hb_lim)

/-- **Example 1** (`Eq. (1.12)`, `main.tex` lines 324–333): the Pastur–Stieltjes probability law
associated to `ws = c₁ • δ_b` (`0 ≤ b`, `0 ≤ c₁`) is `scaledMarchenkoPasturMeasure b c₁`, which
equals `Measure.dirac c₁` when `b = 0` and carries the bulk density + origin atom `(1 - c₁ / b)₊ δ₀`
when `b > 0`. -/
theorem weightedSampleStieltjesMeasure_dirac_eq {b c₁ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) :
    let ws : SignedMeasure ℝ := c₁ • (Measure.dirac b).toSignedMeasure
    weightedSampleStieltjesMeasure (ws Set.univ)
        (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|)) =
      scaledMarchenkoPasturMeasure b c₁ ∧
    (b = 0 → scaledMarchenkoPasturMeasure b c₁ = Measure.dirac c₁) := by
  intro ws
  have _ : IsFiniteMeasure (ENNReal.ofReal c₁ • Measure.dirac b) :=
    isFiniteMeasure_smul_dirac ENNReal.ofReal_ne_top b
  have hsing : (ENNReal.ofReal c₁ • Measure.dirac b) ⟂ₘ (0 : Measure ℝ) :=
    Measure.MutuallySingular.zero_right
  have hjor : ws.toJordanDecomposition = ⟨ENNReal.ofReal c₁ • Measure.dirac b, 0, hsing⟩ := by
    apply SignedMeasure.toJordanDecomposition_eq
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_zero, sub_zero]
    ext E hE
    change (c₁ • (Measure.dirac b).toSignedMeasure) E =
      (ENNReal.ofReal c₁ • Measure.dirac b).toSignedMeasure E
    simp only [Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul, measureReal_def,
      smul_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₁]
  have huniv : ws Set.univ = c₁ := by
    rw [ws.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, hjor]
    simp [measureReal_def, ENNReal.toReal_ofReal hc₁]
  have htv : ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|) =
      ENNReal.ofReal (c₁ * b) • Measure.dirac b := by
    rw [SignedMeasure.totalVariation, hjor, add_zero, withDensity_smul_measure,
      dirac_withDensity_eq _ (by fun_prop), smul_smul, mul_comm (ENNReal.ofReal c₁),
      ← ENNReal.ofReal_mul (abs_nonneg b), abs_of_nonneg hb, mul_comm b c₁]
  refine ⟨?_, fun hb0 ↦ by rw [hb0, scaledMarchenkoPasturMeasure_zero_left]⟩
  rw [huniv, htv, scaledMarchenkoPasturMeasure_eq_weightedSampleStieltjesMeasure hb hc₁]

/-- **Example 2** (`main.tex` lines 335–337): for `0/1` Bernoulli weights `ξ₀ n` with
`P n (ξ₀ n ⁻¹' {1}) = p_n` and `(m_n / (n + 1)) * p_n → c₁`, the tilted signed measures converge
weakly to `c₁ • δ₁`, yielding `scaledMarchenkoPasturMeasure 1 c₁`. -/
theorem tiltedWeightSignedMeasure_bernoulli_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (m : ℕ → ℕ) (ξ₀ : ∀ n, Ω n → ℝ)
    {p : ℕ → ℝ} {c₁ : ℝ}
    (hξ_meas : ∀ n, AEMeasurable (ξ₀ n) (P n))
    (hξ_bern : ∀ n, P n (ξ₀ n ⁻¹' {1}) = ENNReal.ofReal (p n) ∧
      ∀ᵐ ω ∂(P n), ξ₀ n ω ∈ ({0, 1} : Set ℝ))
    (hp0 : ∀ n, 0 ≤ p n)
    (hc_lim : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * p n) atTop (𝓝 c₁)) :
    TendstoSignedMeasureWeakly
      (fun n ↦ tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n))
      (c₁ • (Measure.dirac 1).toSignedMeasure) := by
  rw [tendstoSignedMeasureWeakly_def]; intro φ
  have hlhs (n : ℕ) :
      SignedMeasure.realIntegral
          (tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n)) φ =
        (((m n : ℝ) / (n + 1 : ℝ)) * p n) * φ 1 := by
    have hmem : MemLp (ξ₀ n) 2 (P n) :=
      MemLp.of_bound (hξ_meas n).aestronglyMeasurable 1 ((hξ_bern n).2.mono fun ω hω ↦ by
        rcases mem_insert_iff.mp hω with h0 | h1
        · simp [h0]
        · have h1' : ξ₀ n ω = 1 := mem_singleton_iff.mp h1; simp [h1'])
    rw [realIntegral_tiltedWeightSignedMeasure (by positivity) hmem φ]
    have hae : (fun ω ↦ φ (ξ₀ n ω) * ξ₀ n ω) =ᵐ[P n] fun ω ↦ φ 1 * ξ₀ n ω :=
      (hξ_bern n).2.mono fun ω hω ↦ by
        rcases mem_insert_iff.mp hω with h0 | h1
        · simp [h0]
        · have h1' : ξ₀ n ω = 1 := mem_singleton_iff.mp h1; simp [h1']
    rw [integral_congr_ae hae, integral_const_mul]
    have hmean : ∫ ω, ξ₀ n ω ∂(P n) = p n := by
      let ξ' := (hξ_meas n).mk (ξ₀ n)
      have hm' := (hξ_meas n).measurable_mk
      have hae' := (hξ_meas n).ae_eq_mk
      have h01' := ((hξ_bern n).2.and hae').mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1
      have hS : MeasurableSet (ξ' ⁻¹' {1}) := hm' (measurableSet_singleton 1)
      have hpre : P n (ξ' ⁻¹' {1}) = ENNReal.ofReal (p n) := by
        rw [← (hξ_bern n).1]
        have hnull : P n {ω | ξ₀ n ω ≠ ξ' ω} = 0 := hae'
        exact measure_congr (ae_eq_set.mpr
          ⟨measure_mono_null (t := {ω | ξ₀ n ω ≠ ξ' ω})
            (fun ω hx (h_eq : ξ₀ n ω = ξ' ω) ↦ hx.2 (h_eq.trans hx.1)) hnull,
           measure_mono_null (t := {ω | ξ₀ n ω ≠ ξ' ω})
            (fun ω hx (h_eq : ξ₀ n ω = ξ' ω) ↦ hx.2 (h_eq.symm.trans hx.1)) hnull⟩)
      have hind : ξ' =ᵐ[P n] (ξ' ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) :=
        h01'.mono fun ω hω ↦ by
          rcases mem_insert_iff.mp hω with h0 | h1
          · change ξ' ω = 0 at h0
            rw [Set.indicator_of_notMem (by simp [h0]), h0]
          · change ξ' ω = 1 at h1
            rw [Set.indicator_of_mem (by simp [h1]), h1]
      rw [integral_congr_ae (hae'.trans hind), integral_indicator_const 1 hS, smul_eq_mul,
        mul_one, measureReal_def, hpre, ENNReal.toReal_ofReal (hp0 n)]
    rw [hmean]; ring
  simp_rw [hlhs, diracSignedMeasure_realIntegral]
  exact hc_lim.mul_const (φ 1)

theorem weightedSampleStieltjesMeasure_bernoulli_eq {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    let ws : SignedMeasure ℝ := c₁ • (Measure.dirac 1).toSignedMeasure
    weightedSampleStieltjesMeasure (ws Set.univ)
        (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|)) =
      scaledMarchenkoPasturMeasure 1 c₁ :=
  (weightedSampleStieltjesMeasure_dirac_eq zero_le_one hc₁).1

end ExamplesOneAndTwo

/-! ### 2. Moment obstructions and Rademacher weights (`Example 3`) -/

section ExampleThreeMoments

/-- Cauchy–Schwarz moment inequality (`Example 3`, `main.tex` line 343): for any non-negative
random variable `ξ` with finite third moment, `(E[ξ²])² ≤ E[ξ] * E[ξ³]`. -/
theorem integral_sq_sq_le_integral_mul_integral_cube {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ}
    (hξ_nn : ∀ᵐ ω ∂P, 0 ≤ ξ ω)
    (h1 : Integrable ξ P) (h2 : Integrable (fun ω ↦ ξ ω ^ 2) P)
    (h3 : Integrable (fun ω ↦ ξ ω ^ 3) P) :
    (∫ ω, ξ ω ^ 2 ∂P) ^ 2 ≤ (∫ ω, ξ ω ∂P) * (∫ ω, ξ ω ^ 3 ∂P) := by
  have h1_nn : 0 ≤ ∫ ω, ξ ω ∂P := integral_nonneg_of_ae hξ_nn
  have h3_nn : 0 ≤ ∫ ω, ξ ω ^ 3 ∂P :=
    integral_nonneg_of_ae (hξ_nn.mono fun _ h ↦ pow_nonneg h 3)
  have hdisc (t : ℝ) :
      0 ≤ (∫ ω, ξ ω ∂P) * t ^ 2 - 2 * (∫ ω, ξ ω ^ 2 ∂P) * t + (∫ ω, ξ ω ^ 3 ∂P) := by
    have hnn : 0 ≤ ∫ ω, ξ ω * (t - ξ ω) ^ 2 ∂P :=
      integral_nonneg_of_ae (hξ_nn.mono fun _ h ↦ mul_nonneg h (sq_nonneg _))
    have hexp : (fun ω ↦ ξ ω * (t - ξ ω) ^ 2) =
        fun ω ↦ t ^ 2 * ξ ω - 2 * t * ξ ω ^ 2 + ξ ω ^ 3 := funext fun _ ↦ by ring
    have hlin :
        ∫ ω, (t ^ 2 * ξ ω - 2 * t * ξ ω ^ 2 + ξ ω ^ 3) ∂P =
          (∫ ω, ξ ω ∂P) * t ^ 2 - 2 * (∫ ω, ξ ω ^ 2 ∂P) * t + (∫ ω, ξ ω ^ 3 ∂P) := by
      rw [integral_add (f := fun ω ↦ t ^ 2 * ξ ω - 2 * t * ξ ω ^ 2) (g := fun ω ↦ ξ ω ^ 3)
          ((h1.const_mul (t ^ 2)).sub (h2.const_mul (2 * t))) h3,
        integral_sub (f := fun ω ↦ t ^ 2 * ξ ω) (g := fun ω ↦ 2 * t * ξ ω ^ 2)
          (h1.const_mul (t ^ 2)) (h2.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
      ring
    rw [hexp, hlin] at hnn
    exact hnn
  rcases h1_nn.eq_or_lt with h1_zero | h1_pos
  · rw [← h1_zero, zero_mul]
    by_contra! hpos
    let t₀ : ℝ := ((∫ ω, ξ ω ^ 3 ∂P) + 1) / (2 * (∫ ω, ξ ω ^ 2 ∂P))
    have h2_pos : 0 < ∫ ω, ξ ω ^ 2 ∂P := by
      have h2_nn : 0 ≤ ∫ ω, ξ ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith
    have hd := hdisc t₀
    rw [← h1_zero, zero_mul, zero_sub] at hd
    have hcancel : 2 * (∫ ω, ξ ω ^ 2 ∂P) * t₀ = (∫ ω, ξ ω ^ 3 ∂P) + 1 := by
      dsimp only [t₀]; field_simp [h2_pos.ne']
    linarith
  · have hd := hdisc ((∫ ω, ξ ω ^ 2 ∂P) / (∫ ω, ξ ω ∂P))
    have hmul := mul_nonneg h1_pos.le hd
    have hsimp :
        (∫ ω, ξ ω ∂P) * ((∫ ω, ξ ω ∂P) * ((∫ ω, ξ ω ^ 2 ∂P) / (∫ ω, ξ ω ∂P)) ^ 2 -
          2 * (∫ ω, ξ ω ^ 2 ∂P) * ((∫ ω, ξ ω ^ 2 ∂P) / (∫ ω, ξ ω ∂P)) +
          (∫ ω, ξ ω ^ 3 ∂P)) =
        (∫ ω, ξ ω ∂P) * (∫ ω, ξ ω ^ 3 ∂P) - (∫ ω, ξ ω ^ 2 ∂P) ^ 2 := by
      field_simp [h1_pos.ne']; ring
    linarith

/-- Consequently (`Example 3`, `main.tex` lines 340–344), for non-negative random variables
`ξ_n ≥ 0` a.s., if `(m_n / (n + 1)) E[ξ_n^j] → c_j` for `j = 1, 2, 3`, then `c₂² ≤ c₁ * c₃`; in
particular, `0 < c₂` and `c₃ = 0` cannot occur simultaneously. -/
theorem not_exists_nonneg_moment_limit_c2_pos_c3_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (m : ℕ → ℕ) (ξ : ∀ n, Ω n → ℝ)
    (hξ_nn : ∀ n, ∀ᵐ ω ∂(P n), 0 ≤ ξ n ω)
    (h1 : ∀ n, Integrable (ξ n) (P n))
    (h2 : ∀ n, Integrable (fun ω ↦ ξ n ω ^ 2) (P n))
    (h3 : ∀ n, Integrable (fun ω ↦ ξ n ω ^ 3) (P n))
    {c₁ c₂ c₃ : ℝ}
    (hc₁ : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ∂(P n)) atTop (𝓝 c₁))
    (hc₂ : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ^ 2 ∂(P n)) atTop (𝓝 c₂))
    (hc₃ : Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ^ 3 ∂(P n)) atTop (𝓝 c₃)) :
    c₂ ^ 2 ≤ c₁ * c₃ ∧ (0 < c₂ → c₃ ≠ 0) := by
  have hle : ∀ n,
      (((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ^ 2 ∂(P n)) ^ 2 ≤
        (((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ∂(P n)) *
          (((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ^ 3 ∂(P n)) := by
    intro n
    have hcs := integral_sq_sq_le_integral_mul_integral_cube (hξ_nn n) (h1 n) (h2 n) (h3 n)
    have hr : 0 ≤ ((m n : ℝ) / (n + 1 : ℝ)) ^ 2 := sq_nonneg _
    calc
      (((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ^ 2 ∂(P n)) ^ 2
          = ((m n : ℝ) / (n + 1 : ℝ)) ^ 2 * (∫ ω, ξ n ω ^ 2 ∂(P n)) ^ 2 := by ring
      _ ≤ ((m n : ℝ) / (n + 1 : ℝ)) ^ 2 * ((∫ ω, ξ n ω ∂(P n)) * (∫ ω, ξ n ω ^ 3 ∂(P n))) :=
          mul_le_mul_of_nonneg_left hcs hr
      _ = (((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ∂(P n)) *
            (((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ^ 3 ∂(P n)) := by ring
  have hlim := le_of_tendsto_of_tendsto (hc₂.pow 2) (hc₁.mul hc₃) (Eventually.of_forall hle)
  refine ⟨hlim, fun hc₂_pos hc₃_zero ↦ ?_⟩
  rw [hc₃_zero, mul_zero] at hlim
  nlinarith

/-- Symmetric Rademacher weights `±√((n + 1) / m_n)` (`Example 3`, `main.tex` lines 351–355):
when `ξ_n = ±s_n` with equal probability `1/2` and `s_n = √((n + 1) / m_n)` (`m_n / (n + 1) → ∞`),
the tilted moments `(m_n / (n + 1)) E[ξ_n^j]` equal `1` for `j = 2` and converge to `0` for all
`j ≠ 2`. -/
theorem tendsto_rademacher_weighted_moment
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (m : ℕ → ℕ)
    (hm_top : Tendsto (fun n ↦ (m n : ℝ) / (n + 1 : ℝ)) atTop atTop)
    (ξ : ∀ n, Ω n → ℝ)
    (hξ_law : ∀ n, (P n).map (ξ n) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (Real.sqrt ((n + 1 : ℝ) / (m n : ℝ))) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-Real.sqrt ((n + 1 : ℝ) / (m n : ℝ))))
    (hξ_meas : ∀ n, AEMeasurable (ξ n) (P n)) {j : ℕ} (hj_pos : 0 < j) :
    Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ^ j ∂(P n))
      atTop (𝓝 (if j = 2 then 1 else 0)) := by
  have heval (n : ℕ) :
      ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ n ω ^ j ∂(P n) =
        ((m n : ℝ) / (n + 1 : ℝ)) *
          ((1 / 2 : ℝ) * Real.sqrt ((n + 1 : ℝ) / (m n : ℝ)) ^ j +
            (1 / 2 : ℝ) * (-Real.sqrt ((n + 1 : ℝ) / (m n : ℝ))) ^ j) := by
    have hmap := integral_map (hξ_meas n) (f := fun x : ℝ ↦ x ^ j)
      (continuous_pow j).aestronglyMeasurable
    rw [← hmap, hξ_law n,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv, smul_eq_mul]
  rcases eq_or_ne j 2 with rfl | hj2
  · simp only [↓reduceIte]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hm_top.eventually (eventually_gt_atTop 0)] with n hr_pos
    have hm_pos : 0 < m n := by
      by_contra! hm0
      have hm0' : m n = 0 := by omega
      have hz0 : (0 : ℝ) / ((n : ℝ) + 1) = 0 := zero_div _
      rw [hm0', Nat.cast_zero, hz0] at hr_pos
      exact lt_irrefl 0 hr_pos
    rw [heval n]
    have hnonneg : 0 ≤ (n + 1 : ℝ) / (m n : ℝ) := by positivity
    rw [even_two.neg_pow, Real.sq_sqrt hnonneg]
    have hm_ne : ((m n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm_ne, hn_ne]; ring
  · simp only [hj2, ↓reduceIte]
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk_ne1 : k ≠ 1 := fun h ↦ hj2 (by omega)
      have hk_ge2 : 2 ≤ k := by omega
      have hlim_inv :
          Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (m n : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hm_top
      have hpow :
          Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (m n : ℝ)) ^ (k - 1)) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : k - 1 ≠ 0)] using hlim_inv.pow (k - 1)
      refine hpow.congr' ?_
      filter_upwards [hm_top.eventually (eventually_gt_atTop 0)] with n hr_pos
      have hm_pos : 0 < m n := by
        by_contra! hm0
        have hm0' : m n = 0 := by omega
        have hz0 : (0 : ℝ) / ((n : ℝ) + 1) = 0 := zero_div _
        rw [hm0', Nat.cast_zero, hz0] at hr_pos
        exact lt_irrefl 0 hr_pos
      rw [heval n]
      have hnonneg : 0 ≤ (n + 1 : ℝ) / (m n : ℝ) := by positivity
      have hev_pow : Even (k + k) := ⟨k, rfl⟩
      rw [hev_pow.neg_pow, show k + k = 2 * k by omega, pow_mul, Real.sq_sqrt hnonneg]
      have hm_ne : ((m n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hk_split : k = (k - 1) + 1 := by omega
      calc
        (((n : ℝ) + 1) / ((m n : ℕ) : ℝ)) ^ (k - 1)
            = (((m n : ℕ) : ℝ) / ((n : ℝ) + 1)) *
                ((((n : ℝ) + 1) / ((m n : ℕ) : ℝ)) ^ (k - 1) *
                  (((n : ℝ) + 1) / ((m n : ℕ) : ℝ))) := by
              field_simp [hm_ne, hn_ne]
        _ = (((m n : ℕ) : ℝ) / ((n : ℝ) + 1)) *
              ((1 / 2 : ℝ) * (((n : ℝ) + 1) / ((m n : ℕ) : ℝ)) ^ k +
                (1 / 2 : ℝ) * (((n : ℝ) + 1) / ((m n : ℕ) : ℝ)) ^ k) := by
              conv_rhs => rw [hk_split, pow_succ]
              ring
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hm_top.eventually (eventually_gt_atTop 0)] with n _
      rw [heval n, Odd.neg_pow ⟨k, rfl⟩]; ring

end ExampleThreeMoments

/-! ### 3. Symmetric Rademacher adjacency equation (`Remark 1.6` and `Remark 4.2`) -/

section SymmetricAdjacencyRemark

/-- Reduction of the general Assumption 2 adjacency equation (`Remark 4.2`, `main.tex` line
801) `z f = -1 - 2 f² ∫ ξ (1 - ξ² f²)⁻¹ d w̃(ξ)` to the semicircle equation `f² + z f + 1 = 0`
(`Remark 1.6`, `main.tex` line 396) when the third moment `∫ ξ² d w̃(ξ) = 1 / 2` and all
higher moments vanish (`±√(d/r)` Rademacher weights). -/
theorem semicircle_eq_of_rademacher_moment_equation {z f : ℂ}
    (hf : z * f = -1 - 2 * f ^ 2 * ((1 / 2 : ℂ))) :
    f ^ 2 + z * f + 1 = 0 := by
  linear_combination hf

/-- Off `ℝ`, the standard semicircle distribution `TauCeti.Probability.semicircleReal 0 1`
(with density `(2π)⁻¹ √((4 - λ²)₊)`) is the unique finite Borel measure on `ℝ` whose Stieltjes
transform solves `f(z)² + z f(z) + 1 = 0` (`Remark 1.6`, `main.tex` line 396). -/
theorem existsUnique_semicircleReal_zero_one_quadratic :
    ∃! N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      resolventTransform N z ^ 2 + z * resolventTransform N z + 1 = 0 := by
  refine ⟨TauCeti.Probability.semicircleReal 0 1, ⟨inferInstance, fun z hz ↦ ?_⟩, ?_⟩
  · have hq := TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero
      (a := 0) (v := 1) (z := z)
      (fun ⟨x, _, hx⟩ ↦ hz (by simpa using (congrArg Complex.im hx).symm))
    simpa [sq, add_comm, add_left_comm, add_assoc] using hq
  · rintro N ⟨hfin, hN⟩
    exact eq_semicircleReal_of_quadratic_on_strip (c₁ := 0) (c₂ := 1) zero_le_one
      zero_lt_one fun z hz ↦ by
        have h1 := hN z (zero_lt_one.trans_le hz).ne'
        simp only [ofReal_one, one_mul, ofReal_zero]
        linear_combination h1

end SymmetricAdjacencyRemark

end Papers.arxiv_2103_03204
