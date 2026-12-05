module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v1),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.ErrataWitnessesStructural
public import Papers.arxiv_2112_09959.SampleMeanConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Constructive Counterexample Witnesses for Errata 3–4 (`arXiv:2112.09959v1`)

Machine-checked counterexamples on canonical carriers witnessing the finite-sample concentration
errata in Section 3 and Appendix B of `arXiv:2112.09959v1` (Errata 1–2 live in
`ErrataWitnessesStructural.lean`; Errata 5–9 live in `ErrataWitnessesRisk.lean`):

3. **`errata3_lemma5_proxy_bound_false`**: Lemma 5 (`lemma:sample-mean`, `arxiv.tex:1403–1420`)
   fails with the claimed bound `C ≤ σ / √‖S‖` when `λ_min(S) < ‖S‖`.
4. **`errata4_lemma6_uncentered_bound_false_large_mu`**: uncentered Lemma 6 (`lemma:sample-cov`,
   `arxiv.tex:1443–1450`) cannot hold with universal constants independent of `‖μ‖`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2112_09959

private lemma pi1_eval0_real_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {A : Set (Fin 1 → α)} {B : Set α} (hBm : MeasurableSet B)
    (hAB : A ⊆ (fun ω : Fin 1 → α ↦ ω 0) ⁻¹' B) :
    (Measure.pi fun _ : Fin 1 ↦ P).real A ≤ P.real B := by
  have hp := measurePreserving_eval (fun _ : Fin 1 ↦ P) (0 : Fin 1)
  calc (Measure.pi fun _ : Fin 1 ↦ P).real A
      ≤ (Measure.pi fun _ : Fin 1 ↦ P).real ((fun ω : Fin 1 → α ↦ ω 0) ⁻¹' B) :=
        measureReal_mono hAB
    _ = ((Measure.pi fun _ : Fin 1 ↦ P).map (Function.eval 0)).real B := by
        rw [Measure.real, Measure.real, Measure.map_apply hp.measurable hBm]
    _ = P.real B := by rw [hp.map_eq]

/-! ### Erratum 3: Lemma 5 whitening variance proxy (`arxiv.tex:1403–1420`) -/

private lemma nu1_mgf_le (t : ℝ) :
    (4999 / 5000 : ℝ) + (1 / 5000 : ℝ) * Real.cosh (4 * t) ≤ Real.exp (t ^ 2 / 2) := by
  have hexp4 : Real.exp 4 < 55 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 2.72))
      (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hexp8 : Real.exp 8 < 3026 := by
    rw [show (8 : ℝ) = (2 : ℕ) * 4 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ hexp4 (Real.exp_pos 4).le (by norm_num)).trans (by norm_num)
  have hcb : ∀ B : ℝ, |4 * t| ≤ B → Real.cosh (4 * t) ≤ (Real.exp B + 1) / 2 := fun B hB ↦ by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr hB, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (4 * t)))]
  rcases le_or_gt |t| (1 / 4 : ℝ) with h1 | h1
  · have hsq : t ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hdiv := Real.exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ 8 * t ^ 2)
      (by linarith : 8 * t ^ 2 < 1)
    have hc : Real.cosh (4 * t) ≤ 1 + 16 * t ^ 2 := (Real.cosh_le_exp_half_sq (4 * t)).trans
      (by rw [show (4 * t) ^ 2 / 2 = 8 * t ^ 2 by ring]
          exact hdiv.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg t])))
    linarith [sq_nonneg t, Real.add_one_le_exp (t ^ 2 / 2)]
  · rcases le_or_gt |t| 1 with h2 | h2
    · have hc := hcb 4 (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
      have ht2 : (1 / 16 : ℝ) < t ^ 2 := by
        have := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero; rw [sq_abs] at this; linarith
      linarith [Real.add_one_le_exp (t ^ 2 / 2)]
    · rcases le_or_gt |t| 2 with h3 | h3
      · have hc := hcb 8 (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
        have ht2 : (1 : ℝ) < t ^ 2 := by
          have := pow_lt_pow_left₀ h2 zero_le_one two_ne_zero; rw [sq_abs] at this; linarith
        linarith [Real.add_one_le_exp (t ^ 2 / 2)]
      · have ht2 : (4 : ℝ) < t ^ 2 := by
          have := pow_lt_pow_left₀ h3 (by norm_num) two_ne_zero; rw [sq_abs] at this; linarith
        have hc : Real.cosh (4 * t) ≤ Real.exp 8 * Real.exp (t ^ 2 / 2) := by
          rw [← Real.cosh_abs, Real.cosh_eq, ← Real.exp_add, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have hq : 4 * |t| ≤ 8 + t ^ 2 / 2 := by nlinarith [sq_nonneg (|t| - 4), sq_abs t]
          have hneg : -(4 * |t|) ≤ 8 + t ^ 2 / 2 := by linarith [abs_nonneg t, sq_nonneg t]
          linarith [Real.exp_le_exp.mpr hq, Real.exp_le_exp.mpr hneg]
        have hexp_pos := Real.exp_pos (t ^ 2 / 2)
        linarith [Real.add_one_le_exp (t ^ 2 / 2), show (1 / 5000 : ℝ) * Real.cosh (4 * t) ≤
          (1513 / 2500 : ℝ) * Real.exp (t ^ 2 / 2) by nlinarith]

private def errata3Coords (i : Fin 401) : Measure ℝ :=
  if i = 0 then ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-1)
  else ((4999 / 5000 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 +
    ((1 / 10000 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 4 +
    ((1 / 10000 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-4)

private lemma errata3Coords_measure (i : Fin 401) {s : Set ℝ} (hs : MeasurableSet s) :
    errata3Coords i s = if i = 0 then
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 1 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (-1)
      else ((4999 / 5000 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 0 +
        ((1 / 10000 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 4 +
        ((1 / 10000 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (-4) := by
  dsimp only [errata3Coords]; split_ifs <;> simp [Measure.dirac_apply' _ hs]

private lemma isProb_errata3Coords (i : Fin 401) : IsProbabilityMeasure (errata3Coords i) := by
  refine ⟨?_⟩; rw [errata3Coords_measure i MeasurableSet.univ]; split_ifs
  · simp only [Set.indicator_univ, Pi.one_apply, mul_one]; exact nnreal_sum2_eq_one (by norm_num)
  · simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.eq (by norm_num))

private lemma errata3Coords_integral (i : Fin 401) (f : ℝ → ℝ) :
    ∫ x, f x ∂(errata3Coords i) = if i = 0 then (1 / 2 : ℝ) * f 1 + (1 / 2) * f (-1)
      else (4999 / 5000) * f 0 + (1 / 10000) * f 4 + (1 / 10000) * f (-4) := by
  have hi : ∀ (a : ℝ) (c : ℝ≥0), Integrable f ((c : ℝ≥0∞) • Measure.dirac a) :=
    fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  dsimp only [errata3Coords]; split_ifs
  · simp only [integral_add_measure (hi 1 _) (hi (-1) _), integral_smul_measure, integral_dirac,
      ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]
  · simp only [integral_add_measure ((hi 0 _).add_measure (hi 4 _)) (hi (-4) _),
      integral_add_measure (hi 0 _) (hi 4 _), integral_smul_measure, integral_dirac,
      ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]

private lemma errata3_diag_props :
    let d : Fin 401 → ℝ := fun i ↦ if i = 0 then 1 else 16 / 5000
    (Matrix.diagonal d).PosDef ∧ ‖Matrix.diagonal d‖ = 1 ∧
      (Matrix.diagonal d).trace = 57 / 25 := by
  intro d; refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; by_cases h : i = j <;> simp [h, Ne.symm], fun x hx ↦ ?_⟩
    have hpos : ∀ i : Fin 401, 0 < d i := fun i ↦ by dsimp [d]; split_ifs <;> norm_num
    rcases (by by_contra hall; push Not at hall; exact hx (funext hall) : ∃ i, x i ≠ 0)
      with ⟨i₀, hi₀⟩
    rw [show star x ⬝ᵥ (Matrix.diagonal d) *ᵥ x = ∑ i : Fin 401, d i * x i ^ 2 by
      simp only [dotProduct, star_trivial, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hpos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩
  · rw [Matrix.l2_opNorm_def]; refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      change ‖((Matrix.diagonal d) *ᵥ x.ofLp) i‖ ^ 2 ≤ ‖x i‖ ^ 2
      rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hd1 : d i ^ 2 ≤ 1 := by dsimp [d]; split_ifs <;> norm_num
      nlinarith [sq_nonneg (x i)]
    · let e0 : EuclideanSpace ℝ (Fin 401) := EuclideanSpace.single 0 (1 : ℝ)
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hde0 : (Matrix.diagonal d).toEuclideanLin e0 = e0 := by
        ext i; change ((Matrix.diagonal d) *ᵥ e0.ofLp) i = e0 i
        rw [Matrix.mulVec_diagonal]; by_cases hi : i = 0 <;> simp [d, e0, hi]
      have hop := (Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap.le_opNorm e0
      change ‖(Matrix.diagonal d).toEuclideanLin e0‖ ≤
        ‖(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap‖ * ‖e0‖ at hop
      rw [hde0, he0, mul_one] at hop; exact hop
  · rw [Matrix.trace_diagonal, Fin.sum_univ_succ]; simp [d, Fin.succ_ne_zero]; norm_num

private abbrev errata3ToE : (Fin 401 → ℝ) → EuclideanSpace ℝ (Fin 401) := WithLp.toLp 2

private lemma errata3ToE_cont : Continuous errata3ToE :=
  PiLp.continuous_toLp 2 (fun _ : Fin 401 ↦ ℝ)

private def errata3Qpi : Measure (Fin 401 → ℝ) :=
  have _ := isProb_errata3Coords
  Measure.pi errata3Coords

private def errata3P : Measure (EuclideanSpace ℝ (Fin 401)) := errata3Qpi.map errata3ToE

private lemma errata3Qpi_prob : IsProbabilityMeasure errata3Qpi := by
  have _ := isProb_errata3Coords
  exact show IsProbabilityMeasure (Measure.pi errata3Coords) from inferInstance

private lemma errata3P_prob : IsProbabilityMeasure errata3P :=
  have _ := errata3Qpi_prob
  (Measure.isProbabilityMeasure_map_iff errata3ToE_cont.measurable.aemeasurable).mpr ‹_›

private lemma errata3_ae_box :
    (∀ᵐ y ∂errata3Qpi, y ∈ Set.univ.pi (fun _ : Fin 401 ↦ Set.Icc (-4 : ℝ) 4)) ∧
      ∀ y ∈ Set.univ.pi (fun _ : Fin 401 ↦ Set.Icc (-4 : ℝ) 4),
        ‖errata3ToE y‖ ≤ 4 * Real.sqrt 401 := by
  have _ := isProb_errata3Coords; have _ := errata3Qpi_prob
  let box : Set (Fin 401 → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (-4 : ℝ) 4)
  have hbox : errata3Qpi box = 1 := by
    dsimp only [errata3Qpi]
    rw [Measure.pi_pi]; refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [errata3Coords_measure i measurableSet_Icc]; split_ifs
    · simp only [Set.indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Icc (-4) 4),
        Set.indicator_of_mem (by norm_num : (-1 : ℝ) ∈ Set.Icc (-4) 4), Pi.one_apply, mul_one]
      exact nnreal_sum2_eq_one (by norm_num)
    · simp only [Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc (-4) 4),
        Set.indicator_of_mem (by norm_num : (4 : ℝ) ∈ Set.Icc (-4) 4),
        Set.indicator_of_mem (by norm_num : (-4 : ℝ) ∈ Set.Icc (-4) 4), Pi.one_apply, mul_one]
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.eq (by norm_num))
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [ae_iff]; change errata3Qpi boxᶜ = 0
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      (measure_ne_top errata3Qpi _), measure_univ, hbox, tsub_self]
  · rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 401, ‖(errata3ToE y).ofLp i‖ ^ 2 ≤ 16 * 401 :=
      calc ∑ i : Fin 401, ‖(errata3ToE y).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin 401, (16 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hyi := hy i (Set.mem_univ i); rw [Real.norm_eq_abs, sq_abs]
            change (y i) ^ 2 ≤ 16; nlinarith [hyi.1, hyi.2]
        _ = 16 * 401 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    exact (Real.sqrt_le_sqrt hsum).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])

private lemma errata3P_mem_M2 : errata3P ∈ M2 401 :=
  have _ := errata3Qpi_prob
  ⟨errata3P_prob,
    (memLp_map_measure_iff aestronglyMeasurable_id errata3ToE_cont.measurable.aemeasurable).mpr
      (MemLp.of_bound errata3ToE_cont.aestronglyMeasurable (4 * Real.sqrt 401)
        (errata3_ae_box.1.mono errata3_ae_box.2))⟩

private lemma errata3P_coord_zero (i : Fin 401) :
    ∫ x : EuclideanSpace ℝ (Fin 401), x i ∂errata3P = 0 := by
  have _ := isProb_errata3Coords
  have hpres := measurePreserving_eval errata3Coords i
  dsimp only [errata3P]
  rw [integral_map errata3ToE_cont.measurable.aemeasurable (by fun_prop)]
  change ∫ y : Fin 401 → ℝ, id (y i) ∂(Measure.pi errata3Coords) = 0
  rw [← integral_map hpres.measurable.aemeasurable continuous_id.aestronglyMeasurable,
    hpres.map_eq, errata3Coords_integral i id]
  split_ifs <;> norm_num

private lemma errata3P_mean0 : ∫ x, x ∂errata3P = 0 := by
  have _ := isProb_errata3Coords
  change ∫ x, id x ∂errata3P = 0; dsimp only [errata3P]
  rw [integral_map errata3ToE_cont.measurable.aemeasurable continuous_id.aestronglyMeasurable]
  change ∫ y : Fin 401 → ℝ, errata3ToE y ∂(Measure.pi errata3Coords) = 0
  have hci : ∀ i : Fin 401,
      Integrable (fun y : Fin 401 → ℝ ↦ (errata3ToE y) i) (Measure.pi errata3Coords) :=
    fun i ↦ (measurePreserving_eval errata3Coords i).integrable_comp_of_integrable (g := id)
      (by have hi : ∀ (a : ℝ) (c : ℝ≥0), Integrable id ((c : ℝ≥0∞) • Measure.dirac a) :=
            fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
          dsimp only [errata3Coords]; split_ifs
          exacts [(hi 1 _).add_measure (hi (-1) _),
            ((hi 0 _).add_measure (hi 4 _)).add_measure (hi (-4) _)])
  ext i; rw [eval_integral_piLp hci i]
  have hcz := errata3P_coord_zero i; dsimp only [errata3P, errata3Qpi] at hcz
  rw [integral_map errata3ToE_cont.measurable.aemeasurable (by fun_prop)] at hcz
  simpa [errata3ToE] using hcz

private lemma errata3P_subG : IsSubGaussianDist 1 errata3P := by
  have _ := isProb_errata3Coords; have _ := errata3Qpi_prob
  refine ⟨errata3P_mem_M2, zero_le_one, fun z ↦ ⟨?_, ?_⟩⟩
  · rw [errata3P_mean0]; simp_rw [sub_zero]; dsimp only [errata3P]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 401) ↦ Real.exp ⟪z, x⟫) := by fun_prop
    refine (integrable_map_measure hcont.aestronglyMeasurable
        errata3ToE_cont.measurable.aemeasurable).mpr
      (Integrable.of_bound (hcont.comp errata3ToE_cont).aestronglyMeasurable
        (Real.exp (‖z‖ * (4 * Real.sqrt 401))) ?_)
    filter_upwards [errata3_ae_box.1] with y hy
    dsimp only [Function.comp_def]; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((real_inner_le_norm z (errata3ToE y)).trans
      (mul_le_mul_of_nonneg_left (errata3_ae_box.2 y hy) (norm_nonneg z)))
  · rw [errata3P_mean0]; simp_rw [sub_zero]; dsimp only [errata3P]
    rw [integral_map errata3ToE_cont.measurable.aemeasurable (by fun_prop)]
    change ∫ y : Fin 401 → ℝ, Real.exp ⟪z, errata3ToE y⟫ ∂(Measure.pi errata3Coords) ≤ _
    have hprod_fn : (fun y : Fin 401 → ℝ ↦ Real.exp ⟪z, errata3ToE y⟫) =
        fun y ↦ ∏ i : Fin 401, Real.exp (z i * y i) := by
      ext y; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, errata3ToE,
        Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
    rw [hprod_fn, MeasureTheory.integral_fintype_prod_eq_prod (fun i x ↦ Real.exp (z i * x))]
    have hmgf : ∀ i : Fin 401,
        ∫ x, Real.exp (z i * x) ∂(errata3Coords i) ≤ Real.exp ((z i) ^ 2 / 2) := fun i ↦ by
      rw [errata3Coords_integral i]; split_ifs
      · calc (1 / 2 : ℝ) * Real.exp (z i * 1) + (1 / 2) * Real.exp (z i * (-1))
            = Real.cosh (z i) := by rw [Real.cosh_eq, mul_one, mul_neg_one]; ring
          _ ≤ Real.exp ((z i) ^ 2 / 2) := Real.cosh_le_exp_half_sq (z i)
      · rw [show (4999 / 5000 : ℝ) * Real.exp (z i * 0) + (1 / 10000) * Real.exp (z i * 4) +
            (1 / 10000) * Real.exp (z i * (-4)) =
            4999 / 5000 + (1 / 5000) * Real.cosh (4 * z i) by
          rw [mul_zero, Real.exp_zero, Real.cosh_eq, show z i * 4 = 4 * z i by ring,
            show z i * (-4) = -(4 * z i) by ring]; ring]
        exact nu1_mgf_le (z i)
    calc ∏ i : Fin 401, ∫ x, Real.exp (z i * x) ∂(errata3Coords i)
        ≤ ∏ i : Fin 401, Real.exp ((z i) ^ 2 / 2) := Finset.prod_le_prod₀
          (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun i _ ↦ hmgf i
      _ = Real.exp (∑ i : Fin 401, (z i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2 * 1) := by
          congr 1; rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div]; ring

private lemma errata3P_cov :
    TauCeti.covMatrix errata3P =
      Matrix.diagonal (fun i : Fin 401 ↦ if i = 0 then 1 else 16 / 5000) := by
  have _ := isProb_errata3Coords
  let d : Fin 401 → ℝ := fun i ↦ if i = 0 then 1 else 16 / 5000
  ext i j; rw [TauCeti.covMatrix_apply, covariance, errata3P_coord_zero i, errata3P_coord_zero j]
  simp_rw [sub_zero]; dsimp only [errata3P]
  rw [integral_map errata3ToE_cont.measurable.aemeasurable (by fun_prop)]
  change ∫ y : Fin 401 → ℝ, y i * y j ∂(Measure.pi errata3Coords) = Matrix.diagonal d i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq]; have hp := measurePreserving_eval errata3Coords i
    change ∫ y : Fin 401 → ℝ, (fun x : ℝ ↦ x * x) (y i) ∂(Measure.pi errata3Coords) = d i
    rw [← integral_map hp.measurable.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ x * x).aestronglyMeasurable, hp.map_eq,
      errata3Coords_integral i (fun x ↦ x * x)]
    dsimp [d]; split_ifs <;> norm_num
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hp := TauCeti.measurePreserving_eval_pair errata3Coords hij
    change ∫ y : Fin 401 → ℝ, (fun p : ℝ × ℝ ↦ p.1 * p.2) (y i, y j)
      ∂(Measure.pi errata3Coords) = 0
    rw [← integral_map hp.measurable.aemeasurable
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2).aestronglyMeasurable, hp.map_eq]
    change ∫ y : ℝ × ℝ, id y.1 * id y.2 ∂((errata3Coords i).prod (errata3Coords j)) = 0
    rw [MeasureTheory.integral_prod_mul]; simp only [id_eq, errata3Coords_integral]
    split_ifs <;> norm_num

private lemma errata3P_good_lt :
    errata3P.real {x : EuclideanSpace ℝ (Fin 401) | ‖x‖ < 4} < 1 - 1 / 20 := by
  have _ := isProb_errata3Coords; have _ := errata3P_prob
  let suppSet : Set (EuclideanSpace ℝ (Fin 401)) :=
    {x | ∀ i : Fin 401, i ≠ 0 → x i ∈ ({-4, 0, 4} : Set ℝ)}
  let zeroTail : Set (EuclideanSpace ℝ (Fin 401)) := {x | ∀ i : Fin 401, i ≠ 0 → x i = 0}
  have htail_m : ∀ (s : Set ℝ), MeasurableSet s →
      MeasurableSet {x : EuclideanSpace ℝ (Fin 401) | ∀ i : Fin 401, i ≠ 0 → x i ∈ s} :=
    fun s hs ↦ by
      rw [show {x : EuclideanSpace ℝ (Fin 401) | ∀ i : Fin 401, i ≠ 0 → x i ∈ s} =
          ⋂ i : Fin 401, ⋂ (_ : i ≠ 0),
            (fun x : EuclideanSpace ℝ (Fin 401) ↦ x i) ⁻¹' s by ext x; simp]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ hs.preimage (by fun_prop)
  have htail_prob : ∀ (s : Set ℝ), MeasurableSet s →
      errata3P.real {x : EuclideanSpace ℝ (Fin 401) | ∀ i : Fin 401, i ≠ 0 → x i ∈ s} =
        (errata3Coords 1 s).toReal ^ 400 := fun s hs ↦ by
    let T : Set (EuclideanSpace ℝ (Fin 401)) := {x | ∀ i : Fin 401, i ≠ 0 → x i ∈ s}
    let piT : Set (Fin 401 → ℝ) := Set.univ.pi (fun i : Fin 401 ↦ if i = 0 then Set.univ else s)
    have hpre : errata3ToE ⁻¹' T = piT := by ext y; simp [T, piT, errata3ToE]
    dsimp only [errata3P]
    rw [Measure.real, Measure.map_apply errata3ToE_cont.measurable (htail_m s hs), hpre]
    change ((Measure.pi errata3Coords) piT).toReal = _
    rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 401)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), measure_univ, one_mul,
      show ∏ i ∈ Finset.univ.erase (0 : Fin 401),
          errata3Coords i (if i = 0 then Set.univ else s) =
        ∏ _i ∈ Finset.univ.erase (0 : Fin 401), errata3Coords 1 s from
        Finset.prod_congr rfl fun i hi ↦ by
          have hne := (Finset.mem_erase.mp hi).1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, errata3Coords_measure i hs,
            errata3Coords_measure 1 hs, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      ENNReal.toReal_pow]
  have hsupp_zero : errata3P.real suppSetᶜ = 0 := by
    have hm : MeasurableSet ({-4, 0, 4} : Set ℝ) := (Set.toFinite _).measurableSet
    have h1 : errata3Coords 1 ({-4, 0, 4} : Set ℝ) = 1 := by
      rw [errata3Coords_measure 1 hm, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ ({-4, 0, 4} : Set ℝ)),
        Set.indicator_of_mem (by norm_num : (4 : ℝ) ∈ ({-4, 0, 4} : Set ℝ)),
        Set.indicator_of_mem (by norm_num : (-4 : ℝ) ∈ ({-4, 0, 4} : Set ℝ))]
      simp only [Pi.one_apply, mul_one]
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.eq (by norm_num))
    rw [measureReal_compl (htail_m _ hm), probReal_univ, htail_prob _ hm, h1]
    simp only [ENNReal.toReal_one, one_pow, sub_self]
  have hzero_prob : errata3P.real zeroTail = (4999 / 5000 : ℝ) ^ 400 := by
    change errata3P.real {x : EuclideanSpace ℝ (Fin 401) |
      ∀ i : Fin 401, i ≠ 0 → x i ∈ ({0} : Set ℝ)} = _
    rw [htail_prob _ isClosed_singleton.measurableSet,
      errata3Coords_measure 1 isClosed_singleton.measurableSet,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (4 : ℝ) ∉ ({0} : Set ℝ)),
      Set.indicator_of_notMem (by norm_num : (-4 : ℝ) ∉ ({0} : Set ℝ))]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero, ENNReal.coe_toReal, NNReal.coe_div,
      NNReal.coe_ofNat]
  have hgood_sub : {x : EuclideanSpace ℝ (Fin 401) | ‖x‖ < 4} ⊆ zeroTail ∪ suppSetᶜ :=
    fun x hx ↦ by
      by_cases hs : x ∈ suppSet
      · left; intro i hi; by_contra hnz
        have habs : |x i| = 4 := by
          rcases hs i hi with h | h | h
          · simp [h]
          · exact absurd h hnz
          · rw [Set.mem_singleton_iff.mp h]; norm_num
        have hle : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
        rw [Real.norm_eq_abs] at hle; linarith [show ‖x‖ < 4 from hx]
      · exact Or.inr hs
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4999 / 5000)
    (by linarith [Real.add_one_le_exp (-(1 / 5000 : ℝ))] :
      (4999 / 5000 : ℝ) ≤ Real.exp (-(1 / 5000 : ℝ))) 400
  have hexp_mul : (Real.exp (-(1 / 5000 : ℝ))) ^ 400 = (Real.exp (2 / 25 : ℝ))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
  have hinv : (Real.exp (2 / 25 : ℝ))⁻¹ ≤ 25 / 27 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 27 / 25)
      (by linarith [Real.add_one_le_exp (2 / 25 : ℝ)])).trans_eq (by norm_num)
  calc errata3P.real {x : EuclideanSpace ℝ (Fin 401) | ‖x‖ < 4}
      ≤ errata3P.real (zeroTail ∪ suppSetᶜ) := measureReal_mono hgood_sub
    _ ≤ errata3P.real zeroTail + errata3P.real suppSetᶜ := measureReal_union_le _ _
    _ = (4999 / 5000 : ℝ) ^ 400 := by rw [hzero_prob, hsupp_zero, add_zero]
    _ < 1 - 1 / 20 := (hpow.trans_eq hexp_mul).trans_lt (hinv.trans_lt (by norm_num))

/-- **Erratum 3 (`lemma:sample-mean`, `arxiv.tex:1403–1420`)**:
There exist `n ≥ 1`, a distribution `P ∈ M2 n` that is `σSq`-sub-Gaussian (`σSq = 1`) with mean
`0` and positive definite covariance `S` satisfying `‖S‖ = 1`, such that for `N = 1` and
`η = 1 / 20 ∈ (0, 1]`, EVERY `C ≤ √(σSq / ‖S‖)` violates Lemma 5's concentration inequality
`P^1 { ‖sampleMeanVec 1 ω - μ‖ ≤ C (√(Tr(S)/1) + √(2 ‖S‖ log(1/η)/1)) } ≥ 1 - η`. -/
theorem errata3_lemma5_proxy_bound_false :
    ∃ (n : ℕ) (_ : NeZero n) (P : Measure (EuclideanSpace ℝ (Fin n))),
      IsSubGaussianDist 1 P ∧ (TauCeti.covMatrix P).PosDef ∧
      ∃ η ∈ Set.Ioc (0 : ℝ) 1, ∀ C : ℝ, C ≤ Real.sqrt (1 / ‖TauCeti.covMatrix P‖) →
        (Measure.pi fun _ : Fin 1 ↦ P).real
          {ω | ‖sampleMeanVec 1 ω - ∫ x, x ∂P‖ ≤
            C * (Real.sqrt ((TauCeti.covMatrix P).trace / (1 : ℕ)) +
              Real.sqrt (2 * ‖TauCeti.covMatrix P‖ * Real.log (1 / η) / (1 : ℕ)))} < 1 - η := by
  have _ := errata3P_prob
  rcases errata3_diag_props with ⟨hdiag_pd, hdiag_norm, hdiag_tr⟩
  refine ⟨401, ⟨by norm_num⟩, errata3P, errata3P_subG, by rwa [errata3P_cov], 1 / 20,
    ⟨by norm_num, by norm_num⟩, fun C hC ↦ ?_⟩
  rw [errata3P_cov, hdiag_norm] at hC
  rw [errata3P_cov, hdiag_norm, hdiag_tr, errata3P_mean0]
  have hC1 : C ≤ 1 := by simpa using hC
  have hlog20 : Real.log 20 < 3 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hnum : (20 : ℝ) < ∑ i ∈ Finset.range 9, (3 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact hnum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 9)
  have hrhs_lt4 : C * (Real.sqrt ((57 / 25 : ℝ) / (1 : ℕ)) +
      Real.sqrt (2 * 1 * Real.log (1 / (1 / 20 : ℝ)) / (1 : ℕ))) < 4 := by
    have h1 : Real.sqrt ((57 / 25 : ℝ) / (1 : ℕ)) < 152 / 100 := by
      rw [Nat.cast_one, div_one, Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : Real.sqrt (2 * 1 * Real.log (1 / (1 / 20 : ℝ)) / (1 : ℕ)) < 245 / 100 := by
      rw [Nat.cast_one, div_one, show (1 : ℝ) / (1 / 20 : ℝ) = 20 by norm_num,
        Real.sqrt_lt' (by norm_num)]; linarith
    have hpos : 0 ≤ Real.sqrt ((57 / 25 : ℝ) / (1 : ℕ)) +
        Real.sqrt (2 * 1 * Real.log (1 / (1 / 20 : ℝ)) / (1 : ℕ)) := by positivity
    nlinarith
  have hsub_ev : {ω : Fin 1 → EuclideanSpace ℝ (Fin 401) |
      ‖sampleMeanVec 1 ω - 0‖ ≤ C * (Real.sqrt ((57 / 25 : ℝ) / (1 : ℕ)) +
        Real.sqrt (2 * 1 * Real.log (1 / (1 / 20 : ℝ)) / (1 : ℕ)))} ⊆
      (fun ω : Fin 1 → EuclideanSpace ℝ (Fin 401) ↦ ω 0) ⁻¹' {x | ‖x‖ < 4} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
    rw [show sampleMeanVec 1 ω - 0 = ω 0 by
      simp only [sampleMeanVec_def, Nat.cast_one, inv_one, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, one_smul, sub_zero]] at hω
    exact hω.trans_lt hrhs_lt4
  exact (pi1_eval0_real_le errata3P
    (isOpen_lt continuous_norm continuous_const).measurableSet hsub_ev).trans_lt errata3P_good_lt

/-! ### Erratum 4: Uncentered Lemma 6 fails for large `‖μ‖` (`arxiv.tex:1443–1450`) -/

/-- **Erratum 4 (`lemma:sample-cov`, `arxiv.tex:1443–1450`)**:
For every triple of universal constants `(C₁, C₂, C₃)` with `0 < C₁`, `1 ≤ C₂`, and `0 < C₃`,
there exists a `σSq`-sub-Gaussian distribution `P` (with `σSq = 1`, `n = 1`, `N = 1`, and
mean `‖μ‖ = R + 1`) violating the paper's uncentered sample second-moment bound at `η = 1 / 2`. -/
theorem errata4_lemma6_uncentered_bound_false_large_mu :
    ∀ C₁ C₂ C₃ : ℝ, 0 < C₁ → 1 ≤ C₂ → 0 < C₃ →
      ∃ (n N : ℕ) (_ : NeZero n) (_ : NeZero N) (σSq : ℝ)
        (P : Measure (EuclideanSpace ℝ (Fin n))),
        IsSubGaussianDist σSq P ∧ 0 < σSq ∧
        ∃ η ∈ Set.Ioc (0 : ℝ) 1,
          (Measure.pi fun _ : Fin N ↦ P).real
            {ω | ‖sampleSecondMomentMat N ω -
                (TauCeti.covMatrix P +
                  Matrix.of fun i j ↦ (∫ x, x ∂P) i * (∫ x, x ∂P) j)‖ ≤
              σSq * C₁ * (Real.sqrt (n / N) + n / N) +
                σSq * (Real.sqrt (Real.log (C₂ / η) / (C₃ * N)) +
                  Real.log (C₂ / η) / (C₃ * N))} < 1 - η := by
  intro C₁ C₂ C₃ hC₁ hC₂ hC₃
  let R : ℝ := 1 * C₁ * (Real.sqrt ((1 : ℕ) / (1 : ℕ)) + (1 : ℕ) / (1 : ℕ)) +
    1 * (Real.sqrt (Real.log (C₂ / (1 / 2)) / (C₃ * (1 : ℕ))) +
      Real.log (C₂ / (1 / 2)) / (C₃ * (1 : ℕ)))
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ Real.log (C₂ / (1 / 2)) := Real.log_nonneg (by linarith)
    dsimp only [R]; positivity
  let μ₀ : ℝ := R + 1
  let x₁ : EuclideanSpace ℝ (Fin 1) := !₂[μ₀ + 1]
  let x₂ : EuclideanSpace ℝ (Fin 1) := !₂[μ₀ - 1]
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac x₁ + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac x₂
  have hM2 : P ∈ M2 1 := mem_M2_two_point (nnreal_sum2_eq_one (by norm_num)) x₁ x₂
  have _ : IsProbabilityMeasure P := hM2.1
  have hmean : ∫ x, x ∂P = !₂[μ₀] := by
    change ∫ x, id x ∂P = !₂[μ₀]; rw [integral_two_point]; ext i; fin_cases i; simp [x₁, x₂]; ring
  have hsubG : IsSubGaussianDist 1 P := by
    refine ⟨hM2, zero_le_one, fun z ↦ ⟨
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top), ?_⟩⟩
    rw [hmean, integral_two_point_real,
      show ⟪z, x₁ - !₂[μ₀]⟫ = z 0 by simp [x₁, PiLp.inner_apply],
      show ⟪z, x₂ - !₂[μ₀]⟫ = -(z 0) by simp [x₂, PiLp.inner_apply]]
    calc ((1 / 2 : ℝ≥0) : ℝ) * Real.exp (z 0) + ((1 / 2 : ℝ≥0) : ℝ) * Real.exp (-(z 0))
        = Real.cosh (z 0) := by rw [Real.cosh_eq]; push_cast; ring
      _ ≤ Real.exp ((z 0) ^ 2 / 2) := Real.cosh_le_exp_half_sq (z 0)
      _ = Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2 * 1) := by
          congr 1; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; ring
  have hcov : TauCeti.covMatrix P = 1 := by
    have hm0 : (∫ x, x ∂P) 0 = μ₀ := by rw [hmean]; simp
    rw [fin1_covMatrix_eq hM2]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [Matrix.of_apply, hm0, integral_two_point_real]; simp [x₁, x₂]; ring
  refine ⟨1, 1, ⟨Nat.one_ne_zero⟩, ⟨Nat.one_ne_zero⟩, 1, P, hsubG, zero_lt_one,
    1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hcov, hmean]
  have hnorm00 : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, |M 0 0| ≤ ‖M‖ := fun M ↦ by
    let e : EuclideanSpace ℝ (Fin 1) := !₂[1]
    have hle := M.toEuclideanLin.toContinuousLinearMap.le_opNorm e
    change ‖M.toEuclideanLin e‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖e‖ at hle
    rw [show ‖M.toEuclideanLin e‖ = |M 0 0| by
        simp [e, EuclideanSpace.norm_eq, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Real.sqrt_sq_eq_abs],
      show ‖e‖ = 1 by simp [e, EuclideanSpace.norm_eq], mul_one] at hle
    rw [Matrix.l2_opNorm_def]; exact hle
  have hsub : {ω : Fin 1 → EuclideanSpace ℝ (Fin 1) |
      ‖sampleSecondMomentMat 1 ω -
          (1 + Matrix.of fun i j ↦ (!₂[μ₀] : EuclideanSpace ℝ (Fin 1)) i *
            (!₂[μ₀] : EuclideanSpace ℝ (Fin 1)) j)‖ ≤ R} ⊆
      (fun ω : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ ω 0) ⁻¹' ({x₁, x₂} : Set _)ᶜ := by
    intro ω hω hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have h0 := (hnorm00 _).trans hω
    rcases hmem with h1 | h2
    · simp only [sampleSecondMomentMat_def, Nat.cast_one, inv_one, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, one_smul, h1, Matrix.sub_apply, Matrix.add_apply,
        Matrix.of_apply, Matrix.one_apply_eq, x₁, Matrix.cons_val_fin_one] at h0
      rw [show (μ₀ + 1) * (μ₀ + 1) - (1 + μ₀ * μ₀) = 2 * μ₀ by ring,
        abs_of_pos (by linarith)] at h0; linarith
    · simp only [sampleSecondMomentMat_def, Nat.cast_one, inv_one, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, one_smul, h2, Matrix.sub_apply, Matrix.add_apply,
        Matrix.of_apply, Matrix.one_apply_eq, x₂, Matrix.cons_val_fin_one] at h0
      rw [show (μ₀ - 1) * (μ₀ - 1) - (1 + μ₀ * μ₀) = -(2 * μ₀) by ring, abs_neg,
        abs_of_pos (by linarith)] at h0; linarith
  have hcm : MeasurableSet (({x₁, x₂} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ) :=
    (Set.toFinite _).measurableSet.compl
  calc (Measure.pi fun _ : Fin 1 ↦ P).real _
      ≤ P.real ({x₁, x₂}ᶜ) := pi1_eval0_real_le P hcm hsub
    _ = 0 := by
        rw [Measure.real, show P ({x₁, x₂}ᶜ) = 0 by simp [P, Measure.dirac_apply' _ hcm],
          ENNReal.toReal_zero]
    _ < 1 - 1 / 2 := by norm_num

end Papers.arxiv_2112_09959

end
