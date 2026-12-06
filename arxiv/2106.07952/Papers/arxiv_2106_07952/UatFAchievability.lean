module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Laura
   Cottatellucci, David Gesbert, "Enforcing Statistical Orthogonality in Massive MIMO Systems
   via Covariance Shaping", arXiv:2106.07952 (v2), https://arxiv.org/abs/2106.07952. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import Papers.arxiv_2106_07952.ClosedFormSINR

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Information-Theoretic UatF Achievability (Proposition 1 Part 1)

Formalizes the information-theoretic UatF achievable sum-rate bound from Proposition 1
(Eq. (18)) of Mursia, Atzeni, Cottatellucci, and Gesbert
(`arXiv:2106.07952v2`) under standard Lean axioms (see `ChannelHardening.lean` for Part 2
asymptotic channel hardening and the rank-1 LoS counterexample):

1. **Variational UatF mutual-information bound**: via Donsker–Varadhan
   (`uatf_mutualInfo_lower_bound`), proves `log_2(1 + effectiveSINR_k) ≤ I(s_k; yBar_k)`
   with finite mutual information (`uatf_mutualInfo_ne_top_and_bits_ge`,
   `sum_logb_effectiveSINR_le_sum_mutualInfo`).
2. **Closed-form MRT achievability**: specializes the UatF mutual-information bound to both
   imperfect-CSIT MRT (`ergodicSumRateLB_le_sum_mutualInfo_imperfectCSIT`, Eq. (16)) and
   perfect-CSIT MRT (`ergodicSumRateLB_le_sum_mutualInfo_perfectCSIT`, Eq. (17)).

## Main declarations

- `Papers.arxiv_2106_07952.uatf_mutualInfo_lower_bound`,
  `Papers.arxiv_2106_07952.hasLaw_shapingNoise_complexGaussian1D`,
  `Papers.arxiv_2106_07952.uatf_mutualInfo_ge_effectiveSINR_nats`,
  `Papers.arxiv_2106_07952.uatf_mutualInfo_ge_effectiveSINR_bits`,
  `Papers.arxiv_2106_07952.uatf_mutualInfo_ne_top_and_bits_ge`,
  `Papers.arxiv_2106_07952.sum_logb_effectiveSINR_le_sum_mutualInfo`,
  `Papers.arxiv_2106_07952.ergodicSumRateLB_le_sum_mutualInfo_imperfectCSIT`,
  `Papers.arxiv_2106_07952.ergodicSumRateLB_le_sum_mutualInfo_perfectCSIT`.

## Source correspondence

- `arXiv:2106.07952v2`, Section III.C, Proposition 1 (Eq. (18)):
  achievability under imperfect and perfect CSIT via
  `ergodicSumRateLB_le_sum_mutualInfo_imperfectCSIT` and
  `ergodicSumRateLB_le_sum_mutualInfo_perfectCSIT`.

## Formalization notes

- None in the finite-`M` mutual-information achievability bound (see `ChannelHardening.lean` and
  `ClosedFormSINR.lean` for Proposition 1's asymptotic `M → ∞` hardening note and the
  Eq. (16) pilot-contamination cross-term norm-squared repair).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix Topology

namespace Papers.arxiv_2106_07952

open scoped Papers.arxiv_2106_07952

section InformationTheoryUatFBound

private lemma unit_const_posDef {v : ℝ} (hv : 0 < v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosDef := by
  rw [show (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) = Matrix.diagonal fun _ : Unit ↦ (v : ℂ) by
    ext i j; simp, Matrix.posDef_diagonal_iff]; exact fun _ ↦ Complex.pos_iff.mpr ⟨hv, rfl⟩

private lemma complex_norm_sub_sq (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * star v).re := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hvu : (v * star u).re = (u * star v).re := by simp [Complex.mul_re]; ring
  rw [hn (u - v), hn u, hn v]; simp only [sub_mul, mul_sub, star_sub, Complex.sub_re]; linarith

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

private lemma properComplexGaussianPDF_unit_apply (m : ℂ) {v : ℝ} (hv : 0 < v) (x : ℂ) :
    properComplexGaussianPDFReal (fun _ : Unit ↦ m) (Matrix.of fun _ _ : Unit ↦ (v : ℂ))
        (fun _ ↦ x) = Real.exp (-‖x - m‖ ^ 2 / v) / (Real.pi * v) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ : Unit ↦ (v : ℂ)
  have hdet : C.det.re = v := by
    rw [show C = Matrix.diagonal fun _ : Unit ↦ (v : ℂ) by ext i j; simp [C], Matrix.det_diagonal]
    simp
  have hinv : C⁻¹ = Matrix.of fun _ _ : Unit ↦ ((v⁻¹ : ℝ) : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_; ext ⟨⟩ ⟨⟩; simp only [C, Matrix.mul_apply,
      Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Complex.ofReal_inv]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv.ne')
  have hquad : (star ((fun _ : Unit ↦ x) - fun _ : Unit ↦ m) ⬝ᵥ
      C⁻¹ *ᵥ ((fun _ : Unit ↦ x) - fun _ : Unit ↦ m)).re = ‖x - m‖ ^ 2 / v := by
    simp only [hinv, dotProduct, Matrix.mulVec, Fintype.sum_unique, Pi.star_apply, Pi.sub_apply,
      Matrix.of_apply]
    rw [show star (x - m) * (((v⁻¹ : ℝ) : ℂ) * (x - m)) = ((v⁻¹ : ℝ) : ℂ) *
        ((x - m) * star (x - m)) by ring, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [properComplexGaussianPDFReal_of_posDef _ _ (unit_const_posDef hv), hdet, hquad,
    Fintype.card_unit, pow_one, neg_div, div_eq_inv_mul, mul_comm]

private lemma memLp_two_mul_of_indep {α β Ω : Type*} [MeasurableSpace Ω]
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hIndep : IndepFun X Y P) {f : α → ℂ} {g : β → ℂ} (hf_m : Measurable f)
    (hg_m : Measurable g) (hf : MemLp (f ∘ X) 2 P) (hg : MemLp (g ∘ Y) 2 P) :
    MemLp (fun ω ↦ f (X ω) * g (Y ω)) 2 P := by
  change MemLp ((f ∘ X) * (g ∘ Y)) 2 P
  rw [memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable),
    show (fun ω ↦ ‖((f ∘ X) * (g ∘ Y)) ω‖ ^ 2) = fun ω ↦ ‖f (X ω)‖ ^ 2 * ‖g (Y ω)‖ ^ 2 from
      funext fun ω ↦ by simp only [Pi.mul_apply, Function.comp_apply, norm_mul, mul_pow]]
  exact (hIndep.comp (hf_m.norm.pow_const 2) (hg_m.norm.pow_const 2)).integrable_mul
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)

/-- **Donsker–Varadhan Gaussian UatF mutual-information lower bound**: for a standard proper
complex Gaussian input `X ~ CN(0, 1)` and square-integrable uncorrelated noise `Z` with
`∫ Z * star X = 0` and `∫ ‖Z‖^2 = σSq' > 0`, `log(1 + ‖a‖^2 / σSq') ≤ I(X; a X + Z)`. -/
theorem uatf_mutualInfo_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X Z : Ω → ℂ) (a : ℂ) {σSq' : ℝ} (hσ : 0 < σSq')
    (hX : HasLaw X (InformationTheory.complexGaussian1D 0 1) P)
    (hZ_lp : MemLp Z 2 P) (hZX : ∫ ω, Z ω * star (X ω) ∂P = 0)
    (hZ_sq : ∫ ω, ‖Z ω‖ ^ 2 ∂P = σSq') :
    ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 / σSq')) ≤
      InformationTheory.mutualInfoRV X (fun ω ↦ a * X ω + Z ω) P := by
  let Y : Ω → ℂ := fun ω ↦ a * X ω + Z ω
  have hX_ae := hX.aemeasurable; have hZ_ae := hZ_lp.aestronglyMeasurable.aemeasurable
  have hY_ae : AEMeasurable Y P := (hX_ae.const_mul a).add hZ_ae
  have hXY_ae : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX_ae.prodMk hY_ae
  let ρ : Measure (ℂ × ℂ) := P.map fun ω ↦ (X ω, Y ω); have hρ_prob : IsProbabilityMeasure ρ :=
    inferInstance
  have hfst : ρ.fst = complexGaussian1D 0 1 :=
    (Measure.fst_map_prodMk₀ hX_ae hY_ae).trans hX.map_eq
  let ν : Measure (ℂ × ℂ) := (complexGaussian1D 0 1).prod ρ.snd
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let vY : ℝ := ‖a‖ ^ 2 + σSq'; have hvY_pos : 0 < vY := by positivity
  let w : ℝ := σSq' / vY; have hw_pos : 0 < w := div_pos hσ hvY_pos
  let β : ℂ := star a / (vY : ℂ)
  let f : ℂ × ℂ → ℝ :=
    fun p ↦ Real.log (1 + ‖a‖ ^ 2 / σSq') - ‖p.1 - β * p.2‖ ^ 2 / w + ‖p.1‖ ^ 2
  have hf_meas : Measurable f := by fun_prop
  have hlog_eq : Real.log (1 + ‖a‖ ^ 2 / σSq') = Real.log w⁻¹ := by
    congr 1; dsimp only [w, vY]; field_simp [hσ.ne']; ring
  have hinner_lint : ∀ y : ℂ,
      (∫⁻ x : ℂ, ENNReal.ofReal (Real.exp (f (x, y))) ∂complexGaussian1D 0 1) = 1 := fun y ↦ by
    let C1 : Matrix Unit Unit ℂ := Matrix.of fun _ _ : Unit ↦ ((1 : ℝ) : ℂ)
    let Cw : Matrix Unit Unit ℂ := Matrix.of fun _ _ : Unit ↦ (w : ℂ)
    have hfy : Measurable (fun x : ℂ ↦ ENNReal.ofReal (Real.exp (f (x, y)))) :=
      ENNReal.measurable_ofReal.comp (hf_meas.comp (measurable_id.prodMk measurable_const)).exp
    have hpt : ∀ z : Unit → ℂ,
        ENNReal.ofReal (Real.exp (f (z (), y))) * properComplexGaussianPDF (fun _ : Unit ↦ 0) C1 z =
          properComplexGaussianPDF (fun _ : Unit ↦ β * y) Cw z := fun z ↦ by
      rw [show z = fun _ : Unit ↦ z () from funext fun () ↦ rfl, properComplexGaussianPDF_eq_ofReal,
        properComplexGaussianPDF_eq_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; dsimp only [C1, Cw]
      rw [properComplexGaussianPDF_unit_apply 0 zero_lt_one (z ()),
        properComplexGaussianPDF_unit_apply (β * y) hw_pos (z ())]
      dsimp only [f]; rw [hlog_eq, Real.exp_add, Real.exp_sub, Real.exp_log (inv_pos.mpr hw_pos),
        sub_zero, div_one, mul_one, Real.exp_neg, neg_div, Real.exp_neg]
      field_simp [hw_pos.ne', (Real.exp_pos (‖z ()‖ ^ 2)).ne',
        (Real.exp_pos (‖z () - β * y‖ ^ 2 / w)).ne']
    rw [complexGaussian1D_def, lintegral_map hfy (measurable_pi_apply ())]
    change (∫⁻ z : Unit → ℂ, ENNReal.ofReal (Real.exp (f (z (), y)))
        ∂properComplexGaussianMeasure (fun _ : Unit ↦ 0) C1) = 1
    have hm_eval : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
    have hf_comp_meas : Measurable (fun z : Unit → ℂ ↦ ENNReal.ofReal (Real.exp (f (z (), y)))) :=
      hfy.comp hm_eval
    rw [properComplexGaussianMeasure_eq_withDensity (fun _ : Unit ↦ 0)
        (unit_const_posDef zero_lt_one),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_properComplexGaussianPDF _ _)
        hf_comp_meas,
      show (∫⁻ z : Unit → ℂ, (properComplexGaussianPDF (fun _ : Unit ↦ 0) C1 *
          fun z : Unit → ℂ ↦ ENNReal.ofReal (Real.exp (f (z (), y)))) z ∂volume) =
        ∫⁻ z : Unit → ℂ, properComplexGaussianPDF (fun _ : Unit ↦ β * y) Cw z ∂volume from
        lintegral_congr fun z ↦ by dsimp only [Pi.mul_apply]; rw [mul_comm, hpt z],
      lintegral_properComplexGaussianPDF_eq_one (fun _ : Unit ↦ β * y) (unit_const_posDef hw_pos)]
  have hlint_one : (∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (f p)) ∂ν) = 1 := by
    rw [lintegral_prod_symm (fun p : ℂ × ℂ ↦ ENNReal.ofReal (Real.exp (f p)))
      (ENNReal.measurable_ofReal.comp hf_meas.exp).aemeasurable]
    simp_rw [hinner_lint]; rw [lintegral_const, measure_univ, one_mul]
  have hef_int : Integrable (fun p : ℂ × ℂ ↦ Real.exp (f p)) ν :=
    ⟨hf_meas.exp.aestronglyMeasurable, by
      rw [hasFiniteIntegral_def, show (fun p : ℂ × ℂ ↦ ‖Real.exp (f p)‖ₑ) =
        fun p ↦ ENNReal.ofReal (Real.exp (f p)) from funext fun p ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)], hlint_one]
      exact ENNReal.one_lt_top⟩
  have hint_exp_one : ∫ p : ℂ × ℂ, Real.exp (f p) ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p ↦ (Real.exp_pos _).le)
      hf_meas.exp.aestronglyMeasurable, hlint_one, ENNReal.toReal_one]
  have hX_lp : MemLp X 2 P := by
    rw [show X = id ∘ X from rfl, ← memLp_map_measure_iff aestronglyMeasurable_id hX_ae, hX.map_eq]
    exact memLp_id_complexGaussian1D 0 1 2 (by simp)
  have hX_sq : ∫ ω, ‖X ω‖ ^ 2 ∂P = 1 := by
    rw [show (fun ω ↦ ‖X ω‖ ^ 2) = (fun x : ℂ ↦ ‖x‖ ^ 2) ∘ X from rfl,
      hX.integral_comp (by fun_prop), integral_norm_sq_complexGaussian1D zero_le_one]
  have hf_comp_eq : ∀ ω : Ω, f (X ω, Y ω) =
      Real.log (1 + ‖a‖ ^ 2 / σSq') + (1 - w) * ‖X ω‖ ^ 2 - (‖β‖ ^ 2 / w) * ‖Z ω‖ ^ 2 +
        2 * (β * (Z ω * star (X ω))).re := fun ω ↦ by
    have h1w : (1 : ℂ) - β * a = (w : ℂ) := by
      dsimp only [β, w]
      rw [div_mul_eq_mul_div, show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
        one_sub_div (Complex.ofReal_ne_zero.mpr hvY_pos.ne')]; push_cast [vY]; ring
    have hcross : (((w : ℂ) * X ω) * star (β * Z ω)).re = w * (β * (Z ω * star (X ω))).re := by
      have hst : star (((w : ℂ) * X ω) * star (β * Z ω)) = (w : ℂ) * (β * (Z ω * star (X ω))) := by
        rw [star_mul', star_mul', star_star, show star (w : ℂ) = (w : ℂ) by
          rw [RCLike.star_def, Complex.conj_ofReal]]; ring
      rw [← Complex.conj_re, ← RCLike.star_def, hst, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hnorm : ‖(w : ℂ) * X ω - β * Z ω‖ ^ 2 =
        w ^ 2 * ‖X ω‖ ^ 2 + ‖β‖ ^ 2 * ‖Z ω‖ ^ 2 - 2 * w * (β * (Z ω * star (X ω))).re := by
      rw [complex_norm_sub_sq, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hw_pos.le, mul_pow, mul_pow, hcross]; ring
    dsimp only [f]
    rw [show X ω - β * Y ω = (w : ℂ) * X ω - β * Z ω by dsimp only [Y]; rw [← h1w]; ring, hnorm]
    field_simp [hw_pos.ne']; ring
  have hXX_int := (memLp_two_iff_integrable_sq_norm hX_ae.aestronglyMeasurable).mp hX_lp
  have hZZ_int := (memLp_two_iff_integrable_sq_norm hZ_ae.aestronglyMeasurable).mp hZ_lp
  have hZX_int : Integrable (fun ω ↦ Z ω * star (X ω)) P := hZ_lp.integrable_mul hX_lp.star
  have hre_int : Integrable (fun ω ↦ 2 * (β * (Z ω * star (X ω))).re) P :=
    (Complex.reCLM.integrable_comp (hZX_int.const_mul β)).const_mul 2
  have h1_int : Integrable (fun ω ↦ Real.log (1 + ‖a‖ ^ 2 / σSq') + (1 - w) * ‖X ω‖ ^ 2) P :=
    (integrable_const _).add (hXX_int.const_mul (1 - w))
  have h2_int : Integrable (fun ω ↦ Real.log (1 + ‖a‖ ^ 2 / σSq') + (1 - w) * ‖X ω‖ ^ 2 -
      (‖β‖ ^ 2 / w) * ‖Z ω‖ ^ 2) P := h1_int.sub (hZZ_int.const_mul (‖β‖ ^ 2 / w))
  have hf_int_ρ : Integrable f ρ := (integrable_map_measure hf_meas.aestronglyMeasurable
      hXY_ae).mpr <| by
    change Integrable (fun ω ↦ f (X ω, Y ω)) P; simp_rw [hf_comp_eq]; exact h2_int.add hre_int
  have hf_int_val : ∫ p : ℂ × ℂ, f p ∂ρ = Real.log (1 + ‖a‖ ^ 2 / σSq') := by
    rw [integral_map hXY_ae hf_meas.aestronglyMeasurable]
    change ∫ ω, f (X ω, Y ω) ∂P = _; simp_rw [hf_comp_eq]
    have hre0 : ∫ ω, 2 * (β * (Z ω * star (X ω))).re ∂P = 0 := by
      have hcomm := Complex.reCLM.integral_comp_comm (hZX_int.const_mul β)
      simp only [Complex.reCLM_apply] at hcomm
      rw [integral_const_mul, hcomm, integral_const_mul, hZX, mul_zero, Complex.zero_re, mul_zero]
    rw [integral_add h2_int hre_int, integral_sub h1_int (hZZ_int.const_mul _),
      integral_add (integrable_const _) (hXX_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, hX_sq, hZ_sq, hre0, mul_one, add_zero]
    have hbal : (1 - w) - (‖β‖ ^ 2 / w) * σSq' = 0 := by
      dsimp only [β, w, vY]; rw [norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg hvY_pos.le, div_pow]; field_simp [hσ.ne', hvY_pos.ne']; ring
    linarith [hbal]
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int_ρ hef_int
  rw [hf_int_val, hint_exp_one, Real.log_one, sub_zero] at hdv
  rw [mutualInfoRV_def, mutualInfo_def]; change _ ≤ klDiv ρ (ρ.fst.prod ρ.snd); rwa [hfst]

/-- Linear combination `vᴴ z` of i.i.d. complex Gaussian noise `z ~ CN(0, σ_UE^2 I_N)` is
distributed as `complexGaussian1D 0 (σ_UE^2 * ‖v‖^2)`. -/
theorem hasLaw_shapingNoise_complexGaussian1D {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (v : EuclideanSpace ℂ (Fin N)) (z : Ω → Fin N → ℂ) (σUE : ℝ)
    (hz : HasLaw z (properComplexGaussianMeasure (0 : Fin N → ℂ)
      (((σUE ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P) :
    HasLaw (fun ω ↦ ∑ n : Fin N, star (v n) * z ω n)
      (InformationTheory.complexGaussian1D 0 (σUE ^ 2 * ‖v‖ ^ 2)) P := by
  let L : Matrix Unit (Fin N) ℂ := Matrix.of fun _ n ↦ star (v n)
  let C : Matrix (Fin N) (Fin N) ℂ := ((σUE ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hC : C.PosSemidef := by
    dsimp only [C]; rw [Complex.coe_smul]; exact Matrix.PosSemidef.one.smul (sq_nonneg σUE)
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) hC L 0
  have hcov : L * C * Lᴴ = Matrix.of fun _ _ : Unit ↦ ((σUE ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    ext ⟨⟩ ⟨⟩; simp only [L, C, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_star]
    rw [show (∑ x : Fin N, (∑ x_1 : Fin N,
        star (v x_1) * (((σUE ^ 2 : ℝ) : ℂ) * if x_1 = x then 1 else 0)) * v x) =
        ((σUE ^ 2 : ℝ) : ℂ) * ∑ x : Fin N, star (v x) * v x from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x (fun b _ hb ↦ by simp [hb]) (by simp)]; simp; ring,
      show (∑ x : Fin N, star (v x) * v x) = ((‖v‖ ^ 2 : ℝ) : ℂ) from by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      ← Complex.ofReal_mul]
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  have hLz : AEMeasurable (fun ω ↦ L *ᵥ z ω + 0) P := (by fun_prop : Measurable
    (fun x : Fin N → ℂ ↦ L *ᵥ x + 0)).aemeasurable.comp_aemeasurable hz.aemeasurable
  refine ⟨(by fun_prop : Measurable (fun w : Fin N → ℂ ↦ ∑ n : Fin N, star (v n) * w n)
    ).aemeasurable.comp_aemeasurable hz.aemeasurable, ?_⟩
  rw [show (fun ω ↦ ∑ n : Fin N, star (v n) * z ω n) = (fun x : Unit → ℂ ↦ x ()) ∘
      (fun ω ↦ L *ᵥ z ω + 0) from funext fun ω ↦ by simp [L, Matrix.mulVec, dotProduct],
    ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply ()).aemeasurable hLz,
    show (fun ω ↦ L *ᵥ z ω + 0) = (fun x : Fin N → ℂ ↦ L *ᵥ x + 0) ∘ z from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hz.aemeasurable, hz.map_eq, haff,
    complexGaussian1D_def]; rfl

private lemma measurable_quadFormVec_pair {M K N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (k j : Fin K) :
    Measurable fun p : (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) ↦
      quadFormVec v (p.1 k) (p.2 j) := by
  simp_rw [quadFormVec_eq_double_sum]
  refine Finset.measurable_sum Finset.univ fun n _ ↦ Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have hH : Measurable fun p : (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) ↦
      p.1 k n m := (((measurable_pi_apply m).comp (measurable_pi_apply n)).comp
    (Matrix.ofMeasurableEquiv (Fin N) (Fin M) ℂ).symm.measurable).comp
    ((measurable_pi_apply k).comp measurable_fst)
  exact (measurable_const.mul hH).mul (by fun_prop)

private lemma memLp_uatfEffectiveNoise {M K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ)
    (ρBS : ℝ) (z : Ω → Fin K → Fin N → ℂ) (k : Fin K)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s P)
    (hg_memLp : ∀ j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 P)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 P) (hz_memLp : ∀ n, MemLp (fun ω ↦ z ω k n) 2 P) :
    MemLp (uatfEffectiveNoise P H v w s ρBS z k) 2 P := by
  let mean_gkk : ℂ := ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂P
  let cFn : Fin K → (Fin K → Matrix (Fin N) (Fin M) ℂ) × (Fin K → Fin M → ℂ) → ℂ := fun j p ↦
    ((Real.sqrt ρBS : ℝ) : ℂ) * if j = k then quadFormVec (v k) (p.1 k) (p.2 k) - mean_gkk
      else quadFormVec (v k) (p.1 k) (p.2 j)
  have hsplit : uatfEffectiveNoise P H v w s ρBS z k = fun ω ↦
      (∑ j : Fin K, cFn j (H ω, w ω) * s ω j) + ∑ n : Fin N, star (v k n) * z ω k n := by
    ext ω; rw [uatfEffectiveNoise_def, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ cFn j (H ω, w ω) * s ω j) (Finset.mem_univ k)]
    simp only [cFn, ↓reduceIte, Finset.mul_sum]; congr 1; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1, mul_assoc]
  rw [hsplit]; refine (memLp_finsetSum Finset.univ fun j _ ↦ ?_).add
    (memLp_finsetSum Finset.univ fun n _ ↦ (hz_memLp n).const_mul _)
  have hf_m : Measurable (cFn j) := by
    by_cases hjk : j = k <;> simp only [cFn, hjk, ↓reduceIte]
    exacts [measurable_const.mul ((measurable_quadFormVec_pair (v k) k k).sub measurable_const),
      measurable_const.mul (measurable_quadFormVec_pair (v k) k j)]
  have hcoeff_lp : MemLp (cFn j ∘ fun ω ↦ (H ω, w ω)) 2 P := by
    by_cases hjk : j = k <;> simp only [Function.comp_def, cFn, hjk, ↓reduceIte]
    exacts [((hg_memLp k).sub (memLp_const _)).const_mul _, (hg_memLp j).const_mul _]
  exact memLp_two_mul_of_indep hIndep_s hf_m (measurable_pi_apply j) hcoeff_lp (hs_memLp j)

/-- **Proposition 1 (`prop:achievable_sr`) Part 1 (nats)**: the UatF rate `log(1 + effectiveSINR)`
is a lower bound on the per-UE mutual information `I(s_k; yBar_k)` in nats. -/
theorem uatf_mutualInfo_ge_effectiveSINR_nats {M K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) {ρBS σUE : ℝ}
    (hρ : 0 < ρBS) (hσ : 0 < σUE) (z : Ω → Fin K → Fin N → ℂ) (k : Fin K)
    (hs_law : HasLaw (fun ω ↦ s ω k) (InformationTheory.complexGaussian1D 0 1) P)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s P)
    (hIndep_z : IndepFun (fun ω ↦ ((H ω, w ω), s ω)) z P)
    (hg_memLp : ∀ j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 P)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 P) (hz_memLp : ∀ n, MemLp (fun ω ↦ z ω k n) 2 P)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂P = if i = j then 1 else 0)
    (hz_mean : ∀ n, ∫ ω, z ω k n ∂P = 0)
    (hz_cov : ∀ m n, ∫ ω, z ω k m * star (z ω k n) ∂P =
      if m = n then ((σUE ^ 2 : ℝ) : ℂ) else 0) :
    ENNReal.ofReal (Real.log (1 + effectiveSINR P H v w (ρBS / σUE ^ 2) k)) ≤
      InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
        (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) P := by
  let a : ℂ := ((Real.sqrt ρBS : ℝ) : ℂ) * ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂P
  let Z : Ω → ℂ := uatfEffectiveNoise P H v w s ρBS z k; let σSq' : ℝ := ∫ ω, ‖Z ω‖ ^ 2 ∂P
  have hY : (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) =
      fun ω ↦ a * s ω k + Z ω :=
    funext fun ω ↦ shapedDownlinkSignal_eq_mean_add_effNoise P H v w s ρBS z k ω
  have hσ_var := integral_norm_uatfEffectiveNoise_sq H v w s hρ.le σUE z k hIndep_s hIndep_z
    hg_memLp hs_memLp hz_memLp hs_cov hz_mean hz_cov
  by_cases hσ' : 0 < σSq'
  · have hZ_lp := memLp_uatfEffectiveNoise H v w s ρBS z k hIndep_s hg_memLp hs_memLp hz_memLp
    have hZX := integral_uatfEffectiveNoise_mul_conj_symbol_eq_zero H v w s ρBS z k hIndep_s
      hIndep_z hg_memLp hs_memLp (fun n ↦ (hz_memLp n).integrable one_le_two) hs_cov hz_mean
    have hlb := uatf_mutualInfo_lower_bound (fun ω ↦ s ω k) Z a hσ' hs_law hZ_lp hZX rfl
    have heff := effectiveSINR_eq_signal_div_uatfEffectiveNoise H v w s hρ hσ z k hIndep_s hIndep_z
      hg_memLp hs_memLp hz_memLp hs_cov hz_mean hz_cov
    have hsig : (∫ ω, ‖a * s ω k‖ ^ 2 ∂P) = ‖a‖ ^ 2 := by
      have hs1 : ∫ ω, ‖s ω k‖ ^ 2 ∂P = 1 := by
        rw [show (fun ω ↦ ‖s ω k‖ ^ 2) = (fun x : ℂ ↦ ‖x‖ ^ 2) ∘ (fun ω ↦ s ω k) from rfl,
          hs_law.integral_comp (by fun_prop), integral_norm_sq_complexGaussian1D zero_le_one]
      rw [show (fun ω ↦ ‖a * s ω k‖ ^ 2) = fun ω ↦ ‖a‖ ^ 2 * ‖s ω k‖ ^ 2 from
        funext fun ω ↦ by rw [norm_mul, mul_pow], integral_const_mul, hs1, mul_one]
    rw [hY, ← (hsig ▸ heff : ‖a‖ ^ 2 / σSq' = effectiveSINR P H v w (ρBS / σUE ^ 2) k)]; exact hlb
  · have hσ0 : σSq' = 0 := le_antisymm (not_lt.mp hσ') (integral_nonneg fun _ ↦ sq_nonneg _)
    let S : ℝ := (∫ ω, ‖quadFormVec (v k) (H ω k) (w ω k) -
        ∫ ω', quadFormVec (v k) (H ω' k) (w ω' k) ∂P‖ ^ 2 ∂P) +
      ∑ j ∈ Finset.univ.erase k, ∫ ω, ‖quadFormVec (v k) (H ω k) (w ω j)‖ ^ 2 ∂P
    have hS_nn : 0 ≤ S := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hσ_eq : ρBS * S + σUE ^ 2 * ‖v k‖ ^ 2 = 0 := by
      change σSq' = ρBS * S + σUE ^ 2 * ‖v k‖ ^ 2 at hσ_var; linarith
    have h0 : ρBS * S = 0 := by
      linarith [mul_nonneg hρ.le hS_nn, mul_nonneg (sq_nonneg σUE) (sq_nonneg ‖v k‖)]
    have hsum0 : S = 0 := (mul_eq_zero.mp h0).resolve_left hρ.ne'
    have hvk0 : ‖v k‖ ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left (pow_ne_zero 2 hσ.ne')
    rw [show effectiveSINR P H v w (ρBS / σUE ^ 2) k = 0 by
        dsimp only [S] at hsum0; rw [effectiveSINR_def]; dsimp only
        rw [hsum0, hvk0, mul_zero, add_zero, div_zero],
      add_zero, Real.log_one, ENNReal.ofReal_zero]; exact zero_le

/-- **Proposition 1 (`prop:achievable_sr`) Part 1 (bits in `ℝ≥0∞`)**: bit-rate inequality
`ofReal (logb 2 (1 + effectiveSINR)) ≤ mutualInfoRV / ofReal (log 2)`. -/
theorem uatf_mutualInfo_ge_effectiveSINR_bits {M K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) {ρBS σUE : ℝ}
    (hρ : 0 < ρBS) (hσ : 0 < σUE) (z : Ω → Fin K → Fin N → ℂ) (k : Fin K)
    (hs_law : HasLaw (fun ω ↦ s ω k) (InformationTheory.complexGaussian1D 0 1) P)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s P)
    (hIndep_z : IndepFun (fun ω ↦ ((H ω, w ω), s ω)) z P)
    (hg_memLp : ∀ j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 P)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 P) (hz_memLp : ∀ n, MemLp (fun ω ↦ z ω k n) 2 P)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂P = if i = j then 1 else 0)
    (hz_mean : ∀ n, ∫ ω, z ω k n ∂P = 0)
    (hz_cov : ∀ m n, ∫ ω, z ω k m * star (z ω k n) ∂P =
      if m = n then ((σUE ^ 2 : ℝ) : ℂ) else 0) :
    ENNReal.ofReal (Real.logb 2 (1 + effectiveSINR P H v w (ρBS / σUE ^ 2) k)) ≤
      InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
          (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) P /
        ENNReal.ofReal (Real.log 2) := by
  rw [Real.logb, ENNReal.ofReal_div_of_pos (Real.log_pos one_lt_two)]
  exact ENNReal.div_le_div_right (uatf_mutualInfo_ge_effectiveSINR_nats H v w s hρ hσ z k hs_law
    hIndep_s hIndep_z hg_memLp hs_memLp hz_memLp hs_cov hz_mean hz_cov) _

private lemma memLp_coord_of_hasLaw_properComplexGaussian {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ζ : Ω → Fin N → ℂ} {m : Fin N → ℂ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hζ : HasLaw ζ (properComplexGaussianMeasure m C) P) (n : Fin N) :
    MemLp (fun ω ↦ ζ ω n) 2 P := by
  rw [show (fun ω ↦ ζ ω n) = (fun x : Fin N → ℂ ↦ x n) ∘ ζ from rfl, ← memLp_map_measure_iff
    (measurable_pi_apply n).aestronglyMeasurable hζ.aemeasurable, hζ.map_eq]
  exact memLp_apply_properComplexGaussianMeasure m C n 2 (by simp)

private lemma integral_coord_zero_of_hasLaw_properComplexGaussian {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ζ : Ω → Fin N → ℂ} {C : Matrix (Fin N) (Fin N) ℂ}
    (hζ : HasLaw ζ (properComplexGaussianMeasure (0 : Fin N → ℂ) C) P) (n : Fin N) :
    ∫ ω, ζ ω n ∂P = 0 := by
  rw [show (fun ω ↦ ζ ω n) = (fun x : Fin N → ℂ ↦ x n) ∘ ζ from rfl,
    hζ.integral_comp (measurable_pi_apply n).aestronglyMeasurable]
  let L : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) n
  change ∫ x, L x ∂_ = 0
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_properComplexGaussianMeasure]
  rfl

private lemma integral_mul_conj_of_hasLaw_properComplexGaussian_one {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ζ : Ω → Fin N → ℂ} {σUE : ℝ}
    (hζ : HasLaw ζ (properComplexGaussianMeasure (0 : Fin N → ℂ)
      (((σUE ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P) (m n : Fin N) :
    ∫ ω, ζ ω m * star (ζ ω n) ∂P = if m = n then ((σUE ^ 2 : ℝ) : ℂ) else 0 := by
  rw [show (fun ω ↦ ζ ω m * star (ζ ω n)) = (fun x : Fin N → ℂ ↦ x m * star (x n)) ∘ ζ from rfl,
    hζ.integral_comp (by fun_prop)]
  have hC : (((σUE ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
    rw [Complex.coe_smul]; exact Matrix.PosSemidef.one.smul (sq_nonneg σUE)
  simpa [Matrix.smul_apply, Matrix.one_apply] using
    integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N → ℂ) hC m n

/-- **Finiteness and real bit-rate UatF lower bound**: when `v k ≠ 0`, `σ_UE > 0`, and
`z_k ~ CN(0, σ_UE^2 I_N)` is independent of `(H, w, s)`, the mutual information `I(s_k; yBar_k)`
is finite (`≠ ⊤`) and bounds `log_2(1 + effectiveSINR_k)` from above. -/
theorem uatf_mutualInfo_ne_top_and_bits_ge {M K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) {ρBS σUE : ℝ}
    (hρ : 0 < ρBS) (hσ : 0 < σUE) (z : Ω → Fin K → Fin N → ℂ) (k : Fin K)
    (hv : v k ≠ 0) (hs_law : HasLaw (fun ω ↦ s ω k) (InformationTheory.complexGaussian1D 0 1) P)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s P)
    (hIndep_z : IndepFun (fun ω ↦ ((H ω, w ω), s ω)) z P)
    (hg_memLp : ∀ j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 P)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 P)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂P = if i = j then 1 else 0)
    (hz_law : HasLaw (fun ω ↦ z ω k) (properComplexGaussianMeasure (0 : Fin N → ℂ)
      (((σUE ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P) :
    InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
        (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) P ≠ ⊤ ∧
      Real.logb 2 (1 + effectiveSINR P H v w (ρBS / σUE ^ 2) k) ≤
        (InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
          (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) P).toReal /
          Real.log 2 := by
  let Qk : Ω → (Fin K → ℂ) × (Fin K → ℂ) := fun ω ↦ (fun j ↦ quadFormVec (v k) (H ω k) (w ω j), s ω)
  let u : (Fin K → ℂ) × (Fin K → ℂ) → ℂ :=
    fun q ↦ ((Real.sqrt ρBS : ℝ) : ℂ) * ∑ j : Fin K, q.1 j * q.2 j
  let η : Ω → ℂ := fun ω ↦ ∑ n : Fin N, star (v k n) * z ω k n
  have hQk_ae : AEMeasurable Qk P :=
    (AEMeasurable.of_eval fun j ↦ (hg_memLp j).aestronglyMeasurable.aemeasurable).prodMk
      (AEMeasurable.of_eval fun j ↦ (hs_memLp j).aestronglyMeasurable.aemeasurable)
  have hη_law := hasLaw_shapingNoise_complexGaussian1D (v k) (fun ω ↦ z ω k) σUE hz_law
  have hη_ae : AEMeasurable η P := hη_law.aemeasurable
  have hY_eq : (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) =
      fun ω ↦ u (Qk ω) + η ω := by
    ext ω; simp only [shapedDownlinkSignal_def, u, Qk, η, Finset.mul_sum, mul_assoc]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ((Real.sqrt ρBS : ℝ) : ℂ) *
      (quadFormVec (v k) (H ω k) (w ω j) * s ω j)) (Finset.mem_univ k)]
  have hY_ae : AEMeasurable (fun ω ↦ u (Qk ω) + η ω) P :=
    ((by fun_prop : Measurable u).aemeasurable.comp_aemeasurable hQk_ae).add hη_ae
  have hind_Qk_η : IndepFun Qk η P := hIndep_z.comp (Measurable.prodMk
    (Measurable.of_eval fun j ↦ (measurable_quadFormVec_pair (v k) k j).comp measurable_fst)
    measurable_snd) (by fun_prop : Measurable fun z₀ : Fin K → Fin N → ℂ ↦
      ∑ n, star (v k n) * z₀ k n)
  let σ_η : ℝ := σUE ^ 2 * ‖v k‖ ^ 2
  have hσ_η_pos : 0 < σ_η := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  let κ : Kernel ((Fin K → ℂ) × (Fin K → ℂ)) ℂ := Kernel.comap (complexAWGNKernel 1 σ_η) u
    (by fun_prop)
  have hprobQ : IsProbabilityMeasure (P.map Qk) := inferInstance
  have hjoint_eq : (P.map fun ω ↦ (Qk ω, u (Qk ω) + η ω)) = (P.map Qk) ⊗ₘ κ := by
    let T : ((Fin K → ℂ) × (Fin K → ℂ)) × ℂ → ((Fin K → ℂ) × (Fin K → ℂ)) × ℂ :=
      fun p ↦ (p.1, u p.1 + p.2)
    have hT : Measurable T := by fun_prop
    have hT_comp : (P.map fun ω ↦ (Qk ω, u (Qk ω) + η ω)) =
        ((P.map Qk).prod (complexGaussian1D 0 σ_η)).map T := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hQk_ae hη_ae] at hind_Qk_η
      rw [← hη_law.map_eq, ← hind_Qk_η,
        AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (hQk_ae.prodMk hη_ae)]; rfl
    rw [hT_comp]; ext S hS
    rw [Measure.map_apply hT hS, Measure.compProd_apply hS, Measure.prod_apply (hT hS)]
    refine lintegral_congr fun q ↦ ?_
    have hκq : κ q = (complexGaussian1D 0 σ_η).map (fun w ↦ u q + w) := by
      have haff := map_affine_properComplexGaussianMeasure (0 : Unit → ℂ)
        (unit_const_posDef hσ_η_pos).posSemidef (1 : Matrix Unit Unit ℂ) (fun _ : Unit ↦ u q)
      rw [Matrix.mulVec_zero, zero_add, Matrix.one_mul, Matrix.conjTranspose_one,
        Matrix.mul_one] at haff
      have hm_eval : Measurable (fun x : Unit → ℂ ↦ x ()) := measurable_pi_apply ()
      have hadd_m : Measurable (fun w : ℂ ↦ u q + w) := by fun_prop
      have haff_m : Measurable (fun x : Unit → ℂ ↦
          (1 : Matrix Unit Unit ℂ) *ᵥ x + fun _ ↦ u q) := by fun_prop
      rw [complexGaussian1D_def, Measure.map_map hadd_m hm_eval,
        show (fun w : ℂ ↦ u q + w) ∘ (fun x : Unit → ℂ ↦ x ()) = (fun x : Unit → ℂ ↦ x ()) ∘
          fun x : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ) *ᵥ x + fun _ ↦ u q from
          funext fun x ↦ by simp [add_comm],
        ← Measure.map_map hm_eval haff_m, show (fun _ : Unit ↦ (0 : ℂ)) = 0 from rfl, haff]
      simp [κ, complexAWGNKernel_apply, complexGaussian1D_def]
    rw [hκq, Measure.map_apply (by fun_prop) (measurable_prodMk_left hS)]; rfl
  have hdpi : mutualInfoRV (fun ω ↦ s ω k) (fun ω ↦ u (Qk ω) + η ω) P ≤
      mutualInfoRV Qk (fun ω ↦ u (Qk ω) + η ω) P := by
    rw [show (fun ω ↦ s ω k) = (fun q : (Fin K → ℂ) × (Fin K → ℂ) ↦ q.2 k) ∘ Qk from rfl]
    exact mutualInfoRV_comp_le hQk_ae hY_ae ((measurable_pi_apply k).comp measurable_snd)
      measurable_id
  have hu_lp : MemLp (fun ω ↦ u (Qk ω)) 2 P := (memLp_finsetSum Finset.univ fun j _ ↦
    memLp_two_mul_of_indep hIndep_s (measurable_quadFormVec_pair (v k) k j) (measurable_pi_apply j)
      (hg_memLp j) (hs_memLp j)).const_mul _
  have hu_sq_int : Integrable (fun ω ↦ ‖u (Qk ω)‖ ^ 2 / σ_η) P :=
    ((memLp_two_iff_integrable_sq_norm hu_lp.aestronglyMeasurable).mp hu_lp).div_const σ_η
  have hkl_eval : (∫⁻ q, klDiv (κ q) (complexGaussian1D 0 σ_η) ∂(P.map Qk)) =
      ENNReal.ofReal (∫ ω, ‖u (Qk ω)‖ ^ 2 / σ_η ∂P) := by
    have hpt : (fun q ↦ klDiv (κ q) (complexGaussian1D 0 σ_η)) =
        fun q ↦ ENNReal.ofReal (‖u q‖ ^ 2 / σ_η) := by
      ext q; rw [show κ q = complexGaussian1D (u q) σ_η by simp [κ, complexAWGNKernel_apply],
        klDiv_complexGaussian1D (u q) 0 hσ_η_pos hσ_η_pos, div_self hσ_η_pos.ne', Real.log_one,
        zero_add, sub_zero, add_div, div_self hσ_η_pos.ne']; congr 1; ring
    have hm_ofReal : Measurable (fun q : (Fin K → ℂ) × (Fin K → ℂ) ↦
        ENNReal.ofReal (‖u q‖ ^ 2 / σ_η)) := ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [hpt, lintegral_map' hm_ofReal.aemeasurable hQk_ae, ← ofReal_integral_eq_lintegral_ofReal
      hu_sq_int (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  have hmi_ne_top : mutualInfoRV (fun ω ↦ s ω k)
      (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) P ≠ ⊤ := by
    rw [hY_eq]
    have hupper : mutualInfoRV Qk (fun ω ↦ u (Qk ω) + η ω) P ≤
        ENNReal.ofReal (∫ ω, ‖u (Qk ω)‖ ^ 2 / σ_η ∂P) := by
      rw [mutualInfoRV_def, hjoint_eq, ← channelMutualInfo_def]
      exact (channelMutualInfo_le_lintegral_klDiv (P.map Qk) κ
        (complexGaussian1D 0 σ_η)).trans hkl_eval.le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdpi.trans hupper)
  have hlog2 := Real.log_pos one_lt_two
  have htoReal := ENNReal.toReal_mono (ENNReal.div_ne_top hmi_ne_top
    (ENNReal.ofReal_pos.mpr hlog2).ne') (uatf_mutualInfo_ge_effectiveSINR_bits H v w s hρ hσ z k
      hs_law hIndep_s hIndep_z hg_memLp hs_memLp
      (fun n ↦ memLp_coord_of_hasLaw_properComplexGaussian hz_law n) hs_cov
      (fun n ↦ integral_coord_zero_of_hasLaw_properComplexGaussian hz_law n)
      (fun m n ↦ integral_mul_conj_of_hasLaw_properComplexGaussian_one hz_law m n))
  rw [ENNReal.toReal_ofReal (Real.logb_nonneg one_lt_two (le_add_of_nonneg_right
    (effectiveSINR_nonneg P H v w (div_nonneg hρ.le (sq_nonneg _)) k))),
    ENNReal.toReal_div, ENNReal.toReal_ofReal hlog2.le] at htoReal
  exact ⟨hmi_ne_top, htoReal⟩

/-- **Proposition 1 (`prop:achievable_sr`) Part 1 (summed over `Fin K`)**:
the sum of UatF bit rates `∑ k, log_2(1 + effectiveSINR_k)` is at most the sum of per-UE
mutual informations in bits. -/
theorem sum_logb_effectiveSINR_le_sum_mutualInfo {M K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Ω → Fin K → Fin M → ℂ) (s : Ω → Fin K → ℂ) {ρBS σUE : ℝ}
    (hρ : 0 < ρBS) (hσ : 0 < σUE) (z : Ω → Fin K → Fin N → ℂ) (hv : ∀ k, v k ≠ 0)
    (hs_law : ∀ k, HasLaw (fun ω ↦ s ω k) (InformationTheory.complexGaussian1D 0 1) P)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, w ω)) s P)
    (hIndep_z : IndepFun (fun ω ↦ ((H ω, w ω), s ω)) z P)
    (hg_memLp : ∀ k j, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (w ω j)) 2 P)
    (hs_memLp : ∀ j, MemLp (fun ω ↦ s ω j) 2 P)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂P = if i = j then 1 else 0)
    (hz_law : ∀ k, HasLaw (fun ω ↦ z ω k) (properComplexGaussianMeasure (0 : Fin N → ℂ)
      (((σUE ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P) :
    (∀ k : Fin K, InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
        (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) P ≠ ⊤) ∧
      (∑ k : Fin K, Real.logb 2 (1 + effectiveSINR P H v w (ρBS / σUE ^ 2) k)) ≤
        ∑ k : Fin K, (InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
          (fun ω ↦ shapedDownlinkSignal (H ω) v (w ω) (s ω) ρBS (z ω) k) P).toReal /
          Real.log 2 := by
  have hsingle := fun k ↦ uatf_mutualInfo_ne_top_and_bits_ge H v w s hρ hσ z k (hv k) (hs_law k)
    hIndep_s hIndep_z (hg_memLp k) hs_memLp hs_cov (hz_law k)
  exact ⟨fun k ↦ (hsingle k).1, Finset.sum_le_sum fun k _ ↦ (hsingle k).2⟩

private lemma memLp_effChannelLaw_coord_uatf {M K : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (k : Fin K) (m : Fin M) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun gH : Fin K → Fin M → ℂ ↦ gH k m) p (effChannelLaw Φ) := by
  rw [effChannelLaw_def]; exact (memLp_apply_properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) m p
    hp).comp_measurePreserving (measurePreserving_eval
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k)

private lemma memLp_effChannelInnerEst_joint {M K P : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (ρUE varrhoUE σBS : ℝ) (pVec : Fin P → Fin τ → ℂ)
    (k j : Fin K) :
    MemLp (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j) 2
      (jointChannelNoiseMeasure Φ τ σBS) := by
  rw [jointChannelNoiseMeasure_def]
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hgg : ∀ l : Fin K, ∀ m n : Fin M, MemLp (fun p : (Fin K → Fin M → ℂ) ×
      (Fin M × Fin τ → ℂ) ↦ star (p.1 k m) * p.1 l n) 2 ((effChannelLaw Φ).prod
      (pilotNoiseLaw M τ σBS)) := fun l m n ↦ (((memLp_effChannelLaw_coord_uatf Φ k m 4
    (by simp)).star.mul (memLp_effChannelLaw_coord_uatf Φ l n 4 (by simp))).comp_measurePreserving
      measurePreserving_fst)
  have hgz : ∀ m n : Fin M, ∀ t : Fin τ, MemLp (fun p : (Fin K → Fin M → ℂ) ×
      (Fin M × Fin τ → ℂ) ↦ star (p.1 k m) * p.2 (n, t)) 2 ((effChannelLaw Φ).prod
      (pilotNoiseLaw M τ σBS)) := fun m n t ↦ ((memLp_effChannelLaw_coord_uatf Φ k m 4
    (by simp)).star.comp_measurePreserving measurePreserving_fst).mul ((by
      rw [pilotNoiseLaw_def]; exact memLp_apply_properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ)
        (((σBS ^ 2 : ℝ) : ℂ) • 1) (n, t) 4 (by simp) :
        MemLp (fun z : Fin M × Fin τ → ℂ ↦ z (n, t)) 4 (pilotNoiseLaw M τ σBS)
      ).comp_measurePreserving measurePreserving_snd)
  let W : Matrix (Fin M) (Fin M) ℂ := Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹
  let c : ℂ := ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ)
  have hrew : effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j =
      fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ ∑ m : Fin M, ∑ n : Fin M, ∑ t : Fin τ,
        ((c * W m n * star (pVec (pilotOf j) t)) * (star (p.1 k m) * p.2 (n, t)) +
          ∑ l : Fin K, (c * W m n * ((Real.sqrt ρUE : ℝ) : ℂ) * pVec (pilotOf l) t *
            star (pVec (pilotOf j) t)) * (star (p.1 k m) * p.1 l n)) := by
    ext p; simp only [effChannelInnerEst_def, mmseEstEff_def, uplinkPilotSignalEff_def,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, star_star]
    change (∑ m : Fin M, star (p.1 k m) * (c * ∑ n : Fin M, W m n * ∑ t : Fin τ,
      ((∑ l : Fin K, ((Real.sqrt ρUE : ℝ) : ℂ) * (p.1 l n * pVec (pilotOf l) t)) +
        p.2 (n, t)) * star (pVec (pilotOf j) t))) = _
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [add_mul, mul_add, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]; simp only [mul_assoc]; rw [add_comm]
        exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l _ ↦ by ring)
  rw [hrew]; exact memLp_finsetSum Finset.univ fun m _ ↦ memLp_finsetSum Finset.univ fun n _ ↦
    memLp_finsetSum Finset.univ fun t _ ↦ MemLp.add ((hgz m n t).const_mul _)
      (memLp_finsetSum Finset.univ fun l _ ↦ (hgg l m n).const_mul _)

/-- **Proposition 1 (`prop:achievable_sr`) Part 1 (MRT specialization)**: under MRT precoding with
imperfect CSIT on a joint Gaussian effective-channel and pilot-noise space, the closed-form
ergodic sum-rate lower bound `ergodicSumRateLBImperfectCSIT` is at most the sum of per-UE
mutual informations in bits. -/
theorem ergodicSumRateLB_le_sum_mutualInfo_imperfectCSIT {M K N P τ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : ∀ j, (Cov j).PosSemidef)
    (pilotOf : Fin K → Fin P) (hτ : 0 < τ)
    {ρUE σBS ρBS σUE : ℝ} (hρUE : 0 < ρUE) (hσBS : 0 < σBS) (hρBS : 0 < ρBS) (hσUE : 0 < σUE)
    (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (Z : Ω → Matrix (Fin M) (Fin τ) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (hv : ∀ k, v k ≠ 0)
    (s : Ω → Fin K → ℂ) (z : Ω → Fin K → Fin N → ℂ)
    (hLaw : HasLaw
      (fun ω ↦ ((fun j m ↦ star (effChannel (v j) (H ω j) m)),
        fun a : Fin M × Fin τ ↦ Z ω a.1 a.2))
      (jointChannelNoiseMeasure (fun j ↦ effCov (Cov j) (v j)) τ σBS) μ)
    (hnorm : 0 < ∑ j : Fin K, (effCov (Cov j) (v j)).trace.re)
    (hs_law : ∀ k, HasLaw (fun ω ↦ s ω k) (InformationTheory.complexGaussian1D 0 1) μ)
    (hIndep_s : IndepFun (fun ω ↦ (H ω, Z ω)) s μ)
    (hIndep_z : IndepFun (fun ω ↦ ((H ω, Z ω), s ω)) z μ)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂μ = if i = j then 1 else 0)
    (hz_law : ∀ k, HasLaw (fun ω ↦ z ω k) (properComplexGaussianMeasure (0 : Fin N → ℂ)
      (((σUE ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    let Φ : Fin K → Matrix (Fin M) (Fin M) ℂ := fun j ↦ effCov (Cov j) (v j)
    let normHBarSq : ℝ := ∑ j : Fin K, (Φ j).trace.re
    let wMRT : Ω → Fin K → Fin M → ℂ := fun ω j ↦
      (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) •
        mmseEstEff Φ pilotOf τ ρUE (ρUE / σBS ^ 2)
          (uplinkPilotSignalEff (fun i ↦ effChannel (v i) (H ω i)) pVec pilotOf ρUE (Z ω))
          pVec j
    (∀ k : Fin K,
      InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
        (fun ω ↦ shapedDownlinkSignal (H ω) v (wMRT ω) (s ω) ρBS (z ω) k) μ ≠ ⊤) ∧
      ergodicSumRateLBImperfectCSIT Φ pilotOf τ (ρUE / σBS ^ 2) (ρBS / σUE ^ 2)
          (fun k ↦ ‖v k‖ ^ 2) ≤
        ∑ k : Fin K,
          (InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
            (fun ω ↦ shapedDownlinkSignal (H ω) v (wMRT ω) (s ω) ρBS (z ω) k) μ).toReal /
            Real.log 2 := by
  intro Φ normHBarSq wMRT
  let Ψ : Ω → (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) := fun ω ↦
    ((fun j m ↦ star (effChannel (v j) (H ω j) m)), fun a : Fin M × Fin τ ↦ Z ω a.1 a.2)
  let gBarHatHerm : Ω → Fin K → Fin M → ℂ := fun ω j ↦ mmseEstEff Φ pilotOf τ ρUE (ρUE / σBS ^ 2)
    (uplinkPilotSignalEff (fun i ↦ effChannel (v i) (H ω i)) pVec pilotOf ρUE (Z ω)) pVec j
  have hΦ : ∀ j, (Φ j).PosSemidef := fun j ↦ effCov_posSemidef (hCov j) (v j)
  have hFrob_eq : (∑ j : Fin K, ∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ) =
      normHBarSq := by
    have hint : ∀ j : Fin K, Integrable (fun ω ↦ ∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) μ :=
      fun j ↦ integrable_finsetSum Finset.univ fun m _ ↦ by
        have hlp : MemLp (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ p.1 j m) 2
            (jointChannelNoiseMeasure Φ τ σBS) := by
          rw [jointChannelNoiseMeasure_def]
          exact (memLp_effChannelLaw_coord_uatf Φ j m 2 (by simp)).comp_measurePreserving
            measurePreserving_fst
        rw [show (fun ω ↦ ‖effChannel (v j) (H ω j) m‖ ^ 2) =
            (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ ‖p.1 j m‖ ^ 2) ∘ Ψ from
            funext fun ω ↦ by dsimp only [Function.comp_apply, Ψ]; rw [norm_star]]
        exact (integrable_map_measure (by fun_prop : Measurable fun p : (Fin K → Fin M → ℂ) ×
          (Fin M × Fin τ → ℂ) ↦ ‖p.1 j m‖ ^ 2).aestronglyMeasurable hLaw.aemeasurable).mp
          (hLaw.map_eq ▸ (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp)
    have hmeas_g : Measurable fun gH : Fin K → Fin M → ℂ ↦
        ∑ j : Fin K, ∑ m : Fin M, ‖star (gH j m)‖ ^ 2 := by fun_prop
    have hmeas_p : Measurable fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        ∑ j : Fin K, ∑ m : Fin M, ‖star (p.1 j m)‖ ^ 2 := hmeas_g.comp measurable_fst
    have hmp := measurePreserving_fst (μ := effChannelLaw Φ) (ν := pilotNoiseLaw M τ σBS)
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint j, show (fun ω ↦ ∑ j : Fin K, ∑ m : Fin M,
        ‖effChannel (v j) (H ω j) m‖ ^ 2) = (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
          ∑ j : Fin K, ∑ m : Fin M, ‖star (p.1 j m)‖ ^ 2) ∘ Ψ from funext fun ω ↦ by
        dsimp only [Function.comp_apply, Ψ]; simp only [star_star],
      hLaw.integral_comp hmeas_p.aestronglyMeasurable, jointChannelNoiseMeasure_def]
    change (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        (fun gH : Fin K → Fin M → ℂ ↦ ∑ j : Fin K, ∑ m : Fin M, ‖star (gH j m)‖ ^ 2) p.1
        ∂(effChannelLaw Φ).prod (pilotNoiseLaw M τ σBS)) = normHBarSq
    rw [← integral_map measurable_fst.aemeasurable hmeas_g.aestronglyMeasurable, hmp.map_eq]
    exact integral_frobNormSq_effChannel hΦ
  have hΦ_meas_w : Measurable fun q : (Fin K → Matrix (Fin N) (Fin M) ℂ) ×
      Matrix (Fin M) (Fin τ) ℂ ↦ (q.1, fun j : Fin K ↦ (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) •
        mmseEstEff Φ pilotOf τ ρUE (ρUE / σBS ^ 2) (uplinkPilotSignalEff
          (fun i ↦ effChannel (v i) (q.1 i)) pVec pilotOf ρUE q.2) pVec j) := by
    have hq1 : ∀ i n m, Measurable fun q : (Fin K → Matrix (Fin N) (Fin M) ℂ) ×
        Matrix (Fin M) (Fin τ) ℂ ↦ q.1 i n m := fun i n m ↦ (((measurable_pi_apply m).comp
      (measurable_pi_apply n)).comp (Matrix.ofMeasurableEquiv (Fin N) (Fin M) ℂ).symm.measurable
      ).comp ((measurable_pi_apply i).comp measurable_fst)
    have hq2 : ∀ m t, Measurable fun q : (Fin K → Matrix (Fin N) (Fin M) ℂ) ×
        Matrix (Fin M) (Fin τ) ℂ ↦ q.2 m t := fun m t ↦ (((measurable_pi_apply t).comp
      (measurable_pi_apply m)).comp (Matrix.ofMeasurableEquiv (Fin M) (Fin τ) ℂ).symm.measurable
      ).comp measurable_snd
    refine measurable_fst.prodMk (Measurable.of_eval fun j ↦ Measurable.of_eval fun m ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, mmseEstEff_def, Matrix.mulVec, dotProduct,
      uplinkPilotSignalEff_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, effChannel_apply]
    refine measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun n _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦
        (Measurable.add (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
          ((continuous_star.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul (hq1 l i n))).mul measurable_const))
          (hq2 n t)).mul measurable_const)))
  have hg_memLp : ∀ k j : Fin K, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (wMRT ω j)) 2 μ :=
    fun k j ↦ by
      have hlp_p := (memLp_effChannelInnerEst_joint Φ pilotOf τ ρUE (ρUE / σBS ^ 2) σBS pVec k j
        ).const_mul (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ)
      have hlp_map : MemLp (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
          (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) *
            effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k j p) 2 (μ.map Ψ) :=
        hLaw.map_eq.symm ▸ hlp_p
      rw [show (fun ω ↦ quadFormVec (v k) (H ω k) (wMRT ω j)) =
          (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
            (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) *
              effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k j p) ∘ Ψ from
          funext fun ω ↦ by
            dsimp only [Function.comp_apply, wMRT]; rw [quadFormVec_smul_right]; congr 1
            simp only [quadFormVec_def, effChannelInnerEst_def, Ψ, star_star]; rfl,
        ← memLp_map_measure_iff hlp_map.aestronglyMeasurable hLaw.aemeasurable]; exact hlp_map
  have hs_memLp : ∀ j : Fin K, MemLp (fun ω ↦ s ω j) 2 μ := fun j ↦ by
    rw [show (fun ω ↦ s ω j) = id ∘ fun ω ↦ s ω j from rfl, ← memLp_map_measure_iff
      aestronglyMeasurable_id (hs_law j).aemeasurable, (hs_law j).map_eq]
    exact memLp_id_complexGaussian1D 0 1 2 (by simp)
  have hbound := sum_logb_effectiveSINR_le_sum_mutualInfo H v wMRT s hρBS hσUE z hv hs_law
    (hIndep_s.comp hΦ_meas_w measurable_id)
    (hIndep_z.comp (hΦ_meas_w.prodMap measurable_id) measurable_id) hg_memLp hs_memLp hs_cov hz_law
  have hsinr_eq : ∀ k : Fin K, effectiveSINR μ H v wMRT (ρBS / σUE ^ 2) k =
      imperfectCSITSINR Φ pilotOf τ (ρUE / σBS ^ 2) (ρBS / σUE ^ 2) (‖v k‖ ^ 2) k := fun k ↦ by
    have h1 := effectiveSINR_mrt_eq μ H gBarHatHerm v (ρBS / σUE ^ 2) (hFrob_eq ▸ hnorm) k
    have h2 := mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw hCov pilotOf hτ hρUE hσBS ρBS σUE
      pVec hpilot H Z v hLaw k
    dsimp only at h1 h2; rw [hFrob_eq] at h1
    exact (h1 : effectiveSINR μ H v wMRT (ρBS / σUE ^ 2) k =
      mrtEffectiveSINR μ H gBarHatHerm v (ρBS / σUE ^ 2) k).trans h2
  rw [ergodicSumRateLB_imperfectCSIT_def, ergodicSumRateLB_def]; simp_rw [← hsinr_eq]; exact hbound

/-- **Proposition 1 (`prop:achievable_sr`) Part 1 (perfect-CSIT MRT specialization)**: under
true-channel MRT precoding on an effective-channel Gaussian probability space, the closed-form
perfect-CSIT ergodic sum-rate lower bound `ergodicSumRateLBPerfectCSIT` is at most the sum of
per-UE mutual informations in bits. -/
theorem ergodicSumRateLB_le_sum_mutualInfo_perfectCSIT {M K N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : ∀ j, (Cov j).PosSemidef)
    {ρBS σUE : ℝ} (hρBS : 0 < ρBS) (hσUE : 0 < σUE)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (hv : ∀ k, v k ≠ 0)
    (s : Ω → Fin K → ℂ) (z : Ω → Fin K → Fin N → ℂ)
    (hLaw : HasLaw (fun ω j m ↦ star (effChannel (v j) (H ω j) m))
      (effChannelLaw (fun j ↦ effCov (Cov j) (v j))) μ)
    (hnorm : 0 < ∑ j : Fin K, (effCov (Cov j) (v j)).trace.re)
    (hs_law : ∀ k, HasLaw (fun ω ↦ s ω k) (InformationTheory.complexGaussian1D 0 1) μ)
    (hIndep_s : IndepFun H s μ) (hIndep_z : IndepFun (fun ω ↦ (H ω, s ω)) z μ)
    (hs_cov : ∀ i j, ∫ ω, s ω i * star (s ω j) ∂μ = if i = j then 1 else 0)
    (hz_law : ∀ k, HasLaw (fun ω ↦ z ω k) (properComplexGaussianMeasure (0 : Fin N → ℂ)
      (((σUE ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    let Φ : Fin K → Matrix (Fin M) (Fin M) ℂ := fun j ↦ effCov (Cov j) (v j)
    let normHBarSq : ℝ := ∑ j : Fin K, (Φ j).trace.re
    let wMRT : Ω → Fin K → Fin M → ℂ := fun ω j ↦
      (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) • fun m ↦ star (effChannel (v j) (H ω j) m)
    (∀ k : Fin K,
      InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
        (fun ω ↦ shapedDownlinkSignal (H ω) v (wMRT ω) (s ω) ρBS (z ω) k) μ ≠ ⊤) ∧
      ergodicSumRateLBPerfectCSIT Φ (ρBS / σUE ^ 2) (fun k ↦ ‖v k‖ ^ 2) ≤
        ∑ k : Fin K,
          (InformationTheory.mutualInfoRV (fun ω ↦ s ω k)
            (fun ω ↦ shapedDownlinkSignal (H ω) v (wMRT ω) (s ω) ρBS (z ω) k) μ).toReal /
            Real.log 2 := by
  intro Φ normHBarSq wMRT
  let Ψ : Ω → Fin K → Fin M → ℂ := fun ω j m ↦ star (effChannel (v j) (H ω j) m)
  let gBarHatHerm : Ω → Fin K → Fin M → ℂ := Ψ
  have hΦ : ∀ j, (Φ j).PosSemidef := fun j ↦ effCov_posSemidef (hCov j) (v j)
  have hFrob_eq : (∑ j : Fin K, ∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ) =
      normHBarSq := by
    have hint : ∀ j : Fin K, Integrable (fun ω ↦ ∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) μ :=
      fun j ↦ integrable_finsetSum Finset.univ fun m _ ↦ by
        have hlp := memLp_effChannelLaw_coord_uatf Φ j m 2 (by simp)
        rw [show (fun ω ↦ ‖effChannel (v j) (H ω j) m‖ ^ 2) =
            (fun gH : Fin K → Fin M → ℂ ↦ ‖gH j m‖ ^ 2) ∘ Ψ from
            funext fun ω ↦ by dsimp only [Function.comp_apply, Ψ]; rw [norm_star]]
        exact (integrable_map_measure (by fun_prop : Measurable fun gH : Fin K → Fin M → ℂ ↦
          ‖gH j m‖ ^ 2).aestronglyMeasurable hLaw.aemeasurable).mp
          (hLaw.map_eq ▸ (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp)
    have hmeas_g : Measurable fun gH : Fin K → Fin M → ℂ ↦
        ∑ j : Fin K, ∑ m : Fin M, ‖star (gH j m)‖ ^ 2 := by fun_prop
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint j, show (fun ω ↦ ∑ j : Fin K, ∑ m : Fin M,
        ‖effChannel (v j) (H ω j) m‖ ^ 2) = (fun gH : Fin K → Fin M → ℂ ↦
          ∑ j : Fin K, ∑ m : Fin M, ‖star (gH j m)‖ ^ 2) ∘ Ψ from funext fun ω ↦ by
        dsimp only [Function.comp_apply, Ψ]; simp only [star_star],
      hLaw.integral_comp hmeas_g.aestronglyMeasurable]
    exact integral_frobNormSq_effChannel hΦ
  have hΦ_meas_w : Measurable fun H₀ : Fin K → Matrix (Fin N) (Fin M) ℂ ↦
      (H₀, fun j : Fin K ↦ (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) •
        fun m : Fin M ↦ star (effChannel (v j) (H₀ j) m)) := by
    have hH₀ : ∀ i n m, Measurable fun H₀ : Fin K → Matrix (Fin N) (Fin M) ℂ ↦ H₀ i n m :=
      fun i n m ↦ (((measurable_pi_apply m).comp (measurable_pi_apply n)).comp
        (Matrix.ofMeasurableEquiv (Fin N) (Fin M) ℂ).symm.measurable).comp (measurable_pi_apply i)
    refine measurable_id.prodMk (Measurable.of_eval fun j ↦ Measurable.of_eval fun m ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, effChannel_apply]
    exact measurable_const.mul (continuous_star.measurable.comp
      (Finset.measurable_sum Finset.univ fun n _ ↦ measurable_const.mul (hH₀ j n m)))
  have hg_memLp : ∀ k j : Fin K, MemLp (fun ω ↦ quadFormVec (v k) (H ω k) (wMRT ω j)) 2 μ :=
    fun k j ↦ by
      let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
      have hlp_g : MemLp (fun gH : Fin K → Fin M → ℂ ↦
          (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) * ∑ m : Fin M, star (gH k m) * gH j m) 2
          (effChannelLaw Φ) :=
        (memLp_finsetSum Finset.univ fun m _ ↦
          (memLp_effChannelLaw_coord_uatf Φ k m 4 (by simp)).star.mul
            (memLp_effChannelLaw_coord_uatf Φ j m 4 (by simp))).const_mul _
      have hlp_map : MemLp (fun gH : Fin K → Fin M → ℂ ↦
          (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) * ∑ m : Fin M, star (gH k m) * gH j m) 2
          (μ.map Ψ) := hLaw.map_eq.symm ▸ hlp_g
      rw [show (fun ω ↦ quadFormVec (v k) (H ω k) (wMRT ω j)) =
          (fun gH : Fin K → Fin M → ℂ ↦ (((Real.sqrt normHBarSq)⁻¹ : ℝ) : ℂ) *
            ∑ m : Fin M, star (gH k m) * gH j m) ∘ Ψ from funext fun ω ↦ by
          dsimp only [Function.comp_apply, wMRT]
          rw [quadFormVec_smul_right]; congr 1
          simp only [quadFormVec_def, Ψ, star_star],
        ← memLp_map_measure_iff hlp_map.aestronglyMeasurable hLaw.aemeasurable]
      exact hlp_map
  have hs_memLp : ∀ j : Fin K, MemLp (fun ω ↦ s ω j) 2 μ := fun j ↦ by
    rw [show (fun ω ↦ s ω j) = id ∘ fun ω ↦ s ω j from rfl, ← memLp_map_measure_iff
      aestronglyMeasurable_id (hs_law j).aemeasurable, (hs_law j).map_eq]
    exact memLp_id_complexGaussian1D 0 1 2 (by simp)
  have hbound := sum_logb_effectiveSINR_le_sum_mutualInfo H v wMRT s hρBS hσUE z hv hs_law
    (hIndep_s.comp hΦ_meas_w measurable_id)
    (hIndep_z.comp (hΦ_meas_w.prodMap measurable_id) measurable_id) hg_memLp hs_memLp hs_cov hz_law
  have hsinr_eq : ∀ k : Fin K, effectiveSINR μ H v wMRT (ρBS / σUE ^ 2) k =
      perfectCSITSINR Φ (ρBS / σUE ^ 2) (‖v k‖ ^ 2) k := fun k ↦ by
    have h1 := effectiveSINR_mrt_eq μ H gBarHatHerm v (ρBS / σUE ^ 2) (hFrob_eq ▸ hnorm) k
    have h2 := mrtEffectiveSINR_eq_perfectCSITSINR_of_hasLaw hCov (ρBS / σUE ^ 2) H v hLaw k
    dsimp only at h1 h2; rw [hFrob_eq] at h1
    exact (h1 : effectiveSINR μ H v wMRT (ρBS / σUE ^ 2) k =
      mrtEffectiveSINR μ H gBarHatHerm v (ρBS / σUE ^ 2) k).trans h2
  rw [ergodicSumRateLB_perfectCSIT_def, ergodicSumRateLB_def]; simp_rw [← hsinr_eq]; exact hbound

end InformationTheoryUatFBound

end Papers.arxiv_2106_07952
