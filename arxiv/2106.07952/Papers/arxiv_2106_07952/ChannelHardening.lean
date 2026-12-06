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

public import Papers.arxiv_2106_07952.UatFAchievability

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Asymptotic Channel Hardening, Rayleigh i.i.d. Limit, and Rank-1 LoS Counterexample

Formalizes Part 2 of Proposition 1 (Eqs. (18)–(19)) of Mursia, Atzeni,
Cottatellucci, and Gesbert (`arXiv:2106.07952v2`) under standard Lean axioms:

1. **General `L¹` channel hardening**: `tendsto_ergodicSumRateLB_sub_expected_shapedSumRate`
   proves `RBar^{lb}_M - 𝔼[RBar_M] → 0` whenever thermal noise floors are uniformly bounded away
   from `0` and both desired signal power and inter-UE interference harden in `L¹`.
2. **Shared-pilot i.i.d. Rayleigh MRT realization**:
   `tendsto_rayleigh_iid_ergodicSumRateLB_sub_expected` proves `RBar^{lb}_M - 𝔼[RBar_M] → 0` for
   `K = 2` UEs sharing a pilot (`τ = 1`) over `M + 1` i.i.d. Rayleigh antennas (`Φ_M k = I_{M+1}`).
3. **Rank-1 LoS counterexample**: `prop1_rank1_los_counterexample` constructs fixed rank-1
   unit-trace LoS covariances `Φ_M 0 = e₀ e₀ᴴ` where `RBar^{lb}_M < 1` and `1 < 𝔼[RBar_M]` for
   every `M : ℕ`, showing that hardening cannot be omitted from Proposition 1.

## Main declarations

- `Papers.arxiv_2106_07952.tendsto_ergodicSumRateLB_sub_expected_shapedSumRate`,
  `Papers.arxiv_2106_07952.tendsto_rayleigh_iid_ergodicSumRateLB_sub_expected`,
  `Papers.arxiv_2106_07952.prop1_rank1_los_counterexample`.

## Source correspondence

- `arXiv:2106.07952v2`, Section III.C, Proposition 1 (Eqs. (18)–(19),
  `lim_{M → ∞} RBar^{lb} = 𝔼[RBar]`): `tendsto_ergodicSumRateLB_sub_expected_shapedSumRate`,
  `tendsto_rayleigh_iid_ergodicSumRateLB_sub_expected`, and `prop1_rank1_los_counterexample`.

## Formalization notes

- Proposition 1 (Eq. (19), `main.tex:260--264`) claims
  `lim_{M → ∞} RBar^{lb} = 𝔼[RBar]` without imposing a channel-hardening or spatial-diversity
  hypothesis on the covariance sequence; `prop1_rank1_los_counterexample` refutes the unguarded
  limit for fixed rank-1 unit-trace LoS covariances, while
  `tendsto_ergodicSumRateLB_sub_expected_shapedSumRate` and
  `tendsto_rayleigh_iid_ergodicSumRateLB_sub_expected` establish the limit under hardening.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix Topology

namespace Papers.arxiv_2106_07952

open scoped Papers.arxiv_2106_07952

section AsymptoticHardeningAndCounterexample

private lemma unit_const_posDef_hardening {v : ℝ} (hv : 0 < v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosDef := by
  rw [show (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) = Matrix.diagonal fun _ : Unit ↦ (v : ℂ) by
    ext i j; simp, Matrix.posDef_diagonal_iff]; exact fun _ ↦ Complex.pos_iff.mpr ⟨hv, rfl⟩

private lemma complex_norm_sub_sq_hardening (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * star v).re := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hvu : (v * star u).re = (u * star v).re := by simp [Complex.mul_re]; ring
  rw [hn (u - v), hn u, hn v]; simp only [sub_mul, mul_sub, star_sub, Complex.sub_re]; linarith

private lemma holderTriple_four_four_two_hardening : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

private lemma hasLaw_eval_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i₀ : ι) (v : ℝ) (hv : C i₀ i₀ = (v : ℂ)) :
    HasLaw (fun x : ι → ℂ ↦ x i₀) (complexGaussian1D 0 v)
      (properComplexGaussianMeasure (0 : ι → ℂ) C) := by
  refine ⟨(measurable_pi_apply i₀).aemeasurable, ?_⟩
  let L : Matrix Unit ι ℂ := Matrix.of fun _ i ↦ if i = i₀ then 1 else 0
  have haff := map_affine_properComplexGaussianMeasure (0 : ι → ℂ) hC L 0
  have hcov : L * C * Lᴴ = Matrix.of fun _ _ : Unit ↦ (v : ℂ) := by
    ext ⟨⟩ ⟨⟩; simp only [L, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb]) (by simp),
      Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [hv]
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  have hcomp : (fun x : ι → ℂ ↦ x i₀) = (fun y : Unit → ℂ ↦ y ()) ∘ fun x ↦ L *ᵥ x + 0 :=
    funext fun x ↦ by
      simp only [Function.comp_apply, L, Matrix.mulVec, dotProduct, Matrix.of_apply, add_zero]
      rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  rw [hcomp, ← Measure.map_map (measurable_pi_apply ()) (by fun_prop), haff, complexGaussian1D_def]
  rfl

private lemma properComplexGaussianPDF_unit_apply_hardening (m : ℂ) {v : ℝ} (hv : 0 < v) (x : ℂ) :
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
  rw [properComplexGaussianPDFReal_of_posDef _ _ (unit_const_posDef_hardening hv), hdet, hquad,
    Fintype.card_unit, pow_one, neg_div, div_eq_inv_mul, mul_comm]

private lemma memLp_effChannelLaw_coord_hardening {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) (m : Fin M) (p : ℝ≥0∞)
    (hp : p ≠ ∞) :
    MemLp (fun gH : Fin K → Fin M → ℂ ↦ gH k m) p (effChannelLaw Φ) := by
  rw [effChannelLaw_def]; exact (memLp_apply_properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) m p
    hp).comp_measurePreserving (measurePreserving_eval
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k)

private lemma memLp_effChannelInnerEst_hardening {M K P : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P) (τ : ℕ)
    (ρUE varrhoUE σBS : ℝ) (pVec : Fin P → Fin τ → ℂ) (k j : Fin K) :
    MemLp (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j) 2
      (jointChannelNoiseMeasure Φ τ σBS) := by
  rw [jointChannelNoiseMeasure_def]
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_hardening
  have hgg : ∀ l : Fin K, ∀ m n : Fin M, MemLp (fun p : (Fin K → Fin M → ℂ) ×
      (Fin M × Fin τ → ℂ) ↦ star (p.1 k m) * p.1 l n) 2 ((effChannelLaw Φ).prod
      (pilotNoiseLaw M τ σBS)) := fun l m n ↦ (((memLp_effChannelLaw_coord_hardening Φ k m 4
    (by simp)).star.mul (memLp_effChannelLaw_coord_hardening Φ l n 4
      (by simp))).comp_measurePreserving measurePreserving_fst)
  have hgz : ∀ m n : Fin M, ∀ t : Fin τ, MemLp (fun p : (Fin K → Fin M → ℂ) ×
      (Fin M × Fin τ → ℂ) ↦ star (p.1 k m) * p.2 (n, t)) 2 ((effChannelLaw Φ).prod
      (pilotNoiseLaw M τ σBS)) := fun m n t ↦ ((memLp_effChannelLaw_coord_hardening Φ k m 4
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

private lemma l2_variance_eq_integral_normSq_sub_uatf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℂ} (hX : MemLp X 2 μ) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖∫ ω, X ω ∂μ‖ ^ 2 := by
  let m : ℂ := ∫ ω', X ω' ∂μ; have hX_int : Integrable X μ := hX.integrable one_le_two
  have hXX := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hXm : Integrable (fun ω ↦ (X ω * star m).re) μ :=
    Complex.reCLM.integrable_comp (hX_int.mul_const (star m))
  have hadd : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + ‖m‖ ^ 2) μ := hXX.add (integrable_const _)
  have hre : (∫ ω, (X ω * star m).re ∂μ) = ‖m‖ ^ 2 := by
    have h := Complex.reCLM.integral_comp_comm (hX_int.mul_const (star m))
    simp only [Complex.reCLM_apply] at h
    rw [h, integral_mul_const, show (∫ ω, X ω ∂μ) = m from rfl, RCLike.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change ∫ ω, ‖X ω - m‖ ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2
  simp_rw [fun ω ↦ complex_norm_sub_sq_hardening (X ω) m]
  rw [integral_sub hadd (hXm.const_mul 2), integral_add hXX (integrable_const _),
    integral_const_mul, hre, integral_const, probReal_univ, one_smul]; ring

private lemma abs_log_sub_log_le {u v c₀ : ℝ} (hc₀ : 0 < c₀) (hu : c₀ ≤ u) (hv : c₀ ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / c₀ := by
  have hbd : ∀ a b : ℝ, 0 < a → c₀ ≤ b → Real.log a - Real.log b ≤ |a - b| / c₀ :=
    fun a b ha hb ↦ by
      have hb_pos := lt_of_lt_of_le hc₀ hb
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb_pos)
      rw [Real.log_div ha.ne' hb_pos.ne', show a / b - 1 = (a - b) / b by field_simp [hb_pos.ne']]
        at h1
      exact h1.trans ((div_le_div_of_nonneg_right (le_abs_self _) hb_pos.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hc₀ hb))
  refine abs_sub_le_iff.mpr ⟨hbd u v (lt_of_lt_of_le hc₀ hu) hv, ?_⟩
  rw [abs_sub_comm]; exact hbd v u (lt_of_lt_of_le hc₀ hv) hu

private lemma abs_logb_one_add_div_sub_le {x x' y y' c₀ : ℝ} (hc₀ : 0 < c₀)
    (hx : 0 ≤ x) (hx' : 0 ≤ x') (hy : c₀ ≤ y) (hy' : c₀ ≤ y') :
    |Real.logb 2 (1 + x / y) - Real.logb 2 (1 + x' / y')| ≤
      (|x - x'| + 2 * |y - y'|) / (c₀ * Real.log 2) := by
  have hy_pos := lt_of_lt_of_le hc₀ hy; have hy'_pos := lt_of_lt_of_le hc₀ hy'
  have hnum : |Real.log (y + x) - Real.log (y' + x')| ≤ (|x - x'| + |y - y'|) / c₀ :=
    (abs_log_sub_log_le hc₀ (by linarith) (by linarith)).trans (div_le_div_of_nonneg_right
      (by rw [show (y + x) - (y' + x') = (x - x') + (y - y') by ring]; exact abs_add_le _ _) hc₀.le)
  have hlog : |Real.log (1 + x / y) - Real.log (1 + x' / y')| ≤ (|x - x'| + 2 * |y - y'|) / c₀ := by
    rw [show 1 + x / y = (y + x) / y by field_simp [hy_pos.ne'],
      show 1 + x' / y' = (y' + x') / y' by field_simp [hy'_pos.ne'], Real.log_div (by linarith)
        hy_pos.ne', Real.log_div (by linarith) hy'_pos.ne', show (Real.log (y + x) - Real.log y) -
        (Real.log (y' + x') - Real.log y') = (Real.log (y + x) - Real.log (y' + x')) -
        (Real.log y - Real.log y') by ring]
    exact (abs_sub _ _).trans ((add_le_add hnum (abs_log_sub_log_le hc₀ hy hy')).trans_eq (by ring))
  have hlog2 := Real.log_pos one_lt_two
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2]
  exact (div_le_div_of_nonneg_right hlog hlog2.le).trans_eq (by ring)

private lemma logb_one_add_div_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.logb 2 (1 + x / y) ≤ x / (y * Real.log 2) := by
  have h := (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x / y)).trans_eq
    (add_sub_cancel_left 1 (x / y))
  rw [Real.logb]
  exact (div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le).trans_eq (by ring)

private lemma logb_self_div_succ_mono {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    Real.logb 2 (1 + t / (t + 1)) ≤ Real.logb 2 (1 + s / (s + 1)) := by
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_; have hs := ht.trans hts
  have hfrac : t / (t + 1) ≤ s / (s + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  linarith

private lemma logb_self_div_succ_le_one {t : ℝ} (ht : 0 ≤ t) :
    Real.logb 2 (1 + t / (t + 1)) ≤ 1 := by
  have hdl : t / (t + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)).trans_eq
    (Real.logb_self_eq_one one_lt_two)

private lemma integrable_logb_ratio_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω) (hX_ae : AEMeasurable X μ) :
    Integrable (fun ω ↦ Real.logb 2 (1 + X ω / (X ω + 1))) μ := by
  refine Integrable.of_mem_Icc 0 1 ?_ (Filter.Eventually.of_forall fun ω ↦ ⟨Real.logb_nonneg
    one_lt_two (le_add_of_nonneg_right (div_nonneg (hX_nn ω) (by linarith [hX_nn ω]))),
    logb_self_div_succ_le_one (hX_nn ω)⟩)
  simp only [Real.logb]; exact (Real.measurable_log.comp_aemeasurable
    (aemeasurable_const.add (hX_ae.div (hX_ae.add aemeasurable_const)))).div_const (Real.log 2)

private lemma tendsto_logb_one_add_div_add_const (c : ℝ) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun M ↦ Real.logb 2 (1 + f M / (f M + c))) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / (x + c)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ (1 + c * x⁻¹)⁻¹) atTop (𝓝 ((1 + c * 0)⁻¹)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).inv₀ (by norm_num)
    norm_num at h0; refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.logb 2 (1 + t)) 1 := by
    simp only [Real.logb]; exact ((Real.continuousAt_log (by norm_num)).comp
      (continuousAt_const.add continuousAt_id)).div_const _
  have hl := hcont.tendsto.comp (hdiv.comp hf)
  rwa [show (1 + 1 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at hl

/-- **Proposition 1 (`prop:achievable_sr`) Part 2 (General Channel-Hardening Theorem)**:
whenever the per-UE thermal noise floor `(1 / ϱ_BS) ‖v_{M,k}‖^2` is uniformly bounded below by
`c₀ > 0` and both the desired signal power and the inter-UE interference power harden in `L¹`,
the UatF ergodic sum-rate lower bound converges to the expected instantaneous sum rate
`RBar^{lb}_M - 𝔼[RBar_M] → 0`. -/
theorem tendsto_ergodicSumRateLB_sub_expected_shapedSumRate {K : ℕ}
    {M_ant N : ℕ → ℕ} {Ω : ℕ → Type*} [∀ M, MeasurableSpace (Ω M)]
    (P : ∀ M, Measure (Ω M)) [∀ M, IsProbabilityMeasure (P M)]
    (H : ∀ M, Ω M → Fin K → Matrix (Fin (N M)) (Fin (M_ant M)) ℂ)
    (v : ∀ M, Fin K → EuclideanSpace ℂ (Fin (N M)))
    (w : ∀ M, Ω M → Fin K → Fin (M_ant M) → ℂ) (ϱBS c₀ : ℝ) (hc₀ : 0 < c₀)
    (hv_lb : ∀ M k, c₀ ≤ (1 / ϱBS) * ‖v M k‖ ^ 2)
    (hg_lp : ∀ M k j, MemLp (fun ω ↦ quadFormVec (v M k) (H M ω k) (w M ω j)) 2 (P M))
    (hsig_hard : ∀ k, Tendsto (fun M ↦
      ∫ ω, |‖quadFormVec (v M k) (H M ω k) (w M ω k)‖ ^ 2 -
        ‖∫ ω', quadFormVec (v M k) (H M ω' k) (w M ω' k) ∂P M‖ ^ 2| ∂P M) atTop (𝓝 0))
    (hint_hard : ∀ k, Tendsto (fun M ↦
      ∫ ω, |(∑ j ∈ Finset.univ.erase k, ‖quadFormVec (v M k) (H M ω k) (w M ω j)‖ ^ 2) -
        (∑ j ∈ Finset.univ.erase k,
          ∫ ω', ‖quadFormVec (v M k) (H M ω' k) (w M ω' j)‖ ^ 2 ∂P M)| ∂P M) atTop (𝓝 0)) :
    Tendsto (fun M ↦
      ergodicSumRateLB (fun k ↦ effectiveSINR (P M) (H M) (v M) (w M) ϱBS k) -
        ∫ ω, shapedSumRate (H M ω) (v M) (w M ω) ϱBS ∂P M) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let rateK : ∀ M, Fin K → Ω M → ℝ := fun M k ω ↦ Real.logb 2 (1 +
    ‖quadFormVec (v M k) (H M ω k) (w M ω k)‖ ^ 2 / ((∑ j ∈ Finset.univ.erase k,
      ‖quadFormVec (v M k) (H M ω k) (w M ω j)‖ ^ 2) + (1 / ϱBS) * ‖v M k‖ ^ 2))
  have hrate_int : ∀ M k, Integrable (rateK M k) (P M) := fun M k ↦ by
    have hX_int := (memLp_two_iff_integrable_sq_norm (hg_lp M k k).aestronglyMeasurable).mp
      (hg_lp M k k)
    have hmeas_g : ∀ j : Fin K, AEStronglyMeasurable
        (fun ω ↦ ‖quadFormVec (v M k) (H M ω k) (w M ω j)‖ ^ 2) (P M) :=
      fun j ↦ (hg_lp M k j).aestronglyMeasurable.norm.pow 2
    have hmeas_den : AEStronglyMeasurable (fun ω ↦ (∑ j ∈ Finset.univ.erase k,
        ‖quadFormVec (v M k) (H M ω k) (w M ω j)‖ ^ 2) + (1 / ϱBS) * ‖v M k‖ ^ 2) (P M) :=
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hmeas_g j).add aestronglyMeasurable_const
    have hmeas_r : AEStronglyMeasurable (rateK M k) (P M) := by
      simp only [rateK, Real.logb]
      exact ((Real.measurable_log.comp_aemeasurable (aemeasurable_const.add
        ((hmeas_g k).aemeasurable.div hmeas_den.aemeasurable))).div_const _).aestronglyMeasurable
    refine (hX_int.div_const (c₀ * Real.log 2)).mono' hmeas_r
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hden_lb : c₀ ≤ (∑ j ∈ Finset.univ.erase k,
        ‖quadFormVec (v M k) (H M ω k) (w M ω j)‖ ^ 2) + (1 / ϱBS) * ‖v M k‖ ^ 2 :=
      le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hv_lb M k)
    have hden_pos := lt_of_lt_of_le hc₀ hden_lb
    rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hden_pos.le)))]
    exact (logb_one_add_div_le (sq_nonneg _) hden_pos).trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (mul_pos hc₀ hlog2) (mul_le_mul_of_nonneg_right hden_lb hlog2.le))
  have hterm : ∀ k : Fin K, Tendsto (fun M ↦ Real.logb 2
      (1 + effectiveSINR (P M) (H M) (v M) (w M) ϱBS k) - ∫ ω, rateK M k ω ∂P M) atTop (𝓝 0) :=
    fun k ↦ by
      have herr_lim : Tendsto (fun M ↦ (3 * (∫ ω, |‖quadFormVec (v M k) (H M ω k) (w M ω k)‖ ^ 2 -
            ‖∫ ω', quadFormVec (v M k) (H M ω' k) (w M ω' k) ∂P M‖ ^ 2| ∂P M) +
          2 * (∫ ω, |(∑ j ∈ Finset.univ.erase k, ‖quadFormVec (v M k) (H M ω k) (w M ω j)‖ ^ 2) -
            (∑ j ∈ Finset.univ.erase k, ∫ ω',
              ‖quadFormVec (v M k) (H M ω' k) (w M ω' j)‖ ^ 2 ∂P M)| ∂P M)) /
          (c₀ * Real.log 2)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul (hsig_hard k)).add
          (tendsto_const_nhds.mul (hint_hard k))).div_const (c₀ * Real.log 2)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ herr_lim)
      intro M
      let S : Ω M → ℝ := fun ω ↦ ‖quadFormVec (v M k) (H M ω k) (w M ω k)‖ ^ 2
      let Iω : Ω M → ℝ :=
        fun ω ↦ ∑ j ∈ Finset.univ.erase k, ‖quadFormVec (v M k) (H M ω k) (w M ω j)‖ ^ 2
      let mean_g := ∫ ω', quadFormVec (v M k) (H M ω' k) (w M ω' k) ∂P M; let aM := ‖mean_g‖ ^ 2
      let var_g := ∫ ω, ‖quadFormVec (v M k) (H M ω k) (w M ω k) - mean_g‖ ^ 2 ∂P M
      let int_lb := ∑ j ∈ Finset.univ.erase k,
        ∫ ω', ‖quadFormVec (v M k) (H M ω' k) (w M ω' j)‖ ^ 2 ∂P M
      let noise := (1 / ϱBS) * ‖v M k‖ ^ 2; let bM := var_g + int_lb + noise
      have hX_int := (memLp_two_iff_integrable_sq_norm (hg_lp M k k).aestronglyMeasurable).mp
        (hg_lp M k k)
      have hsig_int : Integrable (fun ω ↦ |S ω - aM|) (P M) :=
        (hX_int.sub (integrable_const aM)).abs
      have hint_int : Integrable (fun ω ↦ |Iω ω - int_lb|) (P M) :=
        ((integrable_finsetSum _ fun j _ ↦ (memLp_two_iff_integrable_sq_norm
          (hg_lp M k j).aestronglyMeasurable).mp (hg_lp M k j)).sub
          (integrable_const int_lb)).abs
      have hvar_le : var_g ≤ ∫ ω, |S ω - aM| ∂P M := by
        have hsub := integral_sub hX_int (integrable_const aM)
        rw [integral_const, probReal_univ, one_smul] at hsub; dsimp only [var_g, aM, mean_g]
        rw [l2_variance_eq_integral_normSq_sub_uatf (hg_lp M k k), ← hsub]
        exact integral_mono (hX_int.sub (integrable_const aM)) hsig_int fun ω ↦ le_abs_self _
      have hvar_nn : 0 ≤ var_g := integral_nonneg fun _ ↦ sq_nonneg _
      have hbM_lb : c₀ ≤ bM := le_add_of_nonneg_of_le (add_nonneg hvar_nn
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)) (hv_lb M k)
      have hpt_bd : ∀ ω : Ω M,
          ‖Real.logb 2 (1 + effectiveSINR (P M) (H M) (v M) (w M) ϱBS k) - rateK M k ω‖ ≤
            (|S ω - aM| + 2 * (var_g + |Iω ω - int_lb|)) / (c₀ * Real.log 2) := fun ω ↦ by
        have hY_lb : c₀ ≤ Iω ω + noise :=
          le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hv_lb M k)
        rw [Real.norm_eq_abs, effectiveSINR_def]
        refine (abs_logb_one_add_div_sub_le hc₀ (sq_nonneg _) (sq_nonneg _) hbM_lb hY_lb).trans
          (div_le_div_of_nonneg_right ?_ (mul_pos hc₀ hlog2).le)
        have hy_diff : |bM - (Iω ω + noise)| ≤ var_g + |Iω ω - int_lb| := by
          rw [show bM - (Iω ω + noise) = var_g + (int_lb - Iω ω) by dsimp only [bM]; ring]
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hvar_nn, abs_sub_comm])
        rw [abs_sub_comm aM]; linarith
      have h2_int : Integrable (fun ω ↦ 2 * (var_g + |Iω ω - int_lb|)) (P M) :=
        ((integrable_const var_g).add hint_int).const_mul 2
      have hbd_int : Integrable (fun ω ↦
          (|S ω - aM| + 2 * (var_g + |Iω ω - int_lb|)) / (c₀ * Real.log 2)) (P M) :=
        (hsig_int.add h2_int).div_const (c₀ * Real.log 2)
      rw [show Real.logb 2 (1 + effectiveSINR (P M) (H M) (v M) (w M) ϱBS k) -
          ∫ ω, rateK M k ω ∂P M = ∫ ω, (Real.logb 2
            (1 + effectiveSINR (P M) (H M) (v M) (w M) ϱBS k) - rateK M k ω) ∂P M by
          rw [integral_sub (integrable_const _) (hrate_int M k), integral_const, probReal_univ,
            one_smul]]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        ((integrable_const _).sub (hrate_int M k)).norm hbd_int hpt_bd).trans ?_)
      rw [integral_div, integral_add hsig_int h2_int, integral_const_mul,
        integral_add (integrable_const var_g) hint_int, integral_const, probReal_univ, one_smul]
      exact div_le_div_of_nonneg_right (by linarith [hvar_le]) (mul_pos hc₀ hlog2).le
  have hdiff_sum : ∀ M : ℕ, ergodicSumRateLB (fun k ↦ effectiveSINR (P M) (H M) (v M) (w M) ϱBS k) -
      ∫ ω, shapedSumRate (H M ω) (v M) (w M ω) ϱBS ∂P M =
      ∑ k : Fin K, (Real.logb 2 (1 + effectiveSINR (P M) (H M) (v M) (w M) ϱBS k) -
        ∫ ω, rateK M k ω ∂P M) := fun M ↦ by
    rw [ergodicSumRateLB_def, show (fun ω ↦ shapedSumRate (H M ω) (v M) (w M ω) ϱBS) =
      fun ω ↦ ∑ k : Fin K, rateK M k ω from funext fun ω ↦ shapedSumRate_def _ _ _ _,
      integral_finsetSum Finset.univ fun k _ ↦ hrate_int M k, Finset.sum_sub_distrib]
  simp_rw [hdiff_sum]; simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hterm k

/-- **Proposition 1 (`prop:achievable_sr`) Part 2 (Rayleigh i.i.d. MRT realization)**:
for `K = 2` UEs sharing a pilot (`τ = 1`) over `M + 1` i.i.d. Rayleigh antennas (`Φ_M k = I_{M+1}`)
with MRT precoding, `RBar^{lb}_M - 𝔼[RBar_M] → 0` as `M → ∞`. -/
theorem tendsto_rayleigh_iid_ergodicSumRateLB_sub_expected :
    let pilotOf : Fin 2 → Fin 1 := fun _ ↦ 0
    let pVec : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let v : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let Φ : ∀ M : ℕ, Fin 2 → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun _ _ ↦ 1
    let H : ∀ M : ℕ, (Fin 2 → Fin (M + 1) → ℂ) × (Fin (M + 1) × Fin 1 → ℂ) →
        Fin 2 → Matrix (Fin 1) (Fin (M + 1)) ℂ :=
      fun _ ω j ↦ liftChannel (v j) (ω.1 j)
    let wMRT : ∀ M : ℕ, (Fin 2 → Fin (M + 1) → ℂ) × (Fin (M + 1) × Fin 1 → ℂ) →
        Fin 2 → Fin (M + 1) → ℂ :=
      fun M ω j ↦ (((Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹ : ℝ) : ℂ) •
        mmseEstEff (Φ M) pilotOf 1 1 1
          (uplinkPilotSignalEff (fun i ↦ effChannel (v i) (H M ω i)) pVec pilotOf 1
            (Matrix.of fun m t ↦ ω.2 (m, t)))
          pVec j
    Tendsto (fun M ↦
      ergodicSumRateLBImperfectCSIT (Φ M) pilotOf 1 1 1 (fun k ↦ ‖v k‖ ^ 2) -
        ∫ ω, shapedSumRate (H M ω) v (wMRT M ω) 1 ∂jointChannelNoiseMeasure (Φ M) 1 1)
      atTop (𝓝 0) := by
  intro pilotOf pVec v Φ H wMRT
  have hv_ne : ∀ j : Fin 2, v j ≠ 0 := fun j h ↦ absurd (congrArg (fun u ↦ u 0) h) (by simp [v])
  have hv_norm : ∀ j : Fin 2, ‖v j‖ ^ 2 = 1 := fun j ↦ by simp [v, EuclideanSpace.norm_sq_eq]
  have hpilot : ∀ p q : Fin 1, (∑ t : Fin 1, pVec p t * star (pVec q t)) =
      if p = q then ((1 : ℕ) : ℂ) else 0 := fun p q ↦ by fin_cases p; fin_cases q; simp [pVec]
  have hΦ_psd : ∀ M : ℕ, ∀ j : Fin 2, (Φ M j).PosSemidef := fun _ _ ↦ Matrix.PosSemidef.one
  have hQ_inv : ∀ M : ℕ, ∀ j : Fin 2, (pilotNormCov (Φ M) pilotOf 1 1 j)⁻¹ =
      ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) := fun M j ↦ by
    refine Matrix.inv_eq_right_inv ?_; rw [show pilotNormCov (Φ M) pilotOf 1 1 j = (3 : ℂ) • 1 by
      rw [pilotNormCov_eq_sum, Fin.sum_univ_two]; ext a b
      by_cases hab : a = b <;> simp [Φ, pilotOf, hab]; norm_num,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]; norm_num
  have htr : ∀ M : ℕ, ∀ j : Fin 2,
      (Φ M j * (pilotNormCov (Φ M) pilotOf 1 1 j)⁻¹ * Φ M j).trace =
        (((M : ℝ) + 1) / 3 : ℂ) := fun M j ↦ by
    rw [show Φ M j * (pilotNormCov (Φ M) pilotOf 1 1 j)⁻¹ * Φ M j = ((1 / 3 : ℝ) : ℂ) • 1 by
      rw [hQ_inv M j]; simp [Φ], Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  have hlb_lim : Tendsto (fun M : ℕ ↦ ergodicSumRateLBImperfectCSIT
      (Φ M) pilotOf 1 1 1 (fun k ↦ ‖v k‖ ^ 2)) atTop (𝓝 2) := by
    have hlb_val : ∀ M : ℕ, ergodicSumRateLBImperfectCSIT (Φ M) pilotOf 1 1 1 (fun k ↦ ‖v k‖ ^ 2) =
        2 * Real.logb 2 (1 + ((M : ℝ) + 1) / (((M : ℝ) + 1) + 24)) := fun M ↦ by
      rw [ergodicSumRateLB_imperfectCSIT_def, ergodicSumRateLB_def, Fin.sum_univ_two]
      have hsinr : ∀ k : Fin 2, imperfectCSITSINR (Φ M) pilotOf 1 1 1 (‖v k‖ ^ 2) k =
          ((M : ℝ) + 1) / (((M : ℝ) + 1) + 24) := fun k ↦ by
        rw [imperfectCSITSINR_def, hv_norm k]
        have hsame : ∀ a b : Fin 2,
            ‖(Φ M a * (pilotNormCov (Φ M) pilotOf 1 1 b)⁻¹ * Φ M b).trace‖ ^ 2 =
              (((M : ℝ) + 1) / 3) ^ 2 := fun a b ↦ by
          rw [show Φ M a * (pilotNormCov (Φ M) pilotOf 1 1 b)⁻¹ * Φ M b =
              Φ M b * (pilotNormCov (Φ M) pilotOf 1 1 b)⁻¹ * Φ M b by simp [Φ], htr M b,
            show (((M : ℝ) + 1) / 3 : ℂ) = ((((M : ℝ) + 1) / 3 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have htr1 : ∀ j : Fin 2, (Φ M k * Φ M j * (pilotNormCov (Φ M) pilotOf 1 1 j)⁻¹ *
            Φ M j).trace.re = ((M : ℝ) + 1) / 3 := fun j ↦ by
          rw [show Φ M k * Φ M j * (pilotNormCov (Φ M) pilotOf 1 1 j)⁻¹ * Φ M j =
            Φ M j * (pilotNormCov (Φ M) pilotOf 1 1 j)⁻¹ * Φ M j by simp [Φ], htr M j]; norm_cast
        have htr2 : (∑ j ∈ Finset.univ.erase k, if pilotOf j = pilotOf k then
            ‖(Φ M k * (pilotNormCov (Φ M) pilotOf 1 1 j)⁻¹ * Φ M j).trace‖ ^ 2 else 0) =
            (((M : ℝ) + 1) / 3) ^ 2 := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Fin.sum_univ_two]
          fin_cases k <;> simp [pilotOf, hsame]
        rw [hsame k k, Fin.sum_univ_two, htr1 0, htr1 1, htr2,
          show (∑ j : Fin 2, (Φ M j).trace.re) = 2 * ((M : ℝ) + 1) by simp [Φ]; ring]
        have hm_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        field_simp [hm_pos.ne']; ring
      rw [hsinr 0, hsinr 1, two_mul]
    simp_rw [hlb_val]; simpa only [mul_one] using tendsto_const_nhds.mul
      (tendsto_logb_one_add_div_add_const 24
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hexp_lim : Tendsto (fun M : ℕ ↦
      ∫ ω, shapedSumRate (H M ω) v (wMRT M ω) 1 ∂jointChannelNoiseMeasure (Φ M) 1 1)
      atTop (𝓝 2) := by
    have hw_eq : ∀ M : ℕ, ∀ ω, wMRT M ω 0 = wMRT M ω 1 := fun M ω ↦ by
      dsimp only [wMRT]; rw [mmseEstEff_def, mmseEstEff_def,
        pilotNormCov_eq_of_pilot_eq (Φ M) pilotOf 1 1 (show pilotOf 0 = pilotOf 1 from rfl)]
    have heff : ∀ M ω i m, effChannel (v i) (H M ω i) m = star (ω.1 i m) :=
      fun M ω i m ↦ effChannel_liftChannel (hv_ne i) (ω.1 i) m
    have hq_eq : ∀ M k ω, quadFormVec (v k) (H M ω k) (wMRT M ω k) =
        (((Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹ : ℝ) : ℂ) *
          effChannelInnerEst (Φ M) pilotOf 1 1 1 pVec k k ω := fun M k ω ↦ by
      have heff' : (fun i ↦ effChannel (v i) (H M ω i)) = fun i m ↦ star (ω.1 i m) :=
        funext fun i ↦ funext fun m ↦ heff M ω i m
      dsimp only [wMRT]; rw [quadFormVec_smul_right]; congr 1
      simp only [quadFormVec_def, effChannelInnerEst_def, heff, heff']
    have hk_lim : ∀ k : Fin 2, Tendsto (fun M : ℕ ↦
        ∫ ω, Real.logb 2 (1 + ‖quadFormVec (v k) (H M ω k) (wMRT M ω k)‖ ^ 2 /
          (‖quadFormVec (v k) (H M ω k) (wMRT M ω k)‖ ^ 2 + 1))
          ∂jointChannelNoiseMeasure (Φ M) 1 1) atTop (𝓝 1) := fun k ↦ by
      let μM : ∀ M : ℕ, _ := fun M ↦ jointChannelNoiseMeasure (Φ M) 1 1
      let Y : ∀ M : ℕ, _ → ℂ := fun M ω ↦
        ((((M : ℝ) + 1)⁻¹ : ℝ) : ℂ) * effChannelInnerEst (Φ M) pilotOf 1 1 1 pVec k k ω
      let fM : ∀ M : ℕ, _ → ℝ := fun M ω ↦ Real.logb 2 (1 + ‖quadFormVec (v k)
        (H M ω k) (wMRT M ω k)‖ ^ 2 / (‖quadFormVec (v k) (H M ω k) (wMRT M ω k)‖ ^ 2 + 1))
      have hX_eq : ∀ M : ℕ, ∀ ω, ‖quadFormVec (v k) (H M ω k) (wMRT M ω k)‖ ^ 2 =
          (((M : ℝ) + 1) / 2) * ‖Y M ω‖ ^ 2 := fun M ω ↦ by
        have hm_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        rw [hq_eq M k ω, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
          (Real.sqrt_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
        dsimp only [Y]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (inv_nonneg.mpr hm_pos.le), mul_pow, inv_pow]; field_simp [hm_pos.ne']
      have hY_lp : ∀ M : ℕ, MemLp (Y M) 2 (μM M) := fun M ↦
        (memLp_effChannelInnerEst_hardening (Φ M) pilotOf 1 1 1 1 pVec k k).const_mul _
      have hY_var : ∀ M : ℕ, (∫ ω, ‖Y M ω - (1 / 3 : ℂ)‖ ^ 2 ∂μM M) =
          1 / (3 * ((M : ℝ) + 1)) := fun M ↦ by
        have hm_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hpt : (fun ω ↦ ‖Y M ω - (1 / 3 : ℂ)‖ ^ 2) = fun ω ↦ (((M : ℝ) + 1)⁻¹) ^ 2 *
            ‖effChannelInnerEst (Φ M) pilotOf 1 1 1 pVec k k ω -
              ∫ ω', effChannelInnerEst (Φ M) pilotOf 1 1 1 pVec k k ω' ∂μM M‖ ^ 2 := by
          ext ω; rw [integral_effChannel_inner_mmseEst (hΦ_psd M) pilotOf zero_lt_one zero_lt_one
            1 1 pVec hpilot k, htr M k, show Y M ω - (1 / 3 : ℂ) = ((((M : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
              (effChannelInnerEst (Φ M) pilotOf 1 1 1 pVec k k ω - (((M : ℝ) + 1) / 3 : ℂ)) by
              dsimp only [Y]; push_cast; field_simp [hm_pos.ne'],
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow]
        rw [hpt, integral_const_mul, variance_effChannel_inner_mmseEst (hΦ_psd M) pilotOf
            zero_lt_one zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) = 1 / 1 ^ 2) pVec hpilot k,
          show Φ M k * Φ M k * (pilotNormCov (Φ M) pilotOf 1 1 k)⁻¹ * Φ M k =
            Φ M k * (pilotNormCov (Φ M) pilotOf 1 1 k)⁻¹ * Φ M k by simp [Φ], htr M k,
          show (((M : ℝ) + 1) / 3 : ℂ) = ((((M : ℝ) + 1) / 3 : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]; field_simp [hm_pos.ne']
      have hpt_bd : ∀ M : ℕ, ∀ ω, 1 - fM M ω ≤
          (1 - Real.logb 2 (1 + (((M : ℝ) + 1) / 72) / (((M : ℝ) + 1) / 72 + 1))) +
            36 * ‖Y M ω - (1 / 3 : ℂ)‖ ^ 2 := fun M ω ↦ by
        dsimp only [fM]; rw [hX_eq M ω]
        have hc_pos : (0 : ℝ) ≤ ((M : ℝ) + 1) / 72 := by positivity
        by_cases hclose : ‖Y M ω - (1 / 3 : ℂ)‖ < 1 / 6
        · have hn13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
          have hY_lb : (1 / 6 : ℝ) ≤ ‖Y M ω‖ := by
            linarith [norm_sub_norm_le (1 / 3 : ℂ) (Y M ω), norm_sub_rev (1 / 3 : ℂ) (Y M ω)]
          have hY_sq : (1 / 36 : ℝ) ≤ ‖Y M ω‖ ^ 2 := by nlinarith
          have hm1 := logb_self_div_succ_mono hc_pos
            (show ((M : ℝ) + 1) / 72 ≤ ((M : ℝ) + 1) / 2 * ‖Y M ω‖ ^ 2 by nlinarith)
          linarith [show 0 ≤ 36 * ‖Y M ω - (1 / 3 : ℂ)‖ ^ 2 by positivity]
        · have hfar : 1 / 6 ≤ ‖Y M ω - (1 / 3 : ℂ)‖ := not_lt.mp hclose
          have h0 := Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity :
            0 ≤ (((M : ℝ) + 1) / 2 * ‖Y M ω‖ ^ 2) / (((M : ℝ) + 1) / 2 * ‖Y M ω‖ ^ 2 + 1)))
          linarith [show 1 ≤ 36 * ‖Y M ω - (1 / 3 : ℂ)‖ ^ 2 by nlinarith,
            sub_nonneg.mpr (logb_self_div_succ_le_one hc_pos)]
      have hf_int : ∀ M : ℕ, Integrable (fM M) (μM M) := fun M ↦ by
        simpa only [fM, hX_eq M] using integrable_logb_ratio_le_one
          (X := fun ω ↦ (((M : ℝ) + 1) / 2) * ‖Y M ω‖ ^ 2)
          (fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _))
          (aemeasurable_const.mul ((hY_lp M).aestronglyMeasurable.aemeasurable.norm.pow_const 2))
      have hsq_int : ∀ M : ℕ, Integrable (fun ω ↦ 36 * ‖Y M ω - (1 / 3 : ℂ)‖ ^ 2) (μM M) :=
        fun M ↦ ((memLp_two_iff_integrable_sq_norm
          ((hY_lp M).sub (memLp_const _)).aestronglyMeasurable).mp
          ((hY_lp M).sub (memLp_const _))).const_mul 36
      have hlo : ∀ M : ℕ, 1 - ((1 - Real.logb 2 (1 + (((M : ℝ) + 1) / 72) /
          (((M : ℝ) + 1) / 72 + 1))) + 12 / ((M : ℝ) + 1)) ≤ ∫ ω, fM M ω ∂μM M := fun M ↦ by
        have hm_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hmono := integral_mono ((integrable_const 1).sub (hf_int M))
          ((integrable_const _).add (hsq_int M)) (hpt_bd M)
        change (∫ a, 1 - fM M a ∂μM M) ≤
          ∫ a, (1 - Real.logb 2 (1 + (((M : ℝ) + 1) / 72) / (((M : ℝ) + 1) / 72 + 1))) +
            36 * ‖Y M a - (1 / 3 : ℂ)‖ ^ 2 ∂μM M at hmono
        rw [integral_sub (integrable_const 1) (hf_int M), integral_add (integrable_const _)
          (hsq_int M), integral_const, integral_const, probReal_univ, one_smul, one_smul,
          integral_const_mul, hY_var M] at hmono
        have h36 : 36 * (1 / (3 * ((M : ℝ) + 1))) = 12 / ((M : ℝ) + 1) := by
          field_simp [hm_pos.ne']; ring
        linarith
      have hhi : ∀ M : ℕ, ∫ ω, fM M ω ∂μM M ≤ 1 := fun M ↦ by
        simpa [integral_const, probReal_univ] using integral_mono (hf_int M) (integrable_const 1)
          fun ω ↦ logb_self_div_succ_le_one (sq_nonneg _)
      have hlo_lim : Tendsto (fun M : ℕ ↦ 1 - ((1 - Real.logb 2 (1 + (((M : ℝ) + 1) / 72) /
          (((M : ℝ) + 1) / 72 + 1))) + 12 / ((M : ℝ) + 1))) atTop (𝓝 1) := by
        have hlog_c := tendsto_logb_one_add_div_add_const 1 ((tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))).atTop_div_const (by norm_num : (0 : ℝ) < 72))
        have h12 : Tendsto (fun M : ℕ ↦ 12 / ((M : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_self, add_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hlog_c).add h12)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds hlo hhi
    have hsum_eq : ∀ M : ℕ,
        (∫ ω, shapedSumRate (H M ω) v (wMRT M ω) 1 ∂jointChannelNoiseMeasure (Φ M) 1 1) =
          ∑ k : Fin 2, ∫ ω, Real.logb 2 (1 + ‖quadFormVec (v k) (H M ω k) (wMRT M ω k)‖ ^ 2 /
            (‖quadFormVec (v k) (H M ω k) (wMRT M ω k)‖ ^ 2 + 1))
            ∂jointChannelNoiseMeasure (Φ M) 1 1 := fun M ↦ by
      have hsh : (fun ω ↦ shapedSumRate (H M ω) v (wMRT M ω) 1) = fun ω ↦ ∑ k : Fin 2, Real.logb 2
          (1 + ‖quadFormVec (v k) (H M ω k) (wMRT M ω k)‖ ^ 2 /
            (‖quadFormVec (v k) (H M ω k) (wMRT M ω k)‖ ^ 2 + 1)) := by
        ext ω; rw [shapedSumRate_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hv_norm k, one_div_one, one_mul]; congr 3; fin_cases k <;> simp [hw_eq M ω]
      rw [hsh, integral_finsetSum Finset.univ fun k _ ↦ integrable_logb_ratio_le_one
        (fun ω ↦ sq_nonneg _) (by simp_rw [hq_eq M k]; exact ((memLp_effChannelInnerEst_hardening
          (Φ M) pilotOf 1 1 1 1 pVec k k).const_mul _
          ).aestronglyMeasurable.aemeasurable.norm.pow_const 2)]
    refine (tendsto_congr fun M ↦ (hsum_eq M).symm).mp ?_
    simpa only [Fin.sum_univ_two, one_add_one_eq_two] using
      tendsto_finsetSum Finset.univ fun k _ ↦ hk_lim k
  simpa only [sub_self] using hlb_lim.sub hexp_lim

private lemma measurableSet_re_im_box (a b c d : ℝ) :
    MeasurableSet {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} :=
  (measurableSet_Icc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Icc.preimage Complex.continuous_im.measurable)

private lemma complexGaussian1D_zero_one_real_box_ge {a b c d cExp : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hcExp : 0 ≤ cExp)
    (hExp : ∀ z : ℂ, z.re ∈ Set.Icc a b → z.im ∈ Set.Icc c d → cExp ≤ Real.exp (-‖z‖ ^ 2)) :
    (cExp / 4) * (b - a) * (d - c) ≤
      (InformationTheory.complexGaussian1D 0 1).real
        {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} := by
  let B : Set ℂ := {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d}
  have hB_meas : MeasurableSet B := measurableSet_re_im_box a b c d
  let C1 : Matrix Unit Unit ℂ := Matrix.of fun _ _ : Unit ↦ ((1 : ℝ) : ℂ)
  let preB : Set (Unit → ℂ) := (fun z : Unit → ℂ ↦ z ()) ⁻¹' B
  have hpreB_meas : MeasurableSet preB := hB_meas.preimage (measurable_pi_apply ())
  have hpreB_vol : volume preB = ENNReal.ofReal ((b - a) * (d - c)) := by
    rw [show preB = (MeasurableEquiv.funUnique Unit ℂ) ⁻¹' B from rfl,
      (MeasureTheory.volume_preserving_funUnique Unit ℂ).measure_preimage hB_meas.nullMeasurableSet,
      show B = Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) from
        Set.ext fun z ↦ by simp [B, Complex.measurableEquivRealProd_apply]; tauto,
      Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  have hG_lb : ENNReal.ofReal ((cExp / 4) * ((b - a) * (d - c))) ≤ complexGaussian1D 0 1 B := by
    rw [complexGaussian1D_def, Measure.map_apply (measurable_pi_apply ()) hB_meas]
    change ENNReal.ofReal ((cExp / 4) * ((b - a) * (d - c))) ≤
      (properComplexGaussianMeasure (fun _ : Unit ↦ 0) C1) preB
    rw [properComplexGaussianMeasure_eq_withDensity (fun _ : Unit ↦ 0)
        (unit_const_posDef_hardening zero_lt_one), withDensity_apply _ hpreB_meas]
    have hpt : ∀ z ∈ preB, ENNReal.ofReal (cExp / 4) ≤
        properComplexGaussianPDF (fun _ : Unit ↦ 0) C1 z := fun z hz ↦ by
      rw [show z = fun _ : Unit ↦ z () from funext fun () ↦ rfl, properComplexGaussianPDF_eq_ofReal]
      refine ENNReal.ofReal_le_ofReal ?_; dsimp only [C1]
      rw [properComplexGaussianPDF_unit_apply_hardening 0 zero_lt_one (z ()), sub_zero, div_one,
        mul_one]
      exact div_le_div₀ (Real.exp_pos _).le (hExp (z ()) hz.1 hz.2) Real.pi_pos Real.pi_le_four
    calc ENNReal.ofReal ((cExp / 4) * ((b - a) * (d - c))) =
          ENNReal.ofReal (cExp / 4) * ENNReal.ofReal ((b - a) * (d - c)) :=
          ENNReal.ofReal_mul (div_nonneg hcExp (by norm_num))
      _ = ∫⁻ _ in preB, ENNReal.ofReal (cExp / 4) ∂volume := by rw [setLIntegral_const, hpreB_vol]
      _ ≤ ∫⁻ z in preB, properComplexGaussianPDF (fun _ : Unit ↦ 0) C1 z ∂volume :=
          setLIntegral_mono' hpreB_meas hpt
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hG_lb
  rwa [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hcExp (by norm_num))
    (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))), ← mul_assoc] at hreal

/-- **Proposition 1 (`prop:achievable_sr`) Counterexample for Fixed Rank-1 LoS**:
for a single UE (`K = 1`) with rank-1 unit-trace LoS covariance `Φ_M 0 = e₀ e₀ᴴ` across `M + 1`
antennas and `ϱ_BS = 2^2000`, `RBar^{lb}_M < 1` while `1 < 𝔼[RBar_M]` for every `M : ℕ`, so
`lim_{M → ∞} (RBar^{lb}_M - 𝔼[RBar_M]) = 0` fails without a hardening assumption. -/
theorem prop1_rank1_los_counterexample :
    let pilotOf : Fin 1 → Fin 1 := fun _ ↦ 0
    let pVec : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let v : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let Φ : ∀ M : ℕ, Fin 1 → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun _ _ ↦
      Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then (1 : ℂ) else 0
    let H : ∀ M : ℕ, (Fin 1 → Fin (M + 1) → ℂ) × (Fin (M + 1) × Fin 1 → ℂ) →
        Fin 1 → Matrix (Fin 1) (Fin (M + 1)) ℂ := fun _ ω j ↦ liftChannel (v j) (ω.1 j)
    let wMRT : ∀ M : ℕ, (Fin 1 → Fin (M + 1) → ℂ) × (Fin (M + 1) × Fin 1 → ℂ) →
        Fin 1 → Fin (M + 1) → ℂ :=
      fun M ω j ↦ (((Real.sqrt (∑ i : Fin 1, (Φ M i).trace.re))⁻¹ : ℝ) : ℂ) •
        mmseEstEff (Φ M) pilotOf 1 1 1
          (uplinkPilotSignalEff (fun i ↦ effChannel (v i) (H M ω i)) pVec pilotOf 1
            (Matrix.of fun m t ↦ ω.2 (m, t))) pVec j
    (∀ M : ℕ, (Φ M 0).PosSemidef ∧ (Φ M 0).trace = 1) ∧
      (∀ M : ℕ, ergodicSumRateLBImperfectCSIT (Φ M) pilotOf 1 1 ((2 : ℝ) ^ 2000)
          (fun k ↦ ‖v k‖ ^ 2) < 1) ∧
      (∀ M : ℕ, 1 < ∫ p, shapedSumRate (H M p) v (wMRT M p) ((2 : ℝ) ^ 2000)
          ∂jointChannelNoiseMeasure (Φ M) 1 1) ∧
      ¬ Tendsto (fun M ↦
        ergodicSumRateLBImperfectCSIT (Φ M) pilotOf 1 1 ((2 : ℝ) ^ 2000) (fun k ↦ ‖v k‖ ^ 2) -
          ∫ p, shapedSumRate (H M p) v (wMRT M p) ((2 : ℝ) ^ 2000)
            ∂jointChannelNoiseMeasure (Φ M) 1 1) atTop (𝓝 0) := by
  intro pilotOf pVec v Φ H wMRT
  have hv_ne : ∀ j : Fin 1, v j ≠ 0 := fun j h ↦ absurd (congrArg (fun u ↦ u 0) h) (by simp [v])
  have hv_norm : ∀ j : Fin 1, ‖v j‖ ^ 2 = 1 := fun j ↦ by simp [v, EuclideanSpace.norm_sq_eq]
  have hΦ_psd : ∀ M : ℕ, (Φ M 0).PosSemidef := fun M ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [Φ, ha, hb],
      fun x ↦ ?_⟩
    rw [show star x ⬝ᵥ (Φ M 0) *ᵥ x = star (x 0) * x 0 by
      simp only [dotProduct, Matrix.mulVec, Φ, Matrix.of_apply]
      rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by simp [ha]) (by simp),
        Finset.sum_eq_single 0 (fun a _ ha ↦ by simp [ha]) (by simp)]; simp,
      mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩
  have hΦ_tr : ∀ M : ℕ, (Φ M 0).trace = 1 := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Φ, Matrix.of_apply]
    rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  have hΦsq : ∀ M : ℕ, Φ M 0 * Φ M 0 = Φ M 0 := fun M ↦ by
    ext a b; simp only [Matrix.mul_apply, Φ, Matrix.of_apply]
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by simp [hc]) (by simp)]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  have hQ_inv : ∀ M : ℕ, (pilotNormCov (Φ M) pilotOf 1 1 0)⁻¹ =
      1 - ((1 / 2 : ℝ) : ℂ) • Φ M 0 := fun M ↦ by
    refine Matrix.inv_eq_right_inv ?_; rw [pilotNormCov_eq_sum, Fin.sum_univ_one]
    simp only [pilotOf, ↓reduceIte, Nat.cast_one, mul_one, one_div, inv_one, Complex.ofReal_one,
      one_smul, mul_sub, add_mul, one_mul, Matrix.mul_smul, hΦsq M]
    ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num; ring
  have hΦQ : ∀ M : ℕ, Φ M 0 * (pilotNormCov (Φ M) pilotOf 1 1 0)⁻¹ =
      ((1 / 2 : ℝ) : ℂ) • Φ M 0 := fun M ↦ by
    rw [hQ_inv M, mul_sub, mul_one, Matrix.mul_smul, hΦsq M]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; norm_num; ring
  have hΦQΦ : ∀ M : ℕ, Φ M 0 * (pilotNormCov (Φ M) pilotOf 1 1 0)⁻¹ * Φ M 0 =
      ((1 / 2 : ℝ) : ℂ) • Φ M 0 := fun M ↦ by rw [hΦQ M, Matrix.smul_mul, hΦsq M]
  have hlb_lt : ∀ M : ℕ, ergodicSumRateLBImperfectCSIT (Φ M) pilotOf 1 1 ((2 : ℝ) ^ 2000)
      (fun k ↦ ‖v k‖ ^ 2) < 1 := fun M ↦ by
    rw [ergodicSumRateLB_imperfectCSIT_def, ergodicSumRateLB_def, Fin.sum_univ_one,
      imperfectCSITSINR_def, hv_norm 0, Fin.sum_univ_one]
    have htr1 : (Φ M 0 * (pilotNormCov (Φ M) pilotOf 1 1 0)⁻¹ * Φ M 0).trace = (1 / 2 : ℂ) := by
      rw [hΦQΦ M, Matrix.trace_smul, hΦ_tr M, smul_eq_mul, mul_one]; norm_num
    have htr2 : (Φ M 0 * Φ M 0 * (pilotNormCov (Φ M) pilotOf 1 1 0)⁻¹ * Φ M 0).trace.re =
        1 / 2 := by rw [hΦsq M, hΦQΦ M, Matrix.trace_smul, hΦ_tr M, smul_eq_mul, mul_one]; norm_num
    rw [htr1, htr2, Fin.sum_univ_one, show (Φ M 0).trace.re = 1 by rw [hΦ_tr M]; simp,
      show Finset.univ.erase (0 : Fin 1) = ∅ by ext j; simp [Subsingleton.elim j 0],
      Finset.sum_empty, add_zero, show ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) by norm_num]
    have hsinr_lt : (1 / 4 : ℝ) / (1 / 2 + 1 / (2 : ℝ) ^ 2000 * 1 * 1) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      exact (show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num).trans_lt
        (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) (by norm_num))
    exact lt_of_lt_of_le (Real.logb_lt_logb one_lt_two (by positivity) (by gcongr))
      ((Real.logb_le_logb_of_le one_lt_two (by positivity) (by norm_num : (1 + 1 / 2 : ℝ) ≤ 2)
        ).trans_eq (Real.logb_self_eq_one one_lt_two))
  have hexp_gt : ∀ M : ℕ, 2 ≤ ∫ p, shapedSumRate (H M p) v (wMRT M p) ((2 : ℝ) ^ 2000)
      ∂jointChannelNoiseMeasure (Φ M) 1 1 := fun M ↦ by
    let π₁ : (Fin 1 → Fin (M + 1) → ℂ) → ℂ := fun gH ↦ gH 0 0
    let π₂ : (Fin (M + 1) × Fin 1 → ℂ) → ℂ := fun z ↦ z (0, 0)
    have hmp₁ : MeasurePreserving π₁ (effChannelLaw (Φ M)) (complexGaussian1D 0 1) := by
      rw [effChannelLaw_def]; exact ((hasLaw_eval_properComplexGaussianMeasure (hΦ_psd M)
        (0 : Fin (M + 1)) 1 (by simp [Φ])).measurePreserving (measurable_pi_apply _)).comp
        (measurePreserving_eval (fun i : Fin 1 ↦ properComplexGaussianMeasure _ (Φ M i)) 0)
    have hmp₂ : MeasurePreserving π₂ (pilotNoiseLaw (M + 1) 1 1) (complexGaussian1D 0 1) := by
      have hC₂ : (((1 ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin (M + 1) × Fin 1) (Fin (M + 1) × Fin 1) ℂ)).PosSemidef := by
        rw [Complex.coe_smul]; exact Matrix.PosSemidef.one.smul (sq_nonneg _)
      rw [pilotNoiseLaw_def]; exact (hasLaw_eval_properComplexGaussianMeasure hC₂ (0, 0) 1
        (by simp)).measurePreserving (measurable_pi_apply _)
    have hmp_prod : MeasurePreserving (Prod.map π₁ π₂) (jointChannelNoiseMeasure (Φ M) 1 1)
        ((complexGaussian1D 0 1).prod (complexGaussian1D 0 1)) := by
      rw [jointChannelNoiseMeasure_def]; exact hmp₁.prod hmp₂
    let g₀ : ℂ × ℂ → ℝ := fun q ↦ Real.logb 2 (1 + (2 : ℝ) ^ 1998 * ‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2)
    have hrate_eq : (fun p ↦ shapedSumRate (H M p) v (wMRT M p) ((2 : ℝ) ^ 2000)) =
        fun p ↦ g₀ (Prod.map π₁ π₂ p) := by
      ext p
      have hw_p : ∀ m : Fin (M + 1), wMRT M p 0 m =
          if m = 0 then (1 / 2 : ℂ) * (p.1 0 0 + p.2 (0, 0)) else 0 := fun m ↦ by
        dsimp only [wMRT, H]; rw [Fin.sum_univ_one, hΦ_tr M,
          show (((Real.sqrt ((1 : ℂ).re))⁻¹ : ℝ) : ℂ) = 1 by simp, one_smul,
          mmseEstEff_def, uplinkPilotSignalEff_def, hΦQ M]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.smul_apply,
          Matrix.of_apply, Matrix.add_apply, Fin.sum_univ_one, effChannel_liftChannel (hv_ne 0),
          star_star, Φ]
        rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [hn]) (by simp)]
        by_cases hm : m = 0 <;> simp [hm, pVec]
      have hq_val : quadFormVec (v 0) (H M p 0) (wMRT M p 0) =
          star (p.1 0 0) * ((1 / 2 : ℂ) * (p.1 0 0 + p.2 (0, 0))) := by
        dsimp only [H]; rw [quadFormVec_def]; simp_rw [effChannel_liftChannel (hv_ne 0), hw_p]
        rw [Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (by simp)]; simp
      rw [shapedSumRate_def, Fin.sum_univ_one, show Finset.univ.erase (0 : Fin 1) = ∅ by
          ext j; simp [Subsingleton.elim j 0], Finset.sum_empty, zero_add, hv_norm 0, mul_one,
        hq_val, show ‖star (p.1 0 0) * ((1 / 2 : ℂ) * (p.1 0 0 + p.2 (0, 0)))‖ ^ 2 /
            (1 / (2 : ℝ) ^ 2000) = (2 : ℝ) ^ 1998 * ‖p.1 0 0‖ ^ 2 * ‖p.1 0 0 + p.2 (0, 0)‖ ^ 2 by
          have h22000 : (2 : ℝ) ^ 2000 = 4 * (2 : ℝ) ^ 1998 := by
            rw [show (2000 : ℕ) = 2 + 1998 from rfl, pow_add]; norm_num
          rw [norm_mul, norm_mul, norm_star, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_pow,
            mul_pow, div_div_eq_mul_div, div_one, h22000]; generalize (2 : ℝ) ^ 1998 = c; ring]; rfl
    have hg₀_meas : Measurable g₀ := by
      simp only [g₀, Real.logb]; exact (Real.measurable_log.comp (measurable_const.add
        ((measurable_const.mul (measurable_fst.norm.pow_const 2)).mul
        ((measurable_fst.add measurable_snd).norm.pow_const 2)))).div_const _
    rw [hrate_eq]; change 2 ≤ ∫ p, g₀ (Prod.map π₁ π₂ p) ∂jointChannelNoiseMeasure (Φ M) 1 1
    rw [← integral_map hmp_prod.measurable.aemeasurable hg₀_meas.aestronglyMeasurable,
      hmp_prod.map_eq]
    let μ₂ : Measure (ℂ × ℂ) := (complexGaussian1D 0 1).prod (complexGaussian1D 0 1)
    have hg₀_int : Integrable g₀ μ₂ := by
      have hu4 : MemLp (fun q : ℂ × ℂ ↦ q.1) 4 μ₂ :=
        (memLp_id_complexGaussian1D 0 1 4 (by simp)).comp_measurePreserving measurePreserving_fst
      have hq4 : Integrable (fun q : ℂ × ℂ ↦
          2 * (2 : ℝ) ^ 1998 / Real.log 2 * (‖q.1‖ ^ 4 + ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2)) μ₂ := by
        let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_hardening
        have hsq0 : MemLp (fun q : ℂ × ℂ ↦ ‖q.1‖ * ‖q.1‖) 2 μ₂ := hu4.norm.mul hu4.norm
        have hsq : MemLp (fun q : ℂ × ℂ ↦ ‖q.1‖ ^ 2) 2 μ₂ := by simpa only [← sq] using hsq0
        have h1 : Integrable (fun q : ℂ × ℂ ↦ ‖q.1‖ ^ 4) μ₂ := by
          simpa only [Real.norm_of_nonneg (sq_nonneg _), show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from
            fun x ↦ by ring] using
            (memLp_two_iff_integrable_sq_norm hsq.aestronglyMeasurable).mp hsq
        exact (h1.add ((integrable_norm_sq_complexGaussian1D 0 1).mul_prod
          (integrable_norm_sq_complexGaussian1D 0 1))).const_mul _
      refine hq4.mono' hg₀_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg
        (Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity)))]
      have hlog_le := logb_one_add_div_le (x := (2 : ℝ) ^ 1998 * ‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2)
        (y := 1) (by positivity) zero_lt_one; rw [div_one, one_mul] at hlog_le
      have htri : ‖q.1 + q.2‖ ^ 2 ≤ 2 * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := (pow_le_pow_left₀
        (norm_nonneg _) (norm_add_le q.1 q.2) 2).trans (by nlinarith [sq_nonneg (‖q.1‖ - ‖q.2‖)])
      have hlog2 := Real.log_pos one_lt_two
      have hc1 : (0 : ℝ) ≤ (2 : ℝ) ^ 1998 := by positivity
      generalize (2 : ℝ) ^ 1998 = c at hc1 hlog_le ⊢
      exact hlog_le.trans ((div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left htri
        (by positivity)).trans_eq (by ring) : c * ‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2 ≤
          2 * c * (‖q.1‖ ^ 4 + ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2)) hlog2.le).trans_eq (by ring))
    let B₁ : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ z.im ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    let B₂ : Set ℂ :=
      {z : ℂ | z.re ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) ∧ z.im ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)}
    have hB₁_prob : (243 : ℝ) / 8192 ≤ (complexGaussian1D 0 1).real B₁ := by
      refine le_trans (by norm_num) (complexGaussian1D_zero_one_real_box_ge (a := 1 / 2) (b := 1)
        (c := -1 / 2) (d := 1 / 2) (cExp := (3 / 4 : ℝ) ^ 5) (by norm_num) (by norm_num)
        (by norm_num) fun z hz1 hz2 ↦ ?_)
      have hre : z.re ^ 2 ≤ 1 := by nlinarith [hz1.1, hz1.2]
      have him : z.im ^ 2 ≤ 1 / 4 := by nlinarith [hz2.1, hz2.2]
      have hns : ‖z‖ ^ 2 ≤ 5 / 4 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      calc (3 / 4 : ℝ) ^ 5 ≤ (Real.exp (-1 / 4)) ^ 5 := pow_le_pow_left₀ (by norm_num)
            (by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]) 5
        _ = Real.exp (-5 / 4) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-‖z‖ ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have hB₂_prob : (7 : ℝ) / 128 ≤ (complexGaussian1D 0 1).real B₂ := by
      refine le_trans (by norm_num) (complexGaussian1D_zero_one_real_box_ge (a := -1 / 4)
        (b := 1 / 4) (c := -1 / 4) (d := 1 / 4) (cExp := 7 / 8) (by norm_num) (by norm_num)
        (by norm_num) fun z hz1 hz2 ↦ ?_)
      have hre : z.re ^ 2 ≤ 1 / 16 := by nlinarith [hz1.1, hz1.2]
      have him : z.im ^ 2 ≤ 1 / 16 := by nlinarith [hz2.1, hz2.2]
      have hns : ‖z‖ ^ 2 ≤ 1 / 8 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      exact (by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)] : (7 / 8 : ℝ) ≤
        Real.exp (-1 / 8)).trans (Real.exp_le_exp.mpr (by linarith))
    have hprod_prob : (1701 : ℝ) / 1048576 ≤ μ₂.real (B₁ ×ˢ B₂) := by
      rw [show μ₂.real (B₁ ×ˢ B₂) = (complexGaussian1D 0 1).real B₁ *
        (complexGaussian1D 0 1).real B₂ by simp only [Measure.real, μ₂, Measure.prod_prod,
          ENNReal.toReal_mul]]
      linarith [mul_le_mul hB₁_prob hB₂_prob (by norm_num) (by positivity)]
    have hbox_pt : ∀ q ∈ B₁ ×ˢ B₂, (1992 : ℝ) ≤ g₀ q := fun q hq ↦ by
      have h1 : (1 / 4 : ℝ) ≤ ‖q.1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [show 1 / 4 ≤ q.1.re ^ 2 by nlinarith [hq.1.1.1, hq.1.1.2], sq_nonneg q.1.im]
      have h2 : (1 / 16 : ℝ) ≤ ‖q.1 + q.2‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re]
        have hre : 1 / 4 ≤ q.1.re + q.2.re := by linarith [hq.1.1.1, hq.2.1.1]
        nlinarith [hre, sq_nonneg (q.1 + q.2).im]
      have hprod_lb : (2 : ℝ) ^ 1992 ≤ (2 : ℝ) ^ 1998 * ‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2 := by
        have h12 : (1 / 64 : ℝ) ≤ ‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2 := by nlinarith
        rw [show (2 : ℝ) ^ 1998 = 64 * (2 : ℝ) ^ 1992 by
          rw [show (1998 : ℕ) = 6 + 1992 from rfl, pow_add]; norm_num]
        have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ 1992 := by positivity
        generalize (2 : ℝ) ^ 1992 = c at hc0 ⊢
        calc c = 64 * c * (1 / 64) := by ring
          _ ≤ 64 * c * (‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = 64 * c * ‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2 := by ring
      calc (1992 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1992 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
        _ ≤ g₀ q := Real.logb_le_logb_of_le one_lt_two (pow_pos (by norm_num) 1992)
            (le_add_of_nonneg_of_le zero_le_one hprod_lb)
    have hset_le := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ₂ _))
      hg₀_int.integrableOn ((measurableSet_re_im_box _ _ _ _).prod
        (measurableSet_re_im_box _ _ _ _)) hbox_pt
    rw [setIntegral_const] at hset_le
    have hfull_le := setIntegral_le_integral (s := B₁ ×ˢ B₂) hg₀_int (Filter.Eventually.of_forall
      fun q ↦ Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity)))
    change _ ≤ ∫ q, g₀ q ∂μ₂
    have h2 : (2 : ℝ) ≤ μ₂.real (B₁ ×ˢ B₂) • (1992 : ℝ) := by rw [smul_eq_mul]; linarith
    exact h2.trans (hset_le.trans hfull_le)
  refine ⟨fun M ↦ ⟨hΦ_psd M, hΦ_tr M⟩, hlb_lt, fun M ↦ lt_of_lt_of_le one_lt_two (hexp_gt M), ?_⟩
  intro htend; obtain ⟨M, hM⟩ := (htend.eventually
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))).exists
  linarith [hlb_lt M, hexp_gt M, hM.1]

end AsymptoticHardeningAndCounterexample

end Papers.arxiv_2106_07952
