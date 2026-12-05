module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01466.MimoKld

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Non-i.i.d. MIMO Witness for the Sub-Optimal CUSUM Asymptotic SADD Theorem

Lean 4 construction of a non-degenerate, genuinely non-i.i.d. `Fin 2` MIMO stabilizing LQG
witness for `Papers.«arxiv-2101.01466».tendsto_supAvgDetectionDelay_suboptCusum_div_log`
(`arXiv:2101.01466v1`, Section III.C, `\label{eqn:cusum_subopt}`, `\label{ref:subopt_SADD}`),
demonstrating joint satisfiability of all standing plant hypotheses, strict optimality gap
`0 < suboptCusumKLD < optCusumExpectedKLD`, pre-change i.i.d. Gaussian ARL calibration and
stopping-time agreement, nonzero post-attack lag-1 innovation autocorrelation, failure of the
true-likelihood-ratio `hllr` change-of-measure inequality for the sub-optimal increment, and
convergence of `SADD(suboptCusumStoppingTime ... arl_h) / log arl_h` to `1 / suboptCusumKLD`.

## Main declarations

- `exists_noniid_suboptCusum_asymptotic_sadd_witness`: joint non-vacuity and non-i.i.d.
  separation witness for `tendsto_supAvgDetectionDelay_suboptCusum_div_log`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2101_01466

section SuboptCusumNonIidWitness

private lemma natCast_eq_some_enat : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some_enat m]; rfl

private lemma witness_zero_lqg_standing_props {n : Type*} [Fintype n] [DecidableEq n] :
    let Z : Matrix n n ℝ := 0
    let I : Matrix n n ℝ := 1
    let K := kalmanFilterGain I I I
    let L := watermarkLqrGain Z I I I
    Matrix.IsControllable Z I ∧ Matrix.IsObservable Z I ∧
      IsStabilizingFilterDARE Z I I I I ∧ Matrix.IsStabilizingDARE Z I I I I ∧
      (attackFilterMatrix Z I I K L).IsSchurStable ∧ L = 0 := by
  dsimp only
  let Z : Matrix n n ℝ := 0
  let I : Matrix n n ℝ := 1
  have hctrl : Matrix.IsControllable Z I :=
    Matrix.isControllable_iff_forall_exists_control_zero.mpr fun x ↦
      ⟨1, fun _ ↦ x, by simp [Z, I, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]⟩
  have hobs : Matrix.IsObservable Z I :=
    Matrix.isObservable_iff_forall_eq_zero.mpr fun x hx ↦ by
      have h0 := hx 0; simpa [Z, I] using h0
  have hdare : Matrix.IsStabilizingDARE Z I I I I := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨Matrix.PosSemidef.one, by simp [Z, I, Matrix.riccatiStep_def], ?_⟩
    have hgain : Matrix.lqrGain Z I I I = 0 := by simp [Z, I, Matrix.lqrGain_def]
    rw [hgain, Matrix.mul_zero, sub_zero]; exact Matrix.isSchurStable_zero
  have hfdare : IsStabilizingFilterDARE Z I I I I := by
    rw [isStabilizingFilterDARE_iff_isStabilizingDARE_transpose Matrix.isSymm_one]
    simpa [Z, I] using hdare
  have hL : watermarkLqrGain Z I I I = 0 := by
    simp [Z, I, watermarkLqrGain_def, Matrix.lqrGain_def]
  have hcalA : (attackFilterMatrix Z I I
      (kalmanFilterGain I I I) (watermarkLqrGain Z I I I)).IsSchurStable := by
    rw [attackFilterMatrix_def, hL, Matrix.mul_zero, add_zero, Matrix.mul_zero]
    exact Matrix.isSchurStable_zero
  exact ⟨hctrl, hobs, hfdare, hdare, hcalA, hL⟩

private lemma witness_zero_lqg_gap_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Aa Qa : Matrix n n ℝ} (hQa : Qa.PosDef) (hEzz0 : attackObsCov Aa Qa = 1) :
    let Z : Matrix n n ℝ := 0
    let I : Matrix n n ℝ := 1
    let K := kalmanFilterGain I I I
    let L := watermarkLqrGain Z I I I
    let Sγ := kalmanInnovCov I I I
    let Sγ_tilde := attackInnovCov Z I I K L Aa (attackObsCov Aa Qa) I
    optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD I I Sγ Sγ_tilde I =
        2⁻¹ * Real.log (I.det / Qa.det) ∧
      Sγ_tilde - I * I * I * Iᵀ * Iᵀ = I := by
  dsimp only
  let Z : Matrix n n ℝ := 0
  let I : Matrix n n ℝ := 1
  obtain ⟨_, _, _, _, _, hL⟩ := witness_zero_lqg_standing_props (n := n)
  have hSγ : (kalmanInnovCov I I I).PosDef :=
    posDef_kalmanInnovCov I Matrix.PosSemidef.one Matrix.PosDef.one
  let Sξ := attackInnovCov Z I I (kalmanFilterGain I I I)
      (watermarkLqrGain Z I I I) Aa (attackObsCov Aa Qa) I - I * I * I * Iᵀ * Iᵀ
  have hschur : Sξ = I := by dsimp only [Sξ]; rw [attackInnovCov_def, hL, hEzz0]; simp [Z, I]
  have hSξ : Sξ.PosDef := hschur ▸ Matrix.PosDef.one
  have hgap := optCusumExpectedKLD_sub_suboptCusumKLD I I hQa hSγ hSξ
  refine ⟨?_, hschur⟩
  rw [hgap, show _ - _ = Sξ from rfl, hschur]

private abbrev wS := EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)
private abbrev wI : Matrix (Fin 2) (Fin 2) ℝ := 1
private noncomputable def wS2 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • wI
private noncomputable abbrev wG : Measure wS := multivariateGaussian 0 (normalJointCov wS2 wI)
private abbrev wF : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → wS)) := Filtration.piLE

private noncomputable def wCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_wCoin : IsProbabilityMeasure wCoin :=
  ⟨by simp only [wCoin, add_apply, smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩

private lemma integral_wCoin (g : Bool → ℝ) :
    ∫ b, g b ∂wCoin = 2⁻¹ * g true + 2⁻¹ * g false := by
  have h : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  rw [wCoin, integral_add_measure (Integrable.of_finite.smul_measure h)
    (Integrable.of_finite.smul_measure h), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]; simp

private lemma markovChainLaw_const_map_eval {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    ∀ n : ℕ, (markovChainLaw ν (Kernel.const α ν)).map (fun w : ℕ → α ↦ w n) = ν
  | 0 => markovChainLaw_map_eval_zero ν (Kernel.const α ν)
  | n + 1 => by
    rw [markovChainLaw_map_eval_succ, markovChainLaw_const_map_eval ν n]
    ext s hs; rw [Measure.bind_apply hs (Kernel.const α ν).aemeasurable]; simp

private lemma condExp_next_coord_iid {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g ν) (n : ℕ) :
    (markovChainLaw ν (Kernel.const α ν))[fun ω : ℕ → α ↦ g (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[markovChainLaw ν (Kernel.const α ν)] fun _ ↦ ∫ a, g a ∂ν := by
  let κ : Kernel α α := Kernel.const α ν
  have hpow : ((κ ^ n : Kernel α α) ∘ₘ ν) = ν := by
    rw [← Measure.markovChainLaw_map_eval, markovChainLaw_const_map_eval]
  have hf_int : Integrable (fun y : ℕ → α ↦ g (y 1))
      (markovChainLaw ((κ ^ n : Kernel α α) ∘ₘ ν) κ) := by
    rw [hpow]; have hm := markovChainLaw_const_map_eval ν 1
    exact (integrable_map_measure (hm.symm ▸ hg_int.1) (measurable_pi_apply 1).aemeasurable).mp
      (hm.symm ▸ hg_int)
  have hsh : (fun ω : ℕ → α ↦ g (ω (n + 1))) =
      fun ω ↦ g (((TauCeti.Probability.shift α)^[n] ω) 1) := by
    ext ω; simp only [TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 n]
  have hev (x : α) : ∫ y, g (y 1) ∂markovChainLaw (Measure.dirac x) κ = ∫ a, g a ∂ν := by
    have hm : Measure.map (fun y : ℕ → α ↦ y 1) (markovChainLaw (Measure.dirac x) κ) = ν := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]; simp [κ]
    exact (integral_map (measurable_pi_apply 1).aemeasurable
      hg_meas.stronglyMeasurable.aestronglyMeasurable).symm.trans (by rw [hm])
  rw [hsh]
  filter_upwards [Measure.condExp_shift_iterate_markovChainLaw ν κ n hf_int] with ω hω
  rw [hω, hev]

private lemma sum_Ico_altHalf_eq (ν a : ℕ) (ha : ν ≤ a) : ∀ m : ℕ,
    (∑ k ∈ Finset.Ico a (a + m), (if Even (k - ν) then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) =
      if Even m then 0 else if Even (a - ν) then 1 / 2 else -(1 / 2 : ℝ)
  | 0 => by simp
  | m + 1 => by
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m),
      sum_Ico_altHalf_eq ν a ha m]
    have hsub : a + m - ν = (a - ν) + m := by omega
    by_cases hm : Even m <;> by_cases ha' : Even (a - ν) <;>
      simp [hsub, Nat.even_add, Nat.even_add_one, hm, ha']

private lemma abs_llrWindowSum_sub_log2_le {Ω : Type*} {Z : ℕ → Ω → ℝ} {ω : Ω} {ν a m : ℕ}
    (hνa : ν ≤ a)
    (hZ : ∀ k, ν ≤ k → Z k ω = if Even (k - ν) then Real.log 2 + 1 / 2 else Real.log 2 - 1 / 2) :
    |llrWindowSum Z a m ω - (m : ℝ) * Real.log 2| ≤ 1 / 2 := by
  have hsum : llrWindowSum Z a m ω = (m : ℝ) * Real.log 2 +
      ∑ k ∈ Finset.Ico a (a + m), (if Even (k - ν) then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
    rw [llrWindowSum_def, Finset.sum_congr rfl fun k hk ↦ (by
        rw [hZ k (hνa.trans (Finset.mem_Ico.mp hk).1)]; split_ifs <;> ring :
        Z k ω = Real.log 2 + if Even (k - ν) then (1 / 2 : ℝ) else -(1 / 2 : ℝ)),
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  rw [hsum, add_sub_cancel_left, sum_Ico_altHalf_eq ν a hνa m]; split_ifs <;> norm_num

private noncomputable def wEven (b : Bool) : wS :=
  WithLp.toLp 2 (Sum.elim (fun _ : Fin 2 ↦ if b then (1 : ℝ) else -1)
    (fun _ : Fin 2 ↦ if b then (-1 : ℝ) else 1))

private noncomputable def wOdd (b : Bool) : wS :=
  WithLp.toLp 2 (Sum.elim (fun _ : Fin 2 ↦ if b then (1 : ℝ) else -1) (fun _ : Fin 2 ↦ (0 : ℝ)))

private noncomputable def wSplice (ν : ℕ) (p : (ℕ → wS) × Bool) : ℕ → wS :=
  fun t ↦ if t ≤ ν then p.1 t else if Even (t - (ν + 1)) then wEven p.2 else wOdd p.2

private lemma measurable_wSplice (ν : ℕ) : Measurable (wSplice ν) := by
  refine Measurable.of_eval fun t ↦ ?_; dsimp only [wSplice]; split_ifs
  · exact (measurable_pi_apply t).comp measurable_fst
  · exact (measurable_of_countable wEven).comp measurable_snd
  · exact (measurable_of_countable wOdd).comp measurable_snd

private noncomputable def wPinf : Measure (ℕ → wS) := markovChainLaw wG (Kernel.const wS wG)
private noncomputable def wPseq (ν : ℕ) : Measure (ℕ → wS) := (wPinf.prod wCoin).map (wSplice ν)
private def wγ (k : ℕ) (ω : ℕ → wS) (i : Fin 2) : ℝ := WithLp.ofLp (ω (k + 1)) (Sum.inl i)
private def we (k : ℕ) (ω : ℕ → wS) (j : Fin 2) : ℝ := WithLp.ofLp (ω (k + 1)) (Sum.inr j)
private noncomputable def wZ (k : ℕ) (ω : ℕ → wS) : ℝ :=
  suboptCusumLLR wI wI wS2 wS2 wI (wγ k ω) (we k ω)

private lemma measurable_wγ (n : ℕ) : Measurable (wγ n) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply (Sum.inl i)).comp
    ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply (n + 1)))

private lemma measurable_we (n : ℕ) : Measurable (we n) :=
  Measurable.of_eval fun j ↦ (measurable_pi_apply (Sum.inr j)).comp
    ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply (n + 1)))

private lemma measurable_wZ (n : ℕ) : Measurable (wZ n) :=
  measurable_suboptCusumLLR wI wI wS2 wS2 wI (measurable_wγ n) (measurable_we n)

private lemma wS2_eq_add : wS2 = wI + wI := by
  rw [wS2, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]

private lemma wS2_sub_eq : wS2 - wI * wI * wI * wIᵀ * wIᵀ = wI := by
  simp only [wI, mul_one, Matrix.transpose_one, wS2_eq_add, add_sub_cancel_right]

private lemma w_norm_pd : (normalJointCov wS2 wI).PosDef :=
  posDef_normalJointCov (by rw [wS2]; exact Matrix.PosDef.one.smul (by norm_num)) Matrix.PosDef.one

private lemma w_atk_pd : (attackJointCov wI wI wS2 wI).PosDef :=
  posDef_attackJointCov (by rw [wS2_sub_eq]; exact Matrix.PosDef.one) Matrix.PosDef.one

private lemma w_kld_eq : suboptCusumKLD wI wI wS2 wS2 wI = Real.log 2 := by
  rw [suboptCusumKLD_def, wS2_sub_eq, Matrix.det_one, Fintype.card_fin]
  have hinv : wS2⁻¹ = (2⁻¹ : ℝ) • wI := Matrix.inv_eq_right_inv (by
    rw [wS2, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ two_ne_zero, one_smul])
  have htr : (wS2⁻¹ * wS2).trace = 2 := by
    rw [hinv, wS2, smul_mul_smul_comm, mul_one, inv_mul_cancel₀ two_ne_zero, one_smul,
      Matrix.trace_one, Fintype.card_fin]; norm_num
  have hdet : wS2.det = 4 := by
    rw [wS2, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  have hlog : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  rw [htr, hdet, hlog]; ring

private lemma w_quad_eval (c₁ c₂ c₃ c₄ a b : ℝ) :
    let x : wS := WithLp.toLp 2 (Sum.elim (fun _ : Fin 2 ↦ a) (fun _ : Fin 2 ↦ b))
    inner ℝ x (Matrix.toEuclideanLin
        (Matrix.fromBlocks (c₁ • wI) (c₂ • wI) (c₃ • wI) (c₄ • wI)) x) =
      2 * ((c₁ * a + c₂ * b) * a + (c₃ * a + c₄ * b) * b) := by
  intro x
  have hmul : (Matrix.fromBlocks (c₁ • wI) (c₂ • wI) (c₃ • wI) (c₄ • wI)).mulVec (WithLp.ofLp x) =
      Sum.elim (fun _ : Fin 2 ↦ c₁ * a + c₂ * b) (fun _ : Fin 2 ↦ c₃ * a + c₄ * b) := by
    ext (i | i) <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x, wI,
        Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change star (Matrix.fromBlocks (c₁ • wI) (c₂ • wI) (c₃ • wI) (c₄ • wI) *ᵥ x.ofLp) ⬝ᵥ x.ofLp = _
  rw [hmul, star_trivial, dotProduct, Fintype.sum_sum_type]
  simp only [x, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]; ring

private lemma w_llr_eval (b : Bool) :
    suboptCusumLLR wI wI wS2 wS2 wI (fun i ↦ WithLp.ofLp (wEven b) (Sum.inl i))
        (fun j ↦ WithLp.ofLp (wEven b) (Sum.inr j)) = Real.log 2 + 1 / 2 ∧
      suboptCusumLLR wI wI wS2 wS2 wI (fun i ↦ WithLp.ofLp (wOdd b) (Sum.inl i))
        (fun j ↦ WithLp.ofLp (wOdd b) (Sum.inr j)) = Real.log 2 - 1 / 2 := by
  have hNinv : (normalJointCov wS2 wI)⁻¹ =
      Matrix.fromBlocks ((2⁻¹ : ℝ) • wI) ((0 : ℝ) • wI) ((0 : ℝ) • wI) ((1 : ℝ) • wI) := by
    refine Matrix.inv_eq_right_inv ?_; rw [normalJointCov_def, Matrix.fromBlocks_multiply, wS2]
    simp only [wI, zero_smul, one_smul, smul_mul_smul_comm, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, Matrix.fromBlocks_one]
  have hAinv : (attackJointCov wI wI wS2 wI)⁻¹ =
      Matrix.fromBlocks ((1 : ℝ) • wI) ((1 : ℝ) • wI) ((1 : ℝ) • wI) ((2 : ℝ) • wI) := by
    refine Matrix.inv_eq_right_inv ?_; rw [attackJointCov_def, Matrix.fromBlocks_multiply, wS2]
    simp only [wI, one_smul, mul_one, Matrix.transpose_one, mul_smul_comm]
    ext (i | i) (j | j) <;>
      (by_cases hij : i = j <;> simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hij])
    all_goals norm_num
  have hdet : (normalJointCov wS2 wI).det / (attackJointCov wI wI wS2 wI).det = 4 := by
    rw [det_normalJointCov, det_attackJointCov, wS2_sub_eq, wS2, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin]; norm_num
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  constructor <;> (
    rw [suboptCusumLLR_eq_quadratic w_atk_pd w_norm_pd, hdet, hlog4, hAinv, hNinv]
    simp only [wEven, wOdd, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr]
    rw [w_quad_eval, w_quad_eval]
    cases b <;> norm_num <;> ring)

private lemma w_arl {arl_h : ℝ} (harl : 1 < arl_h) :
    ENNReal.ofReal arl_h ≤ avgRunLengthENNReal wPinf
      (suboptCusumStoppingTime wI wI wS2 wS2 wI wγ we arl_h) := by
  let g : wS → ℝ := fun w ↦ suboptCusumLLR wI wI wS2 wS2 wI
    (fun i ↦ WithLp.ofLp w (Sum.inl i)) (fun j ↦ WithLp.ofLp w (Sum.inr j))
  have hg : Measurable g := measurable_suboptCusumLLR wI wI wS2 wS2 wI
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (Sum.inl i)).comp (WithLp.measurable_ofLp 2 _))
    (Measurable.of_eval fun j ↦ (measurable_pi_apply (Sum.inr j)).comp (WithLp.measurable_ofLp 2 _))
  have hexp_m : Measurable (fun w ↦ Real.exp (g w)) := Real.measurable_exp.comp hg
  have hint : Integrable (fun w ↦ Real.exp (g w)) wG := by
    refine ⟨hexp_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, wG, multivariateGaussian_eq_withDensity (m := (0 : wS)) w_norm_pd,
      show (fun w ↦ ‖Real.exp (g w)‖ₑ) = fun w ↦ ENNReal.ofReal (Real.exp (g w)) from
        funext fun w ↦ Real.eNorm_eq_ofReal (Real.exp_nonneg _),
      lintegral_withDensity_eq_lintegral_mul volume (measurable_multivariateGaussianPDF 0 _)
        hexp_m.ennreal_ofReal]
    have hmul (w : wS) : (multivariateGaussianPDF 0 (normalJointCov wS2 wI) *
        fun x ↦ ENNReal.ofReal (Real.exp (g x))) w =
        multivariateGaussianPDF 0 (attackJointCov wI wI wS2 wI) w := by
      have hsum : WithLp.toLp 2 (Sum.elim (fun i ↦ WithLp.ofLp w (Sum.inl i))
          (fun j ↦ WithLp.ofLp w (Sum.inr j))) = w := by ext (i | j) <;> rfl
      have hp1 := multivariateGaussianPDFReal_pos w_atk_pd.det_pos 0 w
      have hp2 := multivariateGaussianPDFReal_pos w_norm_pd.det_pos 0 w
      simp only [Pi.mul_apply, multivariateGaussianPDF_def, ← ENNReal.ofReal_mul hp2.le]
      congr 1; dsimp only [g]
      rw [suboptCusumLLR_def, hsum, Real.exp_log (div_pos hp1 hp2), mul_div_cancel₀ _ hp2.ne']
    rw [lintegral_congr hmul, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← multivariateGaussian_eq_withDensity (m := (0 : wS)) w_atk_pd, measure_univ]
    exact ENNReal.one_lt_top
  have _ : IsProbabilityMeasure wPinf := by dsimp only [wPinf]; infer_instance
  refine arl_suboptCusumStoppingTime_ge (ℱ := wF) harl
    (fun n ↦ (hg.comp (Filtration.adapted_piLE (X := fun _ : ℕ ↦ wS) (n + 1))).stronglyMeasurable)
    (fun n ↦ ?_) (fun n ↦ ?_)
  · have hm : Measure.map (fun w : ℕ → wS ↦ w (n + 1)) wPinf = wG :=
      markovChainLaw_const_map_eval wG (n + 1)
    exact (integrable_map_measure (μ := wPinf) (g := fun w : wS ↦ Real.exp (g w))
      (f := fun w : ℕ → wS ↦ w (n + 1)) (hm.symm ▸ hint.1)
      (measurable_pi_apply (n + 1)).aemeasurable).mp (hm.symm ▸ hint)
  · filter_upwards [condExp_next_coord_iid hexp_m hint n] with ω hω
    change (markovChainLaw wG (Kernel.const wS wG))[fun ω' ↦ Real.exp (g (ω' (n + 1))) |
      Filtration.piLE n] ω ≤ 1
    rw [hω, integral_exp_suboptCusumLLR_multivariateGaussian w_atk_pd w_norm_pd]

private lemma w_agree ⦃τ : (ℕ → wS) → WithTop ℕ⦄ (hτ : IsStoppingTime wF τ) ⦃ν : ℕ⦄ (_ : 1 ≤ ν) :
    wPseq ν {ω | (ν : WithTop ℕ) < τ ω} = wPinf {ω | (ν : WithTop ℕ) < τ ω} := by
  let _ : IsProbabilityMeasure wCoin := isProbabilityMeasure_wCoin
  have hℱ : MeasurableSet[wF ν] {ω | (ν : WithTop ℕ) < τ ω} :=
    (by ext ω; simp [not_le] : {ω | (ν : WithTop ℕ) < τ ω} = {ω | τ ω ≤ (ν : WithTop ℕ)}ᶜ) ▸
      (hτ ν).compl
  rw [Filtration.piLE_eq_comap_prefix] at hℱ; obtain ⟨Bset, hBset, hEq⟩ := hℱ
  have hpm : MeasurableSet {ω | (ν : WithTop ℕ) < τ ω} :=
    hEq ▸ hBset.preimage (Measurable.of_eval fun i : Fin (ν + 1) ↦ measurable_pi_apply i.1)
  have hfib : wSplice ν ⁻¹' {ω | (ν : WithTop ℕ) < τ ω} =
      {ω | (ν : WithTop ℕ) < τ ω} ×ˢ Set.univ := by
    ext ⟨ω, b⟩
    rw [Set.mem_preimage, Set.mem_prod, and_iff_left (Set.mem_univ b), ← hEq, Set.mem_preimage,
      Set.mem_preimage, show (fun i : Fin (ν + 1) ↦ wSplice ν (ω, b) i.1) =
        fun i : Fin (ν + 1) ↦ ω i.1 from
        funext fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp i.2) h]
  rw [wPseq, Measure.map_apply (measurable_wSplice ν) hpm, hfib, Measure.prod_prod, measure_univ,
    mul_one]

private lemma w_Z_splice {ν k : ℕ} (hνk : ν ≤ k) (p : (ℕ → wS) × Bool) :
    wZ k (wSplice ν p) = if Even (k - ν) then Real.log 2 + 1 / 2 else Real.log 2 - 1 / 2 := by
  rcases p with ⟨ω, b⟩; obtain ⟨heven, hodd⟩ := w_llr_eval b
  have hsp : wSplice ν (ω, b) (k + 1) = if Even (k - ν) then wEven b else wOdd b := by
    dsimp only [wSplice]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show k + 1 - (ν + 1) = k - ν by omega]
  change suboptCusumLLR wI wI wS2 wS2 wI
    (fun i ↦ WithLp.ofLp (wSplice ν (ω, b) (k + 1)) (Sum.inl i))
    (fun j ↦ WithLp.ofLp (wSplice ν (ω, b) (k + 1)) (Sum.inr j)) = _
  rw [hsp]; split_ifs <;> [exact heven; exact hodd]

private lemma w_Z_ae (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (hνk : ν ≤ k) :
    ∀ᵐ ω ∂(wPseq ν), wZ k ω = if Even (k - ν) then Real.log 2 + 1 / 2 else Real.log 2 - 1 / 2 := by
  rw [wPseq, ae_map_iff (measurable_wSplice ν).aemeasurable
    (measurableSet_eq_fun (measurable_wZ k) measurable_const)]
  exact Eventually.of_forall (w_Z_splice hνk)

private lemma w_lln :
    ∃ ν₀ : ℕ, 1 ≤ ν₀ ∧ ∀ᵐ ω ∂(wPseq ν₀), Tendsto (fun n : ℕ ↦ llrWindowSum wZ ν₀ n ω / (n : ℝ))
      atTop (𝓝 (suboptCusumKLD wI wI wS2 wS2 wI)) := by
  refine ⟨1, le_rfl, ?_⟩; rw [w_kld_eq]
  have hae : ∀ᵐ ω ∂(wPseq 1), ∀ k : ℕ, 1 ≤ k →
      wZ k ω = if Even (k - 1) then Real.log 2 + 1 / 2 else Real.log 2 - 1 / 2 :=
    ae_all_iff.mpr fun k ↦ if hk : 1 ≤ k then (w_Z_ae 1 le_rfl k hk).mono fun _ hω _ ↦ hω
      else Eventually.of_forall fun _ h ↦ absurd h hk
  filter_upwards [hae] with ω hω
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨Nat.ceil (1 / (2 * ε)) + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff := abs_llrWindowSum_sub_log2_le le_rfl hω (m := n)
  rw [Real.dist_eq, show llrWindowSum wZ 1 n ω / (n : ℝ) - Real.log 2 =
    (llrWindowSum wZ 1 n ω - (n : ℝ) * Real.log 2) / (n : ℝ) by field_simp [hn_pos.ne'],
    abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp
    ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega) : (Nat.ceil (1 / (2 * ε)) : ℝ) < n))
  linarith

private lemma w_block :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℕ → ℝ, (∀ m, 0 ≤ δ m) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ ⦃h : ℝ⦄, 0 < h →
        h ≤ (m : ℝ) * suboptCusumKLD wI wI wS2 wS2 wI * (1 - ε) →
        ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ r : ℕ,
          wPseq ν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime wZ h ω ∧
              llrWindowSum wZ (ν + r * m) m ω < h} ≤
            ENNReal.ofReal (δ m) *
              wPseq ν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime wZ h ω} := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro ε hε; let m₀ : ℕ := Nat.ceil (1 / (2 * ε * Real.log 2)) + 1
  refine ⟨fun m ↦ if m < m₀ then 1 else 0, fun m ↦ by dsimp only; split_ifs <;> norm_num,
    tendsto_const_nhds.congr' ((eventually_ge_atTop m₀).mono fun _ hm ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm)).symm),
    fun m _ h _ hh_le ν _ r ↦ ?_⟩
  dsimp only; split_ifs with hm
  · rw [ENNReal.ofReal_one, one_mul]; exact measure_mono fun _ hω ↦ hω.1
  · rw [ENNReal.ofReal_zero, zero_mul]
    have hsub : {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime wZ h ω ∧
        llrWindowSum wZ (ν + r * m) m ω < h} ⊆
        {ω | llrWindowSum wZ (ν + r * m) m ω < h} := fun _ hω ↦ hω.2
    refine (measure_mono hsub).trans_eq ?_
    rw [wPseq, Measure.map_apply (measurable_wSplice ν)
      (measurableSet_lt (measurable_llrWindowSum measurable_wZ _ _) measurable_const)]
    have hempty : wSplice ν ⁻¹' {ω | llrWindowSum wZ (ν + r * m) m ω < h} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      have hbd := abs_llrWindowSum_sub_log2_le (Nat.le_add_right ν (r * m))
        (fun k hk ↦ w_Z_splice hk p) (m := m)
      have hε_pos : 0 < ε := hε.1
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε * Real.log 2)).mp
        ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega) :
          (Nat.ceil (1 / (2 * ε * Real.log 2)) : ℝ) < m))
      rw [w_kld_eq] at hh_le
      have hlt : llrWindowSum wZ (ν + r * m) m (wSplice ν p) < h := hp
      linarith [(neg_le_abs _).trans hbd]
    rw [hempty, measure_empty]

private lemma w_cov_ne : vecCrossCov (wPseq 1) (wγ 1) (wγ 2) ≠ 0 := by
  let _ : IsProbabilityMeasure wCoin := isProbabilityMeasure_wCoin
  let _ : IsProbabilityMeasure wPinf := by dsimp only [wPinf]; infer_instance
  intro h0
  have h00 : cov[fun ω ↦ wγ 1 ω 0, fun ω ↦ wγ 2 ω 0; wPseq 1] = 0 := by
    simpa [vecCrossCov_apply] using congrFun (congrFun h0 0) 0
  have hmean (k : ℕ) (hk : 1 ≤ k) : ∫ ω, wγ k ω 0 ∂(wPseq 1) = 0 := by
    have hfun : (fun p : (ℕ → wS) × Bool ↦ wγ k (wSplice 1 p) 0) =
        fun p ↦ if p.2 then (1 : ℝ) else -1 := funext fun ⟨_, b⟩ ↦ by
      dsimp only [wγ, wSplice]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; split_ifs <;> simp [wEven, wOdd])
    rw [wPseq, integral_map (f := fun ω ↦ wγ k ω 0) (measurable_wSplice 1).aemeasurable
      ((measurable_pi_apply 0).comp (measurable_wγ k)).aestronglyMeasurable, hfun,
      integral_prod (fun p : (ℕ → wS) × Bool ↦ if p.2 then (1 : ℝ) else -1)
        (Integrable.of_bound
          ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
            measurable_snd).aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ by cases p.2 <;> norm_num))]
    simp only [integral_wCoin, ↓reduceIte, Bool.false_eq_true, integral_const,
      probReal_univ, one_smul]; norm_num
  rw [covariance, hmean 1 le_rfl, hmean 2 (by omega)] at h00; simp only [sub_zero] at h00
  rw [wPseq, integral_map (f := fun ω ↦ wγ 1 ω 0 * wγ 2 ω 0) (measurable_wSplice 1).aemeasurable
    (((measurable_pi_apply 0).comp (measurable_wγ 1)).mul
      ((measurable_pi_apply 0).comp (measurable_wγ 2))).aestronglyMeasurable,
    show (fun p : (ℕ → wS) × Bool ↦ wγ 1 (wSplice 1 p) 0 * wγ 2 (wSplice 1 p) 0) =
      fun _ ↦ (1 : ℝ) from funext fun ⟨_, b⟩ ↦ by cases b <;> simp [wγ, wSplice, wEven, wOdd],
    integral_const, probReal_univ, one_smul] at h00
  exact one_ne_zero h00

private lemma w_hllr_fail :
    ¬ (∀ ⦃τ : (ℕ → wS) → WithTop ℕ⦄, IsStoppingTime wF τ →
      ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ a : ℝ,
        wPseq ν {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ) ∧ llrWindowSum wZ ν n ω < a} ≤
          ENNReal.ofReal (Real.exp a) * wPinf {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ)}) := by
  let _ : IsProbabilityMeasure wCoin := isProbabilityMeasure_wCoin
  let _ : IsProbabilityMeasure wPinf := by dsimp only [wPinf]; infer_instance
  intro hllr; let S0 : Set wS := {wEven true} ∪ {wEven false}
  let τ₀ : (ℕ → wS) → WithTop ℕ := fun ω ↦ if ω 2 ∈ S0 then ((2 : ℕ) : WithTop ℕ) else ⊤
  have hms : MeasurableSet S0 := (measurableSet_singleton _).union (measurableSet_singleton _)
  have hτ₀_st : IsStoppingTime wF τ₀ := fun k ↦ by
    have htop : ¬ ((⊤ : WithTop ℕ) ≤ (k : WithTop ℕ)) :=
      natCast_eq_some_enat k ▸ not_le.mpr (WithTop.coe_lt_top k)
    by_cases hk : k < 2
    · have hset : {ω | τ₀ ω ≤ (k : WithTop ℕ)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, τ₀]
        split_ifs
        · exact not_le.mpr (Nat.cast_lt.mpr hk)
        · exact htop
      exact hset ▸ (@MeasurableSet.empty _ (wF k))
    · have hset : {ω | τ₀ ω ≤ (k : WithTop ℕ)} = (fun ω : ℕ → wS ↦ ω 2) ⁻¹' S0 := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, τ₀]
        split_ifs with h
        · exact iff_of_true (Nat.cast_le.mpr (by omega)) h
        · exact iff_of_false htop h
      exact hset ▸ wF.mono (by omega : 2 ≤ k) _
        (hms.preimage (Filtration.adapted_piLE (X := fun _ : ℕ ↦ wS) 2))
  have hτ₀_eq : {ω | τ₀ ω = ((1 + 1 : ℕ) : WithTop ℕ)} = (fun ω : ℕ → wS ↦ ω 2) ⁻¹' S0 := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, τ₀]
    split_ifs with h <;> [exact iff_of_true rfl h;
      exact iff_of_false (natCast_eq_some_enat 2 ▸ WithTop.top_ne_coe) h]
  have hPinf_zero : wPinf {ω | τ₀ ω = ((1 + 1 : ℕ) : WithTop ℕ)} = 0 := by
    rw [hτ₀_eq, wPinf, ← Measure.map_apply (measurable_pi_apply 2) hms,
      markovChainLaw_const_map_eval wG 2]
    have hs (x : wS) : wG {x} = 0 := by
      rw [wG, multivariateGaussian_eq_withDensity (m := (0 : wS)) w_norm_pd,
        withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hs, hs, add_zero])) zero_le
  have hPseq_one : wPseq 1 {ω | τ₀ ω = ((1 + 1 : ℕ) : WithTop ℕ) ∧
      llrWindowSum wZ 1 1 ω < Real.log 2 + 1} = 1 := by
    rw [wPseq, Measure.map_apply (measurable_wSplice 1)
      ((hτ₀_eq ▸ hms.preimage (measurable_pi_apply 2)).inter
        (measurableSet_lt (measurable_llrWindowSum measurable_wZ 1 1) measurable_const))]
    have huniv : wSplice 1 ⁻¹' {ω | τ₀ ω = ((1 + 1 : ℕ) : WithTop ℕ) ∧
        llrWindowSum wZ 1 1 ω < Real.log 2 + 1} = Set.univ := by
      ext ⟨ω, b⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨by dsimp only [τ₀]; rw [show wSplice 1 (ω, b) 2 = wEven b by simp [wSplice]]
                 cases b <;> simp [S0], ?_⟩
      rw [llrWindowSum_succ, llrWindowSum_zero, zero_add, w_Z_splice le_rfl (ω, b)]; simp; linarith
    rw [huniv, measure_univ]
  have hcontra := hllr hτ₀_st le_rfl le_rfl (Real.log 2 + 1)
  rw [hPseq_one, hPinf_zero, mul_zero] at hcontra
  exact one_ne_zero (le_antisymm hcontra zero_le)

/-- **Non-degenerate, genuinely non-i.i.d. MIMO witness for the sub-optimal CUSUM asymptotic SADD
theorem**: on the controllable, observable `Fin 2` stabilizing LQG plant (`A = 0`,
`B = C = Q = R = W = U = P = S = Se = 1`, `Aa = (1 / 2) • 1`, `Qa = (3 / 4) • 1`), we have
`0 < suboptCusumKLD = log 2 < optCusumExpectedKLD = log (8 / 3)`, a genuine pre-change i.i.d.
`multivariateGaussian 0 (normalJointCov Sγ Se)` process satisfying the pre-change ARL guarantee
and pre-change stopping-time agreement `hagree`, and a genuinely non-i.i.d. post-attack process
with alternating LLR increments `log 2 ± 1 / 2` and nonzero lag-1 autocorrelation
`vecCrossCov (Pseq 1) (γbar 1) (γbar 2) ≠ 0`, for which the old true-likelihood-ratio hypothesis
`hllr` **fails** while `tendsto_supAvgDetectionDelay_suboptCusum_div_log` **fires** and yields
`SADD(suboptCusumStoppingTime ... arl_h) / log arl_h → 1 / suboptCusumKLD`. -/
theorem exists_noniid_suboptCusum_asymptotic_sadd_witness :
    ∃ (A B C Q R W U P S Aa Qa Se : Matrix (Fin 2) (Fin 2) ℝ)
      (Ω : Type) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (Pinf : Measure Ω) (Pseq : ℕ → Measure Ω)
      (γbar : ℕ → Ω → Fin 2 → ℝ) (e : ℕ → Ω → Fin 2 → ℝ),
      let K := kalmanFilterGain C R P
      let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      let Ezz0 := attackObsCov Aa Qa
      let Sγ := kalmanInnovCov C R P
      let Sγ_tilde := attackInnovCov A B C K L Aa Ezz0 Se
      let Z := fun k ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω) (e k ω)
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧
        Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧ Qa.PosDef ∧ Se.PosDef ∧
        IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
        calA.IsSchurStable ∧ Aa.IsSchurStable ∧
        0 < suboptCusumKLD C B Sγ Sγ_tilde Se ∧
        suboptCusumKLD C B Sγ Sγ_tilde Se < optCusumExpectedKLD Sγ Sγ_tilde Qa ∧
        IsProbabilityMeasure Pinf ∧ (∀ ν, IsProbabilityMeasure (Pseq ν)) ∧
        (∀ arl_h : ℝ, 1 < arl_h →
          ENNReal.ofReal arl_h ≤
            avgRunLengthENNReal Pinf (suboptCusumStoppingTime C B Sγ Sγ_tilde Se γbar e arl_h)) ∧
        (∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ → ∀ ⦃ν : ℕ⦄, 1 ≤ ν →
          (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω} = Pinf {ω | (ν : WithTop ℕ) < τ ω}) ∧
        (∀ ν : ℕ, 1 ≤ ν → ∀ k : ℕ, ν ≤ k → ∀ᵐ ω ∂(Pseq ν),
          Z k ω = if Even (k - ν) then Real.log 2 + 1 / 2 else Real.log 2 - 1 / 2) ∧
        vecCrossCov (Pseq 1) (γbar 1) (γbar 2) ≠ 0 ∧
        ¬ (∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ → ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ ⦃n : ℕ⦄, 1 ≤ n →
          ∀ a : ℝ, (Pseq ν) {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ) ∧ llrWindowSum Z ν n ω < a} ≤
            ENNReal.ofReal (Real.exp a) * Pinf {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ)}) ∧
        Tendsto (fun arl_h : ℝ ↦
          supAvgDetectionDelay Pseq (suboptCusumStoppingTime C B Sγ Sγ_tilde Se γbar e arl_h) /
            Real.log arl_h)
          atTop (𝓝 (1 / suboptCusumKLD C B Sγ Sγ_tilde Se)) := by
  let Z2 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Aa0 : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • wI
  let Qa0 : Matrix (Fin 2) (Fin 2) ℝ := (3 / 4 : ℝ) • wI
  refine ⟨Z2, wI, wI, wI, wI, wI, wI, wI, wI, Aa0, Qa0, wI,
    ℕ → wS, inferInstance, wF, wPinf, wPseq, wγ, we, ?_⟩
  dsimp only
  obtain ⟨hctrl, hobs, hfdare, hdare, hcalA, _⟩ := witness_zero_lqg_standing_props (n := Fin 2)
  have hQa : Qa0.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hAa : Aa0.IsSchurStable := Matrix.isSchurStable_smul_one (by norm_num)
  have hEzz0 : attackObsCov Aa0 Qa0 = wI := (eq_attackObsCov_of_lyapunov hAa (by
    dsimp only [Aa0, Qa0]
    rw [Matrix.transpose_smul, Matrix.transpose_one, mul_one, smul_mul_smul_comm, mul_one,
      ← add_smul, show (2⁻¹ : ℝ) * 2⁻¹ + 3 / 4 = 1 by norm_num, one_smul])).symm
  have hSγ_eq : kalmanInnovCov wI wI wI = wS2 := by
    rw [kalmanInnovCov_def, wS2_eq_add]; simp only [wI, mul_one, Matrix.transpose_one]
  obtain ⟨hgap, hschur⟩ := witness_zero_lqg_gap_eq hQa hEzz0
  have hSγt_eq : attackInnovCov Z2 wI wI (kalmanFilterGain wI wI wI)
      (watermarkLqrGain Z2 wI wI wI) Aa0 (attackObsCov Aa0 Qa0) wI = wS2 := by
    rw [wS2_eq_add, ← sub_eq_iff_eq_add]
    simpa only [wI, mul_one, Matrix.transpose_one] using hschur
  have hgap_pos : 0 < optCusumExpectedKLD wS2 wS2 Qa0 - suboptCusumKLD wI wI wS2 wS2 wI := by
    rw [hSγ_eq, hSγt_eq] at hgap
    have hratio : wI.det / Qa0.det = 16 / 9 := by
      dsimp only [Qa0]; rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
    rw [hgap, hratio]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 16 / 9)]
  have hI_pos : 0 < suboptCusumKLD wI wI wS2 wS2 wI := w_kld_eq ▸ Real.log_pos (by norm_num)
  let _ : IsProbabilityMeasure wCoin := isProbabilityMeasure_wCoin
  have hPinf_prob : IsProbabilityMeasure wPinf := by dsimp only [wPinf]; infer_instance
  have hPseq_prob : ∀ ν, IsProbabilityMeasure (wPseq ν) := fun ν ↦
    ⟨by rw [wPseq, Measure.map_apply (measurable_wSplice ν) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have htendsto := tendsto_supAvgDetectionDelay_suboptCusum_div_log hI_pos
    measurable_wγ measurable_we w_lln w_block
  rw [hSγ_eq, hSγt_eq]
  exact ⟨hctrl, hobs, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    hQa, Matrix.PosDef.one, hfdare, hdare, hcalA, hAa, hI_pos, by linarith,
    hPinf_prob, hPseq_prob, fun _ h ↦ w_arl h, w_agree, w_Z_ae, w_cov_ne, w_hllr_fail, htendsto⟩

end SuboptCusumNonIidWitness

end Papers.arxiv_2101_01466
end
