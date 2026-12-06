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

public import Papers.arxiv_2106_07952.ErgodicRate

/-!
# Closed-Form Imperfect-CSIT SINR, Perfect-CSIT Limit, and Ergodic Sum-Rate Lower Bound

Formalizes the closed-form MRT effective SINR under imperfect CSIT (Eq. (16)), its exact
bridge to `mrtEffectiveSINR`, the two-UE pilot-group reality identity and three-UE complex
trace counterexample, the perfect-CSIT limit `ϱ_UE → ∞` under orthogonal pilots
(Eq. (17)), and the ergodic achievable sum-rate lower bound (Eq. (18)) of Mursia,
Atzeni, Cottatellucci, and Gesbert (`arXiv:2106.07952v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_07952.imperfectCSITSINR`,
  `Papers.arxiv_2106_07952.imperfectCSITSINR_def`,
  `Papers.arxiv_2106_07952.imperfectCSITSINR_nonneg`,
  `Papers.arxiv_2106_07952.effCov_mul_inv_effCov_posSemidef`,
  `Papers.arxiv_2106_07952.trace_effCov_mul_inv_effCov_real_nonneg`,
  `Papers.arxiv_2106_07952.trace_effCov_mul_effCov_inv_effCov_real_nonneg`.
- `Papers.arxiv_2106_07952.liftChannel`, `Papers.arxiv_2106_07952.liftChannel_def`,
  `Papers.arxiv_2106_07952.liftChannel_apply`,
  `Papers.arxiv_2106_07952.effChannel_liftChannel`,
  `Papers.arxiv_2106_07952.mrtEffectiveSINR_eq_imperfectCSITSINR`,
  `Papers.arxiv_2106_07952.mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw`.
- `Papers.arxiv_2106_07952.im_trace_mul_inv_mul_eq_zero_of_two_ue_pilot`,
  `Papers.arxiv_2106_07952.pilotContam_complex_trace_counterexample`,
  `Papers.arxiv_2106_07952.pilotContam_complex_trace_re_ne_norm_sq`.
- `Papers.arxiv_2106_07952.perfectCSITSINR`,
  `Papers.arxiv_2106_07952.perfectCSITSINR_def`,
  `Papers.arxiv_2106_07952.perfectCSITSINR_nonneg`,
  `Papers.arxiv_2106_07952.mrtEffectiveSINR_eq_perfectCSITSINR`,
  `Papers.arxiv_2106_07952.mrtEffectiveSINR_eq_perfectCSITSINR_of_hasLaw`,
  `Papers.arxiv_2106_07952.tendsto_imperfectCSITSINR_atTop`,
  `Papers.arxiv_2106_07952.ergodicSumRateLB`,
  `Papers.arxiv_2106_07952.ergodicSumRateLB_def`,
  `Papers.arxiv_2106_07952.ergodicSumRateLB_nonneg`,
  `Papers.arxiv_2106_07952.ergodicSumRateLBImperfectCSIT`,
  `Papers.arxiv_2106_07952.ergodicSumRateLBImperfectCSIT_def`,
  `Papers.arxiv_2106_07952.ergodicSumRateLB_imperfectCSIT_def`,
  `Papers.arxiv_2106_07952.ergodicSumRateLBPerfectCSIT`,
  `Papers.arxiv_2106_07952.ergodicSumRateLBPerfectCSIT_def`,
  `Papers.arxiv_2106_07952.ergodicSumRateLB_perfectCSIT_def`,
  `Papers.arxiv_2106_07952.tendsto_ergodicSumRateLB_imperfectCSIT_atTop`.

## Source correspondence

- `arXiv:2106.07952v2`, Section III.C (Eqs. (15)–(18)).

## Formalization notes

- In `arXiv:2106.07952v2` (Eq. (16) and Appendix A Eqs. (52)–(54)), the pilot-contamination
  cross-term for `j ∈ S_p \ {k}` is written as `tr(PhiBar_k Q_j^{-1} PhiBar_j)^2`; for general
  non-commuting PSD matrices with `≥ 3` UEs sharing a pilot, the exact term is
  `‖tr(PhiBar_k Q_j^{-1} PhiBar_j)‖^2` (`pilotContam_complex_trace_counterexample`), reducing to
  `tr(...)^2` whenever the pilot group has at most two UEs
  (`im_trace_mul_inv_mul_eq_zero_of_two_ue_pilot`).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix Topology

namespace Papers.arxiv_2106_07952

open scoped Papers.arxiv_2106_07952

section ClosedFormSINR

/-- Closed-form MRT effective SINR under imperfect CSIT (`eq:sinr_ce`):
`γ_k = ‖tr(PhiBar_k Q_k^{-1} PhiBar_k)‖^2 / (∑_j Re(tr(PhiBar_k PhiBar_j Q_j^{-1} PhiBar_j)) +
∑_{j ≠ k, pilotOf j = pilotOf k} ‖tr(PhiBar_k Q_j^{-1} PhiBar_j)‖^2 +
(1 / ϱ_BS) ‖v_k‖^2 ∑_j Re(tr(PhiBar_j)))`. -/
noncomputable def imperfectCSITSINR {M K P : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (varrhoUE varrhoBS vkNormSq : ℝ) (k : Fin K) : ℝ :=
  let Q := pilotNormCov Φ pilotOf τ varrhoUE
  ‖(Φ k * (Q k)⁻¹ * Φ k).trace‖ ^ 2 /
    ((∑ j : Fin K, (Φ k * Φ j * (Q j)⁻¹ * Φ j).trace.re) +
      (∑ j ∈ Finset.univ.erase k,
        if pilotOf j = pilotOf k then ‖(Φ k * (Q j)⁻¹ * Φ j).trace‖ ^ 2 else 0) +
      (1 / varrhoBS) * vkNormSq * (∑ j : Fin K, (Φ j).trace.re))

/-- Definitional unfolding of `imperfectCSITSINR`. -/
theorem imperfectCSITSINR_def {M K P : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (varrhoUE varrhoBS vkNormSq : ℝ) (k : Fin K) :
    imperfectCSITSINR Φ pilotOf τ varrhoUE varrhoBS vkNormSq k =
      ‖(Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹ * Φ k).trace‖ ^ 2 /
        ((∑ j : Fin K,
            (Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace.re) +
          (∑ j ∈ Finset.univ.erase k,
            if pilotOf j = pilotOf k then
              ‖(Φ k * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace‖ ^ 2
            else 0) +
          (1 / varrhoBS) * vkNormSq * (∑ j : Fin K, (Φ j).trace.re)) := by
  rfl

/-- For PSD `A` and PD `Q`, the triple product `A * Q⁻¹ * A` is positive semidefinite. -/
theorem effCov_mul_inv_effCov_posSemidef {M : ℕ} {A Q : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (hQ : Q.PosDef) : (A * Q⁻¹ * A).PosSemidef := by
  simpa only [hA.isHermitian.eq] using hQ.inv.posSemidef.conjTranspose_mul_mul_same A

/-- Reality and nonnegativity of `tr(A * Q⁻¹ * A)` for PSD `A` and PD `Q`. -/
theorem trace_effCov_mul_inv_effCov_real_nonneg {M : ℕ} {A Q : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (hQ : Q.PosDef) :
    0 ≤ (A * Q⁻¹ * A).trace.re ∧
      ((A * Q⁻¹ * A).trace.re : ℂ) = (A * Q⁻¹ * A).trace ∧
      ‖(A * Q⁻¹ * A).trace‖ ^ 2 = (A * Q⁻¹ * A).trace.re ^ 2 ∧
      (A * Q⁻¹ * A).trace ^ 2 = ((‖(A * Q⁻¹ * A).trace‖ ^ 2 : ℝ) : ℂ) := by
  have hP : (A * Q⁻¹ * A).PosSemidef := effCov_mul_inv_effCov_posSemidef hA hQ
  have hnonneg : 0 ≤ (A * Q⁻¹ * A).trace.re := by
    simpa using Matrix.PosSemidef.one.re_trace_mul_nonneg hP
  have hreal : ((A * Q⁻¹ * A).trace.re : ℂ) = (A * Q⁻¹ * A).trace := by
    simpa using Matrix.PosSemidef.one.ofReal_re_trace_mul hP
  have hnorm : ‖(A * Q⁻¹ * A).trace‖ ^ 2 = (A * Q⁻¹ * A).trace.re ^ 2 := by
    nth_rw 1 [← hreal]
    simp [Real.norm_of_nonneg hnonneg]
  have hsq : (A * Q⁻¹ * A).trace ^ 2 = ((‖(A * Q⁻¹ * A).trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm, ← hreal]
    push_cast
    rfl
  exact ⟨hnonneg, hreal, hnorm, hsq⟩

/-- Reality and nonnegativity of `tr(A * B * Q⁻¹ * B)` for PSD `A`, `B` and PD `Q`. -/
theorem trace_effCov_mul_effCov_inv_effCov_real_nonneg {M : ℕ}
    {A B Q : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hQ : Q.PosDef) :
    0 ≤ (A * B * Q⁻¹ * B).trace.re ∧
      ((A * B * Q⁻¹ * B).trace.re : ℂ) = (A * B * Q⁻¹ * B).trace := by
  have hP : (B * Q⁻¹ * B).PosSemidef := effCov_mul_inv_effCov_posSemidef hB hQ
  have hassoc : A * B * Q⁻¹ * B = A * (B * Q⁻¹ * B) := by simp only [Matrix.mul_assoc]
  rw [hassoc]
  exact ⟨by simpa using hA.re_trace_mul_nonneg hP,
    by simpa using hA.ofReal_re_trace_mul hP⟩

private lemma pilotNormCov_posSemidef {M K P : ℕ} {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (pilotOf : Fin K → Fin P) (τ : ℕ)
    {varrhoUE : ℝ} (hvarUE : 0 ≤ varrhoUE) (j : Fin K) :
    (pilotNormCov Φ pilotOf τ varrhoUE j).PosSemidef := by
  rw [pilotNormCov_eq_sum]
  have hsum : (∑ l : Fin K, if pilotOf l = pilotOf j then Φ l else 0).PosSemidef := by
    refine Finset.sum_induction (fun l ↦ if pilotOf l = pilotOf j then Φ l else 0)
      (fun A ↦ A.PosSemidef) (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun l _ ↦ ?_
    split_ifs
    · exact hΦ l
    · exact Matrix.PosSemidef.zero
  have hc : 0 ≤ 1 / ((τ : ℝ) * varrhoUE) :=
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg τ) hvarUE)
  have hid :
      (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
    rw [Complex.coe_smul]
    exact Matrix.PosSemidef.one.smul hc
  exact hsum.add hid

/-- Nonnegativity of `imperfectCSITSINR` for PSD effective covariances and nonnegative power
ratios. -/
theorem imperfectCSITSINR_nonneg {M K P : ℕ} {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (pilotOf : Fin K → Fin P) (τ : ℕ)
    {varrhoUE varrhoBS vkNormSq : ℝ} (hvarUE : 0 ≤ varrhoUE) (hvarBS : 0 ≤ varrhoBS)
    (hvk : 0 ≤ vkNormSq) (k : Fin K) :
    0 ≤ imperfectCSITSINR Φ pilotOf τ varrhoUE varrhoBS vkNormSq k := by
  rw [imperfectCSITSINR_def]
  refine div_nonneg (sq_nonneg _) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    have hQ_psd : (pilotNormCov Φ pilotOf τ varrhoUE j).PosSemidef :=
      pilotNormCov_posSemidef hΦ pilotOf τ hvarUE j
    have hB_psd : (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).PosSemidef := by
      simpa only [(hΦ j).isHermitian.eq] using hQ_psd.inv.conjTranspose_mul_mul_same (Φ j)
    have hassoc :
        Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j =
          Φ k * (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    simpa only [RCLike.re_to_complex] using (hΦ k).re_trace_mul_nonneg hB_psd
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · refine mul_nonneg (mul_nonneg (div_nonneg zero_le_one hvarBS) hvk) ?_
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simpa only [Matrix.one_mul, RCLike.re_to_complex] using
      Matrix.PosSemidef.one.re_trace_mul_nonneg (hΦ j)

end ClosedFormSINR

section MRTEffectiveSINRBridge

/-- Canonical effective-MISO matrix lift `H_k = (‖v_k‖^{-2}) v_k gBar_k`, satisfying
`v_kᴴ H_k = gBar_k` whenever `v_k ≠ 0`. -/
noncomputable def liftChannel {M N : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (gBarHerm : Fin M → ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m ↦ ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * v n * star (gBarHerm m)

/-- Definitional unfolding of `liftChannel`. -/
theorem liftChannel_def {M N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (gBarHerm : Fin M → ℂ) :
    liftChannel v gBarHerm =
      Matrix.of fun n m ↦ ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * v n * star (gBarHerm m) := by
  rfl

/-- Entrywise evaluation of `liftChannel`. -/
@[simp] theorem liftChannel_apply {M N : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (gBarHerm : Fin M → ℂ) (n : Fin N) (m : Fin M) :
    liftChannel v gBarHerm n m = ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * v n * star (gBarHerm m) := by
  rfl

/-- Applying the shaping combiner `v` to `liftChannel v gBarHerm` recovers `star ∘ gBarHerm`
whenever `v ≠ 0`. -/
theorem effChannel_liftChannel {M N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0)
    (gBarHerm : Fin M → ℂ) (m : Fin M) :
    effChannel v (liftChannel v gBarHerm) m = star (gBarHerm m) := by
  simp only [effChannel_apply, liftChannel_apply]
  have hsum_norm : (∑ n : Fin N, star (v n) * v n) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrew : (∑ n : Fin N, star (v n) * (((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * v n * star (gBarHerm m))) =
      (((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * (∑ n : Fin N, star (v n) * v n)) * star (gBarHerm m) := by
    symm
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hnv : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  rw [hrew, hsum_norm, inv_mul_cancel₀ hnv, one_mul]

private lemma measurable_effChannelInnerEst {M K P : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P) (τ : ℕ)
    (ρUE varrhoUE : ℝ) (pVec : Fin P → Fin τ → ℂ) (k j : Fin K) :
    Measurable (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j) := by
  have hfun : effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j =
      fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        ∑ m : Fin M, star (p.1 k m) *
          (((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) *
            ∑ n : Fin M, (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹) m n *
              ∑ t : Fin τ,
                ((∑ l : Fin K, ((Real.sqrt ρUE : ℝ) : ℂ) *
                    (star (star (p.1 l n)) * pVec (pilotOf l) t)) + p.2 (n, t)) *
                  star (pVec (pilotOf j) t)) := by
    ext p
    rw [effChannelInnerEst_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    simp only [mmseEstEff_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      uplinkPilotSignalEff_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply]
  rw [hfun]
  fun_prop

private lemma sum_integral_normSq_effChannelLaw {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef) :
    (∑ j : Fin K, ∫ gH : Fin K → Fin M → ℂ, (∑ m : Fin M, ‖star (gH j m)‖ ^ 2)
        ∂effChannelLaw Φ) =
      ∑ j : Fin K, (Φ j).trace.re := by
  have hint : ∀ j : Fin K,
      Integrable (fun gH : Fin K → Fin M → ℂ ↦ ∑ m : Fin M, ‖star (gH j m)‖ ^ 2)
        (effChannelLaw Φ) := fun j ↦ by
    refine integrable_finsetSum Finset.univ fun m _ ↦ ?_
    have hm : Integrable (fun w : Fin M → ℂ ↦ ‖w m‖ ^ 2)
        (properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ j)) := by
      simpa only [Pi.zero_apply, sub_zero] using
        integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ j) m
    have hmp := measurePreserving_eval
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) j
    have hcomp : Integrable (fun gH : Fin K → Fin M → ℂ ↦ ‖gH j m‖ ^ 2) (effChannelLaw Φ) := by
      rw [effChannelLaw_def]
      exact (hmp.integrable_comp hm.aestronglyMeasurable).mpr hm
    simpa only [norm_star] using hcomp
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint j]
  exact integral_frobNormSq_effChannel hΦ

private lemma mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw_cov {M K N P τ : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef)
    (pilotOf : Fin K → Fin P) (hτ : 0 < τ)
    {ρUE σBS : ℝ} (hρUE : 0 < ρUE) (hσBS : 0 < σBS) (ρBS σUE : ℝ)
    (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (Z : Ω → Matrix (Fin M) (Fin τ) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (hLaw : HasLaw
      (fun ω ↦ ((fun j m ↦ star (effChannel (v j) (H ω j) m)),
        fun a : Fin M × Fin τ ↦ Z ω a.1 a.2))
      (jointChannelNoiseMeasure Φ τ σBS) μ)
    (k : Fin K) :
    let gBarHatHerm : Ω → Fin K → Fin M → ℂ := fun ω j ↦
      mmseEstEff Φ pilotOf τ ρUE (ρUE / σBS ^ 2)
        (uplinkPilotSignalEff (fun i ↦ effChannel (v i) (H ω i)) pVec pilotOf ρUE (Z ω))
        pVec j
    mrtEffectiveSINR μ H gBarHatHerm v (ρBS / σUE ^ 2) k =
      imperfectCSITSINR Φ pilotOf τ (ρUE / σBS ^ 2) (ρBS / σUE ^ 2) (‖v k‖ ^ 2) k := by
  intro gBarHatHerm
  let Ψ : Ω → (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) := fun ω ↦
    ((fun j m ↦ star (effChannel (v j) (H ω j) m)), fun a : Fin M × Fin τ ↦ Z ω a.1 a.2)
  have hinner : ∀ ω j,
      quadFormVec (v k) (H ω k) (gBarHatHerm ω j) =
        effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k j (Ψ ω) := by
    intro ω j
    rw [quadFormVec_def, effChannelInnerEst_def]
    simp only [Ψ, star_star, gBarHatHerm]
    rfl
  have hmean :
      (∫ ω, quadFormVec (v k) (H ω k) (gBarHatHerm ω k) ∂μ) =
        (Φ k * (pilotNormCov Φ pilotOf τ (ρUE / σBS ^ 2) k)⁻¹ * Φ k).trace := by
    have hcomp :
        (fun ω ↦ quadFormVec (v k) (H ω k) (gBarHatHerm ω k)) =
          effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k k ∘ Ψ :=
      funext fun ω ↦ hinner ω k
    rw [hcomp, hLaw.integral_comp
      (measurable_effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k k
        ).aestronglyMeasurable]
    exact integral_effChannel_inner_mmseEst hΦ pilotOf hτ hρUE (ρUE / σBS ^ 2) σBS pVec hpilot k
  have hvar :
      (∫ ω, ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω k) -
          ∫ ω', quadFormVec (v k) (H ω' k) (gBarHatHerm ω' k) ∂μ‖ ^ 2 ∂μ) =
        (Φ k * Φ k * (pilotNormCov Φ pilotOf τ (ρUE / σBS ^ 2) k)⁻¹ * Φ k).trace.re := by
    let m0 : ℂ := ∫ p', effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k k p'
      ∂jointChannelNoiseMeasure Φ τ σBS
    have hm0 :
        (∫ ω', quadFormVec (v k) (H ω' k) (gBarHatHerm ω' k) ∂μ) = m0 := by
      have hcomp :
          (fun ω ↦ quadFormVec (v k) (H ω k) (gBarHatHerm ω k)) =
            effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k k ∘ Ψ :=
        funext fun ω ↦ hinner ω k
      rw [hcomp]
      exact hLaw.integral_comp
        (measurable_effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k k
          ).aestronglyMeasurable
    have hcomp_var :
        (fun ω ↦ ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω k) -
            ∫ ω', quadFormVec (v k) (H ω' k) (gBarHatHerm ω' k) ∂μ‖ ^ 2) =
          (fun p ↦ ‖effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k k p - m0‖ ^ 2) ∘
            Ψ :=
      funext fun ω ↦ by dsimp only [Function.comp_apply]; rw [hinner ω k, hm0]
    have hmeas : Measurable fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        ‖effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k k p - m0‖ ^ 2 :=
      ((measurable_effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k k).sub
        measurable_const).norm.pow_const 2
    rw [hcomp_var, hLaw.integral_comp hmeas.aestronglyMeasurable]
    exact variance_effChannel_inner_mmseEst hΦ pilotOf hτ hρUE hσBS rfl pVec hpilot k
  have hinterf :
      (∑ j ∈ Finset.univ.erase k,
          ∫ ω, ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω j)‖ ^ 2 ∂μ) =
        ∑ j ∈ Finset.univ.erase k,
          ((Φ k * Φ j * (pilotNormCov Φ pilotOf τ (ρUE / σBS ^ 2) j)⁻¹ * Φ j).trace.re +
            if pilotOf j = pilotOf k then
              ‖(Φ k * (pilotNormCov Φ pilotOf τ (ρUE / σBS ^ 2) j)⁻¹ * Φ j).trace‖ ^ 2
            else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp :
        (fun ω ↦ ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω j)‖ ^ 2) =
          (fun p ↦ ‖effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k j p‖ ^ 2) ∘ Ψ :=
      funext fun ω ↦ by dsimp only [Function.comp_apply]; rw [hinner ω j]
    have hmeas : Measurable fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        ‖effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k j p‖ ^ 2 :=
      (measurable_effChannelInnerEst Φ pilotOf τ ρUE (ρUE / σBS ^ 2) pVec k j).norm.pow_const 2
    rw [hcomp, hLaw.integral_comp hmeas.aestronglyMeasurable]
    exact integral_normSq_effChannel_inner_mmseEst hΦ pilotOf hτ hρUE hσBS rfl pVec hpilot k j
  have hnormHBar :
      (∑ j : Fin K, ∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ) =
        ∑ j : Fin K, (Φ j).trace.re := by
    have hterm : ∀ j : Fin K,
        (∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ) =
          ∫ gH : Fin K → Fin M → ℂ, (∑ m : Fin M, ‖star (gH j m)‖ ^ 2)
            ∂effChannelLaw Φ := fun j ↦ by
      have hcomp :
          (fun ω ↦ ∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) =
            (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
              ∑ m : Fin M, ‖star (p.1 j m)‖ ^ 2) ∘ Ψ :=
        funext fun ω ↦ by dsimp only [Function.comp_apply]; simp only [Ψ, norm_star]
      have hmeas_g : Measurable fun gH : Fin K → Fin M → ℂ ↦
          ∑ m : Fin M, ‖star (gH j m)‖ ^ 2 := by fun_prop
      have hmeas_p : Measurable fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
          ∑ m : Fin M, ‖star (p.1 j m)‖ ^ 2 :=
        hmeas_g.comp measurable_fst
      have hmp := measurePreserving_fst (μ := effChannelLaw Φ) (ν := pilotNoiseLaw M τ σBS)
      rw [hcomp, hLaw.integral_comp hmeas_p.aestronglyMeasurable, jointChannelNoiseMeasure_def,
        ← integral_map measurable_fst.aemeasurable hmeas_g.aestronglyMeasurable, hmp.map_eq]
    simp_rw [hterm]
    exact sum_integral_normSq_effChannelLaw hΦ
  rw [mrtEffectiveSINR_def, imperfectCSITSINR_def]
  dsimp only
  rw [hvar, hmean, hinterf, hnormHBar, Finset.sum_add_distrib, ← add_assoc,
    Finset.add_sum_erase Finset.univ
      (fun j ↦ (Φ k * Φ j * (pilotNormCov Φ pilotOf τ (ρUE / σBS ^ 2) j)⁻¹ * Φ j).trace.re)
      (Finset.mem_univ k)]

/-- **Closed-Form Imperfect-CSIT MRT SINR Bridge (`eq:sinr_ce_0` = `eq:sinr_ce`)**:
evaluating `mrtEffectiveSINR` on `jointChannelNoiseMeasure Φ τ σBS` with the canonical effective
channel lift `liftChannel (v k) (ω.1 k)` and LMMSE channel estimate `mmseEstEff` yields
`imperfectCSITSINR` with `ϱ_UE = ρ_UE / σ_BS^2` and `ϱ_BS = ρ_BS / σ_UE^2`. -/
theorem mrtEffectiveSINR_eq_imperfectCSITSINR {M K N P τ : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef)
    (pilotOf : Fin K → Fin P) (hτ : 0 < τ)
    {ρUE σBS : ℝ} (hρUE : 0 < ρUE) (hσBS : 0 < σBS) (ρBS σUE : ℝ)
    (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (hv : ∀ j, v j ≠ 0) (k : Fin K) :
    let H : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) →
        Fin K → Matrix (Fin N) (Fin M) ℂ :=
      fun ω j ↦ liftChannel (v j) (ω.1 j)
    let gBarHatHerm : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) →
        Fin K → Fin M → ℂ :=
      fun ω j ↦ mmseEstEff Φ pilotOf τ ρUE (ρUE / σBS ^ 2)
        (uplinkPilotSignalEff (fun i m ↦ star (ω.1 i m)) pVec pilotOf ρUE
          (Matrix.of fun m t ↦ ω.2 (m, t))) pVec j
    mrtEffectiveSINR (jointChannelNoiseMeasure Φ τ σBS) H gBarHatHerm v (ρBS / σUE ^ 2) k =
      imperfectCSITSINR Φ pilotOf τ (ρUE / σBS ^ 2) (ρBS / σUE ^ 2) (‖v k‖ ^ 2) k := by
  intro H gBarHatHerm
  let Z : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) → Matrix (Fin M) (Fin τ) ℂ :=
    fun ω ↦ Matrix.of fun m t ↦ ω.2 (m, t)
  have hLaw : HasLaw
      (fun ω : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        ((fun j m ↦ star (effChannel (v j) (H ω j) m)), fun a : Fin M × Fin τ ↦ Z ω a.1 a.2))
      (jointChannelNoiseMeasure Φ τ σBS) (jointChannelNoiseMeasure Φ τ σBS) := by
    have hid :
        (fun ω : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
          ((fun j m ↦ star (effChannel (v j) (H ω j) m)),
            fun a : Fin M × Fin τ ↦ Z ω a.1 a.2)) = id := by
      ext ω j m
      · dsimp only [H]
        rw [effChannel_liftChannel (hv j), star_star]
        rfl
      · rfl
    rw [hid]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hcov := mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw_cov hΦ pilotOf hτ hρUE hσBS
    ρBS σUE pVec hpilot H Z v hLaw k
  have hg :
      (fun ω j ↦ mmseEstEff Φ pilotOf τ ρUE (ρUE / σBS ^ 2)
        (uplinkPilotSignalEff (fun i ↦ effChannel (v i) (H ω i)) pVec pilotOf ρUE (Z ω))
        pVec j) = gBarHatHerm := by
    ext ω j m
    have heff : (fun i ↦ effChannel (v i) (H ω i)) = fun i m' ↦ star (ω.1 i m') := by
      ext i m'
      exact effChannel_liftChannel (hv i) (ω.1 i) m'
    simp only [gBarHatHerm, Z, heff]
  rw [← hg]
  exact hcov

/-- **Pushforward Closed-Form MRT SINR Bridge (`eq:sinr_ce_0` = `eq:sinr_ce`)**:
for any probability space `(Ω, μ)` where `(v_jᴴ H_j)ᴴ` and BS pilot noise `Z` jointly have the
Gaussian distribution `jointChannelNoiseMeasure (fun j ↦ effCov (Cov j) (v j)) τ σBS` (as arises
from independent channel vectors via `hasLaw_effChannelHerm_properComplexGaussian` and independent
AWGN pilot noise), `mrtEffectiveSINR` equals `imperfectCSITSINR` with effective covariances
`PhiBar_j(v_j)`. -/
theorem mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw {M K N P τ : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : ∀ j, (Cov j).PosSemidef)
    (pilotOf : Fin K → Fin P) (hτ : 0 < τ)
    {ρUE σBS : ℝ} (hρUE : 0 < ρUE) (hσBS : 0 < σBS) (ρBS σUE : ℝ)
    (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (Z : Ω → Matrix (Fin M) (Fin τ) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (hLaw : HasLaw
      (fun ω ↦ ((fun j m ↦ star (effChannel (v j) (H ω j) m)),
        fun a : Fin M × Fin τ ↦ Z ω a.1 a.2))
      (jointChannelNoiseMeasure (fun j ↦ effCov (Cov j) (v j)) τ σBS) μ)
    (k : Fin K) :
    let Φ : Fin K → Matrix (Fin M) (Fin M) ℂ := fun j ↦ effCov (Cov j) (v j)
    let gBarHatHerm : Ω → Fin K → Fin M → ℂ := fun ω j ↦
      mmseEstEff Φ pilotOf τ ρUE (ρUE / σBS ^ 2)
        (uplinkPilotSignalEff (fun i ↦ effChannel (v i) (H ω i)) pVec pilotOf ρUE (Z ω))
        pVec j
    mrtEffectiveSINR μ H gBarHatHerm v (ρBS / σUE ^ 2) k =
      imperfectCSITSINR Φ pilotOf τ (ρUE / σBS ^ 2) (ρBS / σUE ^ 2) (‖v k‖ ^ 2) k :=
  mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw_cov
    (fun j ↦ effCov_posSemidef (hCov j) (v j)) pilotOf hτ hρUE hσBS ρBS σUE pVec hpilot H Z v
    hLaw k

end MRTEffectiveSINRBridge

section TwoUEPilotGroupAndCounterexample

private lemma complex_sq_eq_ofReal_norm_sq_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    z ^ 2 = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hz_re : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  rw [← hz_re, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]

/-- When a pilot group contains at most the two UEs `j` and `k`, the pilot-contamination cross
trace `tr(PhiBar_k Q_j^{-1} PhiBar_j)` is real, so its square equals `‖tr(...)‖^2`. -/
theorem im_trace_mul_inv_mul_eq_zero_of_two_ue_pilot {M K P : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ l, (Φ l).PosSemidef)
    (pilotOf : Fin K → Fin P) {τ : ℕ} (hτ : 0 < τ) {varrhoUE : ℝ} (hvarUE : 0 < varrhoUE)
    {j k : Fin K} (hgroup : ∀ l, pilotOf l = pilotOf j → l = j ∨ l = k) :
    (Φ k * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace.im = 0 ∧
      (Φ k * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace ^ 2 =
        ((‖(Φ k * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace‖ ^ 2 : ℝ) : ℂ) := by
  let Q : Matrix (Fin M) (Fin M) ℂ := pilotNormCov Φ pilotOf τ varrhoUE j
  let c : ℝ := 1 / ((τ : ℝ) * varrhoUE)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hQ_pd : Q.PosDef := pilotNormCov_posDef hΦ pilotOf hτ hvarUE j
  have hQ_unit : IsUnit Q := hQ_pd.isUnit
  have him : (Φ k * Q⁻¹ * Φ j).trace.im = 0 := by
    by_cases hkj : pilotOf k = pilotOf j
    · by_cases hjk : k = j
      · subst hjk
        have hreal := (trace_effCov_mul_inv_effCov_real_nonneg (hΦ k) hQ_pd).2.1
        rw [← hreal, Complex.ofReal_im]
      · have hsum_eq :
            (∑ l : Fin K, if pilotOf l = pilotOf j then Φ l else 0) = Φ j + Φ k := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun l ↦ if pilotOf l = pilotOf j then Φ l else 0) (Finset.mem_univ j)]
          simp only [↓reduceIte]
          have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase j)
            (fun l ↦ if pilotOf l = pilotOf j then Φ l else 0) hmem]
          simp only [hkj, ↓reduceIte]
          have hrest :
              (∑ l ∈ (Finset.univ.erase j).erase k,
                if pilotOf l = pilotOf j then Φ l else 0) = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
            have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have hne : pilotOf l ≠ pilotOf j := fun hp ↦ by
              rcases hgroup l hp with rfl | rfl <;> contradiction
            simp [hne]
          rw [hrest, add_zero]
        have hQ_eq : Q = Φ j + Φ k + ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
          dsimp only [Q, c]
          rw [pilotNormCov_eq_sum, hsum_eq]
        have hΦk_eq : Φ k = Q - Φ j - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
          rw [hQ_eq]; abel
        have hmat :
            Φ k * Q⁻¹ * Φ j =
              Φ j - Φ j * Q⁻¹ * Φ j - ((c : ℝ) : ℂ) • (Q⁻¹ * Φ j) := by
          rw [hΦk_eq, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul,
            Matrix.mul_nonsing_inv Q (hQ_unit.map Matrix.detMonoidHom), Matrix.one_mul,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
        have htr :
            (Φ k * Q⁻¹ * Φ j).trace =
              (Φ j).trace - (Φ j * Q⁻¹ * Φ j).trace - (c : ℂ) * (Q⁻¹ * Φ j).trace := by
          rw [hmat, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
        have him1 : (Φ j).trace.im = 0 := by
          have h := Matrix.PosSemidef.one.ofReal_re_trace_mul (hΦ j)
          rw [Matrix.one_mul, RCLike.re_to_complex] at h
          rw [← h]; simp
        have him2 : (Φ j * Q⁻¹ * Φ j).trace.im = 0 := by
          have h := (trace_effCov_mul_inv_effCov_real_nonneg (hΦ j) hQ_pd).2.1
          rw [← h]; simp
        have him3 : (Q⁻¹ * Φ j).trace.im = 0 := by
          have h := hQ_pd.inv.posSemidef.ofReal_re_trace_mul (hΦ j)
          rw [RCLike.re_to_complex] at h
          rw [← h]; simp
        rw [htr, Complex.sub_im, Complex.sub_im, him1, him2, Complex.mul_im, him3,
          Complex.ofReal_im]
        ring
    · have hsum_eq : (∑ l : Fin K, if pilotOf l = pilotOf j then Φ l else 0) = Φ j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj
          have hne : pilotOf l ≠ pilotOf j := fun hp ↦ by
            rcases hgroup l hp with rfl | rfl
            · exact hlj rfl
            · exact hkj hp
          simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hQ_eq : Q = Φ j + ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
        dsimp only [Q, c]
        rw [pilotNormCov_eq_sum, hsum_eq]
      have hQ_inv_mul : Q * Q⁻¹ = 1 :=
        Matrix.mul_nonsing_inv Q (hQ_unit.map Matrix.detMonoidHom)
      have hQinvΦ_eq :
          Q⁻¹ * Φ j =
            Q⁻¹ * (Φ j * Φ j) * Q⁻¹ + ((c : ℝ) : ℂ) • (Q⁻¹ * Φ j * Q⁻¹) := by
        calc
          Q⁻¹ * Φ j = Q⁻¹ * Φ j * 1 := (Matrix.mul_one _).symm
          _ = Q⁻¹ * Φ j * (Q * Q⁻¹) := by rw [hQ_inv_mul]
          _ = Q⁻¹ * Φ j * ((Φ j + ((c : ℝ) : ℂ) • 1) * Q⁻¹) := by rw [hQ_eq]
          _ = Q⁻¹ * (Φ j * Φ j) * Q⁻¹ + ((c : ℝ) : ℂ) • (Q⁻¹ * Φ j * Q⁻¹) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
              Matrix.mul_smul]
            simp only [Matrix.mul_assoc]
      have hQinv_herm : (Q⁻¹)ᴴ = Q⁻¹ := hQ_pd.inv.isHermitian.eq
      have hΦj_sq : (Φ j * Φ j).PosSemidef := by
        simpa only [(hΦ j).isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self (Φ j)
      have hterm1 : (Q⁻¹ * (Φ j * Φ j) * Q⁻¹).PosSemidef := by
        simpa only [hQinv_herm] using hΦj_sq.conjTranspose_mul_mul_same Q⁻¹
      have hterm2 : (((c : ℝ) : ℂ) • (Q⁻¹ * Φ j * Q⁻¹)).PosSemidef := by
        rw [Complex.coe_smul]
        have hmid : (Q⁻¹ * Φ j * Q⁻¹).PosSemidef := by
          simpa only [hQinv_herm] using (hΦ j).conjTranspose_mul_mul_same Q⁻¹
        exact hmid.smul hc_pos.le
      have hQinvΦ_psd : (Q⁻¹ * Φ j).PosSemidef := by
        rw [hQinvΦ_eq]
        exact hterm1.add hterm2
      have hreal : (((Φ k * (Q⁻¹ * Φ j)).trace.re : ℝ) : ℂ) = (Φ k * (Q⁻¹ * Φ j)).trace :=
        (hΦ k).ofReal_re_trace_mul hQinvΦ_psd
      rw [Matrix.mul_assoc (Φ k) Q⁻¹ (Φ j), ← hreal, Complex.ofReal_im]
  exact ⟨him, complex_sq_eq_ofReal_norm_sq_of_im_eq_zero him⟩

/-- **Three-UE complex trace counterexample**: for three non-commuting `2 × 2` positive-definite
effective covariance matrices sharing a pilot (`K = 3`, `P = 1`, `τ = 1`, `ϱ_UE = 1`),
`tr(Φ₀ Q₁⁻¹ Φ₁).im = -1 / 40 ≠ 0`, so `tr(Φ₀ Q₁⁻¹ Φ₁)^2 ≠ ‖tr(Φ₀ Q₁⁻¹ Φ₁)‖^2`. -/
theorem pilotContam_complex_trace_counterexample :
    let Φ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![!![(2 : ℂ), 0; 0, 1], !![(2 : ℂ), 1; 1, 2], !![(2 : ℂ), Complex.I; -Complex.I, 2]]
    let pilotOf : Fin 3 → Fin 1 := fun _ ↦ 0
    (∀ k, (Φ k).PosDef) ∧
      (Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace.im = (-1 : ℝ) / 40 ∧
      (Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace.im ≠ 0 ∧
      (Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace ^ 2 ≠
        ((‖(Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace‖ ^ 2 : ℝ) : ℂ) := by
  intro Φ pilotOf
  have hΦ_pd : ∀ k : Fin 3, (Φ k).PosDef := by
    intro k
    have hHerm : (Φ k).IsHermitian := by
      fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Φ])
    rw [hHerm.posDef_fin_two_iff_trace_pos_and_det_pos]
    fin_cases k <;> constructor <;> rw [Complex.pos_iff] <;>
      simp [Φ, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> norm_num
  let Q₁ : Matrix (Fin 2) (Fin 2) ℂ := pilotNormCov Φ pilotOf 1 1 1
  let R₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(6 : ℂ) / 40, (-1 - Complex.I) / 40; (-1 + Complex.I) / 40, 7 / 40]
  have hQ₁_eq : Q₁ = !![(7 : ℂ), 1 + Complex.I; 1 - Complex.I, 6] := by
    dsimp only [Q₁]
    rw [pilotNormCov_eq_sum]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Φ, pilotOf, Fin.sum_univ_three, Matrix.add_apply] <;> ring
  have hQR : Q₁ * R₁ = 1 := by
    rw [hQ₁_eq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [R₁, Complex.ext_iff]; norm_num)
  have hQ₁_inv : Q₁⁻¹ = R₁ := Matrix.inv_eq_right_inv hQR
  have hz : (Φ 0 * Q₁⁻¹ * Φ 1).trace = (35 : ℂ) / 40 - Complex.I / 40 := by
    rw [hQ₁_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Φ, R₁,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have him : (Φ 0 * Q₁⁻¹ * Φ 1).trace.im = (-1 : ℝ) / 40 := by
    rw [hz]
    simp [Complex.sub_im]
    norm_num
  have him_ne : (Φ 0 * Q₁⁻¹ * Φ 1).trace.im ≠ 0 := by rw [him]; norm_num
  have hsq_ne :
      (Φ 0 * Q₁⁻¹ * Φ 1).trace ^ 2 ≠
        ((‖(Φ 0 * Q₁⁻¹ * Φ 1).trace‖ ^ 2 : ℝ) : ℂ) := by
    intro h
    have him_sq := congrArg Complex.im h
    rw [Complex.ofReal_im, hz] at him_sq
    simp [sq] at him_sq
    norm_num at him_sq
  exact ⟨hΦ_pd, him, him_ne, hsq_ne⟩

/-- In the three-UE witness of `pilotContam_complex_trace_counterexample`, even taking the real
part of `tr(Φ₀ Q₁⁻¹ Φ₁)^2` does not recover `‖tr(Φ₀ Q₁⁻¹ Φ₁)‖^2`:
`((tr(Φ₀ Q₁⁻¹ Φ₁))^2).re ≠ ‖tr(Φ₀ Q₁⁻¹ Φ₁)‖^2`. -/
theorem pilotContam_complex_trace_re_ne_norm_sq :
    let Φ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![!![(2 : ℂ), 0; 0, 1], !![(2 : ℂ), 1; 1, 2], !![(2 : ℂ), Complex.I; -Complex.I, 2]]
    let pilotOf : Fin 3 → Fin 1 := fun _ ↦ 0
    ((Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace ^ 2).re ≠
      ‖(Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace‖ ^ 2 := by
  intro Φ pilotOf
  have him_ne := pilotContam_complex_trace_counterexample.2.2.1
  intro h
  have hre : ((Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace ^ 2).re =
      (Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace.re ^ 2 -
        (Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace.im ^ 2 := by
    simp [sq, Complex.mul_re]
  have hnorm : ‖(Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace‖ ^ 2 =
      (Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace.re ^ 2 +
        (Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hre, hnorm] at h
  have him_sq : (Φ 0 * (pilotNormCov Φ pilotOf 1 1 1)⁻¹ * Φ 1).trace.im ^ 2 = 0 := by linarith
  exact him_ne (sq_eq_zero_iff.mp him_sq)

end TwoUEPilotGroupAndCounterexample

section PerfectCSITLimitAndErgodicRateLB

/-- Closed-form MRT effective SINR under perfect CSIT (`eq:sinr_perfcsit`):
`γ_k^{perf} = Re(tr(PhiBar_k))^2 /
(∑_j Re(tr(PhiBar_k PhiBar_j)) + (1 / ϱ_BS) ‖v_k‖^2 ∑_j Re(tr(PhiBar_j)))`. -/
noncomputable def perfectCSITSINR {M K : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (varrhoBS vkNormSq : ℝ) (k : Fin K) : ℝ :=
  (Φ k).trace.re ^ 2 /
    ((∑ j : Fin K, (Φ k * Φ j).trace.re) +
      (1 / varrhoBS) * vkNormSq * ∑ j : Fin K, (Φ j).trace.re)

/-- Definitional unfolding of `perfectCSITSINR`. -/
theorem perfectCSITSINR_def {M K : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (varrhoBS vkNormSq : ℝ) (k : Fin K) :
    perfectCSITSINR Φ varrhoBS vkNormSq k =
      (Φ k).trace.re ^ 2 /
        ((∑ j : Fin K, (Φ k * Φ j).trace.re) +
          (1 / varrhoBS) * vkNormSq * ∑ j : Fin K, (Φ j).trace.re) := by
  rfl

/-- Nonnegativity of `perfectCSITSINR` for PSD effective covariances and nonnegative power
ratios. -/
theorem perfectCSITSINR_nonneg {M K : ℕ} {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hΦ : ∀ j, (Φ j).PosSemidef) {varrhoBS vkNormSq : ℝ} (hvarBS : 0 ≤ varrhoBS)
    (hvk : 0 ≤ vkNormSq) (k : Fin K) :
    0 ≤ perfectCSITSINR Φ varrhoBS vkNormSq k := by
  rw [perfectCSITSINR_def]
  refine div_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun j _ ↦
      by simpa only [RCLike.re_to_complex] using (hΦ k).re_trace_mul_nonneg (hΦ j)
  · refine mul_nonneg (mul_nonneg (div_nonneg zero_le_one hvarBS) hvk) ?_
    exact Finset.sum_nonneg fun j _ ↦
      by simpa only [Matrix.one_mul, RCLike.re_to_complex] using
        Matrix.PosSemidef.one.re_trace_mul_nonneg (hΦ j)

private lemma memLp_effChannelLaw_coord_perf {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) (m : Fin M) (p : ℝ≥0∞)
    (hp : p ≠ ∞) :
    MemLp (fun gH : Fin K → Fin M → ℂ ↦ gH k m) p (effChannelLaw Φ) := by
  rw [effChannelLaw_def]
  exact (memLp_apply_properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) m p hp
    ).comp_measurePreserving (measurePreserving_eval
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k)

private lemma integral_effChannelLaw_mul_conj_perf {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    (k : Fin K) (m₁ m₂ : Fin M) :
    ∫ gH : Fin K → Fin M → ℂ, gH k m₁ * star (gH k m₂) ∂effChannelLaw Φ = Φ k m₁ m₂ := by
  rw [effChannelLaw_def]
  have hmp := measurePreserving_eval
    (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k
  have hid : ∫ gH : Fin K → Fin M → ℂ, gH k m₁ * star (gH k m₂) ∂Measure.pi
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) =
      ∫ z : Fin M → ℂ, z m₁ * star (z m₂)
        ∂properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
      ((measurable_pi_apply m₁).mul
        (continuous_star.measurable.comp (measurable_pi_apply m₂))).aestronglyMeasurable]
  rw [hid]
  simpa only [Pi.zero_apply, sub_zero] using
    integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) (hΦ k) m₁ m₂

private lemma integral_effChannelLaw_fourth_same_perf {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    (k : Fin K) (a b c d : Fin M) :
    ∫ gH : Fin K → Fin M → ℂ,
        star (gH k a) * gH k b * gH k c * star (gH k d) ∂effChannelLaw Φ =
      Φ k b a * Φ k c d + Φ k b d * Φ k c a := by
  rw [effChannelLaw_def]
  have hmp := measurePreserving_eval
    (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k
  have hm : Measurable (fun z : Fin M → ℂ ↦ z b * star (z a) * z c * star (z d)) :=
    (((measurable_pi_apply b).mul
      (continuous_star.measurable.comp (measurable_pi_apply a))).mul
        (measurable_pi_apply c)).mul
          (continuous_star.measurable.comp (measurable_pi_apply d))
  have hid : ∫ gH, star (gH k a) * gH k b * gH k c * star (gH k d) ∂Measure.pi
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) =
      ∫ z : Fin M → ℂ, z b * star (z a) * z c * star (z d)
        ∂properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun gH ↦ ?_)
    dsimp only [Function.eval]; ring
  rw [hid]
  have hwick := integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
    (0 : Fin M → ℂ) (hΦ k) ![b, c] ![a, d]
  have hlhs :
      (∫ z : Fin M → ℂ, z b * star (z a) * z c * star (z d)
        ∂properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k)) =
      ∫ z : Fin M → ℂ, (∏ i : Fin 2, (z (![b, c] i) - (0 : Fin M → ℂ) (![b, c] i))) *
        ∏ j : Fin 2, star (z (![a, d] j) - (0 : Fin M → ℂ) (![a, d] j))
        ∂properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.zero_apply, sub_zero]
    ring
  have hp1 (A : Matrix (Fin 1) (Fin 1) ℂ) : A.permanent = A 0 0 := by
    simp [Matrix.permanent, Fin.eq_zero]
  rw [hlhs, hwick, Matrix.permanent_succ_column _ 0, Fin.sum_univ_two, hp1, hp1]
  simp only [Matrix.submatrix_apply, show (0 : Fin 2).succAbove 0 = 1 from rfl,
    show (1 : Fin 2).succAbove 0 = 0 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma l2_variance_eq_integral_normSq_sub_perf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℂ} (hX : MemLp X 2 μ) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖∫ ω, X ω ∂μ‖ ^ 2 := by
  let m : ℂ := ∫ ω', X ω' ∂μ
  have hX_int : Integrable X μ := hX.integrable one_le_two
  have hXX := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hXm : Integrable (fun ω ↦ (X ω * star m).re) μ :=
    Complex.reCLM.integrable_comp (hX_int.mul_const (star m))
  have hadd : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + ‖m‖ ^ 2) μ := hXX.add (integrable_const _)
  have hre : (∫ ω, (X ω * star m).re ∂μ) = ‖m‖ ^ 2 := by
    have h := Complex.reCLM.integral_comp_comm (hX_int.mul_const (star m))
    simp only [Complex.reCLM_apply] at h
    rw [h, integral_mul_const, show (∫ ω, X ω ∂μ) = m from rfl, RCLike.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpt : ∀ ω, ‖X ω - m‖ ^ 2 = ‖X ω‖ ^ 2 + ‖m‖ ^ 2 - 2 * (X ω * star m).re := fun ω ↦ by
    have hn : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hvu : (m * star (X ω)).re = (X ω * star m).re := by simp [Complex.mul_re]; ring
    rw [hn (X ω - m), hn (X ω), hn m]
    simp only [sub_mul, mul_sub, star_sub, Complex.sub_re]
    linarith
  change ∫ ω, ‖X ω - m‖ ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2
  simp_rw [hpt]
  rw [integral_sub hadd (hXm.const_mul 2), integral_add hXX (integrable_const _),
    integral_const_mul, hre, integral_const, probReal_univ, one_smul]
  ring

private lemma mrtEffectiveSINR_eq_perfectCSITSINR_of_hasLaw_cov {M K N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef)
    (varrhoBS : ℝ) (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (hLaw : HasLaw (fun ω j m ↦ star (effChannel (v j) (H ω j) m)) (effChannelLaw Φ) μ)
    (k : Fin K) :
    let gBarHatHerm : Ω → Fin K → Fin M → ℂ := fun ω j m ↦ star (effChannel (v j) (H ω j) m)
    mrtEffectiveSINR μ H gBarHatHerm v varrhoBS k =
      perfectCSITSINR Φ varrhoBS (‖v k‖ ^ 2) k := by
  intro gBarHatHerm
  let Ψ : Ω → Fin K → Fin M → ℂ := fun ω j m ↦ star (effChannel (v j) (H ω j) m)
  let _ : ENNReal.HolderTriple 4 4 2 :=
    ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  have hinner : ∀ ω j,
      quadFormVec (v k) (H ω k) (gBarHatHerm ω j) = ∑ m : Fin M, star (Ψ ω k m) * Ψ ω j m := by
    intro ω j
    rw [quadFormVec_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Ψ, gBarHatHerm, star_star]
  let f : Fin K → (Fin K → Fin M → ℂ) → ℂ := fun j gH ↦ ∑ m : Fin M, star (gH k m) * gH j m
  have hf_meas : ∀ j : Fin K, Measurable (f j) := fun j ↦ by
    dsimp only [f]; fun_prop
  have hf_lp : ∀ j : Fin K, MemLp (f j) 2 (effChannelLaw Φ) := fun j ↦ by
    dsimp only [f]
    exact memLp_finsetSum Finset.univ fun m _ ↦
      (memLp_effChannelLaw_coord_perf Φ k m 4 (by simp)).star.mul
        (memLp_effChannelLaw_coord_perf Φ j m 4 (by simp))
  have hmean_law : (∫ gH, f k gH ∂effChannelLaw Φ) = (Φ k).trace := by
    dsimp only [f]
    have hint_fk : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        Integrable (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH k m) (effChannelLaw Φ) :=
      fun m _ ↦ (memLp_effChannelLaw_coord_perf Φ k m 2 (by simp)).star.integrable_mul
        (memLp_effChannelLaw_coord_perf Φ k m 2 (by simp))
    rw [integral_finsetSum Finset.univ hint_fk, Matrix.trace]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [mul_comm (star (_ : ℂ)) _]
    exact integral_effChannelLaw_mul_conj_perf hΦ k m m
  have hmean :
      (∫ ω, quadFormVec (v k) (H ω k) (gBarHatHerm ω k) ∂μ) = (Φ k).trace := by
    have hcomp :
        (fun ω ↦ quadFormVec (v k) (H ω k) (gBarHatHerm ω k)) = f k ∘ Ψ :=
      funext fun ω ↦ hinner ω k
    rw [hcomp, hLaw.integral_comp (hf_meas k).aestronglyMeasurable, hmean_law]
  have hnorm_mean : ‖(Φ k).trace‖ ^ 2 = (Φ k).trace.re ^ 2 := by
    have hre := Matrix.PosSemidef.one.ofReal_re_trace_mul (hΦ k)
    have hnn := Matrix.PosSemidef.one.re_trace_mul_nonneg (hΦ k)
    rw [Matrix.one_mul, RCLike.re_to_complex] at hre hnn
    nth_rw 1 [← hre]
    simp [Real.norm_of_nonneg hnn]
  have hvar :
      (∫ ω, ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω k) -
          ∫ ω', quadFormVec (v k) (H ω' k) (gBarHatHerm ω' k) ∂μ‖ ^ 2 ∂μ) =
        (Φ k * Φ k).trace.re := by
    have hcomp :
        (fun ω ↦ ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω k) -
            ∫ ω', quadFormVec (v k) (H ω' k) (gBarHatHerm ω' k) ∂μ‖ ^ 2) =
          (fun gH ↦ ‖f k gH - ∫ gH', f k gH' ∂effChannelLaw Φ‖ ^ 2) ∘ Ψ :=
      funext fun ω ↦ by dsimp only [Function.comp_apply]; rw [hinner ω k, hmean, hmean_law]
    have hmeas_v : Measurable fun gH : Fin K → Fin M → ℂ ↦
        ‖f k gH - ∫ gH', f k gH' ∂effChannelLaw Φ‖ ^ 2 :=
      ((hf_meas k).sub measurable_const).norm.pow_const 2
    rw [hcomp, hLaw.integral_comp hmeas_v.aestronglyMeasurable,
      l2_variance_eq_integral_normSq_sub_perf (hf_lp k), hmean_law, hnorm_mean]
    have hint_term : ∀ m n : Fin M, Integrable
        (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH k m * gH k n * star (gH k n))
        (effChannelLaw Φ) := fun m n ↦ by
      have h1 : MemLp (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH k m) 2
          (effChannelLaw Φ) :=
        (memLp_effChannelLaw_coord_perf Φ k m 4 (by simp)).star.mul
          (memLp_effChannelLaw_coord_perf Φ k m 4 (by simp))
      have h2 : MemLp (fun gH : Fin K → Fin M → ℂ ↦ gH k n * star (gH k n)) 2
          (effChannelLaw Φ) :=
        (memLp_effChannelLaw_coord_perf Φ k n 4 (by simp)).mul
          (memLp_effChannelLaw_coord_perf Φ k n 4 (by simp)).star
      have heq : (fun gH : Fin K → Fin M → ℂ ↦
            star (gH k m) * gH k m * gH k n * star (gH k n)) =
          (fun gH ↦ (star (gH k m) * gH k m) * (gH k n * star (gH k n))) := by
        ext gH; ring
      rw [heq]
      exact h1.integrable_mul h2
    have hsq_pt : ∀ gH : Fin K → Fin M → ℂ,
        ‖f k gH‖ ^ 2 =
          (∑ m : Fin M, ∑ n : Fin M, star (gH k m) * gH k m * gH k n * star (gH k n)).re := by
      intro gH
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj, ← RCLike.star_def]
      congr 1
      dsimp only [f]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul', star_star]; ring
    have hint_sum : Integrable
        (fun gH : Fin K → Fin M → ℂ ↦
          ∑ m : Fin M, ∑ n : Fin M, star (gH k m) * gH k m * gH k n * star (gH k n))
        (effChannelLaw Φ) :=
      integrable_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
        hint_term m n
    simp_rw [hsq_pt]
    have hre_comm := Complex.reCLM.integral_comp_comm hint_sum
    simp only [Complex.reCLM_apply] at hre_comm
    rw [hre_comm, integral_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_term m n]
    have heval :
        (∑ m : Fin M, ∫ gH, ∑ n : Fin M, star (gH k m) * gH k m * gH k n * star (gH k n)
            ∂effChannelLaw Φ) =
          (Φ k).trace * (Φ k).trace + (Φ k * Φ k).trace := by
      have hinner_sum : ∀ m : Fin M,
          (∫ gH, ∑ n : Fin M, star (gH k m) * gH k m * gH k n * star (gH k n)
              ∂effChannelLaw Φ) =
            ∑ n : Fin M, (Φ k m m * Φ k n n + Φ k m n * Φ k n m) := fun m ↦ by
        rw [integral_finsetSum Finset.univ fun n _ ↦ hint_term m n]
        exact Finset.sum_congr rfl fun n _ ↦ integral_effChannelLaw_fourth_same_perf hΦ k m m n n
      simp_rw [hinner_sum, Finset.sum_add_distrib]
      congr 1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
    have htr_re : (((Φ k).trace.re : ℝ) : ℂ) = (Φ k).trace := by
      simpa using Matrix.PosSemidef.one.ofReal_re_trace_mul (hΦ k)
    rw [heval, Complex.add_re]
    have hsq_re : ((Φ k).trace * (Φ k).trace).re = (Φ k).trace.re ^ 2 := by
      nth_rw 1 [← htr_re]
      nth_rw 2 [← htr_re]
      rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
    rw [hsq_re]; ring
  have hinterf :
      (∑ j ∈ Finset.univ.erase k,
          ∫ ω, ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω j)‖ ^ 2 ∂μ) =
        ∑ j ∈ Finset.univ.erase k, (Φ k * Φ j).trace.re := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hcomp :
        (fun ω ↦ ‖quadFormVec (v k) (H ω k) (gBarHatHerm ω j)‖ ^ 2) =
          (fun gH ↦ ‖f j gH‖ ^ 2) ∘ Ψ :=
      funext fun ω ↦ by dsimp only [Function.comp_apply]; rw [hinner ω j]
    have hint_term : ∀ m n : Fin M, Integrable
        (fun gH : Fin K → Fin M → ℂ ↦ (gH k n * star (gH k m)) * (gH j m * star (gH j n)))
        (effChannelLaw Φ) := fun m n ↦
      have h1 : MemLp (fun gH : Fin K → Fin M → ℂ ↦ gH k n * star (gH k m)) 2
          (effChannelLaw Φ) :=
        (memLp_effChannelLaw_coord_perf Φ k n 4 (by simp)).mul
          (memLp_effChannelLaw_coord_perf Φ k m 4 (by simp)).star
      have h2 : MemLp (fun gH : Fin K → Fin M → ℂ ↦ gH j m * star (gH j n)) 2
          (effChannelLaw Φ) :=
        (memLp_effChannelLaw_coord_perf Φ j m 4 (by simp)).mul
          (memLp_effChannelLaw_coord_perf Φ j n 4 (by simp)).star
      h1.integrable_mul h2
    have hsq_pt : ∀ gH : Fin K → Fin M → ℂ,
        ‖f j gH‖ ^ 2 =
          (∑ m : Fin M, ∑ n : Fin M, (gH k n * star (gH k m)) * (gH j m * star (gH j n))).re := by
      intro gH
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj, ← RCLike.star_def]
      congr 1
      dsimp only [f]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul', star_star]; ring
    have hint_sum : Integrable
        (fun gH : Fin K → Fin M → ℂ ↦
          ∑ m : Fin M, ∑ n : Fin M, (gH k n * star (gH k m)) * (gH j m * star (gH j n)))
        (effChannelLaw Φ) :=
      integrable_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
        hint_term m n
    rw [hcomp, hLaw.integral_comp ((hf_meas j).norm.pow_const 2).aestronglyMeasurable]
    simp_rw [hsq_pt]
    have hre_comm := Complex.reCLM.integral_comp_comm hint_sum
    simp only [Complex.reCLM_apply] at hre_comm
    rw [hre_comm, integral_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_term m n]
    have heval :
        (∑ m : Fin M, ∫ gH, ∑ n : Fin M, (gH k n * star (gH k m)) * (gH j m * star (gH j n))
            ∂effChannelLaw Φ) = (Φ k * Φ j).trace := by
      have hpi := iIndepFun_pi
        (μ := fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i))
        (fun _ ↦ aemeasurable_id)
      have hterm : ∀ m n : Fin M,
          (∫ gH, (gH k n * star (gH k m)) * (gH j m * star (gH j n)) ∂effChannelLaw Φ) =
            Φ k n m * Φ j m n := fun m n ↦ by
        have hind : IndepFun (fun gH : Fin K → Fin M → ℂ ↦ gH k n * star (gH k m))
            (fun gH : Fin K → Fin M → ℂ ↦ gH j m * star (gH j n)) (effChannelLaw Φ) := by
          rw [effChannelLaw_def]
          exact (hpi.indepFun hkj).comp
            ((measurable_pi_apply n).mul (continuous_star.measurable.comp (measurable_pi_apply m)))
            ((measurable_pi_apply m).mul (continuous_star.measurable.comp (measurable_pi_apply n)))
        have h1 : Integrable (fun gH : Fin K → Fin M → ℂ ↦ gH k n * star (gH k m))
            (effChannelLaw Φ) :=
          (memLp_effChannelLaw_coord_perf Φ k n 2 (by simp)).integrable_mul
            (memLp_effChannelLaw_coord_perf Φ k m 2 (by simp)).star
        have h2 : Integrable (fun gH : Fin K → Fin M → ℂ ↦ gH j m * star (gH j n))
            (effChannelLaw Φ) :=
          (memLp_effChannelLaw_coord_perf Φ j m 2 (by simp)).integrable_mul
            (memLp_effChannelLaw_coord_perf Φ j n 2 (by simp)).star
        rw [hind.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable,
          integral_effChannelLaw_mul_conj_perf hΦ k n m,
          integral_effChannelLaw_mul_conj_perf hΦ j m n]
      have hinner_sum : ∀ m : Fin M,
          (∫ gH, ∑ n : Fin M, (gH k n * star (gH k m)) * (gH j m * star (gH j n))
              ∂effChannelLaw Φ) =
            ∑ n : Fin M, Φ k n m * Φ j m n := fun m ↦ by
        rw [integral_finsetSum Finset.univ fun n _ ↦ hint_term m n]
        exact Finset.sum_congr rfl fun n _ ↦ hterm m n
      simp_rw [hinner_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [heval]
  have hnormHBar :
      (∑ j : Fin K, ∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ) =
        ∑ j : Fin K, (Φ j).trace.re := by
    have hterm : ∀ j : Fin K,
        (∫ ω, (∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) ∂μ) =
          ∫ gH : Fin K → Fin M → ℂ, (∑ m : Fin M, ‖star (gH j m)‖ ^ 2)
            ∂effChannelLaw Φ := fun j ↦ by
      have hcomp :
          (fun ω ↦ ∑ m : Fin M, ‖effChannel (v j) (H ω j) m‖ ^ 2) =
            (fun gH : Fin K → Fin M → ℂ ↦ ∑ m : Fin M, ‖star (gH j m)‖ ^ 2) ∘ Ψ :=
        funext fun ω ↦ by dsimp only [Function.comp_apply, Ψ]; simp only [norm_star]
      have hmeas_g : Measurable fun gH : Fin K → Fin M → ℂ ↦
          ∑ m : Fin M, ‖star (gH j m)‖ ^ 2 := by fun_prop
      rw [hcomp, hLaw.integral_comp hmeas_g.aestronglyMeasurable]
    simp_rw [hterm]
    exact sum_integral_normSq_effChannelLaw hΦ
  rw [mrtEffectiveSINR_def, perfectCSITSINR_def]
  dsimp only
  rw [hvar, hmean, hnorm_mean, hinterf, hnormHBar,
    Finset.add_sum_erase Finset.univ (fun j ↦ (Φ k * Φ j).trace.re) (Finset.mem_univ k)]

/-- **Closed-Form Perfect-CSIT MRT SINR Bridge (`eq:sinr_perfcsit`)**:
evaluating `mrtEffectiveSINR` on `effChannelLaw Φ` with true-channel MRT precoding
`gBarHatHerm ω j = star (effChannel (v j) (H ω j))` yields `perfectCSITSINR Φ varrhoBS ‖v k‖^2 k`.
-/
theorem mrtEffectiveSINR_eq_perfectCSITSINR {M K N : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef)
    (varrhoBS : ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (hv : ∀ j, v j ≠ 0) (k : Fin K) :
    let H : (Fin K → Fin M → ℂ) → Fin K → Matrix (Fin N) (Fin M) ℂ :=
      fun ω j ↦ liftChannel (v j) (ω j)
    let gBarHatHerm : (Fin K → Fin M → ℂ) → Fin K → Fin M → ℂ :=
      fun ω j m ↦ star (effChannel (v j) (H ω j) m)
    mrtEffectiveSINR (effChannelLaw Φ) H gBarHatHerm v varrhoBS k =
      perfectCSITSINR Φ varrhoBS (‖v k‖ ^ 2) k := by
  intro H gBarHatHerm
  have hLaw : HasLaw
      (fun ω : Fin K → Fin M → ℂ ↦ fun j m ↦ star (effChannel (v j) (H ω j) m))
      (effChannelLaw Φ) (effChannelLaw Φ) := by
    have hid : (fun ω : Fin K → Fin M → ℂ ↦ fun j m ↦ star (effChannel (v j) (H ω j) m)) =
        id := by
      ext ω j m
      dsimp only [H]
      rw [effChannel_liftChannel (hv j), star_star]
      rfl
    rw [hid]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  exact mrtEffectiveSINR_eq_perfectCSITSINR_of_hasLaw_cov hΦ varrhoBS H v hLaw k

/-- **Pushforward Closed-Form Perfect-CSIT MRT SINR Bridge (`eq:sinr_perfcsit`)**:
for any space `(Ω, μ)` where `(v_jᴴ H_j)ᴴ` has law `effChannelLaw (fun j ↦ effCov (Cov j) (v j))`
with PSD covariances `Cov`, true-channel MRT `mrtEffectiveSINR` equals `perfectCSITSINR`. -/
theorem mrtEffectiveSINR_eq_perfectCSITSINR_of_hasLaw {M K N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : ∀ j, (Cov j).PosSemidef)
    (varrhoBS : ℝ) (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (hLaw : HasLaw
      (fun ω j m ↦ star (effChannel (v j) (H ω j) m))
      (effChannelLaw (fun j ↦ effCov (Cov j) (v j))) μ)
    (k : Fin K) :
    let Φ : Fin K → Matrix (Fin M) (Fin M) ℂ := fun j ↦ effCov (Cov j) (v j)
    let gBarHatHerm : Ω → Fin K → Fin M → ℂ := fun ω j m ↦ star (effChannel (v j) (H ω j) m)
    mrtEffectiveSINR μ H gBarHatHerm v varrhoBS k =
      perfectCSITSINR Φ varrhoBS (‖v k‖ ^ 2) k :=
  mrtEffectiveSINR_eq_perfectCSITSINR_of_hasLaw_cov
    (fun j ↦ effCov_posSemidef (hCov j) (v j)) varrhoBS H v hLaw k

private lemma matrix_mul_inv_add_smul_one_mul_eq {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    let U : Matrix (Fin M) (Fin M) ℂ :=
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
    let lam : Fin M → ℝ := hA.isHermitian.eigenvalues
    A * (A + ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ * A =
      U * Matrix.diagonal (fun i ↦ (((lam i ^ 2 / (lam i + c)) : ℝ) : ℂ)) * Uᴴ := by
  intro U lam
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (RCLike.ofReal ∘ lam)
  let Dc : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun i ↦ ((lam i + c : ℝ) : ℂ))
  let Dinv : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun i ↦ (((lam i + c)⁻¹ : ℝ) : ℂ))
  let Dsq : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun i ↦ (((lam i ^ 2 / (lam i + c)) : ℝ) : ℂ))
  have hU_mul : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hU_star : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * D * Uᴴ := by
    have h := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hAc : A + ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) = U * Dc * Uᴴ := by
    have hsmul : ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        U * Matrix.diagonal (fun _ ↦ ((c : ℝ) : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin M ↦ ((c : ℝ) : ℂ)) =
          ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hspec, hsmul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dc]
    · simp [D, Dc, hij]
  have hDc_inv : Dc * Dinv = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      have hpos : lam i + c ≠ 0 := (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hc).ne'
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
      rw [mul_inv_cancel₀ hpos, Complex.ofReal_one]
    · simp [hij]
  have hinv_eq : (A + ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ = U * Dinv * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAc]
    calc
      U * Dc * Uᴴ * (U * Dinv * Uᴴ)
          = U * Dc * (Uᴴ * U) * Dinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Dc * Dinv) * Uᴴ := by rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hDc_inv]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  rw [hinv_eq]
  calc
    A * (U * Dinv * Uᴴ) * A
        = (U * D * Uᴴ) * (U * Dinv * Uᴴ) * (U * D * Uᴴ) := by rw [hspec]
    _ = U * (D * Dinv * D) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U (D * Uᴴ), hU_star, Matrix.one_mul,
        ← Matrix.mul_assoc Uᴴ U (Dinv * (D * Uᴴ)), hU_star, Matrix.one_mul]
    _ = U * Dsq * Uᴴ := by
      congr 2
      ext i j
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Dsq, Matrix.diagonal_apply_eq, Function.comp_apply]
        change (((lam i : ℝ) : ℂ) * (((lam i + c)⁻¹ : ℝ) : ℂ) * ((lam i : ℝ) : ℂ)) = _
        simp only [← Complex.ofReal_mul]; congr 1; ring
      · simp [Dsq, hij]

private lemma tendsto_eigen_ratio_atTop (lam : ℝ) {τ : ℕ} (hτ : 0 < τ) :
    Tendsto (fun varrhoUE : ℝ ↦ lam ^ 2 / (lam + 1 / ((τ : ℝ) * varrhoUE))) atTop (𝓝 lam) := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have hc0 : Tendsto (fun varrhoUE : ℝ ↦ 1 / ((τ : ℝ) * varrhoUE)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun varrhoUE : ℝ ↦ (τ : ℝ) * varrhoUE) atTop atTop :=
        tendsto_const_nhds.pos_mul_atTop (Nat.cast_pos.mpr hτ) tendsto_id
      exact (tendsto_inv_atTop_zero.comp hmul).congr fun x ↦ (one_div _).symm
    have hden : Tendsto (fun varrhoUE : ℝ ↦ lam + 1 / ((τ : ℝ) * varrhoUE)) atTop (𝓝 lam) := by
      simpa only [add_zero] using tendsto_const_nhds.add hc0
    have hlim : lam ^ 2 / lam = lam := by field_simp [hlam]
    suffices Tendsto (fun varrhoUE : ℝ ↦ lam ^ 2 / (lam + 1 / ((τ : ℝ) * varrhoUE))) atTop
        (𝓝 (lam ^ 2 / lam)) by
      rwa [hlim] at this
    exact tendsto_const_nhds.div hden hlam

private lemma tendsto_effCov_mul_inv_pilotNormCov_mul_entry {M K P : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ l, (Φ l).PosSemidef)
    {pilotOf : Fin K → Fin P} (hinj : Function.Injective pilotOf)
    {τ : ℕ} (hτ : 0 < τ) (j : Fin K) (a b : Fin M) :
    Tendsto (fun varrhoUE : ℝ ↦
        (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j) a b)
      atTop (𝓝 (Φ j a b)) := by
  let U : Matrix (Fin M) (Fin M) ℂ :=
    ((hΦ j).isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  let lam : Fin M → ℝ := (hΦ j).isHermitian.eigenvalues
  have hQ_eq : ∀ varrhoUE : ℝ,
      pilotNormCov Φ pilotOf τ varrhoUE j =
        Φ j + (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    intro varrhoUE
    rw [pilotNormCov_eq_sum]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hinj.ne hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hspec_ab :
      (∑ i : Fin M, U a i * (lam i : ℂ) * Uᴴ i b) = Φ j a b := by
    have hspec := (hΦ j).isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hab := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X a b) hspec
    dsimp only [U, lam]
    rw [hab]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
      rfl
    · intro x _ hxi
      rw [Matrix.diagonal_apply_ne _ hxi, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hev : ∀ᶠ varrhoUE : ℝ in atTop,
      (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j) a b =
        ∑ i : Fin M, U a i * (((lam i ^ 2 / (lam i + 1 / ((τ : ℝ) * varrhoUE))) : ℝ) : ℂ) *
          Uᴴ i b := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with varrhoUE hvarUE
    have hc : 0 < 1 / ((τ : ℝ) * varrhoUE) := by positivity
    dsimp only [U, lam]
    rw [hQ_eq varrhoUE, matrix_mul_inv_add_smul_one_mul_eq (hΦ j) hc]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]
    · intro x _ hxi; rw [Matrix.diagonal_apply_ne _ hxi, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [← hspec_ab]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  refine (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_eigen_ratio_atTop (lam i) hτ))).mul tendsto_const_nhds

/-- **Perfect CSIT Limit (`eq:sinr_perfcsit`)**: under orthogonal pilots (`Function.Injective
pilotOf`), as `ϱ_UE → ∞`, `imperfectCSITSINR` converges to `perfectCSITSINR`. -/
theorem tendsto_imperfectCSITSINR_atTop {M K P : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef)
    {pilotOf : Fin K → Fin P} (hinj : Function.Injective pilotOf)
    {τ : ℕ} (hτ : 0 < τ) {varrhoBS vkNormSq : ℝ} (k : Fin K)
    (hden :
      0 < (∑ j : Fin K, (Φ k * Φ j).trace.re) +
        (1 / varrhoBS) * vkNormSq * ∑ j : Fin K, (Φ j).trace.re) :
    Tendsto (fun varrhoUE ↦ imperfectCSITSINR Φ pilotOf τ varrhoUE varrhoBS vkNormSq k)
      atTop (𝓝 (perfectCSITSINR Φ varrhoBS vkNormSq k)) := by
  have htr_re : ∀ j : Fin K,
      Tendsto (fun varrhoUE ↦
        (Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace.re)
      atTop (𝓝 ((Φ k * Φ j).trace.re)) := by
    intro j
    have htr :
        Tendsto (fun varrhoUE ↦
          (Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace)
        atTop (𝓝 ((Φ k * Φ j).trace)) := by
      have heq_tr : ∀ varrhoUE : ℝ,
          (Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace =
            ∑ a : Fin M, ∑ b : Fin M,
              Φ k a b * (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j) b a := by
        intro varrhoUE
        have hassoc :
            Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j =
              Φ k * (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, Matrix.trace]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [Matrix.diag_apply, Matrix.mul_apply]
      simp_rw [heq_tr]
      have hlim_tr :
          (Φ k * Φ j).trace = ∑ a : Fin M, ∑ b : Fin M, Φ k a b * Φ j b a := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [hlim_tr]
      refine tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦ ?_
      exact tendsto_const_nhds.mul
        (tendsto_effCov_mul_inv_pilotNormCov_mul_entry hΦ hinj hτ j b a)
    exact Complex.continuous_re.continuousAt.tendsto.comp htr
  have hnum :
      Tendsto (fun varrhoUE ↦ ‖(Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹ * Φ k).trace‖ ^ 2)
        atTop (𝓝 ((Φ k).trace.re ^ 2)) := by
    have htr_k :
        Tendsto (fun varrhoUE ↦ (Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹ * Φ k).trace)
          atTop (𝓝 ((Φ k).trace)) := by
      simp_rw [Matrix.trace, Matrix.diag_apply]
      refine tendsto_finsetSum Finset.univ fun a _ ↦ ?_
      exact tendsto_effCov_mul_inv_pilotNormCov_mul_entry hΦ hinj hτ k a a
    have hnorm_lim : ‖(Φ k).trace‖ ^ 2 = (Φ k).trace.re ^ 2 := by
      have hre := Matrix.PosSemidef.one.ofReal_re_trace_mul (hΦ k)
      have hnn := Matrix.PosSemidef.one.re_trace_mul_nonneg (hΦ k)
      rw [Matrix.one_mul, RCLike.re_to_complex] at hre hnn
      nth_rw 1 [← hre]
      simp [Real.norm_of_nonneg hnn]
    rw [← hnorm_lim]
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp htr_k
  have hcross_zero : ∀ varrhoUE : ℝ,
      (∑ j ∈ Finset.univ.erase k,
        if pilotOf j = pilotOf k then
          ‖(Φ k * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace‖ ^ 2
        else 0) = 0 := by
    intro varrhoUE
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [hinj.ne (Finset.mem_erase.mp hj).1]
  have hden_tendsto :
      Tendsto (fun varrhoUE ↦
        (∑ j : Fin K, (Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace.re) +
          (∑ j ∈ Finset.univ.erase k,
            if pilotOf j = pilotOf k then
              ‖(Φ k * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace‖ ^ 2
            else 0) +
          (1 / varrhoBS) * vkNormSq * (∑ j : Fin K, (Φ j).trace.re))
        atTop
        (𝓝 ((∑ j : Fin K, (Φ k * Φ j).trace.re) +
          (1 / varrhoBS) * vkNormSq * ∑ j : Fin K, (Φ j).trace.re)) := by
    simp_rw [hcross_zero, add_zero]
    exact (tendsto_finsetSum Finset.univ fun j _ ↦ htr_re j).add tendsto_const_nhds
  simp_rw [imperfectCSITSINR_def]
  rw [perfectCSITSINR_def]
  exact hnum.div hden_tendsto hden.ne'

/-- Ergodic achievable sum-rate lower bound `RBar^{lb} = ∑_{k=1}^K log_2(1 + γ_k)`
(`eq:R_bar_lb`). -/
noncomputable def ergodicSumRateLB {K : ℕ} (γ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + γ k)

/-- Definitional unfolding of `ergodicSumRateLB`. -/
theorem ergodicSumRateLB_def {K : ℕ} (γ : Fin K → ℝ) :
    ergodicSumRateLB γ = ∑ k : Fin K, Real.logb 2 (1 + γ k) := by
  rfl

/-- Nonnegativity of `ergodicSumRateLB` for nonnegative SINR values. -/
theorem ergodicSumRateLB_nonneg {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    0 ≤ ergodicSumRateLB γ := by
  rw [ergodicSumRateLB_def]
  exact Finset.sum_nonneg fun k _ ↦ Real.logb_nonneg (by norm_num) (by linarith [hγ k])

/-- Ergodic achievable sum-rate lower bound under imperfect CSIT (`eq:R_bar_lb` with
`eq:sinr_ce`). -/
noncomputable def ergodicSumRateLBImperfectCSIT {M K P : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P) (τ : ℕ)
    (varrhoUE varrhoBS : ℝ) (vkNormSq : Fin K → ℝ) : ℝ :=
  ergodicSumRateLB (fun k ↦ imperfectCSITSINR Φ pilotOf τ varrhoUE varrhoBS (vkNormSq k) k)

/-- Definitional unfolding of `ergodicSumRateLBImperfectCSIT`. -/
theorem ergodicSumRateLBImperfectCSIT_def {M K P : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P) (τ : ℕ)
    (varrhoUE varrhoBS : ℝ) (vkNormSq : Fin K → ℝ) :
    ergodicSumRateLBImperfectCSIT Φ pilotOf τ varrhoUE varrhoBS vkNormSq =
      ergodicSumRateLB
        (fun k ↦ imperfectCSITSINR Φ pilotOf τ varrhoUE varrhoBS (vkNormSq k) k) := by
  rfl

/-- Definitional unfolding of `ergodicSumRateLBImperfectCSIT`. -/
theorem ergodicSumRateLB_imperfectCSIT_def {M K P : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P) (τ : ℕ)
    (varrhoUE varrhoBS : ℝ) (vkNormSq : Fin K → ℝ) :
    ergodicSumRateLBImperfectCSIT Φ pilotOf τ varrhoUE varrhoBS vkNormSq =
      ergodicSumRateLB
        (fun k ↦ imperfectCSITSINR Φ pilotOf τ varrhoUE varrhoBS (vkNormSq k) k) := by
  rfl

/-- Ergodic achievable sum-rate lower bound under perfect CSIT (`eq:R_bar_lb` with
`eq:sinr_perfcsit`). -/
noncomputable def ergodicSumRateLBPerfectCSIT {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (varrhoBS : ℝ) (vkNormSq : Fin K → ℝ) : ℝ :=
  ergodicSumRateLB (fun k ↦ perfectCSITSINR Φ varrhoBS (vkNormSq k) k)

/-- Definitional unfolding of `ergodicSumRateLBPerfectCSIT`. -/
theorem ergodicSumRateLBPerfectCSIT_def {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (varrhoBS : ℝ) (vkNormSq : Fin K → ℝ) :
    ergodicSumRateLBPerfectCSIT Φ varrhoBS vkNormSq =
      ergodicSumRateLB (fun k ↦ perfectCSITSINR Φ varrhoBS (vkNormSq k) k) := by
  rfl

/-- Definitional unfolding of `ergodicSumRateLBPerfectCSIT`. -/
theorem ergodicSumRateLB_perfectCSIT_def {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (varrhoBS : ℝ) (vkNormSq : Fin K → ℝ) :
    ergodicSumRateLBPerfectCSIT Φ varrhoBS vkNormSq =
      ergodicSumRateLB (fun k ↦ perfectCSITSINR Φ varrhoBS (vkNormSq k) k) := by
  rfl

/-- Under orthogonal pilots, the imperfect-CSIT ergodic sum-rate lower bound converges to the
perfect-CSIT lower bound as `ϱ_UE → ∞`. -/
theorem tendsto_ergodicSumRateLB_imperfectCSIT_atTop {M K P : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef)
    {pilotOf : Fin K → Fin P} (hinj : Function.Injective pilotOf)
    {τ : ℕ} (hτ : 0 < τ) {varrhoBS : ℝ} (hvarBS : 0 < varrhoBS)
    {vkNormSq : Fin K → ℝ} (hvk : ∀ k, 0 ≤ vkNormSq k)
    (hden : ∀ k : Fin K,
      0 < (∑ j : Fin K, (Φ k * Φ j).trace.re) +
        (1 / varrhoBS) * vkNormSq k * ∑ j : Fin K, (Φ j).trace.re) :
    Tendsto
      (fun varrhoUE ↦ ergodicSumRateLBImperfectCSIT Φ pilotOf τ varrhoUE varrhoBS vkNormSq)
      atTop (𝓝 (ergodicSumRateLBPerfectCSIT Φ varrhoBS vkNormSq)) := by
  simp only [ergodicSumRateLB_imperfectCSIT_def, ergodicSumRateLB_perfectCSIT_def,
    ergodicSumRateLB_def]
  refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  have hsinr := tendsto_imperfectCSITSINR_atTop hΦ hinj hτ k (hden k)
  have hnonneg : 0 ≤ perfectCSITSINR Φ varrhoBS (vkNormSq k) k :=
    perfectCSITSINR_nonneg hΦ hvarBS.le (hvk k) k
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 (1 + x))
      (perfectCSITSINR Φ varrhoBS (vkNormSq k) k) := by
    simp only [Real.logb]
    refine ContinuousAt.div ?_ continuousAt_const (Real.log_pos (by norm_num)).ne'
    exact (Real.continuousAt_log (by linarith)).comp (continuousAt_const.add continuousAt_id)
  exact hcont.tendsto.comp hsinr

end PerfectCSITLimitAndErgodicRateLB

end Papers.arxiv_2106_07952
