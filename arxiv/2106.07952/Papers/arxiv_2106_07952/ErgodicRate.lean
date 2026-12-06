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

public import PaperLib.Analysis.Matrix.GeneralizedRayleigh
public import Papers.arxiv_2106_07952.Downlink
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Appendix A Gaussian Moment Derivations for Covariance-Shaped MRT SINR

Formalizes Appendix A of Mursia, Atzeni, Cottatellucci, and Gesbert
(`arXiv:2106.07952v2`), deriving exact closed-form expectations and second moments on the joint
Gaussian channel and pilot-noise probability space:

1. **Joint Gaussian channel and pilot-noise space** (`effChannelLaw`, `pilotNoiseLaw`,
   `jointChannelNoiseMeasure`): independent zero-mean proper complex Gaussian effective channels
   `gBar_k^H ~ CN(0, PhiBar_k)` and i.i.d. `CN(0, sigma_BS^2)` uplink pilot receiver noise `Z`.
2. **Closed-form Appendix A moment derivations** (`integral_frobNormSq_effChannel`,
   `integral_effChannel_inner_mmseEst`, `variance_effChannel_inner_mmseEst`,
   `integral_normSq_effChannel_inner_mmseEst`): exact Bochner-integral proofs of
   `E[||HBar||_F^2]`, `E[gBar_k gBarHat_k^H]`, `Var[gBar_k gBarHat_k^H]`, and
   `E[|gBar_k gBarHat_j^H|^2]` using proper-complex Wick fourth moments
   (`integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent`).

## Main declarations

- `Papers.arxiv_2106_07952.effChannelLaw`, `Papers.arxiv_2106_07952.pilotNoiseLaw`,
  `Papers.arxiv_2106_07952.jointChannelNoiseMeasure`.
- `Papers.arxiv_2106_07952.integral_frobNormSq_effChannel`,
  `Papers.arxiv_2106_07952.effChannelInnerEst`,
  `Papers.arxiv_2106_07952.integral_effChannel_inner_mmseEst`,
  `Papers.arxiv_2106_07952.variance_effChannel_inner_mmseEst`,
  `Papers.arxiv_2106_07952.integral_normSq_effChannel_inner_mmseEst`.

## Source correspondence

`arXiv:2106.07952v2`, Appendix A (Eqs. (41)–(54)): `jointChannelNoiseMeasure`,
`integral_frobNormSq_effChannel`, `integral_effChannel_inner_mmseEst`,
`variance_effChannel_inner_mmseEst`, `integral_normSq_effChannel_inner_mmseEst`.

## Formalization notes

- In `arXiv:2106.07952v2` (Eq. (16) and Appendix A Eqs. (52)–(54)), the pilot-contamination
  cross-term for `j ∈ S_p \ {k}` is written as `tr(PhiBar_k Q_j^{-1} PhiBar_j)^2`; for general
  non-commuting PSD matrices with `≥ 3` UEs sharing a pilot, the exact Wick evaluation is
  `‖tr(PhiBar_k Q_j^{-1} PhiBar_j)‖^2`, reducing to `tr(...)^2` for two-UE pilot groups
  (see `ClosedFormSINR.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix Topology

namespace Papers.arxiv_2106_07952

open scoped Papers.arxiv_2106_07952

section AppendixAMoments

/-- Product law of independent effective channel conjugate vectors
`gBar_k^H ~ CN(0, PhiBar_k)` for `k = 1, ..., K`. -/
noncomputable def effChannelLaw {M K : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    Measure (Fin K → Fin M → ℂ) :=
  Measure.pi fun k ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k)

theorem effChannelLaw_def {M K : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    effChannelLaw Φ =
      Measure.pi fun k ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) := by
  rfl

scoped instance isProbabilityMeasure_effChannelLaw {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) : IsProbabilityMeasure (effChannelLaw Φ) := by
  rw [effChannelLaw_def]; infer_instance

/-- Law of BS uplink pilot noise `Z ∈ ℂ^{M × τ}` with i.i.d. `CN(0, σ_BS^2)` entries. -/
noncomputable def pilotNoiseLaw (M τ : ℕ) (σBS : ℝ) : Measure (Fin M × Fin τ → ℂ) :=
  properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ)
    (((σBS ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin τ) (Fin M × Fin τ) ℂ))

theorem pilotNoiseLaw_def (M τ : ℕ) (σBS : ℝ) :
    pilotNoiseLaw M τ σBS = properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ)
      (((σBS ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin τ) (Fin M × Fin τ) ℂ)) := by
  rfl

scoped instance isProbabilityMeasure_pilotNoiseLaw (M τ : ℕ) (σBS : ℝ) :
    IsProbabilityMeasure (pilotNoiseLaw M τ σBS) := by
  rw [pilotNoiseLaw_def]; infer_instance

/-- Joint probability measure of independent effective channels `{gBar_k}_{k=1}^K` and BS uplink
pilot noise `Z`. -/
noncomputable def jointChannelNoiseMeasure {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (τ : ℕ) (σBS : ℝ) :
    Measure ((Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ)) :=
  (effChannelLaw Φ).prod (pilotNoiseLaw M τ σBS)

theorem jointChannelNoiseMeasure_def {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (τ : ℕ) (σBS : ℝ) :
    jointChannelNoiseMeasure Φ τ σBS = (effChannelLaw Φ).prod (pilotNoiseLaw M τ σBS) := by
  rfl

scoped instance isProbabilityMeasure_jointChannelNoiseMeasure {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (τ : ℕ) (σBS : ℝ) :
    IsProbabilityMeasure (jointChannelNoiseMeasure Φ τ σBS) := by
  rw [jointChannelNoiseMeasure_def]; infer_instance

private lemma memLp_effChannelLaw_coord {M K : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (k : Fin K) (m : Fin M) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun gH : Fin K → Fin M → ℂ ↦ gH k m) p (effChannelLaw Φ) := by
  rw [effChannelLaw_def]
  have hmp := measurePreserving_eval
    (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k
  exact (memLp_apply_properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) m p hp
    ).comp_measurePreserving hmp

private lemma integral_effChannelLaw_coord_eq_zero {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) (m : Fin M) :
    ∫ gH, gH k m ∂effChannelLaw Φ = 0 := by
  rw [effChannelLaw_def]
  have hmp := measurePreserving_eval
    (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k
  have hid : ∫ gH, gH k m ∂Measure.pi
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) =
      ∫ z : Fin M → ℂ, z m ∂properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
      (measurable_pi_apply m).aestronglyMeasurable]
  rw [hid]
  let L : (Fin M → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℂ) m
  change ∫ z, L z ∂_ = 0
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_properComplexGaussianMeasure]
  rfl

private lemma integral_effChannelLaw_mul_conj {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    (k₁ k₂ : Fin K) (m₁ m₂ : Fin M) :
    ∫ gH, gH k₁ m₁ * star (gH k₂ m₂) ∂effChannelLaw Φ =
      if k₁ = k₂ then Φ k₁ m₁ m₂ else 0 := by
  by_cases hkk : k₁ = k₂
  · subst hkk
    rw [effChannelLaw_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hmp := measurePreserving_eval
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k₁
    have hid : ∫ gH, gH k₁ m₁ * star (gH k₁ m₂) ∂Measure.pi
        (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) =
        ∫ z : Fin M → ℂ, z m₁ * star (z m₂)
          ∂properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k₁) := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply k₁).aemeasurable
        ((measurable_pi_apply m₁).mul
          (continuous_star.measurable.comp (measurable_pi_apply m₂))).aestronglyMeasurable]
    rw [hid]
    simpa only [Pi.zero_apply, sub_zero] using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) (hΦ k₁) m₁ m₂
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkk]
    have hind : IndepFun (fun gH : Fin K → Fin M → ℂ ↦ gH k₁ m₁)
        (fun gH : Fin K → Fin M → ℂ ↦ star (gH k₂ m₂)) (effChannelLaw Φ) := by
      have hpi := iIndepFun_pi
        (μ := fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i))
        (fun i ↦ aemeasurable_id)
      exact (hpi.indepFun hkk).comp (measurable_pi_apply m₁)
        (continuous_star.measurable.comp (measurable_pi_apply m₂))
    rw [hind.integral_fun_mul_eq_mul_integral
      ((memLp_effChannelLaw_coord Φ k₁ m₁ 2 (by simp)).integrable one_le_two).aestronglyMeasurable
      ((memLp_effChannelLaw_coord Φ k₂ m₂ 2 (by simp)).star.integrable
        one_le_two).aestronglyMeasurable]
    rw [integral_effChannelLaw_coord_eq_zero Φ k₁ m₁, zero_mul]

private lemma integral_effChannelLaw_fourth_same {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    (k : Fin K) (a b c d : Fin M) :
    ∫ gH, star (gH k a) * gH k b * gH k c * star (gH k d) ∂effChannelLaw Φ =
      Φ k b a * Φ k c d + Φ k b d * Φ k c a := by
  rw [effChannelLaw_def]
  have hmp := measurePreserving_eval
    (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) k
  have hm : Measurable (fun z : Fin M → ℂ ↦ z b * star (z a) * z c * star (z d)) :=
    (((measurable_pi_apply b).mul (continuous_star.measurable.comp (measurable_pi_apply a))).mul
      (measurable_pi_apply c)).mul (continuous_star.measurable.comp (measurable_pi_apply d))
  have hid : ∫ gH, star (gH k a) * gH k b * gH k c * star (gH k d) ∂Measure.pi
      (fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)) =
      ∫ z : Fin M → ℂ, z b * star (z a) * z c * star (z d)
        ∂properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ k) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun gH ↦ ?_)
    dsimp only [Function.eval]
    ring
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

private lemma integral_effChannelLaw_fourth_ne {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    {k l : Fin K} (hkl : k ≠ l) (a b c d : Fin M) :
    ∫ gH, star (gH k a) * gH l b * star (gH l c) * gH k d ∂effChannelLaw Φ =
      Φ k d a * Φ l b c := by
  have hind : IndepFun (fun gH : Fin K → Fin M → ℂ ↦ gH k d * star (gH k a))
      (fun gH : Fin K → Fin M → ℂ ↦ gH l b * star (gH l c)) (effChannelLaw Φ) := by
    have hpi := iIndepFun_pi
      (μ := fun i : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i))
      (fun i ↦ aemeasurable_id)
    exact (hpi.indepFun hkl).comp
      ((measurable_pi_apply d).mul (continuous_star.measurable.comp (measurable_pi_apply a)))
      ((measurable_pi_apply b).mul (continuous_star.measurable.comp (measurable_pi_apply c)))
  have h1 : Integrable (fun gH : Fin K → Fin M → ℂ ↦ gH k d * star (gH k a)) (effChannelLaw Φ) :=
    (memLp_effChannelLaw_coord Φ k d 2 (by simp)).integrable_mul
      (memLp_effChannelLaw_coord Φ k a 2 (by simp)).star
  have h2 : Integrable (fun gH : Fin K → Fin M → ℂ ↦ gH l b * star (gH l c)) (effChannelLaw Φ) :=
    (memLp_effChannelLaw_coord Φ l b 2 (by simp)).integrable_mul
      (memLp_effChannelLaw_coord Φ l c 2 (by simp)).star
  have hrew : (fun gH : Fin K → Fin M → ℂ ↦ star (gH k a) * gH l b * star (gH l c) * gH k d) =
      fun gH ↦ (gH k d * star (gH k a)) * (gH l b * star (gH l c)) := by
    ext gH; ring
  rw [hrew, hind.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable,
    integral_effChannelLaw_mul_conj hΦ k k d a, integral_effChannelLaw_mul_conj hΦ l l b c]
  simp

private lemma integral_pilotNoiseLaw_mul_conj (M τ : ℕ) (σBS : ℝ) (a b : Fin M × Fin τ) :
    ∫ z, z a * star (z b) ∂pilotNoiseLaw M τ σBS =
      if a = b then ((σBS ^ 2 : ℝ) : ℂ) else 0 := by
  rw [pilotNoiseLaw_def]
  have hC : (((σBS ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin τ) (Fin M × Fin τ) ℂ)).PosSemidef := by
    rw [Complex.coe_smul]
    exact Matrix.PosSemidef.one.smul (sq_nonneg σBS)
  simpa [Matrix.smul_apply, Matrix.one_apply] using
    integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ) hC a b

private lemma integral_pilotNoiseLaw_corr_mul_conj (M τ : ℕ) (σBS : ℝ) (p : Fin τ → ℂ)
    (hp : (∑ t : Fin τ, p t * star (p t)) = (τ : ℂ)) (m n : Fin M) :
    ∫ z, (∑ t : Fin τ, z (m, t) * star (p t)) *
        star (∑ s : Fin τ, z (n, s) * star (p s)) ∂pilotNoiseLaw M τ σBS =
      if m = n then (((τ : ℝ) * σBS ^ 2 : ℝ) : ℂ) else 0 := by
  have hint : ∀ (t s : Fin τ), Integrable
      (fun z : Fin M × Fin τ → ℂ ↦ (star (p t) * p s) * (z (m, t) * star (z (n, s))))
      (pilotNoiseLaw M τ σBS) := fun t s ↦ by
    have hzm := memLp_apply_properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ)
      (((σBS ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin τ) (Fin M × Fin τ) ℂ)) (m, t) 2 (by simp)
    have hzn := memLp_apply_properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ)
      (((σBS ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin τ) (Fin M × Fin τ) ℂ)) (n, s) 2 (by simp)
    rw [pilotNoiseLaw_def]
    exact (hzm.integrable_mul hzn.star).const_mul _
  have hexp : ∀ z : Fin M × Fin τ → ℂ,
      (∑ t : Fin τ, z (m, t) * star (p t)) * star (∑ s : Fin τ, z (n, s) * star (p s)) =
        ∑ t : Fin τ, ∑ s : Fin τ, (star (p t) * p s) * (z (m, t) * star (z (n, s))) := by
    intro z
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_mul, star_star]; ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun t _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦ hint t s]
  have hdiag : ∀ t : Fin τ,
      (∫ z, ∑ s : Fin τ, (star (p t) * p s) * (z (m, t) * star (z (n, s)))
        ∂pilotNoiseLaw M τ σBS) =
      (star (p t) * p t) * (if m = n then ((σBS ^ 2 : ℝ) : ℂ) else 0) := by
    intro t
    rw [integral_finsetSum Finset.univ fun s _ ↦ hint t s, Finset.sum_eq_single t]
    · rw [integral_const_mul, integral_pilotNoiseLaw_mul_conj]
      by_cases hmn : m = n <;> simp [hmn]
    · intro s _ hst
      rw [integral_const_mul, integral_pilotNoiseLaw_mul_conj,
        ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext_iff.mp h).2.symm hst, mul_zero]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  simp_rw [hdiag, ← Finset.sum_mul]
  have hp' : (∑ t : Fin τ, star (p t) * p t) = (τ : ℂ) := by
    simpa only [mul_comm] using hp
  rw [hp']
  by_cases hmn : m = n
  · simp [hmn]
  · simp [hmn]

/-- Expected squared Frobenius norm `𝔼[‖HBar‖_F^2] = ∑_{k=1}^K Re(tr(PhiBar_k))`
(Appendix A, first equation). -/
theorem integral_frobNormSq_effChannel {M K : ℕ} {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hΦ : ∀ k, (Φ k).PosSemidef) :
    (∫ gH, (∑ k : Fin K, ∑ m : Fin M, ‖star (gH k m)‖ ^ 2) ∂effChannelLaw Φ) =
      ∑ k : Fin K, (Φ k).trace.re := by
  have hint : ∀ k : Fin K, ∀ m : Fin M,
      Integrable (fun gH : Fin K → Fin M → ℂ ↦ ‖star (gH k m)‖ ^ 2) (effChannelLaw Φ) :=
    fun k m ↦ by simpa using (memLp_effChannelLaw_coord Φ k m 2 (by simp)).norm.integrable_sq
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦ hint k m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint k m, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hint_mc : Integrable (fun gH : Fin K → Fin M → ℂ ↦ gH k m * star (gH k m))
      (effChannelLaw Φ) :=
    (memLp_effChannelLaw_coord Φ k m 2 (by simp)).integrable_mul
      (memLp_effChannelLaw_coord Φ k m 2 (by simp)).star
  have hre := (Complex.reCLM.integral_comp_comm hint_mc).symm
  simp only [Complex.reCLM_apply] at hre
  have hpt : ∀ gH : Fin K → Fin M → ℂ, (gH k m * star (gH k m)).re = ‖star (gH k m)‖ ^ 2 :=
    fun gH ↦ by
      rw [norm_star, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
  simp_rw [hpt] at hre
  rw [← hre, integral_effChannelLaw_mul_conj hΦ k k m m, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rfl

/-- Helper mapping a sample `(gH, z)` to `gBar_k * gBarHat_j^H`. -/
noncomputable def effChannelInnerEst {M K P : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (ρUE varrhoUE : ℝ) (pVec : Fin P → Fin τ → ℂ)
    (k j : Fin K) (p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ)) : ℂ :=
  let gBar : Fin K → Fin M → ℂ := fun i m ↦ star (p.1 i m)
  let Z : Matrix (Fin M) (Fin τ) ℂ := Matrix.of fun m t ↦ p.2 (m, t)
  let YBar := uplinkPilotSignalEff gBar pVec pilotOf ρUE Z
  let gHatH := mmseEstEff Φ pilotOf τ ρUE varrhoUE YBar pVec j
  ∑ m : Fin M, gBar k m * gHatH m

/-- Definitional unfolding of `effChannelInnerEst`. -/
theorem effChannelInnerEst_def {M K P : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (ρUE varrhoUE : ℝ) (pVec : Fin P → Fin τ → ℂ)
    (k j : Fin K) (p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ)) :
    effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p =
      let gBar : Fin K → Fin M → ℂ := fun i m ↦ star (p.1 i m)
      let Z : Matrix (Fin M) (Fin τ) ℂ := Matrix.of fun m t ↦ p.2 (m, t)
      let YBar := uplinkPilotSignalEff gBar pVec pilotOf ρUE Z
      let gHatH := mmseEstEff Φ pilotOf τ ρUE varrhoUE YBar pVec j
      ∑ m : Fin M, gBar k m * gHatH m := by
  rfl

private lemma effChannelInnerEst_eq_sum {M K P : ℕ} (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (ρUE varrhoUE : ℝ) (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (hτ : 0 < τ) {ρUE_pos : 0 < ρUE} (k j : Fin K)
    (p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ)) :
    effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p =
      (∑ l : Fin K, if pilotOf l = pilotOf j then
        ∑ m : Fin M, ∑ n : Fin M,
          (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹) m n * (star (p.1 k m) * p.1 l n)
        else 0) +
      ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) * ∑ m : Fin M, ∑ n : Fin M,
        (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹) m n *
          (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf j) t)) := by
  dsimp only [effChannelInnerEst]
  rw [mmseEstEff_eq_filter_mulVec Φ _ pVec hpilot pilotOf hτ ρUE_pos varrhoUE]
  simp only [star_star, Matrix.of_apply, Matrix.mulVec, dotProduct]
  let W : Fin M → Fin M → ℂ := fun m n ↦ (Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹) m n
  have hexp : ∀ m : Fin M,
      star (p.1 k m) * ∑ n : Fin M, W m n *
        ((∑ l : Fin K, if pilotOf l = pilotOf j then p.1 l n else 0) +
          ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) *
            ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf j) t)) =
      (∑ n : Fin M, ∑ l : Fin K,
        if pilotOf l = pilotOf j then W m n * (star (p.1 k m) * p.1 l n) else 0) +
      ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) *
        ∑ n : Fin M, W m n *
          (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf j) t)) := by
    intro m
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hlj : pilotOf l = pilotOf j
      · simp only [hlj, ↓reduceIte]; ring
      · simp [hlj]
    · refine Finset.sum_congr rfl fun n _ ↦ by ring
  change (∑ m : Fin M, star (p.1 k m) * ∑ n : Fin M, W m n *
      ((∑ l : Fin K, if pilotOf l = pilotOf j then p.1 l n else 0) +
        ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) *
          ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf j) t))) = _
  simp_rw [hexp, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun n l ↦ if pilotOf l = pilotOf j then W _ n * (star (p.1 k _) * p.1 l n) else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlj : pilotOf l = pilotOf j
    · simp [hlj, W]
    · simp [hlj]
  · rw [← Finset.mul_sum]

private lemma integrable_joint_g_mul_g {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (τ : ℕ) (σBS : ℝ)
    (k l : Fin K) (m n : Fin M) :
    Integrable (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ star (p.1 k m) * p.1 l n)
      (jointChannelNoiseMeasure Φ τ σBS) := by
  rw [jointChannelNoiseMeasure_def]
  exact (((memLp_effChannelLaw_coord Φ k m 2 (by simp)).star.integrable_mul
    (memLp_effChannelLaw_coord Φ l n 2 (by simp))).comp_fst _)

private lemma integrable_joint_g_mul_z {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (τ : ℕ) (σBS : ℝ)
    (k : Fin K) (m n : Fin M) (t : Fin τ) :
    Integrable (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ star (p.1 k m) * p.2 (n, t))
      (jointChannelNoiseMeasure Φ τ σBS) := by
  rw [jointChannelNoiseMeasure_def]
  have hf : Integrable (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m)) (effChannelLaw Φ) :=
    ((memLp_effChannelLaw_coord Φ k m 2 (by simp)).star.integrable one_le_two)
  have hg : Integrable (fun z : Fin M × Fin τ → ℂ ↦ z (n, t)) (pilotNoiseLaw M τ σBS) := by
    rw [pilotNoiseLaw_def]
    exact (memLp_apply_properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ)
      (((σBS ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin τ) (Fin M × Fin τ) ℂ)) (n, t) 2
      (by simp)).integrable one_le_two
  exact hf.mul_prod hg

private lemma integral_joint_W_g_mul_g {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    (τ : ℕ) (σBS : ℝ) (W : Matrix (Fin M) (Fin M) ℂ) (k l : Fin K) :
    (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        ∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l n)
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      if l = k then (W * Φ k).trace else 0 := by
  let Wf : Fin M → Fin M → ℂ := fun m n ↦ W m n
  change (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
      ∑ m : Fin M, ∑ n : Fin M, Wf m n * (star (p.1 k m) * p.1 l n)
      ∂jointChannelNoiseMeasure Φ τ σBS) = _
  rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
    (integrable_joint_g_mul_g Φ τ σBS k l m n).const_mul _]
  have hrow : ∀ m : Fin M,
      (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
          ∑ n : Fin M, Wf m n * (star (p.1 k m) * p.1 l n) ∂jointChannelNoiseMeasure Φ τ σBS) =
        ∑ n : Fin M, Wf m n * (if l = k then Φ k n m else 0) := fun m ↦ by
    rw [integral_finsetSum Finset.univ fun n _ ↦
      (integrable_joint_g_mul_g Φ τ σBS k l m n).const_mul _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, jointChannelNoiseMeasure_def]
    have hprod_int : (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ), star (p.1 k m) * p.1 l n
        ∂(effChannelLaw Φ).prod (pilotNoiseLaw M τ σBS)) =
        ∫ gH : Fin K → Fin M → ℂ, star (gH k m) * gH l n ∂effChannelLaw Φ := by
      have hm := integral_prod_mul (μ := effChannelLaw Φ) (ν := pilotNoiseLaw M τ σBS)
        (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH l n) (fun _ : Fin M × Fin τ → ℂ ↦ (1 : ℂ))
      simpa [integral_const, probReal_univ] using hm
    rw [hprod_int]
    have hprod : (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH l n) =
        fun gH ↦ gH l n * star (gH k m) := by ext gH; ring
    rw [hprod, integral_effChannelLaw_mul_conj hΦ l k n m]
    by_cases hlk : l = k <;> simp [hlk]
  simp_rw [hrow]
  by_cases hlk : l = k
  · subst hlk; simp [Wf, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  · simp [hlk]

/-- **Appendix A (`eq:der1`)**: `𝔼[gBar_k gBarHat_k^H] = tr(PhiBar_k Q_k^{-1} PhiBar_k)`. -/
theorem integral_effChannel_inner_mmseEst {M K P : ℕ} {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hΦ : ∀ k, (Φ k).PosSemidef) (pilotOf : Fin K → Fin P) {τ : ℕ} (hτ : 0 < τ)
    {ρUE : ℝ} (hρ : 0 < ρUE) (varrhoUE σBS : ℝ) (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (k : Fin K) :
    (∫ p, effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k k p
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      (Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹ * Φ k).trace := by
  let W : Matrix (Fin M) (Fin M) ℂ := Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹
  let c : ℂ := ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ)
  simp_rw [effChannelInnerEst_eq_sum Φ pilotOf τ ρUE varrhoUE pVec hpilot hτ (ρUE_pos := hρ) k k]
  have hint_g : ∀ l : Fin K,
      Integrable (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        if pilotOf l = pilotOf k then
          ∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l n) else 0)
        (jointChannelNoiseMeasure Φ τ σBS) := fun l ↦ by
    by_cases hlk : pilotOf l = pilotOf k
    · simp only [hlk, ↓reduceIte]
      exact integrable_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun n _ ↦
          (integrable_joint_g_mul_g Φ τ σBS k l m n).const_mul _
    · simp [hlk]
  have hint_mn : ∀ m n : Fin M,
      Integrable (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        W m n * (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf k) t)))
        (jointChannelNoiseMeasure Φ τ σBS) := fun m n ↦ by
    have hrew : (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        W m n * (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf k) t))) =
        fun p ↦ ∑ t : Fin τ,
          (W m n * star (pVec (pilotOf k) t)) * (star (p.1 k m) * p.2 (n, t)) := by
      ext p; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hrew]; exact integrable_finsetSum Finset.univ fun t _ ↦
      (integrable_joint_g_mul_z Φ τ σBS k m n t).const_mul _
  have hint1 : Integrable (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
      ∑ l : Fin K, if pilotOf l = pilotOf k then
        ∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l n) else 0)
      (jointChannelNoiseMeasure Φ τ σBS) :=
    integrable_finsetSum Finset.univ fun l _ ↦ hint_g l
  have hint2 : Integrable (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
      c * ∑ m : Fin M, ∑ n : Fin M, W m n *
        (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf k) t)))
      (jointChannelNoiseMeasure Φ τ σBS) :=
    (integrable_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_mn m n).const_mul _
  rw [integral_add hint1 hint2]
  have hnoise_zero : (∫ p, c * ∑ m : Fin M, ∑ n : Fin M, W m n *
      (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf k) t))
      ∂jointChannelNoiseMeasure Φ τ σBS) = 0 := by
    rw [integral_const_mul]
    have hsum_zero : (∫ p, ∑ m : Fin M, ∑ n : Fin M, W m n *
        (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf k) t))
        ∂jointChannelNoiseMeasure Φ τ σBS) = 0 := by
      have hterm : ∀ m n : Fin M, (∫ p, W m n *
          (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf k) t))
          ∂jointChannelNoiseMeasure Φ τ σBS) = 0 := fun m n ↦ by
        rw [integral_const_mul, jointChannelNoiseMeasure_def, integral_prod_mul
          (f := fun gH : Fin K → Fin M → ℂ ↦ star (gH k m))
          (g := fun z : Fin M × Fin τ → ℂ ↦ ∑ t : Fin τ, z (n, t) * star (pVec (pilotOf k) t))]
        have hg0 : ∫ gH, star (gH k m) ∂effChannelLaw Φ = 0 := by
          rw [RCLike.star_def, integral_conj, integral_effChannelLaw_coord_eq_zero, map_zero]
        rw [hg0, zero_mul, mul_zero]
      rw [integral_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun n _ ↦ hint_mn m n]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun n _ ↦ hint_mn m n]
      exact Finset.sum_eq_zero fun n _ ↦ hterm m n
    rw [hsum_zero, mul_zero]
  rw [hnoise_zero, add_zero]
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_g l, Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    rw [integral_joint_W_g_mul_g hΦ τ σBS W k k]
    simp [W]
  · intro l _ hlk
    by_cases hp : pilotOf l = pilotOf k
    · simp only [hp, ↓reduceIte]
      rw [integral_joint_W_g_mul_g hΦ τ σBS W k l]
      simp [hlk]
    · simp [hp]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma memLp_pilotNoiseLaw_coord (M τ : ℕ) (σBS : ℝ) (a : Fin M × Fin τ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : Fin M × Fin τ → ℂ ↦ z a) p (pilotNoiseLaw M τ σBS) := by
  rw [pilotNoiseLaw_def]
  exact memLp_apply_properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ)
    (((σBS ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin τ) (Fin M × Fin τ) ℂ)) a p hp

private lemma memLp_joint_g_mul_g {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (τ : ℕ) (σBS : ℝ)
    (k l : Fin K) (m n : Fin M) :
    MemLp (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ star (p.1 k m) * p.1 l n)
      2 (jointChannelNoiseMeasure Φ τ σBS) := by
  rw [jointChannelNoiseMeasure_def]
  let _ : ENNReal.HolderTriple 4 4 2 :=
    ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  exact (((memLp_effChannelLaw_coord Φ k m 4 (by simp)).star.mul
    (memLp_effChannelLaw_coord Φ l n 4 (by simp))).comp_measurePreserving
      measurePreserving_fst)

private lemma memLp_joint_g_mul_z {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (τ : ℕ) (σBS : ℝ)
    (k : Fin K) (m n : Fin M) (t : Fin τ) :
    MemLp (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ star (p.1 k m) * p.2 (n, t))
      2 (jointChannelNoiseMeasure Φ τ σBS) := by
  rw [jointChannelNoiseMeasure_def]
  let _ : ENNReal.HolderTriple 4 4 2 :=
    ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  have h1 : MemLp (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ star (p.1 k m)) 4
      ((effChannelLaw Φ).prod (pilotNoiseLaw M τ σBS)) :=
    (memLp_effChannelLaw_coord Φ k m 4 (by simp)).star.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦ p.2 (n, t)) 4
      ((effChannelLaw Φ).prod (pilotNoiseLaw M τ σBS)) :=
    (memLp_pilotNoiseLaw_coord M τ σBS (n, t) 4 (by simp)).comp_measurePreserving
      measurePreserving_snd
  exact h1.mul h2

private lemma memLp_effChannelInnerEst {M K P : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P) {τ : ℕ} (hτ : 0 < τ)
    {ρUE : ℝ} (hρ : 0 < ρUE) (varrhoUE σBS : ℝ) (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (k j : Fin K) :
    MemLp (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j) 2
      (jointChannelNoiseMeasure Φ τ σBS) := by
  let W : Matrix (Fin M) (Fin M) ℂ := Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹
  let c : ℂ := ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ)
  have hrew : effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j = fun p ↦
      (∑ l : Fin K, if pilotOf l = pilotOf j then
        ∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l n) else 0) +
      c * ∑ m : Fin M, ∑ n : Fin M, ∑ t : Fin τ,
        (W m n * star (pVec (pilotOf j) t)) * (star (p.1 k m) * p.2 (n, t)) := by
    ext p
    rw [effChannelInnerEst_eq_sum Φ pilotOf τ ρUE varrhoUE pVec hpilot hτ (ρUE_pos := hρ) k j p]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hrew]
  refine MemLp.add (memLp_finsetSum Finset.univ fun l _ ↦ ?_)
    ((memLp_finsetSum Finset.univ fun m _ ↦ memLp_finsetSum Finset.univ fun n _ ↦
      memLp_finsetSum Finset.univ fun t _ ↦
        (memLp_joint_g_mul_z Φ τ σBS k m n t).const_mul _).const_mul _)
  by_cases hlj : pilotOf l = pilotOf j
  · simp only [hlj, ↓reduceIte]
    exact memLp_finsetSum Finset.univ fun m _ ↦ memLp_finsetSum Finset.univ fun n _ ↦
      (memLp_joint_g_mul_g Φ τ σBS k l m n).const_mul _
  · simp only [hlj, ↓reduceIte]; exact MemLp.zero

private lemma integral_effChannelLaw_fourth_mixed {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (k l₁ l₂ : Fin K) (hl : l₁ ≠ l₂)
    (m₁ n₁ m₂ n₂ : Fin M) :
    ∫ gH, star (gH k m₁) * gH l₁ n₁ * gH k m₂ * star (gH l₂ n₂) ∂effChannelLaw Φ = 0 := by
  let μ : Fin K → Measure (Fin M → ℂ) := fun i ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Φ i)
  have hpi : iIndepFun (fun (i : Fin K) (ω : Fin K → Fin M → ℂ) ↦ ω i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) fun _ ↦ aemeasurable_id
  let _ : ENNReal.HolderTriple 8 8 4 :=
    ⟨by rw [← two_mul, show (8 : ℝ≥0∞) = 2 * 4 from by norm_num,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  let _ : ENNReal.HolderTriple 4 4 2 :=
    ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  rw [effChannelLaw_def]
  change ∫ gH, star (gH k m₁) * gH l₁ n₁ * gH k m₂ * star (gH l₂ n₂) ∂Measure.pi μ = 0
  by_cases hl1k : l₁ = k
  · subst hl1k
    have hind : IndepFun (fun gH : Fin K → Fin M → ℂ ↦ star (gH l₁ m₁) * gH l₁ n₁ * gH l₁ m₂)
        (fun gH : Fin K → Fin M → ℂ ↦ star (gH l₂ n₂)) (Measure.pi μ) :=
      (hpi.indepFun hl).comp
        (φ := fun w : Fin M → ℂ ↦ star (w m₁) * w n₁ * w m₂)
        (ψ := fun w : Fin M → ℂ ↦ star (w n₂))
        (by fun_prop) (by fun_prop)
    have hL1 : MemLp (fun gH : Fin K → Fin M → ℂ ↦ star (gH l₁ m₁) * gH l₁ n₁ * gH l₁ m₂) 2
        (effChannelLaw Φ) :=
      ((((memLp_effChannelLaw_coord Φ l₁ m₁ 8 (by simp)).star.mul
        (memLp_effChannelLaw_coord Φ l₁ n₁ 8 (by simp)) :
          MemLp (fun gH : Fin K → Fin M → ℂ ↦ star (gH l₁ m₁) * gH l₁ n₁) 4 _)).mul
        (memLp_effChannelLaw_coord Φ l₁ m₂ 4 (by simp)))
    have hL2 : MemLp (fun gH : Fin K → Fin M → ℂ ↦ star (gH l₂ n₂)) 2 (effChannelLaw Φ) :=
      (memLp_effChannelLaw_coord Φ l₂ n₂ 2 (by simp)).star
    rw [effChannelLaw_def] at hL1 hL2
    rw [hind.integral_fun_mul_eq_mul_integral
      (hL1.integrable one_le_two).aestronglyMeasurable
      (hL2.integrable one_le_two).aestronglyMeasurable]
    have hz : ∫ gH : Fin K → Fin M → ℂ, star (gH l₂ n₂) ∂Measure.pi μ = 0 := by
      rw [RCLike.star_def, integral_conj]
      rw [← effChannelLaw_def, integral_effChannelLaw_coord_eq_zero, map_zero]
    rw [hz, mul_zero]
  · have hll : l₂ ≠ l₁ := hl.symm
    have hkl : k ≠ l₁ := Ne.symm hl1k
    have hind : IndepFun
        (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m₁) * gH k m₂ * star (gH l₂ n₂))
        (fun gH : Fin K → Fin M → ℂ ↦ gH l₁ n₁) (Measure.pi μ) :=
      (hpi.indepFun_prodMk (fun i ↦ measurable_pi_apply i) k l₂ l₁ hkl hll).comp
        (φ := fun q : (Fin M → ℂ) × (Fin M → ℂ) ↦ star (q.1 m₁) * q.1 m₂ * star (q.2 n₂))
        (ψ := fun w : Fin M → ℂ ↦ w n₁)
        (by fun_prop) (by fun_prop)
    have hL1 : MemLp
        (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m₁) * gH k m₂ * star (gH l₂ n₂)) 2
        (effChannelLaw Φ) :=
      ((((memLp_effChannelLaw_coord Φ k m₁ 8 (by simp)).star.mul
        (memLp_effChannelLaw_coord Φ k m₂ 8 (by simp)) :
          MemLp (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m₁) * gH k m₂) 4 _)).mul
        (memLp_effChannelLaw_coord Φ l₂ n₂ 4 (by simp)).star)
    have hL2 : MemLp (fun gH : Fin K → Fin M → ℂ ↦ gH l₁ n₁) 2 (effChannelLaw Φ) :=
      memLp_effChannelLaw_coord Φ l₁ n₁ 2 (by simp)
    rw [effChannelLaw_def] at hL1 hL2
    have hrew : (fun gH : Fin K → Fin M → ℂ ↦
          star (gH k m₁) * gH l₁ n₁ * gH k m₂ * star (gH l₂ n₂)) =
        fun gH ↦ (star (gH k m₁) * gH k m₂ * star (gH l₂ n₂)) * gH l₁ n₁ := by
      ext gH; ring
    rw [hrew, hind.integral_fun_mul_eq_mul_integral
      (hL1.integrable one_le_two).aestronglyMeasurable
      (hL2.integrable one_le_two).aestronglyMeasurable]
    have hz : ∫ gH : Fin K → Fin M → ℂ, gH l₁ n₁ ∂Measure.pi μ = 0 := by
      rw [← effChannelLaw_def]; exact integral_effChannelLaw_coord_eq_zero Φ l₁ n₁
    rw [hz, mul_zero]

private lemma sum₂_mul_sum₂ {α : Type*} [CommRing α] {ι : Type*} [Fintype ι]
    (f g : ι → ι → α) :
    (∑ m : ι, ∑ n : ι, f m n) * (∑ m' : ι, ∑ n' : ι, g m' n') =
      ∑ m : ι, ∑ n : ι, ∑ m' : ι, ∑ n' : ι, f m n * g m' n' := by
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m' _ ↦ by rw [Finset.mul_sum]

private lemma sum₄_to_3421 {α : Type*} [AddCommMonoid α] {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ι → α) :
    (∑ m : ι, ∑ n : ι, ∑ m' : ι, ∑ n' : ι, f m n m' n') =
      ∑ m' : ι, ∑ n' : ι, ∑ n : ι, ∑ m : ι, f m n m' n' := by
  have h1 : ∀ m : ι, (∑ n : ι, ∑ m' : ι, ∑ n' : ι, f m n m' n') =
      ∑ m' : ι, ∑ n' : ι, ∑ n : ι, f m n m' n' := fun m ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m' _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n' _ ↦ Finset.sum_comm

private lemma integral_joint_AA {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    (τ : ℕ) (σBS : ℝ) (W : Matrix (Fin M) (Fin M) ℂ) (k l₁ l₂ : Fin K) :
    (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        (∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l₁ n)) *
          star (∑ m' : Fin M, ∑ n' : Fin M, W m' n' * (star (p.1 k m') * p.1 l₂ n'))
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      if l₁ = l₂ then
        (Φ k * W * Φ l₁ * Wᴴ).trace +
          if l₁ = k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0
      else 0 := by
  let Wf : Fin M → Fin M → ℂ := fun m n ↦ W m n
  let WHf : Fin M → Fin M → ℂ := fun n' m' ↦ Wᴴ n' m'
  have hint : ∀ m n m' n' : Fin M, Integrable
      (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        (Wf m n * WHf n' m') * (star (p.1 k m) * p.1 l₁ n * p.1 k m' * star (p.1 l₂ n')))
      (jointChannelNoiseMeasure Φ τ σBS) := fun m n m' n' ↦ by
    have h1 := (memLp_joint_g_mul_g Φ τ σBS k l₁ m n).integrable_mul
      (memLp_joint_g_mul_g Φ τ σBS k l₂ m' n').star
    have heq : (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        (Wf m n * WHf n' m') * (star (p.1 k m) * p.1 l₁ n * p.1 k m' * star (p.1 l₂ n'))) =
        fun p ↦ (Wf m n * WHf n' m') *
          ((star (p.1 k m) * p.1 l₁ n) * star (star (p.1 k m') * p.1 l₂ n')) := by
      ext p; simp only [star_mul', star_star]; ring
    rw [heq]; exact h1.const_mul _
  have hexp : ∀ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
      (∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l₁ n)) *
        star (∑ m' : Fin M, ∑ n' : Fin M, W m' n' * (star (p.1 k m') * p.1 l₂ n')) =
      ∑ m : Fin M, ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M,
        (Wf m n * WHf n' m') * (star (p.1 k m) * p.1 l₁ n * p.1 k m' * star (p.1 l₂ n')) := by
    intro p
    simp only [star_sum]
    rw [sum₂_mul_sum₂]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    simp only [star_mul', star_star, Wf, WHf, Matrix.conjTranspose_apply]; ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m' _ ↦ integrable_finsetSum Finset.univ fun n' _ ↦
      hint m n m' n']
  have hterm : ∀ m n m' n' : Fin M,
      (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        (Wf m n * WHf n' m') * (star (p.1 k m) * p.1 l₁ n * p.1 k m' * star (p.1 l₂ n'))
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      (Wf m n * WHf n' m') *
        if l₁ = l₂ then
          if l₁ = k then Φ k n m * Φ k m' n' + Φ k n n' * Φ k m' m
          else Φ k m' m * Φ l₁ n n'
        else 0 := fun m n m' n' ↦ by
    rw [integral_const_mul, jointChannelNoiseMeasure_def]
    have hprod_int :
        (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
          star (p.1 k m) * p.1 l₁ n * p.1 k m' * star (p.1 l₂ n')
          ∂(effChannelLaw Φ).prod (pilotNoiseLaw M τ σBS)) =
        ∫ gH : Fin K → Fin M → ℂ,
          star (gH k m) * gH l₁ n * gH k m' * star (gH l₂ n') ∂effChannelLaw Φ := by
      have hm := integral_prod_mul (μ := effChannelLaw Φ) (ν := pilotNoiseLaw M τ σBS)
        (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH l₁ n * gH k m' * star (gH l₂ n'))
        (fun _ : Fin M × Fin τ → ℂ ↦ (1 : ℂ))
      simpa [integral_const, probReal_univ] using hm
    rw [hprod_int]
    by_cases hl : l₁ = l₂
    · subst hl
      simp only [↓reduceIte]
      by_cases hlk : l₁ = k
      · subst hlk; simp only [↓reduceIte, integral_effChannelLaw_fourth_same hΦ l₁ m n m' n']
      · simp only [hlk, ↓reduceIte]
        have hrew : (fun gH : Fin K → Fin M → ℂ ↦
            star (gH k m) * gH l₁ n * gH k m' * star (gH l₁ n')) =
            fun gH ↦ star (gH k m) * gH l₁ n * star (gH l₁ n') * gH k m' := by ext gH; ring
        rw [hrew, integral_effChannelLaw_fourth_ne hΦ (Ne.symm hlk) m n n' m']
    · simp only [hl, ↓reduceIte, integral_effChannelLaw_fourth_mixed k l₁ l₂ hl m n m' n']
  have hrow : ∀ m : Fin M,
      (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M,
          (Wf m n * WHf n' m') * (star (p.1 k m) * p.1 l₁ n * p.1 k m' * star (p.1 l₂ n'))
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M, (Wf m n * WHf n' m') *
        if l₁ = l₂ then
          if l₁ = k then Φ k n m * Φ k m' n' + Φ k n n' * Φ k m' m
          else Φ k m' m * Φ l₁ n n'
        else 0 := fun m ↦ by
    rw [integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun m' _ ↦
      integrable_finsetSum Finset.univ fun n' _ ↦ hint m n m' n']
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m' _ ↦
      integrable_finsetSum Finset.univ fun n' _ ↦ hint m n m' n']
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun n' _ ↦ hint m n m' n']
    exact Finset.sum_congr rfl fun n' _ ↦ hterm m n m' n'
  simp_rw [hrow]
  by_cases hl : l₁ = l₂
  · subst hl
    simp only [↓reduceIte]
    by_cases hlk : l₁ = k
    · subst hlk
      simp only [↓reduceIte, mul_add, Finset.sum_add_distrib]
      have hT1 : (∑ m : Fin M, ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M,
          Wf m n * WHf n' m' * (Φ l₁ n m * Φ l₁ m' n')) =
          (W * Φ l₁).trace * (Wᴴ * Φ l₁).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [sum₂_mul_sum₂]
        have hsw : ∀ m n : Fin M,
            (∑ m' : Fin M, ∑ n' : Fin M, Wf m n * WHf n' m' * (Φ l₁ n m * Φ l₁ m' n')) =
            ∑ n' : Fin M, ∑ m' : Fin M, Wf m n * WHf n' m' * (Φ l₁ n m * Φ l₁ m' n') :=
          fun _ _ ↦ Finset.sum_comm
        simp_rw [hsw]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
          Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun m' _ ↦ by
            simp only [Wf, WHf]; ring
      have hT2 : (∑ m : Fin M, ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M,
          Wf m n * WHf n' m' * (Φ l₁ n n' * Φ l₁ m' m)) =
          (Φ l₁ * W * Φ l₁ * Wᴴ).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Wf, WHf, Finset.sum_mul]
        rw [sum₄_to_3421]
        exact Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦
          Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hT1, hT2, add_comm]
    · simp only [hlk, ↓reduceIte, add_zero]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Wf, WHf, Finset.sum_mul]
      rw [sum₄_to_3421]
      exact Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦
        Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  · simp [hl]

private lemma integral_joint_A_mul_star_B {M K : ℕ}
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (τ : ℕ) (σBS : ℝ)
    (W : Matrix (Fin M) (Fin M) ℂ) (c : ℂ) (pVec_q : Fin τ → ℂ) (k l : Fin K) :
    (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        (∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l n)) *
          star (c * ∑ m' : Fin M, ∑ n' : Fin M, W m' n' *
            (star (p.1 k m') * ∑ t : Fin τ, p.2 (n', t) * star (pVec_q t)))
        ∂jointChannelNoiseMeasure Φ τ σBS) = 0 := by
  have hint_t : ∀ m n m' n' : Fin M, ∀ t : Fin τ, Integrable
      (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        (star c * star (W m' n') * pVec_q t) *
          ((W m n * (star (p.1 k m) * p.1 l n) * p.1 k m') * star (p.2 (n', t))))
      (jointChannelNoiseMeasure Φ τ σBS) := fun m n m' n' t ↦ by
    have h1 := (memLp_joint_g_mul_g Φ τ σBS k l m n).integrable_mul
      (memLp_joint_g_mul_z Φ τ σBS k m' n' t).star
    have heq : (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        (star c * star (W m' n') * pVec_q t) *
          ((W m n * (star (p.1 k m) * p.1 l n) * p.1 k m') * star (p.2 (n', t)))) =
        fun p ↦ (star c * star (W m' n') * pVec_q t * W m n) *
          ((star (p.1 k m) * p.1 l n) * star (star (p.1 k m') * p.2 (n', t))) := by
      ext p; simp only [star_mul', star_star]; ring
    rw [heq]; exact h1.const_mul _
  have hterm0 : ∀ m n m' n' : Fin M, ∀ t : Fin τ,
      (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        (star c * star (W m' n') * pVec_q t) *
          ((W m n * (star (p.1 k m) * p.1 l n) * p.1 k m') * star (p.2 (n', t)))
        ∂jointChannelNoiseMeasure Φ τ σBS) = 0 := fun m n m' n' t ↦ by
    rw [integral_const_mul, jointChannelNoiseMeasure_def, integral_prod_mul
      (f := fun gH : Fin K → Fin M → ℂ ↦ W m n * (star (gH k m) * gH l n) * gH k m')
      (g := fun z : Fin M × Fin τ → ℂ ↦ star (z (n', t)))]
    have hz0 : ∫ z : Fin M × Fin τ → ℂ, star (z (n', t)) ∂pilotNoiseLaw M τ σBS = 0 := by
      rw [RCLike.star_def, integral_conj, pilotNoiseLaw_def]
      let L : (Fin M × Fin τ → ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M × Fin τ ↦ ℂ) (n', t)
      have hid : ∫ z : Fin M × Fin τ → ℂ, z (n', t)
          ∂properComplexGaussianMeasure (0 : Fin M × Fin τ → ℂ)
            (((σBS ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin τ) (Fin M × Fin τ) ℂ)) = 0 := by
        change ∫ z, L z ∂_ = 0
        rw [L.integral_comp_id_comm IsGaussian.integrable_id,
          integral_id_properComplexGaussianMeasure]
        rfl
      rw [hid, map_zero]
    rw [hz0, mul_zero, mul_zero]
  have hexp : ∀ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
      (∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l n)) *
        star (c * ∑ m' : Fin M, ∑ n' : Fin M, W m' n' *
          (star (p.1 k m') * ∑ t : Fin τ, p.2 (n', t) * star (pVec_q t))) =
      ∑ m : Fin M, ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M, ∑ t : Fin τ,
        (star c * star (W m' n') * pVec_q t) *
          ((W m n * (star (p.1 k m) * p.1 l n) * p.1 k m') * star (p.2 (n', t))) := by
    intro p
    have hr : star (c * ∑ m' : Fin M, ∑ n' : Fin M, W m' n' *
          (star (p.1 k m') * ∑ t : Fin τ, p.2 (n', t) * star (pVec_q t))) =
        ∑ m' : Fin M, ∑ n' : Fin M, ∑ t : Fin τ,
          (star c * star (W m' n') * pVec_q t) * (p.1 k m' * star (p.2 (n', t))) := by
      simp only [star_mul', star_sum, star_star, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦
        Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hr, sum₂_mul_sum₂]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m' _ ↦ integrable_finsetSum Finset.univ fun n' _ ↦
      integrable_finsetSum Finset.univ fun t _ ↦ hint_t m n m' n' t]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m' _ ↦
    integrable_finsetSum Finset.univ fun n' _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ hint_t m n m' n' t]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m' _ ↦
    integrable_finsetSum Finset.univ fun n' _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ hint_t m n m' n' t]
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun n' _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ hint_t m n m' n' t]
  refine Finset.sum_eq_zero fun n' _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun t _ ↦ hint_t m n m' n' t]
  exact Finset.sum_eq_zero fun t _ ↦ hterm0 m n m' n' t

private lemma integral_joint_BB {M K : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    {τ : ℕ} (hτ : 0 < τ) {ρUE varrhoUE σBS : ℝ} (hρ : 0 < ρUE) (hσ : 0 < σBS)
    (hvar : varrhoUE = ρUE / σBS ^ 2) (W : Matrix (Fin M) (Fin M) ℂ)
    (pVec_q : Fin τ → ℂ) (hpq : (∑ t : Fin τ, pVec_q t * star (pVec_q t)) = (τ : ℂ))
    (k : Fin K) :
    (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        (((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) *
            ∑ m : Fin M, ∑ n : Fin M, W m n *
              (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec_q t))) *
          star (((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) *
            ∑ m' : Fin M, ∑ n' : Fin M, W m' n' *
              (star (p.1 k m') * ∑ t' : Fin τ, p.2 (n', t') * star (pVec_q t')))
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) * (Φ k * W * Wᴴ).trace := by
  let c : ℂ := ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ)
  let Wf : Fin M → Fin M → ℂ := fun m n ↦ W m n
  let WHf : Fin M → Fin M → ℂ := fun n' m' ↦ Wᴴ n' m'
  let Φkf : Fin M → Fin M → ℂ := fun a b ↦ Φ k a b
  let ζ : Fin M → (Fin M × Fin τ → ℂ) → ℂ :=
    fun n z ↦ ∑ t : Fin τ, z (n, t) * star (pVec_q t)
  have hint_g : ∀ m m' : Fin M,
      Integrable (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH k m') (effChannelLaw Φ) :=
    fun m m' ↦ (memLp_effChannelLaw_coord Φ k m 2 (by simp)).star.integrable_mul
      (memLp_effChannelLaw_coord Φ k m' 2 (by simp))
  have hint_z : ∀ n n' : Fin M,
      Integrable (fun z : Fin M × Fin τ → ℂ ↦ ζ n z * star (ζ n' z)) (pilotNoiseLaw M τ σBS) :=
    fun n n' ↦ by
      have hz1 : MemLp (ζ n) 2 (pilotNoiseLaw M τ σBS) :=
        memLp_finsetSum Finset.univ fun t _ ↦
          ((memLp_pilotNoiseLaw_coord M τ σBS (n, t) 2 (by simp)).mul_const _)
      have hz2 : MemLp (ζ n') 2 (pilotNoiseLaw M τ σBS) :=
        memLp_finsetSum Finset.univ fun t _ ↦
          ((memLp_pilotNoiseLaw_coord M τ σBS (n', t) 2 (by simp)).mul_const _)
      exact hz1.integrable_mul hz2.star
  have hint_term : ∀ m n m' n' : Fin M, Integrable
      (fun p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ) ↦
        (c * star c * Wf m n * WHf n' m') *
          ((star (p.1 k m) * p.1 k m') * (ζ n p.2 * star (ζ n' p.2))))
      (jointChannelNoiseMeasure Φ τ σBS) := fun m n m' n' ↦ by
    rw [jointChannelNoiseMeasure_def]
    exact ((hint_g m m').mul_prod (hint_z n n')).const_mul _
  have hexp : ∀ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
      (c * ∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * ζ n p.2)) *
        star (c * ∑ m' : Fin M, ∑ n' : Fin M, W m' n' * (star (p.1 k m') * ζ n' p.2)) =
      ∑ m : Fin M, ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M,
        (c * star c * Wf m n * WHf n' m') *
          ((star (p.1 k m) * p.1 k m') * (ζ n p.2 * star (ζ n' p.2))) := by
    intro p
    have hr : star (c * ∑ m' : Fin M, ∑ n' : Fin M, W m' n' * (star (p.1 k m') * ζ n' p.2)) =
        star c * ∑ m' : Fin M, ∑ n' : Fin M,
          WHf n' m' * (p.1 k m' * star (ζ n' p.2)) := by
      simp only [star_mul', star_sum, star_star, WHf, Matrix.conjTranspose_apply]
    change (c * ∑ m : Fin M, ∑ n : Fin M, Wf m n * (star (p.1 k m) * ζ n p.2)) *
        star (c * ∑ m' : Fin M, ∑ n' : Fin M, W m' n' * (star (p.1 k m') * ζ n' p.2)) = _
    rw [hr]
    calc
      (c * ∑ m : Fin M, ∑ n : Fin M, Wf m n * (star (p.1 k m) * ζ n p.2)) *
          (star c * ∑ m' : Fin M, ∑ n' : Fin M, WHf n' m' * (p.1 k m' * star (ζ n' p.2)))
        = (c * star c) *
            ((∑ m : Fin M, ∑ n : Fin M, Wf m n * (star (p.1 k m) * ζ n p.2)) *
              (∑ m' : Fin M, ∑ n' : Fin M, WHf n' m' * (p.1 k m' * star (ζ n' p.2)))) := by
          ring
      _ = ∑ m : Fin M, ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M,
            (c * star c * Wf m n * WHf n' m') *
              ((star (p.1 k m) * p.1 k m') * (ζ n p.2 * star (ζ n' p.2))) := by
        rw [sum₂_mul_sum₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n' _ ↦ ?_
        ring
  change (∫ p, (c * ∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * ζ n p.2)) *
      star (c * ∑ m' : Fin M, ∑ n' : Fin M, W m' n' * (star (p.1 k m') * ζ n' p.2))
      ∂jointChannelNoiseMeasure Φ τ σBS) = _
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m' _ ↦ integrable_finsetSum Finset.univ fun n' _ ↦
      hint_term m n m' n']
  have hterm : ∀ m n m' n' : Fin M,
      (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        (c * star c * Wf m n * WHf n' m') *
          ((star (p.1 k m) * p.1 k m') * (ζ n p.2 * star (ζ n' p.2)))
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      (c * star c * Wf m n * WHf n' m') *
        (Φ k m' m * (if n = n' then (((τ : ℝ) * σBS ^ 2 : ℝ) : ℂ) else 0)) := fun m n m' n' ↦ by
    rw [integral_const_mul, jointChannelNoiseMeasure_def, integral_prod_mul
      (f := fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH k m')
      (g := fun z : Fin M × Fin τ → ℂ ↦ ζ n z * star (ζ n' z))]
    have hg_eq : ∫ gH : Fin K → Fin M → ℂ, star (gH k m) * gH k m' ∂effChannelLaw Φ =
        Φ k m' m := by
      have hprod : (fun gH : Fin K → Fin M → ℂ ↦ star (gH k m) * gH k m') =
          fun gH ↦ gH k m' * star (gH k m) := by ext gH; ring
      rw [hprod, integral_effChannelLaw_mul_conj hΦ k k m' m]
      simp
    have hz_eq : ∫ z : Fin M × Fin τ → ℂ, ζ n z * star (ζ n' z) ∂pilotNoiseLaw M τ σBS =
        if n = n' then (((τ : ℝ) * σBS ^ 2 : ℝ) : ℂ) else 0 :=
      integral_pilotNoiseLaw_corr_mul_conj M τ σBS pVec_q hpq n n'
    rw [hg_eq, hz_eq]
  have hrow : ∀ m : Fin M,
      (∫ p : (Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ),
        ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M,
          (c * star c * Wf m n * WHf n' m') *
            ((star (p.1 k m) * p.1 k m') * (ζ n p.2 * star (ζ n' p.2)))
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      ∑ n : Fin M, ∑ m' : Fin M, ∑ n' : Fin M, (c * star c * Wf m n * WHf n' m') *
        (Φ k m' m * (if n = n' then (((τ : ℝ) * σBS ^ 2 : ℝ) : ℂ) else 0)) := fun m ↦ by
    rw [integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun m' _ ↦
      integrable_finsetSum Finset.univ fun n' _ ↦ hint_term m n m' n']
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m' _ ↦
      integrable_finsetSum Finset.univ fun n' _ ↦ hint_term m n m' n']
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun n' _ ↦ hint_term m n m' n']
    exact Finset.sum_congr rfl fun n' _ ↦ hterm m n m' n'
  simp_rw [hrow]
  have hscalar : c * star c * (((τ : ℝ) * σBS ^ 2 : ℝ) : ℂ) =
      ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) := by
    have hcc : c * star c = ((1 / ((τ : ℝ) ^ 2 * ρUE) : ℝ) : ℂ) := by
      simp only [c, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt ρUE ^ 2 = ρUE := Real.sq_sqrt hρ.le
      have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
      have hρ_ne : ρUE ≠ 0 := hρ.ne'
      have hsq_ne : Real.sqrt ρUE ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
      field_simp [hτ_ne, hρ_ne, hsq_ne]; rw [hsq]
    rw [hcc, ← Complex.ofReal_mul]
    congr 1
    rw [hvar]
    have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
    have hρ_ne : ρUE ≠ 0 := hρ.ne'
    have hσ_ne : σBS ≠ 0 := hσ.ne'
    field_simp [hτ_ne, hρ_ne, hσ_ne]
  have hcollapse : ∀ m n m' : Fin M,
      (∑ n' : Fin M, (c * star c * Wf m n * WHf n' m') *
        (Φ k m' m * (if n = n' then (((τ : ℝ) * σBS ^ 2 : ℝ) : ℂ) else 0))) =
      ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) * (Φ k m' m * Wf m n * WHf n m') := by
    intro m n m'
    rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte, ← hscalar]; ring
    · intro n' _ hn'; simp [hn'.symm]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  simp_rw [hcollapse, ← Finset.mul_sum]
  congr 1
  change (∑ m : Fin M, ∑ n : Fin M, ∑ m' : Fin M, Φkf m' m * Wf m n * WHf n m') =
      (Φ k * W * Wᴴ).trace
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : ∀ n : Fin M,
      (∑ m : Fin M, ∑ m' : Fin M, Φkf m' m * Wf m n * WHf n m') =
        ∑ m' : Fin M, ∑ m : Fin M, Φkf m' m * Wf m n * WHf n m' :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]

private lemma l2_variance_eq_integral_normSq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℂ} (hX : MemLp X 2 μ) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖∫ ω, X ω ∂μ‖ ^ 2 := by
  let m : ℂ := ∫ ω', X ω' ∂μ
  have hX_int : Integrable X μ := hX.integrable one_le_two
  have hXX_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hXm_int : Integrable (fun ω ↦ (X ω * star m).re) μ :=
    Complex.reCLM.integrable_comp (hX_int.mul_const (star m))
  have hre : (∫ ω, (X ω * star m).re ∂μ) = ‖m‖ ^ 2 := by
    have h := Complex.reCLM.integral_comp_comm (hX_int.mul_const (star m))
    simp only [Complex.reCLM_apply] at h
    rw [h, integral_mul_const, show (∫ ω, X ω ∂μ) = m from rfl, RCLike.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpt : ∀ ω, ‖X ω - m‖ ^ 2 = ‖X ω‖ ^ 2 + ‖m‖ ^ 2 - 2 * (X ω * star m).re := fun ω ↦ by
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm (X ω - m), hnorm (X ω), hnorm m]
    have hm_conj : (m * star (X ω)).re = (X ω * star m).re := by
      simp [Complex.mul_re]; ring
    simp only [sub_mul, mul_sub, star_sub, Complex.sub_re]
    linarith [hm_conj]
  change ∫ ω, ‖X ω - m‖ ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2
  simp_rw [hpt]
  have hadd : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + ‖m‖ ^ 2) μ := hXX_int.add (integrable_const _)
  have h2m : Integrable (fun ω ↦ 2 * (X ω * star m).re) μ := hXm_int.const_mul 2
  rw [integral_sub hadd h2m, integral_add hXX_int (integrable_const _), integral_const_mul, hre,
    integral_const, probReal_univ, one_smul]
  ring

private lemma integral_normSq_effChannel_inner_mmseEst_general {M K P : ℕ}
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ k, (Φ k).PosSemidef)
    (pilotOf : Fin K → Fin P) {τ : ℕ} (hτ : 0 < τ)
    {ρUE varrhoUE σBS : ℝ} (hρ : 0 < ρUE) (hσ : 0 < σBS) (hvar : varrhoUE = ρUE / σBS ^ 2)
    (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (k j : Fin K) :
    (∫ p, ‖effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p‖ ^ 2
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      (Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace.re +
        if pilotOf j = pilotOf k then
          ‖(Φ k * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace‖ ^ 2
        else 0 := by
  let Q : Matrix (Fin M) (Fin M) ℂ := pilotNormCov Φ pilotOf τ varrhoUE j
  let W : Matrix (Fin M) (Fin M) ℂ := Φ j * Q⁻¹
  let c : ℂ := ((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ)
  let A : Fin K → ((Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ)) → ℂ := fun l p ↦
    if pilotOf l = pilotOf j then
      ∑ m : Fin M, ∑ n : Fin M, W m n * (star (p.1 k m) * p.1 l n) else 0
  let B : ((Fin K → Fin M → ℂ) × (Fin M × Fin τ → ℂ)) → ℂ := fun p ↦
    c * ∑ m : Fin M, ∑ n : Fin M, W m n *
      (star (p.1 k m) * ∑ t : Fin τ, p.2 (n, t) * star (pVec (pilotOf j) t))
  have hvar_pos : 0 < varrhoUE := by rw [hvar]; positivity
  have hQ_pd : Q.PosDef := pilotNormCov_posDef hΦ pilotOf hτ hvar_pos j
  have hQ_unit : IsUnit Q := hQ_pd.isUnit
  have hWQ : W * Q = Φ j := by
    dsimp only [W]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q (hQ_unit.map Matrix.detMonoidHom),
      Matrix.mul_one]
  have hWH : Wᴴ = Q⁻¹ * Φ j := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hQ_pd.isHermitian.eq,
      (hΦ j).isHermitian.eq]
  have hQW_star : Q * Wᴴ = Φ j := by
    rw [hWH, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q (hQ_unit.map Matrix.detMonoidHom),
      Matrix.one_mul]
  have hX_lp : MemLp (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j) 2
      (jointChannelNoiseMeasure Φ τ σBS) :=
    memLp_effChannelInnerEst Φ pilotOf hτ hρ varrhoUE σBS pVec hpilot k j
  have hXX_int : Integrable
      (fun p ↦ effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p *
        star (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p))
      (jointChannelNoiseMeasure Φ τ σBS) :=
    hX_lp.integrable_mul hX_lp.star
  have hre := Complex.reCLM.integral_comp_comm hXX_int
  simp only [Complex.reCLM_apply] at hre
  have hpt_re : ∀ p, (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p *
      star (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p)).re =
      ‖effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p‖ ^ 2 := fun p ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hpt_re] at hre
  rw [hre]
  have hA_lp : ∀ l : Fin K, MemLp (A l) 2 (jointChannelNoiseMeasure Φ τ σBS) := fun l ↦ by
    by_cases hlj : pilotOf l = pilotOf j
    · simp only [A, hlj, ↓reduceIte]
      exact memLp_finsetSum Finset.univ fun m _ ↦ memLp_finsetSum Finset.univ fun n _ ↦
        (memLp_joint_g_mul_g Φ τ σBS k l m n).const_mul _
    · simp only [A, hlj, ↓reduceIte]; exact MemLp.zero
  have hS_lp : MemLp (fun p ↦ ∑ l : Fin K, A l p) 2 (jointChannelNoiseMeasure Φ τ σBS) :=
    memLp_finsetSum Finset.univ fun l _ ↦ hA_lp l
  have hB_eq : B = fun p ↦ c * ∑ m : Fin M, ∑ n : Fin M, ∑ t : Fin τ,
      (W m n * star (pVec (pilotOf j) t)) * (star (p.1 k m) * p.2 (n, t)) := by
    ext p; simp only [B]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hB_lp : MemLp B 2 (jointChannelNoiseMeasure Φ τ σBS) := by
    rw [hB_eq]
    exact (memLp_finsetSum Finset.univ fun m _ ↦ memLp_finsetSum Finset.univ fun n _ ↦
      memLp_finsetSum Finset.univ fun t _ ↦
        (memLp_joint_g_mul_z Φ τ σBS k m n t).const_mul _).const_mul _
  have hX_split : effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j =
      fun p ↦ (∑ l : Fin K, A l p) + B p := by
    ext p
    exact effChannelInnerEst_eq_sum Φ pilotOf τ ρUE varrhoUE pVec hpilot hτ (ρUE_pos := hρ) k j p
  have hAB_point : ∀ p,
      effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p *
        star (effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p) =
      (∑ l₁ : Fin K, ∑ l₂ : Fin K, A l₁ p * star (A l₂ p)) +
        (∑ l : Fin K, A l p * star (B p)) +
        (∑ l : Fin K, B p * star (A l p)) +
        B p * star (B p) := fun p ↦ by
    have h1 : (∑ l₁ : Fin K, A l₁ p) * (∑ l₂ : Fin K, star (A l₂ p)) =
        ∑ l₁ : Fin K, ∑ l₂ : Fin K, A l₁ p * star (A l₂ p) := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.mul_sum]
    have h2 : (∑ l : Fin K, A l p) * star (B p) = ∑ l : Fin K, A l p * star (B p) := by
      rw [Finset.sum_mul]
    have h3 : B p * (∑ l : Fin K, star (A l p)) = ∑ l : Fin K, B p * star (A l p) := by
      rw [Finset.mul_sum]
    rw [hX_split]; dsimp only
    rw [add_mul, star_add, mul_add, mul_add, star_sum, h1, h2, h3]
    ring
  have hAA_int : ∀ l₁ l₂ : Fin K,
      Integrable (fun p ↦ A l₁ p * star (A l₂ p)) (jointChannelNoiseMeasure Φ τ σBS) :=
    fun l₁ l₂ ↦ (hA_lp l₁).integrable_mul (hA_lp l₂).star
  have hAB_int : ∀ l : Fin K,
      Integrable (fun p ↦ A l p * star (B p)) (jointChannelNoiseMeasure Φ τ σBS) :=
    fun l ↦ (hA_lp l).integrable_mul hB_lp.star
  have hBA_int : ∀ l : Fin K,
      Integrable (fun p ↦ B p * star (A l p)) (jointChannelNoiseMeasure Φ τ σBS) :=
    fun l ↦ hB_lp.integrable_mul (hA_lp l).star
  have hBB_int : Integrable (fun p ↦ B p * star (B p)) (jointChannelNoiseMeasure Φ τ σBS) :=
    hB_lp.integrable_mul hB_lp.star
  have hS_AB_zero : (∫ p, ∑ l : Fin K, A l p * star (B p)
      ∂jointChannelNoiseMeasure Φ τ σBS) = 0 := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hAB_int l]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : pilotOf l = pilotOf j
    · simp only [A, hlj, ↓reduceIte]
      exact integral_joint_A_mul_star_B Φ τ σBS W c (pVec (pilotOf j)) k l
    · simp [A, hlj]
  have hS_BA_zero : (∫ p, ∑ l : Fin K, B p * star (A l p)
      ∂jointChannelNoiseMeasure Φ τ σBS) = 0 := by
    have hconj : (fun p ↦ ∑ l : Fin K, B p * star (A l p)) =
        fun p ↦ star (∑ l : Fin K, A l p * star (B p)) := by
      ext p; simp only [star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hconj, RCLike.star_def, integral_conj]
    simp only [← RCLike.star_def, hS_AB_zero, star_zero]
  have hS_AA : (∫ p, ∑ l₁ : Fin K, ∑ l₂ : Fin K, A l₁ p * star (A l₂ p)
      ∂jointChannelNoiseMeasure Φ τ σBS) =
      (∑ l : Fin K, if pilotOf l = pilotOf j then (Φ k * W * Φ l * Wᴴ).trace else 0) +
        if pilotOf j = pilotOf k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0 := by
    rw [integral_finsetSum Finset.univ fun l₁ _ ↦
      integrable_finsetSum Finset.univ fun l₂ _ ↦ hAA_int l₁ l₂]
    have hdiag : ∀ l₁ : Fin K,
        (∫ p, ∑ l₂ : Fin K, A l₁ p * star (A l₂ p) ∂jointChannelNoiseMeasure Φ τ σBS) =
        if pilotOf l₁ = pilotOf j then
          (Φ k * W * Φ l₁ * Wᴴ).trace +
            if l₁ = k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0
        else 0 := fun l₁ ↦ by
      rw [integral_finsetSum Finset.univ fun l₂ _ ↦ hAA_int l₁ l₂, Finset.sum_eq_single l₁]
      · by_cases hlj : pilotOf l₁ = pilotOf j
        · simp only [A, hlj, ↓reduceIte]
          rw [integral_joint_AA hΦ τ σBS W k l₁ l₁]
          simp
        · simp [A, hlj]
      · intro l₂ _ hl₂₁
        by_cases h1 : pilotOf l₁ = pilotOf j
        · by_cases h2 : pilotOf l₂ = pilotOf j
          · simp only [A, h1, h2, ↓reduceIte]
            rw [integral_joint_AA hΦ τ σBS W k l₁ l₂,
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm hl₂₁]
          · simp [A, h2]
        · simp [A, h1]
      · intro hl₁; exact absurd (Finset.mem_univ l₁) hl₁
    simp_rw [hdiag]
    have hsplit : (∑ l : Fin K, if pilotOf l = pilotOf j then
          (Φ k * W * Φ l * Wᴴ).trace +
            if l = k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0
          else 0) =
        (∑ l : Fin K, if pilotOf l = pilotOf j then (Φ k * W * Φ l * Wᴴ).trace else 0) +
          ∑ l : Fin K, if pilotOf l = pilotOf j then
            (if l = k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hlj : pilotOf l = pilotOf j <;> simp [hlj]
    rw [hsplit]; congr 1
    rw [Finset.sum_eq_single k]
    · by_cases hkj : pilotOf k = pilotOf j
      · simp [hkj]
      · have hjk : pilotOf j ≠ pilotOf k := fun h ↦ hkj h.symm
        simp [hkj, hjk]
    · intro l _ hlk; by_cases hlj : pilotOf l = pilotOf j <;> simp [hlj, hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hS_BB : (∫ p, B p * star (B p) ∂jointChannelNoiseMeasure Φ τ σBS) =
      ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) * (Φ k * W * Wᴴ).trace :=
    integral_joint_BB hΦ hτ hρ hσ hvar W (pVec (pilotOf j))
      (by simpa only [↓reduceIte] using hpilot (pilotOf j) (pilotOf j)) k
  have hint_12 : Integrable (fun p ↦
      (∑ l₁ : Fin K, ∑ l₂ : Fin K, A l₁ p * star (A l₂ p)) + ∑ l : Fin K, A l p * star (B p))
      (jointChannelNoiseMeasure Φ τ σBS) :=
    (integrable_finsetSum Finset.univ fun l₁ _ ↦
      integrable_finsetSum Finset.univ fun l₂ _ ↦ hAA_int l₁ l₂).add
      (integrable_finsetSum Finset.univ fun l _ ↦ hAB_int l)
  have hint_123 : Integrable (fun p ↦
      (∑ l₁ : Fin K, ∑ l₂ : Fin K, A l₁ p * star (A l₂ p)) + ∑ l : Fin K, A l p * star (B p) +
        ∑ l : Fin K, B p * star (A l p))
      (jointChannelNoiseMeasure Φ τ σBS) :=
    hint_12.add (integrable_finsetSum Finset.univ fun l _ ↦ hBA_int l)
  simp_rw [hAB_point]
  rw [integral_add hint_123 hBB_int,
    integral_add hint_12 (integrable_finsetSum Finset.univ fun l _ ↦ hBA_int l),
    integral_add (integrable_finsetSum Finset.univ fun l₁ _ ↦
      integrable_finsetSum Finset.univ fun l₂ _ ↦ hAA_int l₁ l₂)
      (integrable_finsetSum Finset.univ fun l _ ↦ hAB_int l),
    hS_AA, hS_AB_zero, hS_BA_zero, hS_BB, add_zero, add_zero]
  have hQ_sum : (∑ l : Fin K, if pilotOf l = pilotOf j then (Φ k * W * Φ l * Wᴴ).trace else 0) +
      ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) * (Φ k * W * Wᴴ).trace =
      (Φ k * Φ j * Q⁻¹ * Φ j).trace := by
    have hterm_eq : ∀ l : Fin K,
        (if pilotOf l = pilotOf j then (Φ k * W * Φ l * Wᴴ).trace else 0) =
        (Φ k * W * (if pilotOf l = pilotOf j then Φ l else 0) * Wᴴ).trace := fun l ↦ by
      by_cases hlj : pilotOf l = pilotOf j <;> simp [hlj]
    simp_rw [hterm_eq]
    have hsum_tr : (∑ l : Fin K,
          (Φ k * W * (if pilotOf l = pilotOf j then Φ l else 0) * Wᴴ).trace) =
        (Φ k * W * (∑ l : Fin K, if pilotOf l = pilotOf j then Φ l else 0) * Wᴴ).trace := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    have hsmul_tr : ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) * (Φ k * W * Wᴴ).trace =
        (Φ k * W * (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *
          Wᴴ).trace := by
      let c' : ℂ := ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ)
      calc c' * (Φ k * W * Wᴴ).trace
          = (c' • (Φ k * W * Wᴴ)).trace := by rw [Matrix.trace_smul, smul_eq_mul]
        _ = (Φ k * W * (c' • (1 : Matrix (Fin M) (Fin M) ℂ)) * Wᴴ).trace := by
          congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hsum_tr, hsmul_tr, ← Matrix.trace_add]
    have hmat_eq : Φ k * W * (∑ l : Fin K, if pilotOf l = pilotOf j then Φ l else 0) * Wᴴ +
        Φ k * W * (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Wᴴ =
        Φ k * Φ j * Q⁻¹ * Φ j := by
      calc Φ k * W * (∑ l : Fin K, if pilotOf l = pilotOf j then Φ l else 0) * Wᴴ +
            Φ k * W * (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Wᴴ
          = (Φ k * W * ((∑ l : Fin K, if pilotOf l = pilotOf j then Φ l else 0) +
              (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) •
                (1 : Matrix (Fin M) (Fin M) ℂ)))) * Wᴴ := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = Φ k * W * Q * Wᴴ := by rw [← pilotNormCov_eq_sum Φ pilotOf τ varrhoUE j]
        _ = Φ k * (W * Q) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = Φ k * Φ j * Wᴴ := by rw [hWQ]
        _ = Φ k * Φ j * Q⁻¹ * Φ j := by rw [hWH]; simp only [Matrix.mul_assoc]
    rw [hmat_eq]
  have hnorm_eq : (W * Φ k).trace * (Wᴴ * Φ k).trace =
      ((‖(Φ k * Q⁻¹ * Φ j).trace‖ ^ 2 : ℝ) : ℂ) := by
    let Z : Matrix (Fin M) (Fin M) ℂ := Φ k * Q⁻¹ * Φ j
    have hZ_star : Zᴴ = W * Φ k := by
      dsimp only [Z, W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hΦ j).isHermitian.eq,
        Matrix.conjTranspose_nonsing_inv, hQ_pd.isHermitian.eq, (hΦ k).isHermitian.eq,
        Matrix.mul_assoc]
    have hZ_cyc : (Wᴴ * Φ k).trace = Z.trace := by
      rw [hWH, Matrix.trace_mul_comm (Q⁻¹ * Φ j) (Φ k), ← Matrix.mul_assoc]
    have hW_star : (W * Φ k).trace = star Z.trace := by
      rw [← hZ_star, Matrix.trace_conjTranspose, RCLike.star_def]
    rw [hW_star, hZ_cyc, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hreal_sum :
      ((∑ l : Fin K, if pilotOf l = pilotOf j then (Φ k * W * Φ l * Wᴴ).trace else 0) +
        (if pilotOf j = pilotOf k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0) +
        ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) * (Φ k * W * Wᴴ).trace).re =
      (Φ k * Φ j * Q⁻¹ * Φ j).trace.re +
        if pilotOf j = pilotOf k then ‖(Φ k * Q⁻¹ * Φ j).trace‖ ^ 2 else 0 := by
    have hr : (∑ l : Fin K, if pilotOf l = pilotOf j then (Φ k * W * Φ l * Wᴴ).trace else 0) +
        (if pilotOf j = pilotOf k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0) +
        ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) * (Φ k * W * Wᴴ).trace =
        (Φ k * Φ j * Q⁻¹ * Φ j).trace +
          if pilotOf j = pilotOf k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0 := by
      calc _ = ((∑ l : Fin K, if pilotOf l = pilotOf j then (Φ k * W * Φ l * Wᴴ).trace else 0) +
              ((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) * (Φ k * W * Wᴴ).trace) +
            if pilotOf j = pilotOf k then (W * Φ k).trace * (Wᴴ * Φ k).trace else 0 := by ring
        _ = _ := by rw [hQ_sum]
    rw [hr, Complex.add_re]
    congr 1
    by_cases hjk : pilotOf j = pilotOf k
    · simp only [hjk, ↓reduceIte, hnorm_eq, Complex.ofReal_re]
    · simp [hjk]
  exact hreal_sum

/-- **Appendix A (`eq:der6`)**: `Var[gBar_k gBarHat_k^H] = tr(PhiBar_k^2 Q_k^{-1} PhiBar_k)`. -/
theorem variance_effChannel_inner_mmseEst {M K P : ℕ} {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hΦ : ∀ k, (Φ k).PosSemidef) (pilotOf : Fin K → Fin P) {τ : ℕ} (hτ : 0 < τ)
    {ρUE varrhoUE σBS : ℝ} (hρ : 0 < ρUE) (hσ : 0 < σBS) (hvar : varrhoUE = ρUE / σBS ^ 2)
    (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (k : Fin K) :
    (∫ p, ‖effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k k p -
        ∫ p', effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k k p'
          ∂jointChannelNoiseMeasure Φ τ σBS‖ ^ 2 ∂jointChannelNoiseMeasure Φ τ σBS) =
      (Φ k * Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹ * Φ k).trace.re := by
  have hlp := memLp_effChannelInnerEst Φ pilotOf hτ hρ varrhoUE σBS pVec hpilot k k
  rw [l2_variance_eq_integral_normSq_sub hlp,
    integral_normSq_effChannel_inner_mmseEst_general hΦ pilotOf hτ hρ hσ hvar pVec hpilot k k,
    integral_effChannel_inner_mmseEst hΦ pilotOf hτ hρ varrhoUE σBS pVec hpilot k]
  simp only [↓reduceIte]; ring

/-- **Appendix A (`eq:der7`)**:
`𝔼[|gBar_k gBarHat_j^H|^2] = Re(tr(PhiBar_k PhiBar_j Q_j^{-1} PhiBar_j)) +
1_{pilotOf j = pilotOf k} ‖tr(PhiBar_k Q_j^{-1} PhiBar_j)‖^2`. -/
theorem integral_normSq_effChannel_inner_mmseEst {M K P : ℕ} {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hΦ : ∀ k, (Φ k).PosSemidef) (pilotOf : Fin K → Fin P) {τ : ℕ} (hτ : 0 < τ)
    {ρUE varrhoUE σBS : ℝ} (hρ : 0 < ρUE) (hσ : 0 < σBS) (hvar : varrhoUE = ρUE / σBS ^ 2)
    (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (k j : Fin K) :
    (∫ p, ‖effChannelInnerEst Φ pilotOf τ ρUE varrhoUE pVec k j p‖ ^ 2
        ∂jointChannelNoiseMeasure Φ τ σBS) =
      (Φ k * Φ j * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace.re +
        if pilotOf j = pilotOf k then
          ‖(Φ k * (pilotNormCov Φ pilotOf τ varrhoUE j)⁻¹ * Φ j).trace‖ ^ 2
        else 0 :=
  integral_normSq_effChannel_inner_mmseEst_general hΦ pilotOf hτ hρ hσ hvar pVec hpilot k j

end AppendixAMoments

end Papers.arxiv_2106_07952
