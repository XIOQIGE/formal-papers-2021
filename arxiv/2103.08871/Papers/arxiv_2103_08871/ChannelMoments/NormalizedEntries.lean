module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normalized Cascaded Entry Moments for Rician RIS-Aided Channels

This module reduces the Rician cascaded channel entries to unit-variance normalized entries
`normCascadedEntry` and establishes their `MemLp` integrability as well as their exact
second- and fourth-order moments on the canonical product Gaussian measure
(`arXiv:2103.08871v2`, Section III).

## Main declarations

* `Papers.arxiv_2103_08871.normCascadedEntry` — unit-variance normalized cascaded entry.
* `Papers.arxiv_2103_08871.cascadedChannelFH_entry_eq_scale_mul_normCascadedEntry`,
  `Papers.arxiv_2103_08871.cascadedChannelF_entry_eq_scale_mul_normCascadedEntry`,
  `Papers.arxiv_2103_08871.norm_cascadedChannelF_entry_eq` — scaling reductions for
  `cascadedChannelFH` and `cascadedChannelF`.
* `Papers.arxiv_2103_08871.expectation_F_eq_prod` — reduction of cascaded channel
  expectations to the canonical product Gaussian measure.
* `Papers.arxiv_2103_08871.integral_norm_sq_normCascadedEntry` — exact second moment of
  `normCascadedEntry`.
* `Papers.arxiv_2103_08871.integral_norm_pow_four_normCascadedEntry` — exact fourth moment of
  `normCascadedEntry`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

section Helpers

/-! ### Normalized Cascaded Channel Reductions -/

private lemma star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

/-- Per-element unimodular LoS RIS phase-coupling factor. -/
@[expose]
def loSCouplingUnit (N : ℕ) (spacingRatio φ_r φ_k : ℝ) (θ : Fin N → ℝ) (n : Fin N) : ℂ :=
  star (ulaSteeringVec N spacingRatio φ_k n) * Complex.exp (θ n * Complex.I) *
    ulaSteeringVec N spacingRatio φ_r n

/-- Evaluation formula for `loSCouplingUnit`. -/
theorem loSCouplingUnit_apply (N : ℕ) (spacingRatio φ_r φ_k : ℝ) (θ : Fin N → ℝ) (n : Fin N) :
    loSCouplingUnit N spacingRatio φ_r φ_k θ n =
      star (ulaSteeringVec N spacingRatio φ_k n) * Complex.exp (θ n * Complex.I) *
        ulaSteeringVec N spacingRatio φ_r n :=
  rfl

private lemma norm_exp_real_mul_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- Unit modulus of each per-element LoS RIS coupling factor. -/
lemma norm_loSCouplingUnit (N : ℕ) (spacingRatio φ_r φ_k : ℝ) (θ : Fin N → ℝ)
    (n : Fin N) :
    ‖loSCouplingUnit N spacingRatio φ_r φ_k θ n‖ = 1 := by
  rw [loSCouplingUnit, norm_mul, norm_mul, norm_star, norm_ulaSteeringVec_apply,
    norm_exp_real_mul_I, norm_ulaSteeringVec_apply]
  ring

/-- Sum of per-element LoS coupling units equals `star (effectiveLoSCoeff ...)`. -/
lemma sum_loSCouplingUnit (N : ℕ) (spacingRatio φ_r φ_k : ℝ) (θ : Fin N → ℝ) :
    ∑ n : Fin N, loSCouplingUnit N spacingRatio φ_r φ_k θ n =
      star (effectiveLoSCoeff N spacingRatio φ_r φ_k θ) := by
  rw [effectiveLoSCoeff_def, dotProduct, star_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Pi.star_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single n]
  · simp only [Matrix.conjTranspose_apply, risPhaseMatrix_apply, ↓reduceIte,
      star_mul', star_star, loSCouplingUnit]
    ring
  · intro m _ hmn; simp [Matrix.conjTranspose_apply, risPhaseMatrix_apply, hmn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Sesquilinear inner product of two LoS coupling unit vectors. -/
lemma sum_loSCouplingUnit_mul_star {N K : ℕ} (spacingRatio φ_r : ℝ)
    (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k i : Fin K) :
    (∑ n : Fin N,
      loSCouplingUnit N spacingRatio φ_r (φ_u k) θ n *
        star (loSCouplingUnit N spacingRatio φ_r (φ_u i) θ n)) =
      star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ losUserVec N spacingRatio (φ_u i) := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have he :
      Complex.exp ((θ n : ℂ) * Complex.I) * star (Complex.exp ((θ n : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_real_mul_I,
      one_pow, Complex.ofReal_one]
  have har := mul_star_ulaSteeringVec_apply N spacingRatio φ_r n
  simp only [loSCouplingUnit, losUserVec_apply, Pi.star_apply, star_mul', star_star]
  have hring :
      star (ulaSteeringVec N spacingRatio (φ_u k) n) * Complex.exp ((θ n : ℂ) * Complex.I) *
          ulaSteeringVec N spacingRatio φ_r n *
        (ulaSteeringVec N spacingRatio (φ_u i) n *
          star (Complex.exp ((θ n : ℂ) * Complex.I)) *
          star (ulaSteeringVec N spacingRatio φ_r n)) =
        star (ulaSteeringVec N spacingRatio (φ_u k) n) * ulaSteeringVec N spacingRatio (φ_u i) n *
          (Complex.exp ((θ n : ℂ) * Complex.I) * star (Complex.exp ((θ n : ℂ) * Complex.I))) *
          (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec N spacingRatio φ_r n)) := by
    ring
  rw [hring, he, har, mul_one, mul_one]

/-- Real amplitude normalization factor whose square equals `deltaFactor`. -/
@[expose]
def normScaleFactor (ε β_k K_G K_k : ℝ) : ℝ :=
  (Real.sqrt β_k * Real.sqrt (1 / (K_k + 1))) * (Real.sqrt ε * Real.sqrt (1 / (K_G + 1)))

/-- Defining equation for `normScaleFactor`. -/
theorem normScaleFactor_def (ε β_k K_G K_k : ℝ) :
    normScaleFactor ε β_k K_G K_k =
      (Real.sqrt β_k * Real.sqrt (1 / (K_k + 1))) * (Real.sqrt ε * Real.sqrt (1 / (K_G + 1))) :=
  rfl

/-- Nonnegativity of `normScaleFactor`. -/
lemma normScaleFactor_nonneg (ε β_k K_G K_k : ℝ) :
    0 ≤ normScaleFactor ε β_k K_G K_k := by
  rw [normScaleFactor_def]
  positivity

/-- Square of `normScaleFactor` equals `deltaFactor`. -/
lemma normScaleFactor_sq {ε β_k K_G K_k : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β_k)
    (hKG : 0 ≤ K_G) (hKk : 0 ≤ K_k) :
    normScaleFactor ε β_k K_G K_k ^ 2 = deltaFactor ε β_k K_G K_k := by
  rw [normScaleFactor_def, deltaFactor_def]
  have hKG1 : 0 ≤ 1 / (K_G + 1) := by positivity
  have hKk1 : 0 ≤ 1 / (K_k + 1) := by positivity
  calc
    ((Real.sqrt β_k * Real.sqrt (1 / (K_k + 1))) *
        (Real.sqrt ε * Real.sqrt (1 / (K_G + 1)))) ^ 2
      = (Real.sqrt β_k) ^ 2 * (Real.sqrt (1 / (K_k + 1))) ^ 2 *
          ((Real.sqrt ε) ^ 2 * (Real.sqrt (1 / (K_G + 1))) ^ 2) := by ring
    _ = β_k * (1 / (K_k + 1)) * (ε * (1 / (K_G + 1))) := by
          rw [Real.sq_sqrt hβ, Real.sq_sqrt hKk1, Real.sq_sqrt hε, Real.sq_sqrt hKG1]
    _ = ε * β_k / ((K_G + 1) * (K_k + 1)) := by
          have h1 : K_G + 1 ≠ 0 := by positivity
          have h2 : K_k + 1 ≠ 0 := by positivity
          field_simp [h1, h2]

/-- Normalized cascaded Rician channel entry with unit-variance scattering inputs. -/
@[expose]
def normCascadedEntry {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ)
    (θ : Fin N → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (g : Fin N × Fin M → ℂ) (h : Fin K → Fin N → ℂ) (k : Fin K) (m : Fin M) : ℂ :=
  ∑ n : Fin N,
    ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) + star (h k n)) *
      Complex.exp (θ n * Complex.I) *
      ((Real.sqrt K_G : ℂ) *
          (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
        g (n, m))

/-- Defining equation for `normCascadedEntry`. -/
theorem normCascadedEntry_def {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ)
    (θ : Fin N → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (g : Fin N × Fin M → ℂ) (h : Fin K → Fin N → ℂ) (k : Fin K) (m : Fin M) :
    normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m =
      ∑ n : Fin N,
        ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) + star (h k n)) *
          Complex.exp (θ n * Complex.I) *
          ((Real.sqrt K_G : ℂ) *
              (ulaSteeringVec N spacingRatio φ_r n *
                star (ulaSteeringVec M spacingRatio φ_t m)) +
            g (n, m)) :=
  rfl

/-- Factorization of `cascadedChannelFH` into `normScaleFactor` and `normCascadedEntry`. -/
lemma cascadedChannelFH_entry_eq_scale_mul_normCascadedEntry
    {M N K : ℕ} (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin K → Fin N → ℂ) (k : Fin K) (m : Fin M) :
    cascadedChannelFH
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u) (Matrix.of fun n k ↦ h k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G) k m =
      (normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
        normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u (fun p ↦ G p.1 p.2) h k m := by
  rw [cascadedChannelFH_risPhaseMatrix_apply, normCascadedEntry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsqrtG : Real.sqrt (K_G / (K_G + 1)) = Real.sqrt K_G * Real.sqrt (1 / (K_G + 1)) := by
    rw [div_eq_mul_inv, one_div, Real.sqrt_mul hKG]
  have hsqrtK :
      Real.sqrt (K_u k / (K_u k + 1)) = Real.sqrt (K_u k) * Real.sqrt (1 / (K_u k + 1)) := by
    rw [div_eq_mul_inv, one_div, Real.sqrt_mul (hKu k)]
  have hH :
      star (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
        (Matrix.of fun n k ↦ h k n) n k) =
        ((Real.sqrt (β k) * Real.sqrt (1 / (K_u k + 1)) : ℝ) : ℂ) *
          ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
            star (h k n)) := by
    rw [ricianChannelH_apply, ricianUserVecH_apply, losChannelH_apply, Matrix.of_apply, hsqrtK]
    simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hG' :
      ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G n m =
        ((Real.sqrt ε * Real.sqrt (1 / (K_G + 1)) : ℝ) : ℂ) *
          ((Real.sqrt K_G : ℂ) *
              (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
            G n m) := by
    rw [ricianChannelG_apply, losChannelG_apply, hsqrtG]
    push_cast; ring
  rw [hH, hG', normScaleFactor]
  push_cast; ring

/-- Factorization of `cascadedChannelF` into `normScaleFactor` and `star` of
`normCascadedEntry`. -/
lemma cascadedChannelF_entry_eq_scale_mul_normCascadedEntry
    {M N K : ℕ} (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin K → Fin N → ℂ) (m : Fin M) (k : Fin K) :
    cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u) (Matrix.of fun n k ↦ h k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G) m k =
      (normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
        star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u (fun p ↦ G p.1 p.2) h k m) := by
  rw [← conjTranspose_cascadedChannelFH, Matrix.conjTranspose_apply,
    cascadedChannelFH_entry_eq_scale_mul_normCascadedEntry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hKG hKu G h k m,
    star_mul', star_ofReal']

/-- Modulus reduction of `cascadedChannelF` entries to `normScaleFactor` and
`normCascadedEntry`. -/
lemma norm_cascadedChannelF_entry_eq
    {M N K : ℕ} (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin K → Fin N → ℂ) (m : Fin M) (k : Fin K) :
    ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u) (Matrix.of fun n k ↦ h k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G) m k‖ =
      normScaleFactor ε (β k) K_G (K_u k) *
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u (fun p ↦ G p.1 p.2) h k m‖ := by
  rw [norm_cascadedChannelF_apply,
    cascadedChannelFH_entry_eq_scale_mul_normCascadedEntry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hKG hKu G h k m,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (normScaleFactor_nonneg _ _ _ _)]

private lemma memLp_eval_stdProperComplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i) p
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  let S := TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)
  let μR := multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) S
  have hS : S.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2
      Matrix.PosSemidef.one
  have hcoord (j : ι ⊕ ι) :
      MemLp (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (x j : ℂ)) p μR := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j)
    have hr : MemLp (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x j) p μR :=
      (memLp_map_measure_iff aestronglyMeasurable_id hmp.measurable.aemeasurable).mp
        (hmp.map_eq.symm ▸ memLp_id_gaussianReal' p hp)
    exact Complex.ofRealCLM.comp_memLp' hr
  have hsymm :
      MemLp (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        (TauCeti.complexToRealEuclidean ι).symm x i) p μR := by
    have heq :
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (TauCeti.complexToRealEuclidean ι).symm x i) =
        fun x ↦ (x (Sum.inl i) : ℂ) + Complex.I * (x (Sum.inr i) : ℂ) := by
      ext x
      rw [TauCeti.complexToRealEuclidean_symm_apply, mul_comm]
    rw [heq]
    exact (hcoord (Sum.inl i)).add ((hcoord (Sum.inr i)).const_mul Complex.I)
  have hdef :
      TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
        μR.map (TauCeti.complexToRealEuclidean ι).symm := by
    rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero]
  rw [hdef]
  exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
    (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable.aemeasurable).2 hsymm

/-- Fourth-order `MemLp` integrability of a Rician cascaded channel `F` entry. -/
lemma memLp_four_cascadedChannelF_entry
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (m : Fin M) (k : Fin K) :
    MemLp (fun ω ↦
      cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k) 4 P := by
  have heq :
      (fun ω ↦
        cascadedChannelF
          (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n))
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k) =
        fun ω ↦ ∑ n : Fin N,
          (Complex.exp (-((θ n : ℂ) * Complex.I)) *
            ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n) n k) *
            star (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω) n m) := by
    ext ω; rw [cascadedChannelF_risPhaseMatrix_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm (ricianChannelH _ _ _ _ _ _) (Complex.exp _)]
  rw [heq]
  have htriple : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  refine memLp_finsetSum Finset.univ fun n _ ↦ ?_
  have hG8 : MemLp (fun ω ↦ Gtilde ω n m) 8 P :=
    hG.memLp_fun_comp (memLp_eval_stdProperComplex (n, m) 8 (by simp))
  have hH8 : MemLp (fun ω ↦ htilde ω k n) 8 P :=
    (hh k).memLp_fun_comp (memLp_eval_stdProperComplex n 8 (by simp))
  have hH_entry :
      MemLp (fun ω ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
        (Matrix.of fun n k ↦ htilde ω k n) n k) 8 P := by
    simp only [ricianChannelH_apply, ricianUserVecH_apply, Matrix.of_apply]
    exact ((memLp_const _).add (hH8.const_mul _)).const_mul _
  have hG_entry :
      MemLp (fun ω ↦ star (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t)
        (Gtilde ω) n m)) 8 P := by
    simp only [ricianChannelG_apply]
    exact (((memLp_const _).add (hG8.const_mul _)).const_mul _).star
  exact (hH_entry.const_mul (Complex.exp (-((θ n : ℂ) * Complex.I)))).fun_mul hG_entry

/-- Second-order `MemLp` integrability of squared modulus of a cascaded channel `F` entry. -/
lemma memLp_two_norm_sq_cascadedChannelF_entry
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ) (htilde : Ω → Fin K → Fin N → ℂ)
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (m : Fin M) (k : Fin K) :
    MemLp (fun ω ↦
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 2) 2 P := by
  have h4 := memLp_four_cascadedChannelF_entry ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh m k
  have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  simpa only [sq] using h4.norm.fun_mul h4.norm

/-- Fourth-order `MemLp` integrability of `normCascadedEntry` on the product measure. -/
lemma memLp_four_normCascadedEntry_prod
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (k : Fin K) (m : Fin M) :
    MemLp
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)
      4 ((stdMatMeasure N M).prod (stdUsersMeasure N K)) := by
  let Q := (stdMatMeasure N M).prod (stdUsersMeasure N K)
  have htriple : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  have hg : HasLaw (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦ gh.1)
      (stdMatMeasure N M) Q :=
    HasLaw.mk measurable_fst.aemeasurable (by rw [← Measure.fst, Measure.fst_prod])
  have hh_k : HasLaw (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦ gh.2 k)
      (stdVecMeasure N) Q :=
    (hasLaw_eval_stdUsersMeasure N K k).comp
      (HasLaw.mk measurable_snd.aemeasurable (by rw [← Measure.snd, Measure.snd_prod]))
  refine memLp_finsetSum Finset.univ fun n _ ↦ ?_
  have hg8 : MemLp (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦ gh.1 (n, m)) 8 Q :=
    hg.memLp_fun_comp (memLp_eval_stdProperComplex (n, m) 8 (by simp))
  have hh8 : MemLp (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦ gh.2 k n) 8 Q :=
    hh_k.memLp_fun_comp (memLp_eval_stdProperComplex n 8 (by simp))
  have h1 :
      MemLp (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        Complex.exp (θ n * Complex.I) *
          ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
            star (gh.2 k n))) 8 Q :=
    ((memLp_const _).add hh8.star).const_mul (Complex.exp (θ n * Complex.I))
  have h2 :
      MemLp (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        (Real.sqrt K_G : ℂ) *
          (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
          gh.1 (n, m)) 8 Q :=
    (memLp_const _).add hg8
  simpa only [mul_comm (Complex.exp _)] using h1.fun_mul h2

/-- Second-order `MemLp` integrability of `‖normCascadedEntry ...‖ ^ 2` on the product measure. -/
lemma memLp_two_norm_sq_normCascadedEntry_prod
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (k : Fin K) (m : Fin M) :
    MemLp
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2)
      2 ((stdMatMeasure N M).prod (stdUsersMeasure N K)) := by
  have h4 := memLp_four_normCascadedEntry_prod spacingRatio φ_r φ_t φ_u θ K_G K_u k m
  have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  simpa only [sq] using h4.norm.fun_mul h4.norm

/-- Reduction of any functional expectation of the realized cascaded channel matrix `F` to the
canonical product Gaussian measure. -/
lemma expectation_F_eq_prod
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P)
    (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    {Φ : (Fin M → Fin K → ℂ) → ℝ}
    (hΦ : AEStronglyMeasurable
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        Φ (fun m k ↦ (normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
          star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)))
      ((stdMatMeasure N M).prod (stdUsersMeasure N K))) :
    ∫ ω, Φ (fun m k ↦
      cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k) ∂P =
    ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
      Φ (fun m k ↦ (normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
        star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m))
      ∂((stdMatMeasure N M).prod (stdUsersMeasure N K)) := by
  have hpair := hasLaw_scatteringPair hG hh hindGH hindh
  have hcongr (ω : Ω) :
      (fun m k ↦
        cascadedChannelF
          (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n))
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k) =
      fun m k ↦
        (normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
          star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u
            (fun p ↦ Gtilde ω p.1 p.2) (htilde ω) k m) := by
    ext m k
    exact cascadedChannelF_entry_eq_scale_mul_normCascadedEntry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hKG hKu (Gtilde ω) (htilde ω) m k
  simp_rw [hcongr]
  exact hpair.integral_comp hΦ

private lemma normCascadedEntry_eq_add_lin_h
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ)
    (g : Fin N × Fin M → ℂ) (h : Fin K → Fin N → ℂ) (k : Fin K) (m : Fin M) :
    let z_g : Fin N → ℂ := fun n ↦
      star (ulaSteeringVec N spacingRatio φ_r n) * ulaSteeringVec M spacingRatio φ_t m * g (n, m)
    let a_g : ℂ :=
      (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec M spacingRatio φ_t m *
        ((Real.sqrt K_G : ℂ) * effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ +
          ∑ n : Fin N, star (loSCouplingUnit N spacingRatio φ_r (φ_u k) θ n) * star (z_g n))
    let u_g : Fin N → ℂ := fun n ↦
      star (Complex.exp (θ n * Complex.I)) * star (ulaSteeringVec N spacingRatio φ_r n) *
        ulaSteeringVec M spacingRatio φ_t m * ((Real.sqrt K_G : ℂ) + star (z_g n))
    star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m) =
      a_g + ∑ n : Fin N, u_g n * h k n := by
  intro z_g a_g u_g
  rw [normCascadedEntry, star_sum]
  have hsum :
      (∑ n : Fin N,
        star (((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
            star (h k n)) * Complex.exp (θ n * Complex.I) *
          ((Real.sqrt K_G : ℂ) *
              (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
            g (n, m)))) =
      (∑ n : Fin N,
        (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec M spacingRatio φ_t m *
          (star (loSCouplingUnit N spacingRatio φ_r (φ_u k) θ n) *
            ((Real.sqrt K_G : ℂ) + star (z_g n)))) +
        ∑ n : Fin N, u_g n * h k n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have har := mul_star_ulaSteeringVec_apply N spacingRatio φ_r n
    have hat := star_mul_ulaSteeringVec_apply M spacingRatio φ_t m
    have hg_fac :
        (Real.sqrt K_G : ℂ) *
            (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
          g (n, m) =
        ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m) *
          ((Real.sqrt K_G : ℂ) + z_g n) := by
      dsimp only [z_g]
      calc (Real.sqrt K_G : ℂ) *
            (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
          g (n, m)
          = (Real.sqrt K_G : ℂ) *
              (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
              (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec N spacingRatio φ_r n)) *
                (star (ulaSteeringVec M spacingRatio φ_t m) *
                  ulaSteeringVec M spacingRatio φ_t m) * g (n, m) := by
                rw [har, hat, one_mul, one_mul]
        _ = ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m) *
              ((Real.sqrt K_G : ℂ) +
                star (ulaSteeringVec N spacingRatio φ_r n) *
                  ulaSteeringVec M spacingRatio φ_t m * g (n, m)) := by ring
    rw [hg_fac]
    simp only [star_mul', star_add, star_star, star_ofReal', loSCouplingUnit, u_g, losUserVec_apply]
    ring
  rw [hsum]
  congr 1
  dsimp only [a_g]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have h1 :
      (∑ x : Fin N,
        (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec M spacingRatio φ_t m *
          (star (loSCouplingUnit N spacingRatio φ_r (φ_u k) θ x) * (Real.sqrt K_G : ℂ))) =
        (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec M spacingRatio φ_t m *
          ((Real.sqrt K_G : ℂ) * effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ) := by
    have hsum_star :
        ∑ n : Fin N, star (loSCouplingUnit N spacingRatio φ_r (φ_u k) θ n) =
          effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ := by
      rw [← star_sum, sum_loSCouplingUnit, star_star]
    rw [← hsum_star, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
  have h2 :
      (∑ x : Fin N,
        (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec M spacingRatio φ_t m *
          (star (loSCouplingUnit N spacingRatio φ_r (φ_u k) θ x) * star (z_g x))) =
        (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec M spacingRatio φ_t m *
          ∑ n : Fin N, star (loSCouplingUnit N spacingRatio φ_r (φ_u k) θ n) * star (z_g n) := by
    rw [Finset.mul_sum]
  rw [h1, h2]

/-- Affine decomposition of `normCascadedEntry` in the BS-to-RIS matrix column. -/
lemma normCascadedEntry_eq_add_lin_g
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ)
    (g : Fin N × Fin M → ℂ) (h : Fin K → Fin N → ℂ) (k : Fin K) (m : Fin M) :
    let v : Fin N → ℂ := fun n ↦
      (Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) + star (h k n)
    let β_h : ℂ :=
      (Real.sqrt K_G : ℂ) *
        ∑ n : Fin N, v n * Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n
    let w_h : Fin N → ℂ := fun n ↦ v n * Complex.exp (θ n * Complex.I)
    normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m =
      β_h * star (ulaSteeringVec M spacingRatio φ_t m) + ∑ n : Fin N, w_h n * g (n, m) := by
  intro v β_h w_h
  rw [normCascadedEntry]
  dsimp only [v, β_h, w_h]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-! ### Moment Calculations on the Canonical Product Measure -/

/-- Conditional expectation over `G` of the product of two normalized cascaded entries. -/
lemma integral_g_col_mul_conj_normCascadedEntry
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (h : Fin K → Fin N → ℂ) (k i : Fin K) (m : Fin M) :
    let v := fun j (n : Fin N) ↦
      (Real.sqrt (K_u j) : ℂ) * star (losUserVec N spacingRatio (φ_u j) n) + star (h j n)
    let β_h := fun j ↦
      (Real.sqrt K_G : ℂ) *
        ∑ n : Fin N, v j n * Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n
    ∫ g : Fin N × Fin M → ℂ,
        normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m *
          star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h i m)
        ∂stdMatMeasure N M =
      β_h k * star (β_h i) + ∑ n : Fin N, v k n * star (v i n) := by
  intro v β_h
  let w_h := fun j (n : Fin N) ↦ v j n * Complex.exp (θ n * Complex.I)
  have heq :
      (fun g : Fin N × Fin M → ℂ ↦
        normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m *
          star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h i m)) =
      fun g : Fin N × Fin M → ℂ ↦
        (β_h k * star (ulaSteeringVec M spacingRatio φ_t m) + ∑ n, w_h k n * g (n, m)) *
          star (β_h i * star (ulaSteeringVec M spacingRatio φ_t m) + ∑ n, w_h i n * g (n, m)) := by
    ext g
    rw [normCascadedEntry_eq_add_lin_g spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m,
      normCascadedEntry_eq_add_lin_g spacingRatio φ_r φ_t φ_u θ K_G K_u g h i m]
  rw [heq]
  refine ((hasLaw_col_stdMatMeasure N M m).integral_comp
      (integrable_add_lin_mul_conj_std _ _ (w_h k) (w_h i)).aestronglyMeasurable).trans ?_
  rw [stdVecMeasure_def]
  rw [integral_add_lin_mul_conj_std]
  have hat := star_mul_ulaSteeringVec_apply M spacingRatio φ_t m
  have h1 :
      (β_h k * star (ulaSteeringVec M spacingRatio φ_t m)) *
        star (β_h i * star (ulaSteeringVec M spacingRatio φ_t m)) = β_h k * star (β_h i) := by
    calc (β_h k * star (ulaSteeringVec M spacingRatio φ_t m)) *
          star (β_h i * star (ulaSteeringVec M spacingRatio φ_t m))
        = β_h k * star (β_h i) *
            (star (ulaSteeringVec M spacingRatio φ_t m) * ulaSteeringVec M spacingRatio φ_t m) := by
            simp only [star_mul', star_star]; ring
      _ = β_h k * star (β_h i) := by rw [hat, mul_one]
  have h2 : ∑ n : Fin N, w_h k n * star (w_h i n) = ∑ n : Fin N, v k n * star (v i n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have he :
        Complex.exp ((θ n : ℂ) * Complex.I) * star (Complex.exp ((θ n : ℂ) * Complex.I)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_real_mul_I,
        one_pow, Complex.ofReal_one]
    dsimp only [w_h]
    calc v k n * Complex.exp ((θ n : ℂ) * Complex.I) *
          star (v i n * Complex.exp ((θ n : ℂ) * Complex.I))
        = v k n * star (v i n) *
            (Complex.exp ((θ n : ℂ) * Complex.I) * star (Complex.exp ((θ n : ℂ) * Complex.I))) := by
            simp only [star_mul']; ring
      _ = v k n * star (v i n) := by rw [he, mul_one]
  rw [h1, h2]

/-- Conditional expectation over `H` of `‖normCascadedEntry ...‖ ^ 2`. -/
lemma integral_h_norm_sq_normCascadedEntry
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (hKu : ∀ k, 0 ≤ K_u k)
    (g : Fin N × Fin M → ℂ) (k : Fin K) (m : Fin M) :
    ∫ h : Fin K → Fin N → ℂ,
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m‖ ^ 2
        ∂stdUsersMeasure N K =
      K_u k *
          ‖(Real.sqrt K_G : ℂ) * star (effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ) +
            ∑ n : Fin N, loSCouplingUnit N spacingRatio φ_r (φ_u k) θ n *
              (star (ulaSteeringVec N spacingRatio φ_r n) *
                ulaSteeringVec M spacingRatio φ_t m * g (n, m))‖ ^ 2 +
        ∑ n : Fin N,
          ‖(Real.sqrt K_G : ℂ) +
            star (ulaSteeringVec N spacingRatio φ_r n) *
              ulaSteeringVec M spacingRatio φ_t m * g (n, m)‖ ^ 2 := by
  let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
  let c_u : Fin N → ℂ := loSCouplingUnit N spacingRatio φ_r (φ_u k) θ
  let z_g : Fin N → ℂ := fun n ↦
    star (ulaSteeringVec N spacingRatio φ_r n) * ulaSteeringVec M spacingRatio φ_t m * g (n, m)
  let a_g : ℂ :=
    (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec M spacingRatio φ_t m *
      ((Real.sqrt K_G : ℂ) * ψ k + ∑ n : Fin N, star (c_u n) * star (z_g n))
  let u_g : Fin N → ℂ := fun n ↦
    star (Complex.exp (θ n * Complex.I)) * star (ulaSteeringVec N spacingRatio φ_r n) *
      ulaSteeringVec M spacingRatio φ_t m * ((Real.sqrt K_G : ℂ) + star (z_g n))
  have hZ_eq :
      (fun h : Fin K → Fin N → ℂ ↦
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m‖ ^ 2) =
      fun h : Fin K → Fin N → ℂ ↦ ‖a_g + ∑ n : Fin N, u_g n * h k n‖ ^ 2 := by
    ext h
    rw [← norm_star (normCascadedEntry _ _ _ _ _ _ _ g h k m),
      normCascadedEntry_eq_add_lin_h spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m]
  rw [hZ_eq]
  refine ((hasLaw_eval_stdUsersMeasure N K k).integral_comp
      (integrable_norm_sq_add_lin_std a_g u_g).aestronglyMeasurable).trans ?_
  rw [stdVecMeasure_def]
  rw [integral_norm_sq_add_lin_std a_g u_g]
  have ha_norm :
      ‖a_g‖ ^ 2 = K_u k * ‖(Real.sqrt K_G : ℂ) * star (ψ k) + ∑ n : Fin N, c_u n * z_g n‖ ^ 2 := by
    have hconj :
        star ((Real.sqrt K_G : ℂ) * star (ψ k) + ∑ n : Fin N, c_u n * z_g n) =
          (Real.sqrt K_G : ℂ) * ψ k + ∑ n : Fin N, star (c_u n) * star (z_g n) := by
      simp [star_add, star_sum, star_mul']
    dsimp only [a_g]
    rw [← hconj, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ulaSteeringVec_apply, mul_one, mul_pow,
      Real.sq_sqrt (hKu k), norm_star]
  have hu_norm (n : Fin N) : ‖u_g n‖ ^ 2 = ‖(Real.sqrt K_G : ℂ) + z_g n‖ ^ 2 := by
    have hconj : star ((Real.sqrt K_G : ℂ) + z_g n) = (Real.sqrt K_G : ℂ) + star (z_g n) := by
      simp [star_add]
    dsimp only [u_g]
    rw [← hconj, norm_mul, norm_mul, norm_mul, norm_star, norm_exp_real_mul_I, norm_star,
      norm_ulaSteeringVec_apply, norm_ulaSteeringVec_apply, norm_star]
    ring
  rw [ha_norm]; simp_rw [hu_norm]; dsimp only [ψ, c_u, z_g]

/-- Phase-twisted column law of `stdMatMeasure`. -/
lemma hasLaw_twistedCol_stdMatMeasure (M N : ℕ) (spacingRatio φ_r φ_t : ℝ) (m : Fin M) :
    HasLaw (fun g : Fin N × Fin M → ℂ ↦ fun n : Fin N ↦
        (star (ulaSteeringVec N spacingRatio φ_r n) * ulaSteeringVec M spacingRatio φ_t m) *
          g (n, m))
      (stdVecMeasure N) (stdMatMeasure N M) := by
  let w_g : Fin N → ℂ := fun n ↦
    star (ulaSteeringVec N spacingRatio φ_r n) * ulaSteeringVec M spacingRatio φ_t m
  have hw_g (n : Fin N) : ‖w_g n‖ = 1 := by
    rw [norm_mul, norm_star, norm_ulaSteeringVec_apply, norm_ulaSteeringVec_apply, one_mul]
  exact (hasLaw_phaseTwist_stdVecMeasure N w_g hw_g).comp (hasLaw_col_stdMatMeasure N M m)

/-- Exact second moment of `normCascadedEntry` on the canonical product measure. -/
lemma integral_norm_sq_normCascadedEntry
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (k : Fin K) (m : Fin M) :
    ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2
        ∂((stdMatMeasure N M).prod (stdUsersMeasure N K)) =
      K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
        N * (K_G + K_u k + 1) := by
  let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
  let c_u : Fin N → ℂ := loSCouplingUnit N spacingRatio φ_r (φ_u k) θ
  have hcol_law := hasLaw_twistedCol_stdMatMeasure M N spacingRatio φ_r φ_t m
  rw [integral_prod
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2)
      ((memLp_two_norm_sq_normCascadedEntry_prod
        spacingRatio φ_r φ_t φ_u θ K_G K_u k m).integrable (by norm_num))]
  simp_rw [integral_h_norm_sq_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKu _ k m]
  let a₀ : ℂ := (Real.sqrt K_G : ℂ) * star (ψ k)
  let e : Fin N → Fin N → ℂ := fun n r ↦ if r = n then 1 else 0
  have he_sum (n : Fin N) (z : Fin N → ℂ) : ∑ r, e n r * z r = z n := by
    rw [Finset.sum_eq_single n]; · simp [e]
    · intro b _ hb; simp [e, hb]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have hint1 : Integrable (fun z : Fin N → ℂ ↦ K_u k * ‖a₀ + ∑ n, c_u n * z n‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) :=
    (integrable_norm_sq_add_lin_std a₀ c_u).const_mul _
  have hint2_n (n : Fin N) :
      Integrable (fun z : Fin N → ℂ ↦ ‖(Real.sqrt K_G : ℂ) + z n‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    have heq : (fun z : Fin N → ℂ ↦ ‖(Real.sqrt K_G : ℂ) + z n‖ ^ 2) =
        fun z : Fin N → ℂ ↦ ‖(Real.sqrt K_G : ℂ) + ∑ r, e n r * z r‖ ^ 2 := by
      ext z; rw [he_sum]
    rw [heq]; exact integrable_norm_sq_add_lin_std (Real.sqrt K_G : ℂ) (e n)
  have hint2 : Integrable (fun z : Fin N → ℂ ↦ ∑ n, ‖(Real.sqrt K_G : ℂ) + z n‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) :=
    integrable_finsetSum Finset.univ fun n _ ↦ hint2_n n
  refine (hcol_law.integral_comp (hint1.fun_add hint2).aestronglyMeasurable).trans ?_
  rw [stdVecMeasure_def]
  rw [integral_add hint1 hint2, integral_const_mul, integral_norm_sq_add_lin_std,
    integral_finsetSum Finset.univ fun n _ ↦ hint2_n n]
  have hsingle (n : Fin N) :
      ∫ z : Fin N → ℂ, ‖(Real.sqrt K_G : ℂ) + z n‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ) =
      K_G + 1 := by
    have heq : (fun z : Fin N → ℂ ↦ ‖(Real.sqrt K_G : ℂ) + z n‖ ^ 2) =
        fun z : Fin N → ℂ ↦ ‖(Real.sqrt K_G : ℂ) + ∑ r, e n r * z r‖ ^ 2 := by
      ext z; rw [he_sum]
    rw [heq, integral_norm_sq_add_lin_std]
    have hnorm : ‖(Real.sqrt K_G : ℂ)‖ ^ 2 = K_G := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hKG]
    have he_sq : ∑ r, ‖e n r‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single n]; · simp [e]
      · intro b _ hb; simp [e, hb]
      · intro hn; exact absurd (Finset.mem_univ n) hn
    rw [hnorm, he_sq]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ha_sq : ‖a₀‖ ^ 2 = K_G * ‖ψ k‖ ^ 2 := by
    dsimp only [a₀]; rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, mul_pow, Real.sq_sqrt hKG]
  have hc_sum : ∑ n : Fin N, ‖c_u n‖ ^ 2 = N := by
    simp [c_u, norm_loSCouplingUnit, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_fin]
  rw [ha_sq, hc_sum]; ring

private lemma integral_h_norm_pow_four_normCascadedEntry
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (hKu : ∀ k, 0 ≤ K_u k)
    (g : Fin N × Fin M → ℂ) (k : Fin K) (m : Fin M) :
    let ψ_k := effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ
    let c_u : Fin N → ℂ := loSCouplingUnit N spacingRatio φ_r (φ_u k) θ
    let z_g : Fin N → ℂ := fun n ↦
      (star (ulaSteeringVec N spacingRatio φ_r n) * ulaSteeringVec M spacingRatio φ_t m) *
        g (n, m)
    let a₀ : ℂ := (Real.sqrt K_G : ℂ) * star ψ_k
    ∫ h : Fin K → Fin N → ℂ,
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m‖ ^ 4
        ∂stdUsersMeasure N K =
      (K_u k) ^ 2 *
          (‖a₀ + ∑ n : Fin N, c_u n * z_g n‖ ^ 2 * ‖a₀ + ∑ n : Fin N, c_u n * z_g n‖ ^ 2) +
        2 * K_u k * (‖a₀ + ∑ n : Fin N, c_u n * z_g n‖ ^ 2 *
          ∑ n, ‖(Real.sqrt K_G : ℂ) + z_g n‖ ^ 2) +
        2 * K_u k * (‖a₀ + ∑ n : Fin N, c_u n * z_g n‖ ^ 2 *
          ∑ n, ‖(Real.sqrt K_G : ℂ) + z_g n‖ ^ 2) +
        2 * (∑ n, ‖(Real.sqrt K_G : ℂ) + z_g n‖ ^ 2) ^ 2 := by
  intro ψ_k c_u z_g a₀
  let a_g : ℂ :=
    (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec M spacingRatio φ_t m *
      ((Real.sqrt K_G : ℂ) * ψ_k + ∑ n : Fin N, star (c_u n) * star (z_g n))
  let u_g : Fin N → ℂ := fun n ↦
    star (Complex.exp (θ n * Complex.I)) * star (ulaSteeringVec N spacingRatio φ_r n) *
      ulaSteeringVec M spacingRatio φ_t m * ((Real.sqrt K_G : ℂ) + star (z_g n))
  have hZ_eq :
      (fun h : Fin K → Fin N → ℂ ↦
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m‖ ^ 4) =
      fun h : Fin K → Fin N → ℂ ↦ ‖a_g + ∑ n : Fin N, u_g n * h k n‖ ^ 4 := by
    ext h
    rw [← norm_star (normCascadedEntry _ _ _ _ _ _ _ g h k m),
      normCascadedEntry_eq_add_lin_h spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m]
  have h4_eq : (fun v : Fin N → ℂ ↦ ‖a_g + ∑ n, u_g n * v n‖ ^ 4) =
      fun v ↦ ‖a_g + ∑ n, u_g n * v n‖ ^ 2 * ‖a_g + ∑ n, u_g n * v n‖ ^ 2 := by
    ext v; ring
  have hint_v :
      Integrable (fun v : Fin N → ℂ ↦ ‖a_g + ∑ n, u_g n * v n‖ ^ 4) (stdVecMeasure N) := by
    rw [stdVecMeasure_def]; rw [h4_eq]
    exact integrable_norm_sq_mul_norm_sq_add_lin_std a_g a_g u_g u_g
  rw [hZ_eq]
  refine ((hasLaw_eval_stdUsersMeasure N K k).integral_comp
    hint_v.aestronglyMeasurable).trans ?_
  rw [stdVecMeasure_def]
  rw [h4_eq, integral_norm_sq_mul_norm_sq_add_lin_std]
  have ha_norm : ‖a_g‖ ^ 2 = K_u k * ‖a₀ + ∑ n : Fin N, c_u n * z_g n‖ ^ 2 := by
    have hconj :
        star (a₀ + ∑ n : Fin N, c_u n * z_g n) =
          (Real.sqrt K_G : ℂ) * ψ_k + ∑ n : Fin N, star (c_u n) * star (z_g n) := by
      dsimp only [a₀]; simp [star_add, star_sum, star_mul']
    dsimp only [a_g]
    rw [← hconj, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ulaSteeringVec_apply, mul_one, mul_pow,
      Real.sq_sqrt (hKu k), norm_star]
  have hu_norm (n : Fin N) : ‖u_g n‖ ^ 2 = ‖(Real.sqrt K_G : ℂ) + z_g n‖ ^ 2 := by
    have hconj : star ((Real.sqrt K_G : ℂ) + z_g n) = (Real.sqrt K_G : ℂ) + star (z_g n) := by
      simp [star_add]
    dsimp only [u_g]
    rw [← hconj, norm_mul, norm_mul, norm_mul, norm_star, norm_exp_real_mul_I, norm_star,
      norm_ulaSteeringVec_apply, norm_ulaSteeringVec_apply, norm_star]; ring
  have hre_self :
      (a_g * star a_g * ∑ n, u_g n * star (u_g n)).re = ‖a_g‖ ^ 2 * ∑ n, ‖u_g n‖ ^ 2 := by
    have h1 : a_g * star a_g = ((‖a_g‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : ∑ n, u_g n * star (u_g n) = ((∑ n, ‖u_g n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm_self : ‖∑ n, u_g n * star (u_g n)‖ ^ 2 = (∑ n, ‖u_g n‖ ^ 2) ^ 2 := by
    have h2 : ∑ n, u_g n * star (u_g n) = ((∑ n, ‖u_g n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hre_self, hnorm_self, ha_norm]; simp_rw [hu_norm]; ring

/-- Exact fourth moment of `normCascadedEntry` on the canonical product measure. -/
lemma integral_norm_pow_four_normCascadedEntry
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (k : Fin K) (m : Fin M) :
    ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 4
        ∂((stdMatMeasure N M).prod (stdUsersMeasure N K)) =
      (K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2) ^ 2 +
        4 * K_G * K_u k * N * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 *
          (K_G + K_u k + 1) +
        8 * K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
        2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
        2 * N * (2 * K_G + 2 * K_u k + 1) := by
  let Z := normCascadedEntry (M := M) spacingRatio φ_r φ_t φ_u θ K_G K_u
  let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
  let c_u : Fin N → ℂ := loSCouplingUnit N spacingRatio φ_r (φ_u k) θ
  have hcol_law := hasLaw_twistedCol_stdMatMeasure M N spacingRatio φ_r φ_t m
  rw [integral_prod (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦ ‖Z gh.1 gh.2 k m‖ ^ 4)
      ((memLp_four_normCascadedEntry_prod
        spacingRatio φ_r φ_t φ_u θ K_G K_u k m).integrable_norm_pow (by norm_num))]
  dsimp only [Z]
  simp_rw [integral_h_norm_pow_four_normCascadedEntry
    spacingRatio φ_r φ_t φ_u θ K_G K_u hKu _ k m]
  refine (hcol_law.integral_comp
    (integrable_stdVec_two_lin_quad
      K_G ((K_u k) ^ 2) (2 * K_u k) (2 * K_u k) 2 (ψ k) (ψ k) c_u c_u).aestronglyMeasurable).trans
    ?_
  rw [integral_stdVec_two_lin_quad K_G hKG ((K_u k) ^ 2) (2 * K_u k) (2 * K_u k) 2
      (ψ k) (ψ k) c_u c_u (norm_loSCouplingUnit N spacingRatio φ_r (φ_u k) θ)
      (norm_loSCouplingUnit N spacingRatio φ_r (φ_u k) θ)
      (by rw [← star_sum, sum_loSCouplingUnit, star_star])
      (by rw [← star_sum, sum_loSCouplingUnit, star_star])]
  have hc_dot : ∑ n : Fin N, c_u n * star (c_u n) = (N : ℂ) := by
    have h1 (n : Fin N) : c_u n * star (c_u n) = (1 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_loSCouplingUnit, one_pow, Complex.ofReal_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hre : (ψ k * star (ψ k) * (N : ℂ)).re = N * ‖ψ k‖ ^ 2 := by
    have hm : ψ k * star (ψ k) * (N : ℂ) = ((N * ‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]; push_cast; ring
    rw [hm, Complex.ofReal_re]
  have hnorm_N : ‖(N : ℂ)‖ ^ 2 = (N : ℝ) ^ 2 := by rw [Complex.norm_natCast]
  rw [hc_dot, hre, hnorm_N]; ring

end Helpers

end Papers.arxiv_2103_08871
