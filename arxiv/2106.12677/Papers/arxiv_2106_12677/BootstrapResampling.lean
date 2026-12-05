module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Resampling.Bootstrap
public import Papers.arxiv_2106_12677.RegularityZEstimator

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conditional Bootstrap CLTs, Bootstrap Uniform LLN, and Z-Estimator Consistency

Formalization under standard Lean axioms of Theorem `\ref{bootstrap}`
(`haart_infection_opt_arxiv.tex`) for Judith J. Lok, *Optimal estimation of coarse structural
nested mean models with application to initiating ART in HIV infected patients*
(`arXiv:2106.12677`).

## Source correspondence
* `haart_infection_opt_arxiv.tex` Theorem `\ref{bootstrap}`: `empCovMat`, `empCovMat_def`,
  `empCovMat_apply`, `empCovMat_posSemidef`, `bootstrapSampleLaw_nonempty_congr`,
  `bootstrapLaw_nonempty_congr`, `measurable_sampleAvgFin`, `bootstrapSampleLaw_map_comp`,
  `clmToVecCLM`, `clmToVecCLM_def`, `clmToVecCLM_apply`, `norm_clmToVecCLM_apply_le`,
  `clm_opNorm_lt_of_clmToVecCLM_lt`, `efronBootstrapScore_tendstoInDistribution_of_array`,
  `ae_efronBootstrapScore_tendstoInDistribution_of_iid`,
  `multiplierBootstrap_tendstoInDistribution_of_lindeberg`,
  `multiplierBootstrap_scalar_tendstoInDistribution_lyapunov`, `bootstrap_uniform_lln_in_prob`,
  `bootstrap_zEstimator_huber_sandwich_of_path`, `kolmogorovCdfDist_eq_sSup_rat`,
  `cdf_bootstrapLaw_measurable`, `bootstrap_kolmogorovCdfDist_tendstoInMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

namespace Papers.arxiv_2106_12677

/-! ### 1. Conditional Bootstrap CLTs, Bootstrap Uniform LLN, and Z-Estimator Consistency -/

section BootstrapConsistency

/-- Empirical covariance matrix of a finite sample `x : κ → EuclideanSpace ℝ (Fin d)`. -/
def empCovMat {κ : Type*} [Fintype κ] [Nonempty κ] {d : ℕ}
    (x : κ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.covMatrix (TauCeti.Probability.empiricalMeasureOfFintype x :
    Measure (EuclideanSpace ℝ (Fin d)))

/-- Explicit formula for `empCovMat` via `TauCeti.covMatrix` of the empirical measure. -/
lemma empCovMat_def {κ : Type*} [Fintype κ] [Nonempty κ] {d : ℕ}
    (x : κ → EuclideanSpace ℝ (Fin d)) :
    empCovMat x = TauCeti.covMatrix (TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure (EuclideanSpace ℝ (Fin d))) := rfl

/-- Entrywise formula for `empCovMat` as the covariance matrix entry of the empirical measure. -/
@[simp, grind =]
lemma empCovMat_apply {κ : Type*} [Fintype κ] [Nonempty κ] {d : ℕ}
    (x : κ → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    empCovMat x a b = TauCeti.covMatrix (TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure (EuclideanSpace ℝ (Fin d))) a b := rfl

private lemma empCovMat_nonempty_congr {κ : Type*} [Fintype κ] {d : ℕ}
    (h₁ h₂ : Nonempty κ) (x : κ → EuclideanSpace ℝ (Fin d)) :
    @empCovMat κ _ h₁ d x = @empCovMat κ _ h₂ d x := by
  cases Subsingleton.elim h₁ h₂; rfl

/-- Proof irrelevance of the `Nonempty κ` instance in `bootstrapSampleLaw`. -/
lemma bootstrapSampleLaw_nonempty_congr {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (h₁ h₂ : Nonempty κ) (x : κ → α) :
    @bootstrapSampleLaw ι _ κ α _ h₁ _ x = @bootstrapSampleLaw ι _ κ α _ h₂ _ x := by
  cases Subsingleton.elim h₁ h₂; rfl

/-- Proof irrelevance of the `Nonempty κ` instance in `bootstrapLaw`. -/
lemma bootstrapLaw_nonempty_congr {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [MeasurableSpace β] (h₁ h₂ : Nonempty κ) (T : (ι → α) → β)
    (x : κ → α) :
    @bootstrapLaw ι _ κ α β _ h₁ _ _ T x = @bootstrapLaw ι _ κ α β _ h₂ _ _ T x := by
  cases Subsingleton.elim h₁ h₂; rfl

/-- Measurability of the finite-sample average `y ↦ sampleAvgFin f y` on product spaces. -/
lemma measurable_sampleAvgFin {κ E F : Type*} [Fintype κ] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : E → F} (hf : Measurable f) :
    Measurable (fun y : κ → E ↦ sampleAvgFin f y) := by
  simp_rw [sampleAvgFin_def]
  exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    hf.comp (measurable_pi_apply i)).const_smul (((Fintype.card κ : ℕ) : ℝ)⁻¹)

private lemma memLp_two_empiricalMeasureOfFintype {κ α F : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {f : α → F} (hf : StronglyMeasurable f) (x : κ → α) :
    MemLp f 2 (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  classical
  let C := Finset.univ.sup' Finset.univ_nonempty fun i : κ ↦ ‖f (x i)‖
  have hs : MeasurableSet {a : α | ¬ ‖f a‖ ≤ C} :=
    (measurableSet_le hf.measurable.norm measurable_const).compl
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_iff, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  exact Finset.induction_on Finset.univ (by simp) fun i t hi ih ↦ by
    rw [Finset.sum_insert hi, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem (not_not.mpr (Finset.le_sup' (fun j ↦ ‖f (x j)‖)
        (Finset.mem_univ i))), mul_zero, zero_add, ih]

/-- Positive semidefiniteness of the empirical covariance matrix `empCovMat x`. -/
lemma empCovMat_posSemidef {κ : Type*} [Fintype κ] [Nonempty κ] {d : ℕ}
    (x : κ → EuclideanSpace ℝ (Fin d)) : (empCovMat x).PosSemidef :=
  TauCeti.posSemidef_covMatrix _
    (memLp_two_empiricalMeasureOfFintype continuous_id.stronglyMeasurable x)

private lemma integral_eval_bootstrapSampleLaw {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : κ → α) {f : α → E} (hf : StronglyMeasurable f) (i : ι) :
    ∫ y : ι → α, f (y i) ∂bootstrapSampleLaw ι x =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ j : κ, f (x j) := by
  rw [bootstrapSampleLaw_eq_pi,
    ← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    (measurePreserving_eval
      (fun _ : ι ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)) i).map_eq,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hf]

private lemma empCovMat_apply_eq {κ : Type*} [Fintype κ] [Nonempty κ] {d : ℕ}
    (x : κ → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    empCovMat x a b = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ,
      (x i a - sampleAvgFin id x a) * (x i b - sampleAvgFin id x b) := by
  let μx := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
  have hmean (c : Fin d) : ∫ z, z c ∂μx = sampleAvgFin id x c := by
    change ∫ z, (EuclideanSpace.proj (𝕜 := ℝ) c) z ∂μx = _
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
      (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.stronglyMeasurable,
      sampleAvgFin_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]; rfl
  rw [empCovMat_def, TauCeti.covMatrix_apply, covariance, hmean a, hmean b,
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      (f := fun ω : EuclideanSpace ℝ (Fin d) ↦
        (ω a - sampleAvgFin id x a) * (ω b - sampleAvgFin id x b))
      ((((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.sub continuous_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.sub continuous_const)).stronglyMeasurable),
    smul_eq_mul]

/-- Triangular-array Efron nonparametric bootstrap central limit theorem. -/
theorem efronBootstrapScore_tendstoInDistribution_of_array {d : ℕ} {m k : ℕ → ℕ}
    (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n) (x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hlind_emp : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ ((m n : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m n),
      if ε * √(k n : ℝ) < ‖x n i - sampleAvgFin id (x n)‖ then
        ‖x n i - sampleAvgFin id (x n)‖ ^ 2 else 0) atTop (𝓝 0))
    (hcov_emp : ∀ a b : Fin d, Tendsto (fun (n : ℕ) ↦
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      empCovMat (x n) a b) atTop (𝓝 (S a b))) :
    TendstoInDistribution (fun (n : ℕ) (y : Fin (k n) → EuclideanSpace ℝ (Fin d)) ↦
        √(k n : ℝ) • (sampleAvgFin id y - sampleAvgFin id (x n))) atTop id
      (fun (n : ℕ) ↦ have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
        bootstrapSampleLaw (Fin (k n)) (x n)) (multivariateGaussian 0 S) := by
  let P : (n : ℕ) → Measure (Fin (k n) → EuclideanSpace ℝ (Fin d)) := fun n ↦
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    bootstrapSampleLaw (Fin (k n)) (x n)
  let μbar (n : ℕ) := sampleAvgFin id (x n)
  let X_boot (n j : ℕ) (y : Fin (k n) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    if h : j < k n then (√(k n : ℝ))⁻¹ • (y ⟨j, h⟩ - μbar n) else 0
  have hprob (n : ℕ) : IsProbabilityMeasure (P n) := by
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    dsimp only [P]; infer_instance
  have hX_meas (n : ℕ) {j : ℕ} (hj : j < k n) : Measurable (X_boot n j) := by
    rw [show X_boot n j = fun y ↦ (√(k n : ℝ))⁻¹ • (y ⟨j, hj⟩ - μbar n) from
      funext fun y ↦ by simp [X_boot, hj]]; fun_prop
  have hsum_eq (n : ℕ) (y : Fin (k n) → EuclideanSpace ℝ (Fin d)) :
      ∑ j ∈ Finset.range (k n), X_boot n j y = √(k n : ℝ) • (sampleAvgFin id y - μbar n) := by
    have hkn : (0 : ℝ) < k n := Nat.cast_pos.mpr (hk n)
    have hs : √(k n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkn).ne'
    rw [← Fin.sum_univ_eq_sum_range (X_boot n · y),
      show ∑ i : Fin (k n), X_boot n i y =
        ∑ i : Fin (k n), (√(k n : ℝ))⁻¹ • (y i - μbar n) from
        Finset.sum_congr rfl fun i _ ↦ by simp [X_boot, i.2]]
    ext a
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply,
      sampleAvgFin_def, smul_eq_mul, Fintype.card_fin, id_eq, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hs, hkn.ne']
    rw [Real.sq_sqrt hkn.le]
  have hLp (n : ℕ) {j : ℕ} (hj : j < k n) : MemLp (X_boot n j) 2 (P n) := by
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    let μx := (TauCeti.Probability.empiricalMeasureOfFintype (x n) :
      Measure (EuclideanSpace ℝ (Fin d)))
    have hm1 := (memLp_two_empiricalMeasureOfFintype (by fun_prop : StronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (√(k n : ℝ))⁻¹ • (z - μbar n))) (x n))
      |>.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (k n) ↦ μx) ⟨j, hj⟩)
    have hpi : Measure.pi (fun _ : Fin (k n) ↦ μx) = P n := by
      dsimp only [P]; rw [bootstrapSampleLaw_eq_pi]
    exact hpi ▸ MemLp.ae_eq (Eventually.of_forall fun y ↦ by simp [X_boot, hj]) hm1
  have hindep (n : ℕ) : iIndepFun ((Finset.range (k n)).restrict (X_boot n)) (P n) := by
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    have hmeas_z : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
        (√(k n : ℝ))⁻¹ • (z - μbar n) := by fun_prop
    have hpi := iIndepFun_pi (μ := fun _ : Fin (k n) ↦
      (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure (EuclideanSpace ℝ (Fin d))))
      (X := fun _ (z : EuclideanSpace ℝ (Fin d)) ↦ (√(k n : ℝ))⁻¹ • (z - μbar n))
      (fun _ ↦ hmeas_z.aemeasurable)
    rw [← bootstrapSampleLaw_eq_pi] at hpi
    let emb : Finset.range (k n) → Fin (k n) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    exact (hpi.precomp hemb).congr fun j ↦
      Eventually.of_forall fun y ↦ by simp [emb, X_boot, Finset.mem_range.mp j.2]
  have hmean (n : ℕ) {j : ℕ} (hj : j < k n) : ∫ y, X_boot n j y ∂P n = 0 := by
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n); dsimp only [P]
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (√(k n : ℝ))⁻¹ • (z - μbar n)
    have hf_sm : StronglyMeasurable f := by fun_prop
    have hX_eq : ∀ y, X_boot n j y = f (y ⟨j, hj⟩) := fun y ↦ by simp [X_boot, hj, f]
    simp_rw [hX_eq]
    rw [integral_eval_bootstrapSampleLaw (ι := Fin (k n)) (x n) hf_sm ⟨j, hj⟩]
    simp only [f, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ (m n), smul_sub, smul_smul, μbar,
      sampleAvgFin_def, id_eq]
    rw [mul_assoc _ (m n : ℝ)⁻¹, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hm n).ne'), mul_one,
      mul_comm, sub_self]
  have hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ ∑ j ∈ Finset.range (k n),
      ∫ y in {y | ε < ‖X_boot n j y‖}, ‖X_boot n j y‖ ^ 2 ∂P n) atTop (𝓝 0) := by
    intro ε hε; refine (hlind_emp ε hε).congr fun n ↦ ?_; symm
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    have hkn : (0 : ℝ) < k n := Nat.cast_pos.mpr (hk n)
    have hsqrt_pos : 0 < √(k n : ℝ) := Real.sqrt_pos.mpr hkn
    rw [Finset.sum_congr rfl (fun j hj ↦ ?_), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hkn.ne', one_mul]
    have hj' := Finset.mem_range.mp hj
    let g := fun z : EuclideanSpace ℝ (Fin d) ↦
      if ε * √(k n : ℝ) < ‖z - μbar n‖ then (k n : ℝ)⁻¹ * ‖z - μbar n‖ ^ 2 else 0
    have hind_eq : {y | ε < ‖X_boot n j y‖}.indicator (fun y ↦ ‖X_boot n j y‖ ^ 2) =
        fun y ↦ g (y ⟨j, hj'⟩) := funext fun y ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, X_boot, hj', ↓reduceDIte,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), g, ← div_eq_inv_mul,
        lt_div_iff₀ hsqrt_pos]
      split_ifs
      · rw [div_pow, Real.sq_sqrt hkn.le, div_eq_inv_mul]
      · rfl
    have hg_sm : StronglyMeasurable g :=
      (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        (by fun_prop) measurable_const).stronglyMeasurable
    rw [← integral_indicator (measurableSet_lt measurable_const (hX_meas n hj').norm), hind_eq]
    dsimp only [P]
    rw [integral_eval_bootstrapSampleLaw (ι := Fin (k n)) (x n) hg_sm ⟨j, hj'⟩, smul_eq_mul,
      Fintype.card_fin]
    simp only [g, μbar]
    rw [mul_left_comm (k n : ℝ)⁻¹, Finset.mul_sum (a := (k n : ℝ)⁻¹)]
    exact congrArg (((m n : ℕ) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring)
  have hcov : ∀ a b : Fin d, Tendsto (fun (n : ℕ) ↦ ∑ j ∈ Finset.range (k n),
      ∫ y, X_boot n j y a * X_boot n j y b ∂P n) atTop (𝓝 (S a b)) := by
    intro a b; refine (hcov_emp a b).congr fun n ↦ ?_; symm
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    have hkn : (0 : ℝ) < k n := Nat.cast_pos.mpr (hk n)
    rw [Finset.sum_congr rfl (fun j hj ↦ ?_), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hkn.ne', one_mul]
    have hj' := Finset.mem_range.mp hj
    let g := fun z : EuclideanSpace ℝ (Fin d) ↦
      (k n : ℝ)⁻¹ * ((z a - μbar n a) * (z b - μbar n b))
    have hfn : (fun y ↦ X_boot n j y a * X_boot n j y b) = fun y ↦ g (y ⟨j, hj'⟩) :=
      funext fun y ↦ by
        simp only [X_boot, hj', ↓reduceDIte, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, g]
        calc ((√(k n : ℝ))⁻¹ * (y ⟨j, hj'⟩ a - μbar n a)) *
              ((√(k n : ℝ))⁻¹ * (y ⟨j, hj'⟩ b - μbar n b))
            = ((√(k n : ℝ)) ^ 2)⁻¹ *
                ((y ⟨j, hj'⟩ a - μbar n a) * (y ⟨j, hj'⟩ b - μbar n b)) := by ring
          _ = _ := by rw [Real.sq_sqrt hkn.le]
    have hg_meas : Measurable g :=
      measurable_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.sub_const _).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.sub_const _))
    dsimp only [P]; rw [hfn, integral_eval_bootstrapSampleLaw (ι := Fin (k n)) (x n)
      hg_meas.stronglyMeasurable ⟨j, hj'⟩, smul_eq_mul, Fintype.card_fin, empCovMat_apply_eq,
      Fintype.card_fin]
    simp only [g, ← Finset.mul_sum]; ring
  rw [show (fun (n : ℕ) (y : Fin (k n) → EuclideanSpace ℝ (Fin d)) ↦
      √(k n : ℝ) • (sampleAvgFin id y - sampleAvgFin id (x n))) =
      fun n y ↦ ∑ j ∈ Finset.range (k n), X_boot n j y from
    funext fun n ↦ funext fun y ↦ (hsum_eq n y).symm]
  exact tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hS
    (fun n j hj ↦ hLp n hj) hindep (fun n j hj ↦ hmean n hj) hlind hcov
    (HasLaw.id (μ := multivariateGaussian 0 S))

private lemma tendsto_integral_indicator_norm_sq_gt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_meas : Measurable Z) (hZ_Lp : MemLp Z 2 μ) :
    Tendsto (fun (M : ℕ) ↦
      ∫ ω', (if (M : ℝ) < ‖Z ω'‖ then ‖Z ω'‖ ^ 2 else 0) ∂μ) atTop (𝓝 0) := by
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun ω' ↦ ‖Z ω'‖ ^ 2)
    (F := fun (M : ℕ) ω' ↦ if (M : ℝ) < ‖Z ω'‖ then ‖Z ω'‖ ^ 2 else 0) (f := fun _ ↦ (0 : ℝ))
    (fun M ↦ ((Measurable.ite (measurableSet_lt measurable_const hZ_meas.norm)
      (hZ_meas.norm.pow_const 2) measurable_const)).aestronglyMeasurable)
    hZ_Lp.norm.integrable_sq (fun M ↦ Eventually.of_forall fun ω' ↦ by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp)
    (Eventually.of_forall fun ω' ↦ by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt ‖Z ω'‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
      dsimp only; rw [ite_eq_right_iff.mpr fun hlt ↦
        absurd (hlt.trans_le (Nat.cast_le.mpr hM |>.trans' hM₀.le)) (lt_irrefl _)])

private lemma efron_lindeberg_tail_of_tendsto {d : ℕ}
    {y : ℕ → EuclideanSpace ℝ (Fin d)} {m₀ : EuclideanSpace ℝ (Fin d)}
    (hmean_vec : Tendsto (fun (n : ℕ) ↦ sampleAvgFin id (fun i : Fin (n + 1) ↦ y i.1))
      atTop (𝓝 m₀))
    (htrunc_tail : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ᶠ (n : ℕ) in atTop,
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        (if (M : ℝ) < ‖y i.1 - m₀‖ then ‖y i.1 - m₀‖ ^ 2 else 0) < δ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
      if ε * √((n + 1 : ℕ) : ℝ) < ‖y i.1 - sampleAvgFin id (fun j : Fin (n + 1) ↦ y j.1)‖
      then ‖y i.1 - sampleAvgFin id (fun j : Fin (n + 1) ↦ y j.1)‖ ^ 2 else 0) atTop (𝓝 0) := by
  intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M, hM_ev⟩ := htrunc_tail (η / 6) (by positivity)
  let Δn (n : ℕ) := ‖sampleAvgFin id (fun i : Fin (n + 1) ↦ y i.1) - m₀‖
  have hΔ_tend : Tendsto Δn atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hmean_vec
  have hsqrt_top : Tendsto (fun (n : ℕ) ↦ ε * √((n + 1 : ℕ) : ℝ) / 2) atTop atTop :=
    (Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).atTop_div_const two_pos
  filter_upwards [hΔ_tend.eventually (ge_mem_nhds zero_lt_one),
    hsqrt_top.eventually (eventually_ge_atTop (max 1 ((M : ℝ) + 1))),
    (by simpa using hΔ_tend.pow 2 : Tendsto (fun n ↦ Δn n ^ 2) atTop (𝓝 0)).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < η / 12)), hM_ev] with n hΔ1 hsqrt_ge hΔ_sq htr
  have hΔ_min : Δn n ≤ ε * √((n + 1 : ℕ) : ℝ) / 2 := hΔ1.trans ((le_max_left _ _).trans hsqrt_ge)
  have hM_le : (M : ℝ) + 1 ≤ ε * √((n + 1 : ℕ) : ℝ) / 2 := (le_max_right _ _).trans hsqrt_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))]
  have hpt (i : Fin (n + 1)) :
      (if ε * √((n + 1 : ℕ) : ℝ) < ‖y i.1 - sampleAvgFin id (fun j : Fin (n + 1) ↦ y j.1)‖
        then ‖y i.1 - sampleAvgFin id (fun j : Fin (n + 1) ↦ y j.1)‖ ^ 2 else 0) ≤
      2 * (if (M : ℝ) < ‖y i.1 - m₀‖ then ‖y i.1 - m₀‖ ^ 2 else 0) + 2 * Δn n ^ 2 := by
    have hnorm : ‖y i.1 - sampleAvgFin id (fun j : Fin (n + 1) ↦ y j.1)‖ ≤ ‖y i.1 - m₀‖ + Δn n :=
      (show y i.1 - sampleAvgFin id (fun j : Fin (n + 1) ↦ y j.1) =
        (y i.1 - m₀) - (sampleAvgFin id (fun j : Fin (n + 1) ↦ y j.1) - m₀) by abel) ▸
          norm_sub_le _ _
    split_ifs with hlt hM
    · nlinarith [sq_nonneg (‖y i.1 - m₀‖ - Δn n)]
    · exfalso; linarith [le_of_not_gt hM]
    · positivity
    · positivity
  calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), _
      ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (2 * (if (M : ℝ) < ‖y i.1 - m₀‖ then ‖y i.1 - m₀‖ ^ 2 else 0) + 2 * Δn n ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 2 * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          if (M : ℝ) < ‖y i.1 - m₀‖ then ‖y i.1 - m₀‖ ^ 2 else 0) + 2 * Δn n ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_add]
        field_simp [(Nat.cast_pos.mpr (Nat.succ_pos n)).ne']
    _ < η := by linarith

private lemma empCovMat_centered_sub {d : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin d))
    (m₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (a b : Fin d) :
    empCovMat (fun i : Fin (n + 1) ↦ y i.1) a b =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (y i.1 a - m₀ a) * (y i.1 b - m₀ b) -
        (sampleAvgFin id (fun i : Fin (n + 1) ↦ y i.1) a - m₀ a) *
          (sampleAvgFin id (fun i : Fin (n + 1) ↦ y i.1) b - m₀ b) := by
  rw [empCovMat_apply_eq, Fintype.card_fin]
  let xbar := sampleAvgFin id (fun i : Fin (n + 1) ↦ y i.1)
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'
  have hZc (c : Fin d) :
      ∑ i : Fin (n + 1), (y i.1 c - m₀ c) = ((n + 1 : ℕ) : ℝ) * (xbar c - m₀ c) := by
    have havg : ∑ i : Fin (n + 1), y i.1 c = ((n + 1 : ℕ) : ℝ) * xbar c := by
      rw [show xbar c = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), y i.1 c by
        simp [xbar, sampleAvgFin_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
          smul_eq_mul],
        ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, havg]; ring
  rw [show ∑ i : Fin (n + 1), (y i.1 a - xbar a) * (y i.1 b - xbar b) =
      ∑ i : Fin (n + 1), (y i.1 a - m₀ a) * (y i.1 b - m₀ b) -
        ((n + 1 : ℕ) : ℝ) * ((xbar a - m₀ a) * (xbar b - m₀ b)) by
    simp_rw [show ∀ i : Fin (n + 1), (y i.1 a - xbar a) * (y i.1 b - xbar b) =
      (y i.1 a - m₀ a) * (y i.1 b - m₀ b) - (y i.1 a - m₀ a) * (xbar b - m₀ b) -
        (xbar a - m₀ a) * (y i.1 b - m₀ b) + (xbar a - m₀ a) * (xbar b - m₀ b) from
          fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hZc a, hZc b]; ring, mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Almost-sure conditional Efron bootstrap CLT under i.i.d. `L²` sampling. -/
theorem ae_efronBootstrapScore_tendstoInDistribution_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hY_meas : ∀ k, Measurable (Y k)) (hY_Lp : MemLp (Y 0) 2 μ) :
    ∀ᵐ ω ∂μ, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦
        √((n + 1 : ℕ) : ℝ) •
          (sampleAvgFin id y - sampleAvgFin id (fun i : Fin (n + 1) ↦ Y i.1 ω)))
      atTop id (fun (n : ℕ) ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Y i.1 ω))
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (Y 0)))) := by
  let S := TauCeti.covMatrix (μ.map (Y 0)); let m₀ := ∫ ω, Y 0 ω ∂μ
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ Y k ω - m₀
  have hZ_Lp : MemLp (Z 0) 2 μ := hY_Lp.sub (memLp_const _)
  have hmean_coord (a : Fin d) : ∀ᵐ ω ∂μ,
      Tendsto (fun (n : ℕ) ↦ sampleAvgFin id (fun i : Fin (n + 1) ↦ Y i.1 ω) a)
        atTop (𝓝 (m₀ a)) := by
    have hs := slln_of_iid hindep hident (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
      ((EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (hY_Lp.integrable one_le_two))
    rw [(EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hY_Lp.integrable one_le_two)] at hs
    refine hs.mono fun ω hω ↦ (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp [sampleAvgFin_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun k ↦ (Y k ω) a), div_eq_inv_mul]
  have hsecond_coord (a b : Fin d) : ∀ᵐ ω ∂μ, Tendsto (fun (n : ℕ) ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), Z i.1 ω a * Z i.1 ω b) atTop (𝓝 (S a b)) := by
    let g := fun z : EuclideanSpace ℝ (Fin d) ↦ (z a - m₀ a) * (z b - m₀ b)
    have hc (c : Fin d) : ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) c) (Y 0 ω) ∂μ = m₀ c :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm (hY_Lp.integrable one_le_two)
    have hcov_eq : ∫ ω, g (Y 0 ω) ∂μ = S a b := by
      rw [show S a b = cov[⇑(EuclideanSpace.proj (𝕜 := ℝ) a),
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) b); μ.map (Y 0)] from TauCeti.covMatrix_apply _ a b,
        covariance_map (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable
          (hY_meas 0).aemeasurable, covariance]
      simp only [Function.comp_apply, hc a, hc b, g]; rfl
    have hg_meas : Measurable g :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.sub measurable_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.sub measurable_const)
    have hs := slln_of_iid hindep hident (g := g) hg_meas
      ((hZ_Lp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) a)).integrable_mul
        (hZ_Lp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) b)))
    rw [hcov_eq] at hs
    refine hs.mono fun ω hω ↦ (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp [Fin.sum_univ_eq_sum_range (fun k ↦ g (Y k ω)), g, Z, div_eq_inv_mul]
  have htrunc_ae (M : ℕ) : ∀ᵐ ω ∂μ, Tendsto (fun (n : ℕ) ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1), if (M : ℝ) < ‖Z i.1 ω‖ then ‖Z i.1 ω‖ ^ 2 else 0)
      atTop (𝓝 (∫ ω', (if (M : ℝ) < ‖Z 0 ω'‖ then ‖Z 0 ω'‖ ^ 2 else 0) ∂μ)) := by
    let h := fun z : EuclideanSpace ℝ (Fin d) ↦ if (M : ℝ) < ‖z - m₀‖ then ‖z - m₀‖ ^ 2 else 0
    have hh_m : Measurable h := Measurable.ite
      (measurableSet_lt measurable_const (measurable_id.sub_const _).norm)
      ((measurable_id.sub_const _).norm.pow_const 2) measurable_const
    refine (slln_of_iid hindep hident hh_m ((hZ_Lp.norm.integrable_sq).mono'
      (hh_m.comp (hY_meas 0)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        simp only [h, Z]
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp)))
      |>.mono fun ω hω ↦ (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp [Fin.sum_univ_eq_sum_range (fun k ↦ h (Y k ω)), h, Z, div_eq_inv_mul]
  filter_upwards [ae_all_finset Finset.univ fun a _ ↦ hmean_coord a,
    ae_all_finset Finset.univ fun a _ ↦ ae_all_finset Finset.univ fun b _ ↦ hsecond_coord a b,
    ae_all_iff.mpr htrunc_ae] with ω hmean_ω hsec_ω htrunc_ω
  have hhlind := efron_lindeberg_tail_of_tendsto (y := fun k ↦ Y k ω)
    (tendsto_euclidean_of_coord fun a ↦ hmean_ω a (Finset.mem_univ a)) fun δ hδ ↦ by
      obtain ⟨M, hM⟩ := ((tendsto_integral_indicator_norm_sq_gt ((hY_meas 0).sub_const _)
        hZ_Lp).eventually (gt_mem_nhds hδ)).exists
      exact ⟨M, (htrunc_ω M).eventually (gt_mem_nhds hM)⟩
  have hhcov : ∀ a b : Fin d, Tendsto (fun (n : ℕ) ↦
      have : Nonempty (Fin (n + 1)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos n)
      empCovMat (fun i : Fin (n + 1) ↦ Y i.1 ω) a b) atTop (𝓝 (S a b)) := fun a b ↦ by
    simp_rw [fun n ↦ empCovMat_nonempty_congr (Fin.pos_iff_nonempty.mp (Nat.succ_pos n))
      inferInstance (fun i : Fin (n + 1) ↦ Y i.1 ω), empCovMat_centered_sub (fun k ↦ Y k ω) m₀]
    simpa [Z, PiLp.sub_apply, sub_self, mul_zero, sub_zero] using
      (hsec_ω a (Finset.mem_univ a) b (Finset.mem_univ b)).sub
        (((hmean_ω a (Finset.mem_univ a)).sub_const (m₀ a)).mul
          ((hmean_ω b (Finset.mem_univ b)).sub_const (m₀ b)))
  have hres := efronBootstrapScore_tendstoInDistribution_of_array (m := fun n ↦ n + 1)
    (k := fun n ↦ n + 1) (fun _ ↦ Nat.succ_pos _) (fun _ ↦ Nat.succ_pos _)
    (fun _ i ↦ Y i.1 ω) (S := S) (posSemidef_covMatrix_map hY_Lp) hhlind hhcov
  have heq_m (n : ℕ) :
      (have : Nonempty (Fin (n + 1)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _)
      bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Y i.1 ω)) =
      bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Y i.1 ω) :=
    bootstrapSampleLaw_nonempty_congr (Fin.pos_iff_nonempty.mp (Nat.succ_pos n)) inferInstance _
  exact
    { forall_aemeasurable := fun n ↦ by rw [← heq_m n]; exact hres.forall_aemeasurable n
      aemeasurable_limit := hres.aemeasurable_limit
      tendsto := hres.tendsto.congr fun n ↦ Subtype.ext (congrArg (Measure.map
        (fun y ↦ √((n + 1 : ℕ) : ℝ) • (sampleAvgFin id y -
          sampleAvgFin id (fun i : Fin (n + 1) ↦ Y i.1 ω)))) (heq_m n)) }

/-- Multivariate multiplier bootstrap central limit theorem via the triangular-array Lindeberg–
Feller central limit theorem. -/
theorem multiplierBootstrap_tendstoInDistribution_of_lindeberg {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ℕ} {k : ℕ → ℕ} {W : ∀ n, ℕ → Ω n → ℝ}
    {z : ℕ → ℕ → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hW_Lp : ∀ n, ∀ j < k n, MemLp (W n j) 2 (P n))
    (hW_indep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (W n)) (P n))
    (hW_mean : ∀ n, ∀ j < k n, ∫ ω, W n j ω ∂P n = 1)
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ ∑ j ∈ Finset.range (k n),
      ∫ ω in {ω | ε < |(k n : ℝ)⁻¹ ^ (1 / 2 : ℝ) * (W n j ω - 1) * ‖z n j‖|},
        (k n : ℝ)⁻¹ * (W n j ω - 1) ^ 2 * ‖z n j‖ ^ 2 ∂P n) atTop (𝓝 0))
    (hcov : ∀ a b : Fin d, Tendsto (fun (n : ℕ) ↦ ∑ j ∈ Finset.range (k n),
      ∫ ω, ((k n : ℝ)⁻¹ * (W n j ω - 1) ^ 2) * (z n j a * z n j b) ∂P n) atTop (𝓝 (S a b))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (√(k n : ℝ))⁻¹ • ∑ j ∈ Finset.range (k n), (W n j ω - 1) • z n j)
      atTop id P (multivariateGaussian 0 S) := by
  let X (n j : ℕ) (ω : Ω n) : EuclideanSpace ℝ (Fin d) := ((√(k n : ℝ))⁻¹ * (W n j ω - 1)) • z n j
  have hlind' : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ ∑ j ∈ Finset.range (k n),
      ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂P n) atTop (𝓝 0) := by
    intro ε hε; refine (hlind ε hε).congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hr : (k n : ℝ)⁻¹ ^ (1 / 2 : ℝ) = (√(k n : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.inv_rpow (Nat.cast_nonneg _)]
    have hnorm (ω : Ω n) : ‖X n j ω‖ = |(k n : ℝ)⁻¹ ^ (1 / 2 : ℝ) * (W n j ω - 1) * ‖z n j‖| := by
      rw [norm_smul, Real.norm_eq_abs, hr, abs_mul]; symm
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (z n j))]
    have hsq (ω : Ω n) : ‖X n j ω‖ ^ 2 = (k n : ℝ)⁻¹ * (W n j ω - 1) ^ 2 * ‖z n j‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    simp_rw [hsq, hnorm]
  have hcov' : ∀ a b : Fin d, Tendsto (fun (n : ℕ) ↦ ∑ j ∈ Finset.range (k n),
      ∫ ω, X n j ω a * X n j ω b ∂P n) atTop (𝓝 (S a b)) := by
    intro a b; refine (hcov a b).congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [show ∀ ω, X n j ω a * X n j ω b =
      ((k n : ℝ)⁻¹ * (W n j ω - 1) ^ 2) * (z n j a * z n j b) from fun ω ↦ by
        simp only [X, PiLp.smul_apply, smul_eq_mul]
        calc (((√(k n : ℝ))⁻¹ * (W n j ω - 1)) * z n j a) *
              (((√(k n : ℝ))⁻¹ * (W n j ω - 1)) * z n j b)
            = (((√(k n : ℝ)) ^ 2)⁻¹ * (W n j ω - 1) ^ 2) * (z n j a * z n j b) := by ring
          _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]]
  rw [show (fun (n : ℕ) ω ↦ (√(k n : ℝ))⁻¹ • ∑ j ∈ Finset.range (k n), (W n j ω - 1) • z n j) =
      fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω from funext fun n ↦ funext fun ω ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul ..]
  exact tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hS
    (fun n j hj ↦ (((hW_Lp n j hj).sub (memLp_const 1)).const_mul _).continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (z n j)))
    (fun n ↦ (hW_indep n).comp (fun _ w ↦ ((√(k n : ℝ))⁻¹ * (w - 1)) • z n _)
      (fun j ↦ ((measurable_id.sub_const 1).const_mul _).smul_const _))
    (fun n j hj ↦ by
      rw [integral_smul_const, integral_const_mul,
        integral_sub ((hW_Lp n j hj).integrable one_le_two) (integrable_const 1),
        hW_mean n j hj, integral_const, probReal_univ, one_smul, sub_self, mul_zero, zero_smul])
    hlind' hcov' (HasLaw.id (μ := multivariateGaussian 0 S))

/-- Scalar multiplier bootstrap central limit theorem via the random-weight Lyapunov central
limit theorem. -/
theorem multiplierBootstrap_scalar_tendstoInDistribution_lyapunov {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    {m : ℕ → ℕ} {a W : ∀ n, Ω n → Fin (m n) → ℝ} {σSq M₄ v : ℝ}
    (hσSq : 0 < σSq) (hv : 0 < v) (ha_meas : ∀ n, AEMeasurable (a n) (P n))
    (hW_meas : ∀ n i, AEMeasurable (fun ω ↦ W n ω i) (P n))
    (hW_indep : ∀ n, iIndepFun (fun i ω ↦ W n ω i) (P n))
    (haW_indep : ∀ n, IndepFun (a n) (W n) (P n))
    (hW_int4 : ∀ n i, Integrable (fun ω ↦ (W n ω i - 1) ^ 4) (P n))
    (hW_mean : ∀ n i, ∫ ω, W n ω i ∂(P n) = 1)
    (hW_var : ∀ n i, ∫ ω, (W n ω i - 1) ^ 2 ∂(P n) = σSq)
    (hW_fourth : ∀ n i, ∫ ω, (W n ω i - 1) ^ 4 ∂(P n) ≤ M₄)
    (hvar_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun (n : ℕ) ↦ P n {ω | δ < |σSq * (∑ i : Fin (m n), (a n ω i) ^ 2) - v|})
        atTop (𝓝 0))
    (hfourth_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun (n : ℕ) ↦ P n {ω | δ < ∑ i : Fin (m n), (a n ω i) ^ 4}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 ⟨v, hv.le⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ∑ i : Fin (m n), a n ω i * (W n ω i - 1))
      atTop Z P P' := by
  have hε_mean (n : ℕ) (i : Fin (m n)) : ∫ ω, (W n ω i - 1) ∂(P n) = 0 := by
    have hint1 : Integrable (fun ω ↦ W n ω i - 1) (P n) :=
      ((integrable_const (1 : ℝ)).add (hW_int4 n i)).mono'
        ((hW_meas n i).sub_const 1).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          simp only [Pi.add_apply, Real.norm_eq_abs]
          by_cases h : |W n ω i - 1| ≤ 1
          · linarith [pow_nonneg (sq_nonneg (W n ω i - 1)) 2]
          · push Not at h
            nlinarith [sq_nonneg (|W n ω i - 1| - 1), sq_nonneg (W n ω i - 1),
              sq_abs (W n ω i - 1)])
    have hintW : Integrable (fun ω ↦ W n ω i) (P n) :=
      (hint1.add (integrable_const 1)).congr (Eventually.of_forall fun _ ↦ by simp)
    rw [integral_sub hintW (integrable_const 1), hW_mean n i, integral_const, probReal_univ,
      one_smul, sub_self]
  exact tendstoInDistribution_weightedSum_gaussianReal hσSq hv ha_meas
    (fun n i ↦ (hW_meas n i).sub_const 1)
    (fun n ↦ (hW_indep n).comp (fun _ x ↦ x - 1) (fun _ ↦ measurable_id.sub_const 1))
    (fun n ↦ (haW_indep n).comp measurable_id
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub_const 1))
    hW_int4 hε_mean hW_var hW_fourth hvar_prob hfourth_prob hZ

private lemma measureReal_ge_le_inv_sq_integral {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] {f : α → ℝ} (hf_int : Integrable (fun y ↦ f y ^ 2) P) {t : ℝ}
    (ht : 0 < t) :
    P.real {y | t ≤ |f y|} ≤ t⁻¹ ^ 2 * ∫ y, f y ^ 2 ∂P := by
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hf_int (t ^ 2)
  rw [← le_div_iff₀' (sq_pos_of_pos ht), div_eq_inv_mul] at hmk
  exact ((measureReal_mono (fun y hy ↦ by
    simp only [Set.mem_ofPred_eq] at hy ⊢
    exact (pow_le_pow_left₀ ht.le hy 2).trans_eq (sq_abs _))).trans hmk).trans (by rw [inv_pow])

private lemma bootstrap_cheb_sq_real {E : Type*} [MeasurableSpace E] {m k : ℕ → ℕ}
    (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n) (x : ∀ n, Fin (m n) → E)
    {g : E → ℝ} (hg : Measurable g) (n : ℕ) :
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    Integrable (fun y : Fin (k n) → E ↦ (sampleAvgFin g y - sampleAvgFin g (x n)) ^ 2)
        (bootstrapSampleLaw (Fin (k n)) (x n)) ∧
      ∫ y : Fin (k n) → E, (sampleAvgFin g y - sampleAvgFin g (x n)) ^ 2
          ∂bootstrapSampleLaw (Fin (k n)) (x n) ≤
        (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ g e ^ 2) (x n) := by
  have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
  have : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp (hk n)
  let μstar := bootstrapSampleLaw (Fin (k n)) (x n)
  let f : (Fin (k n) → E) → ℝ := fun y ↦ sampleAvgFin g y - sampleAvgFin g (x n)
  have hcoord (i : Fin (k n)) : MemLp (fun y : Fin (k n) → E ↦ g (y i)) 2 μstar := by
    have h1 :=
      (memLp_two_empiricalMeasureOfFintype hg.stronglyMeasurable (x n)).comp_measurePreserving
        (measurePreserving_eval
          (fun _ : Fin (k n) ↦ (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure E))
          i)
    rwa [← bootstrapSampleLaw_eq_pi] at h1
  have hsum_lp : MemLp (fun y : Fin (k n) → E ↦ sampleAvgFin g y) 2 μstar := by
    rw [show (fun y : Fin (k n) → E ↦ sampleAvgFin g y) =
      ((k n : ℝ)⁻¹) • fun y : Fin (k n) → E ↦ ∑ i : Fin (k n), g (y i) from
      funext fun y ↦ by simp [sampleAvgFin_def]]
    exact (MemLp.ae_eq (Eventually.of_forall fun y ↦ by simp)
      (memLp_finsetSum Finset.univ fun i _ ↦ hcoord i)).const_smul _
  have hf_Lp : MemLp f 2 μstar := hsum_lp.sub (memLp_const _)
  refine ⟨((memLp_two_iff_integrable_sq_norm hf_Lp.aestronglyMeasurable).mp hf_Lp).congr
    (Eventually.of_forall fun y ↦ by simp only [f, Real.norm_eq_abs, sq_abs]), ?_⟩
  have hmeas_avg : Measurable (fun y : Fin (k n) → E ↦
      ((Fintype.card (Fin (k n)) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k n), g (y i)) :=
    measurable_const.mul
      (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply i))
  have hint_f2 : ∫ y, f y ^ 2 ∂μstar = Var[fun y : Fin (k n) → E ↦
      ((Fintype.card (Fin (k n)) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k n), g (y i); μstar] := by
    rw [variance_eq_integral hmeas_avg.aemeasurable,
      integral_sampleMean_bootstrapSampleLaw hg (x n)]
    simp only [f, sampleAvgFin_def, smul_eq_mul]
  have hsum_sq_le : ∑ l : Fin (m n), (g (x n l) - sampleAvgFin g (x n)) ^ 2 ≤
      ∑ l : Fin (m n), g (x n l) ^ 2 := by
    have hgb : ∑ l : Fin (m n), g (x n l) = (m n : ℝ) * sampleAvgFin g (x n) := by
      simp only [sampleAvgFin_def, smul_eq_mul, Fintype.card_fin]
      field_simp [Nat.cast_ne_zero.mpr (hm n).ne']
    rw [show ∑ l : Fin (m n), (g (x n l) - sampleAvgFin g (x n)) ^ 2 =
        ∑ l : Fin (m n), g (x n l) ^ 2 - (m n : ℝ) * sampleAvgFin g (x n) ^ 2 by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hgb]
      ring]
    linarith [mul_nonneg (Nat.cast_nonneg (m n)) (sq_nonneg (sampleAvgFin g (x n)))]
  rw [hint_f2, variance_sampleMean_bootstrapSampleLaw (ι := Fin (k n)) hg (x n),
    Fintype.card_fin, Fintype.card_fin,
    show ((m n : ℕ) : ℝ)⁻¹ * ∑ l : Fin (m n), g (x n l) = sampleAvgFin g (x n) by
      simp [sampleAvgFin_def]]
  calc ((k n : ℝ) * (m n : ℝ))⁻¹ * ∑ l : Fin (m n), (g (x n l) - sampleAvgFin g (x n)) ^ 2
      ≤ ((k n : ℝ) * (m n : ℝ))⁻¹ * ∑ l : Fin (m n), g (x n l) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)
    _ = (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ g e ^ 2) (x n) := by
        simp only [sampleAvgFin_def, smul_eq_mul, Fintype.card_fin, mul_inv]; ring

private lemma bootstrap_cheb_prob_real {E : Type*} [MeasurableSpace E] {m k : ℕ → ℕ}
    (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n) (x : ∀ n, Fin (m n) → E)
    {g : E → ℝ} (hg : Measurable g) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    (bootstrapSampleLaw (Fin (k n)) (x n)).real
      {y : Fin (k n) → E | t ≤ |sampleAvgFin g y - sampleAvgFin g (x n)|} ≤
      t⁻¹ ^ 2 * ((k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ g e ^ 2) (x n)) := by
  have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
  obtain ⟨hint, hle⟩ := bootstrap_cheb_sq_real hm hk x hg n
  exact (measureReal_ge_le_inv_sq_integral _ hint ht).trans
    (mul_le_mul_of_nonneg_left hle (sq_nonneg _))

private lemma bootstrap_cheb_vec {E : Type*} [MeasurableSpace E] {d : ℕ} {m k : ℕ → ℕ}
    (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n) (x : ∀ n, Fin (m n) → E)
    {g : E → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    (bootstrapSampleLaw (Fin (k n)) (x n)).real
      {y : Fin (k n) → E | t ≤ ‖sampleAvgFin g y - sampleAvgFin g (x n)‖} ≤
      t⁻¹ ^ 2 * ((k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ‖g e‖ ^ 2) (x n)) := by
  have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
  let μstar := bootstrapSampleLaw (Fin (k n)) (x n)
  have hcoord (a : Fin d) := bootstrap_cheb_sq_real hm hk x (g := fun e ↦ g e a)
    ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp hg) n
  have hnorm_sq (y : Fin (k n) → E) : ‖sampleAvgFin g y - sampleAvgFin g (x n)‖ ^ 2 =
      ∑ a : Fin d, (sampleAvgFin (fun e ↦ g e a) y - sampleAvgFin (fun e ↦ g e a) (x n)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs, sampleAvgFin_def, PiLp.sub_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hint_sq : Integrable (fun y ↦ ‖sampleAvgFin g y - sampleAvgFin g (x n)‖ ^ 2) μstar :=
    (integrable_finsetSum Finset.univ fun a _ ↦ (hcoord a).1).congr
      (Eventually.of_forall fun y ↦ (hnorm_sq y).symm)
  have hint_le : ∫ y, ‖sampleAvgFin g y - sampleAvgFin g (x n)‖ ^ 2 ∂μstar ≤
      (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ‖g e‖ ^ 2) (x n) := by
    rw [show ∫ y, ‖sampleAvgFin g y - sampleAvgFin g (x n)‖ ^ 2 ∂μstar = ∑ a : Fin d, ∫ y,
        (sampleAvgFin (fun e ↦ g e a) y - sampleAvgFin (fun e ↦ g e a) (x n)) ^ 2 ∂μstar from by
      rw [← integral_finsetSum Finset.univ fun a _ ↦ (hcoord a).1]
      exact integral_congr_ae (Eventually.of_forall hnorm_sq)]
    refine (Finset.sum_le_sum fun a _ ↦ (hcoord a).2).trans_eq ?_
    simp only [sampleAvgFin_def, smul_eq_mul, Fintype.card_fin, ← Finset.mul_sum,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]; rw [Finset.sum_comm]
  rw [show {y : Fin (k n) → E | t ≤ ‖sampleAvgFin g y - sampleAvgFin g (x n)‖} =
      {y | t ≤ |‖sampleAvgFin g y - sampleAvgFin g (x n)‖|} from
    Set.ext fun y ↦ by simp [abs_of_nonneg (norm_nonneg _)]]
  exact (measureReal_ge_le_inv_sq_integral _ hint_sq ht).trans
    (mul_le_mul_of_nonneg_left hint_le (sq_nonneg _))

/-- Vector bootstrap uniform law of large numbers in probability over a compact parameter set
`Θ`. -/
theorem bootstrap_uniform_lln_in_prob {E P : Type*} [MeasurableSpace E] [PseudoMetricSpace P]
    {Θ : Set P} {d : ℕ} {m k : ℕ → ℕ}
    (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n) (x : ∀ n, Fin (m n) → E)
    {Φ : E → P → EuclideanSpace ℝ (Fin d)} {env : E → ℝ} {M_env : ℝ}
    (hΘ : IsCompact Θ)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η)) (henv_meas : Measurable env)
    (henv_bd : ∀ᶠ (n : ℕ) in atTop, sampleAvgFin env (x n) ≤ M_env)
    (henv_var : Tendsto (fun (n : ℕ) ↦ (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ env e ^ 2) (x n))
      atTop (𝓝 0))
    (hΦ_var : ∀ η ∈ Θ, Tendsto (fun (n : ℕ) ↦
      (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ‖Φ e η‖ ^ 2) (x n)) atTop (𝓝 0)) :
    ∀ c : ℝ, 0 < c → Tendsto (fun (n : ℕ) ↦
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      (bootstrapSampleLaw (Fin (k n)) (x n)).real
        {y | c ≤ sSup (Set.range fun η : Θ ↦
          ‖sampleAvgFin (fun e ↦ Φ e η.1) y - sampleAvgFin (fun e ↦ Φ e η.1) (x n)‖)})
      atTop (𝓝 0) := by
  intro c hc
  by_cases hΘ_ne : Θ.Nonempty
  · let L0 : ℝ := max M_env 0 + 1; have hL0_pos : 0 < L0 := by positivity
    let δ : ℝ := c / (4 * L0)
    obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hΘ.elim_finite_subcover_image
      (fun _ _ ↦ Metric.isOpen_ball) (fun η hη ↦ Set.mem_biUnion hη
        (Metric.mem_ball_self (by positivity : 0 < δ)))
    have hbound_tend : Tendsto (fun (n : ℕ) ↦
        1⁻¹ ^ 2 * ((k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ env e ^ 2) (x n)) +
        ∑ η ∈ hS_fin.toFinset,
          (c / 4)⁻¹ ^ 2 * ((k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ‖Φ e η‖ ^ 2) (x n)))
        atTop (𝓝 0) := by
      have hsum0 := tendsto_finsetSum hS_fin.toFinset fun η hη ↦
        (hΦ_var η (hS_sub (hS_fin.mem_toFinset.mp hη))).const_mul ((c / 4)⁻¹ ^ 2)
      simp only [mul_zero, Finset.sum_const_zero] at hsum0
      simpa only [mul_zero, add_zero] using (henv_var.const_mul (1⁻¹ ^ 2)).add hsum0
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_tend
    filter_upwards [henv_bd] with n henv_n
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    have hsub : {y : Fin (k n) → E | c ≤ sSup (Set.range fun η : Θ ↦
          ‖sampleAvgFin (fun e ↦ Φ e η.1) y - sampleAvgFin (fun e ↦ Φ e η.1) (x n)‖)} ⊆
        {y | 1 ≤ |sampleAvgFin env y - sampleAvgFin env (x n)|} ∪
          ⋃ η ∈ hS_fin.toFinset,
            {y | c / 4 ≤ ‖sampleAvgFin (fun e ↦ Φ e η) y -
              sampleAvgFin (fun e ↦ Φ e η) (x n)‖} := by
      intro y hy; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hy ⊢
      by_contra! hgood; obtain ⟨hE_lt, hnet_lt⟩ := hgood
      have hy_env : sampleAvgFin env y ≤ L0 := by
        have : sampleAvgFin env y - sampleAvgFin env (x n) < 1 := (le_abs_self _).trans_lt hE_lt
        dsimp [L0]; linarith [le_max_left M_env 0]
      have hx_env : sampleAvgFin env (x n) ≤ L0 := by dsimp [L0]; linarith [le_max_left M_env 0]
      have hL0_δ : L0 * δ = c / 4 := by dsimp [δ]; field_simp [hL0_pos.ne']
      have hsup := sSup_norm_sub_le_of_net hΘ_ne hS_fin hS_cov
        (fun η hη s hs hd ↦ (sampleAvgFin_lip hΦ_lip y hη (hS_sub hs)).trans_lt
          ((mul_le_mul_of_nonneg_right hy_env dist_nonneg).trans_lt
            ((mul_lt_mul_of_pos_left hd hL0_pos).trans_eq hL0_δ)))
        (fun η hη s hs hd ↦ by
          rw [norm_sub_rev]; exact (sampleAvgFin_lip hΦ_lip (x n) hη (hS_sub hs)).trans_lt
            ((mul_le_mul_of_nonneg_right hx_env dist_nonneg).trans_lt
              ((mul_lt_mul_of_pos_left hd hL0_pos).trans_eq hL0_δ)))
        hnet_lt
      linarith
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (bootstrap_cheb_prob_real hm hk x henv_meas one_pos n)
        ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun η hη ↦
          bootstrap_cheb_vec hm hk x (hΦ_meas η (hS_sub (hS_fin.mem_toFinset.mp hη)))
            (by positivity) n))))
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    have : IsEmpty Θ := Set.not_nonempty_iff_eq_empty.mp hΘ_ne ▸ Set.isEmpty_coe_sort.mpr rfl
    have hemp : {y : Fin (k n) → E | c ≤ sSup (Set.range fun η : Θ ↦
        ‖sampleAvgFin (fun e ↦ Φ e η.1) y - sampleAvgFin (fun e ↦ Φ e η.1) (x n)‖)} = ∅ := by
      ext y; simp [Set.range_eq_empty, hc.not_ge]
    simp [hemp]

/-- Pushforward compatibility of `bootstrapSampleLaw` under coordinatewise composition with a
measurable map `f`. -/
lemma bootstrapSampleLaw_map_comp {ι κ α β γ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (x : κ → α) {f : α → β} (hf : Measurable f) {G : (ι → β) → γ} (hG : Measurable G) :
    (bootstrapSampleLaw ι x).map (fun y : ι → α ↦ G (fun i ↦ f (y i))) =
      (bootstrapSampleLaw ι (f ∘ x)).map G := by
  let mκ : MeasurableSpace κ := ⊤
  have : @MeasurableSingletonClass κ mκ := ⟨fun _ ↦ trivial⟩
  have h1 : Measurable (fun y : ι → α ↦ G (fun i ↦ f (y i))) :=
    hG.comp (measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i))
  rw [@bootstrapSampleLaw_eq_map_uniformOn ι _ κ α _ _ mκ _ _,
    @bootstrapSampleLaw_eq_map_uniformOn ι _ κ β _ _ mκ _ _,
    Measure.map_map h1 (measurable_of_finite _), Measure.map_map hG (measurable_of_finite _)]; rfl

/-- Continuous linear map flattening a linear operator on `EuclideanSpace ℝ (Fin d)` into its
entry vector in `EuclideanSpace ℝ (Fin (d * d))` indexed via `finProdFinEquiv`. -/
def clmToVecCLM (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin (d * d)) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ toLp 2 fun p : Fin (d * d) ↦
        T (EuclideanSpace.single (finProdFinEquiv.symm p).2 1) (finProdFinEquiv.symm p).1
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp }
    (d : ℝ) fun T ↦ by
      have hcoord (p : Fin (d * d)) :
          |T (EuclideanSpace.single (finProdFinEquiv.symm p).2 (1 : ℝ))
            (finProdFinEquiv.symm p).1| ≤ ‖T‖ := by
        have hp : |T (EuclideanSpace.single (finProdFinEquiv.symm p).2 (1 : ℝ))
            (finProdFinEquiv.symm p).1| ≤
            ‖T (EuclideanSpace.single (finProdFinEquiv.symm p).2 (1 : ℝ))‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (T (EuclideanSpace.single (finProdFinEquiv.symm p).2 (1 : ℝ))) _
        exact hp.trans ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg T) (by simp)))
      rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg T)), EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
      calc ∑ p : Fin (d * d),
              (T (EuclideanSpace.single (finProdFinEquiv.symm p).2 (1 : ℝ))
                (finProdFinEquiv.symm p).1) ^ 2
          ≤ ∑ _p : Fin (d * d), ‖T‖ ^ 2 := Finset.sum_le_sum fun p _ ↦
            sq_abs (T (EuclideanSpace.single (finProdFinEquiv.symm p).2 (1 : ℝ)) _) ▸
              pow_le_pow_left₀ (abs_nonneg _) (hcoord p) 2
        _ = ((d : ℝ) * ‖T‖) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring

/-- Explicit vector representation of `clmToVecCLM d T` via `toLp 2` and `finProdFinEquiv`. -/
lemma clmToVecCLM_def (d : ℕ)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    clmToVecCLM d T = toLp 2 fun p : Fin (d * d) ↦
      T (EuclideanSpace.single (finProdFinEquiv.symm p).2 1) (finProdFinEquiv.symm p).1 := rfl

/-- Coordinate evaluation of `clmToVecCLM d T` at `p : Fin (d * d)`. -/
@[simp, grind =]
lemma clmToVecCLM_apply (d : ℕ)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (p : Fin (d * d)) :
    clmToVecCLM d T p =
      T (EuclideanSpace.single (finProdFinEquiv.symm p).2 1) (finProdFinEquiv.symm p).1 := rfl

/-- Euclidean norm bound `‖clmToVecCLM d T‖ ≤ d * ‖T‖` in terms of the operator norm of `T`. -/
lemma norm_clmToVecCLM_apply_le (d : ℕ)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖clmToVecCLM d T‖ ≤ (d : ℝ) * ‖T‖ :=
  (clmToVecCLM d).le_opNorm_of_le (le_rfl : ‖T‖ ≤ ‖T‖) |>.trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg d) _) (norm_nonneg T))

private lemma opNorm_le_of_clmToVecCLM {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖T‖ ≤ (d * d : ℝ) * ‖clmToVecCLM d T‖ := by
  refine (opNorm_euclideanCLM_le_sum_single T).trans ?_
  have hcol (j : Fin d) : ‖T (EuclideanSpace.single j 1)‖ ≤ (d : ℝ) * ‖clmToVecCLM d T‖ := by
    rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg _)), EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hpt (i : Fin d) : ‖T (EuclideanSpace.single j 1) i‖ ^ 2 ≤ ‖clmToVecCLM d T‖ ^ 2 := by
      have hle : |T (EuclideanSpace.single j 1) i| ≤ ‖clmToVecCLM d T‖ := by
        simpa [Real.norm_eq_abs, clmToVecCLM_apply, finProdFinEquiv.symm_apply_apply] using
          PiLp.norm_apply_le (clmToVecCLM d T) (finProdFinEquiv (i, j))
      simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc ∑ i : Fin d, ‖T (EuclideanSpace.single j 1) i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖clmToVecCLM d T‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (d : ℝ) * ‖clmToVecCLM d T‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((d : ℝ) * ‖clmToVecCLM d T‖) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp
          · rw [mul_pow]; nlinarith [show (d : ℝ) ≤ (d : ℝ) ^ 2 from
              mod_cast Nat.le_self_pow (by decide) d, sq_nonneg ‖clmToVecCLM d T‖]
  calc ∑ j : Fin d, ‖T (EuclideanSpace.single j 1)‖
      ≤ ∑ _j : Fin d, (d : ℝ) * ‖clmToVecCLM d T‖ := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (d * d : ℝ) * ‖clmToVecCLM d T‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Strict operator-norm upper bound `‖T‖ < c` from the flattened vector-norm bound
`‖clmToVecCLM d T‖ < c / (d * d + 1)`. -/
lemma clm_opNorm_lt_of_clmToVecCLM_lt {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hlt : ‖clmToVecCLM d T‖ < c / ((d * d : ℝ) + 1)) : ‖T‖ < c := by
  have hc : 0 < c := by
    by_contra h; push Not at h
    exact (norm_nonneg _).not_gt (hlt.trans_le (div_nonpos_of_nonpos_of_nonneg h (by positivity)))
  have hm1 : (d * d : ℝ) * ‖clmToVecCLM d T‖ ≤ ((d * d : ℝ) + 1) * ‖clmToVecCLM d T‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hm2 : ((d * d : ℝ) + 1) * (c / ((d * d : ℝ) + 1)) = c := by
    have hne : ((d * d : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  linarith [opNorm_le_of_clmToVecCLM T,
    mul_lt_mul_of_pos_left hlt (by positivity : 0 < (d * d : ℝ) + 1)]

private lemma let_fun_apply {α γ : Sort*} (v : α) (F : α → γ) :
    (have x := v; F x) = F v := rfl

private lemma let_measureReal_eq {α : Sort*} {β : Type*} [MeasurableSpace β] (v : α)
    (M : α → Measure β) (s : Set β) :
    (have x := v; M x).real s = (have x := v; (M x).real s) := by
  rw [let_fun_apply v M, let_fun_apply v (fun x ↦ (M x).real s)]

private lemma isProbabilityMeasure_let_bootstrapSampleLaw {E : Type*} [MeasurableSpace E]
    {m k : ℕ} (hm : 0 < m) (x : Fin m → E) :
    IsProbabilityMeasure (have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm;
      bootstrapSampleLaw (Fin k) x) := by
  dsimp only; have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm; infer_instance

private lemma sampleAvgFin_nonneg {κ E : Type*} [Fintype κ] {g : E → ℝ}
    (hg : ∀ e, 0 ≤ g e) (z : κ → E) : 0 ≤ sampleAvgFin g z := by
  rw [sampleAvgFin_def, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ hg _)

private lemma inv_mul_sampleAvgFin_sq_tendsto {E : Type*} {m k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop) (x : ∀ n, Fin (m n) → E) {g : E → ℝ}
    (hbd : ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop, sampleAvgFin (fun e ↦ g e ^ 2) (x n) ≤ C) :
    Tendsto (fun (n : ℕ) ↦ (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ g e ^ 2) (x n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbd
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg _)) (sampleAvgFin_nonneg (fun _ ↦ sq_nonneg _) _))
    (hC.mono fun _ hn ↦ mul_le_mul_of_nonneg_left (hn.trans (le_max_left _ 0))
      (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
  simpa only [zero_mul, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk_top)).mul_const (max C 0)

private lemma bootstrap_path_shift_consistency {E : Type*} [MeasurableSpace E] {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m k : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n)
    (x : ∀ n, Fin (m n) → E) {Φ : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {env : E → ℝ} {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {η₀ : EuclideanSpace ℝ (Fin d)} {η_hat : ℕ → EuclideanSpace ℝ (Fin d)}
    {η_star : ∀ n, (Fin (k n) → E) → EuclideanSpace ℝ (Fin d)}
    (hΘ : IsCompact Θ) (hη₀ : η₀ ∈ Θ) (hη_hat_tend : Tendsto η_hat atTop (𝓝 η₀))
    (hη_star_mem : ∀ n y, η_star n y ∈ Θ) (henv_nn : ∀ e, 0 ≤ env e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_ulln : ∀ c : ℝ, 0 < c → Tendsto (fun (n : ℕ) ↦
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      (bootstrapSampleLaw (Fin (k n)) (x n)).real
        {y | c ≤ sSup (Set.range fun η : Θ ↦
          ‖sampleAvgFin (fun e ↦ Φ e η.1) y - sampleAvgFin (fun e ↦ Φ e η.1) (x n)‖)})
      atTop (𝓝 0))
    (hU_sample : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop, ∀ η ∈ Θ,
      ‖sampleAvgFin (fun e ↦ Φ e η) (x n) - Ψ η‖ < c)
    (hid : HasIdentifiableZero (fun η : Θ ↦ Ψ η.1) ⟨η₀, hη₀⟩)
    (hZ_boot : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      (bootstrapSampleLaw (Fin (k n)) (x n)).real
        {y | ε ≤ ‖√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      (have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n);
        bootstrapSampleLaw (Fin (k n)) (x n)).real
        {y | ε ≤ ‖(η₀ + (η_star n y - η_hat n)) - η₀‖}) atTop (𝓝 0) := by
  intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := (hasIdentifiableZero_iff.mp hid).2 (ε / 2) (half_pos hε)
  let P (n : ℕ) := (have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n);
    bootstrapSampleLaw (Fin (k n)) (x n))
  have hprob (n : ℕ) : IsProbabilityMeasure (P n) :=
    isProbabilityMeasure_let_bootstrapSampleLaw (hm n) (x n)
  have hZ' : Tendsto (fun (n : ℕ) ↦ (P n).real
      {y | δ / 3 ≤ ‖√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖}) atTop (𝓝 0) :=
    (hZ_boot (δ / 3) (by positivity)).congr fun _ ↦ (let_measureReal_eq _ _ _).symm
  have hU' : Tendsto (fun (n : ℕ) ↦ (P n).real {y | δ / 3 ≤ sSup (Set.range fun η : Θ ↦
      ‖sampleAvgFin (fun e ↦ Φ e η.1) y - sampleAvgFin (fun e ↦ Φ e η.1) (x n)‖)})
      atTop (𝓝 0) :=
    (hΦ_ulln (δ / 3) (by positivity)).congr fun _ ↦ (let_measureReal_eq _ _ _).symm
  have hsum_tend : Tendsto (fun (n : ℕ) ↦
      (P n).real {y | δ / 3 ≤ ‖√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖} +
      (P n).real {y | δ / 3 ≤ sSup (Set.range fun η : Θ ↦
        ‖sampleAvgFin (fun e ↦ Φ e η.1) y - sampleAvgFin (fun e ↦ Φ e η.1) (x n)‖)})
      atTop (𝓝 0) := by simpa only [add_zero] using hZ'.add hU'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hη_hat_tend).eventually
      (gt_mem_nhds (half_pos hε)), hU_sample (δ / 3) (by positivity)] with n hhat hUs
  have hU_bdd (y : Fin (k n) → E) :=
    bddAbove_range_norm_sub_of_lip (F := EuclideanSpace ℝ (Fin d)) hΘ.isBounded (η₀ := η₀)
      (sampleAvgFin_nonneg henv_nn y) (sampleAvgFin_nonneg henv_nn (x n))
      (fun η hη ↦ sampleAvgFin_lip hΦ_lip y hη hη₀)
      (fun η hη ↦ sampleAvgFin_lip hΦ_lip (x n) hη hη₀)
  have hsub : {y | ε ≤ ‖(η₀ + (η_star n y - η_hat n)) - η₀‖} ⊆
      {y | δ / 3 ≤ ‖√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖} ∪
      {y | δ / 3 ≤ sSup (Set.range fun η : Θ ↦
        ‖sampleAvgFin (fun e ↦ Φ e η.1) y - sampleAvgFin (fun e ↦ Φ e η.1) (x n)‖)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Set.mem_union, add_sub_cancel_left] at hy ⊢
    have hdist : ε / 2 ≤ dist (⟨η_star n y, hη_star_mem n y⟩ : Θ) ⟨η₀, hη₀⟩ := by
      rw [Subtype.dist_eq, dist_eq_norm]; dsimp only
      have htri : ‖η_star n y - η_hat n‖ ≤ ‖η_star n y - η₀‖ + ‖η_hat n - η₀‖ := by
        simpa only [norm_sub_rev η₀ (η_hat n)] using
          norm_sub_le_norm_sub_add_norm_sub (η_star n y) η₀ (η_hat n)
      linarith
    have hΨ_ge : δ ≤ ‖Ψ (η_star n y)‖ := hδ ⟨η_star n y, hη_star_mem n y⟩ hdist
    by_contra! hgood
    have hk1 : (1 : ℝ) ≤ √(k n : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (hk n))
    have hnorm1 : ‖sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖ < δ / 3 := by
      have hsm : ‖√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖ =
          √(k n : ℝ) * ‖sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (le_mul_of_one_le_left (norm_nonneg _) hk1).trans_lt (hsm ▸ hgood.1)
    have hnorm2 : ‖sampleAvgFin (fun e ↦ Φ e (η_star n y)) y -
        sampleAvgFin (fun e ↦ Φ e (η_star n y)) (x n)‖ < δ / 3 :=
      (le_csSup (hU_bdd y) ⟨⟨η_star n y, hη_star_mem n y⟩, rfl⟩).trans_lt hgood.2
    let u := sampleAvgFin (fun e ↦ Φ e (η_star n y)) y
    let v := sampleAvgFin (fun e ↦ Φ e (η_star n y)) (x n)
    let w := Ψ (η_star n y)
    linarith [hUs (η_star n y) (hη_star_mem n y),
      norm_sub_rev w v ▸ norm_sub_norm_le w v, norm_sub_rev v u ▸ norm_sub_norm_le v u]
  exact (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)

private lemma bootstrap_path_shift_score_clt {E : Type*} [MeasurableSpace E] {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m k : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n)
    (x : ∀ n, Fin (m n) → E) {Φ : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {env : E → ℝ} {η₀ : EuclideanSpace ℝ (Fin d)} {η_hat : ℕ → EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hη₀ : η₀ ∈ Θ) (hη_hat_mem : ∀ n, η_hat n ∈ Θ)
    (hη_hat_tend : Tendsto η_hat atTop (𝓝 η₀))
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η))
    (henv_sq_bd : ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop, sampleAvgFin (fun e ↦ env e ^ 2) (x n) ≤ C)
    (hscore_clt : TendstoInDistribution
      (fun (n : ℕ) y ↦ √(k n : ℝ) • (sampleAvgFin (fun e ↦ Φ e η₀) y -
        sampleAvgFin (fun e ↦ Φ e η₀) (x n)))
      atTop id (fun (n : ℕ) ↦ have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
        bootstrapSampleLaw (Fin (k n)) (x n))
      (multivariateGaussian 0 S)) :
    TendstoInDistribution (fun (n : ℕ) y ↦ √(k n : ℝ) •
        (sampleAvgFin (fun e ↦ Φ e (η₀ + (η_hat n - η₀))) y -
          sampleAvgFin (fun e ↦ Φ e (η_hat n)) (x n)))
      atTop id (fun (n : ℕ) ↦ have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
        bootstrapSampleLaw (Fin (k n)) (x n))
      (multivariateGaussian 0 S) := by
  have hprob (n : ℕ) := isProbabilityMeasure_let_bootstrapSampleLaw (k := k n) (hm n) (x n)
  obtain ⟨C_env, hC_env⟩ := henv_sq_bd
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hscore_clt (fun n ↦ ?_) fun ε hε ↦ ?_
  · dsimp only; have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    refine (((measurable_sampleAvgFin (hΦ_meas (η_hat n) (hη_hat_mem n))).sub_const
      (sampleAvgFin (fun e ↦ Φ e (η_hat n)) (x n))).const_smul
      (√(k n : ℝ))).aemeasurable.congr (Eventually.of_forall fun y ↦ by simp)
  · have hcheb_tend : Tendsto (fun (n : ℕ) ↦ ε⁻¹ ^ 2 *
        (‖η_hat n - η₀‖ ^ 2 * sampleAvgFin (fun e ↦ env e ^ 2) (x n))) atTop (𝓝 0) := by
      have hnorm_sq : Tendsto (fun (n : ℕ) ↦ ‖η_hat n - η₀‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hη_hat_tend).pow 2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (sampleAvgFin_nonneg (fun _ ↦ sq_nonneg _) _)))
        (hC_env.mono fun _ hn ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hn.trans (le_max_left _ 0)) (sq_nonneg _)) (sq_nonneg _)) ?_
      simpa only [zero_mul, mul_zero, inv_pow] using
        ((hnorm_sq.mul_const (max C_env 0)).const_mul (ε ^ 2)⁻¹)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    dsimp only; have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
    let g : E → EuclideanSpace ℝ (Fin d) := fun e ↦ Φ e (η_hat n) - Φ e η₀
    have hsq_pos : 0 < √(k n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hk n))
    have heq_set : {y : Fin (k n) → E | ε ≤ dist (√(k n : ℝ) •
          (sampleAvgFin (fun e ↦ Φ e (η₀ + (η_hat n - η₀))) y -
            sampleAvgFin (fun e ↦ Φ e (η_hat n)) (x n)))
          (√(k n : ℝ) • (sampleAvgFin (fun e ↦ Φ e η₀) y -
            sampleAvgFin (fun e ↦ Φ e η₀) (x n)))} ⊆
        {y | ε / √(k n : ℝ) ≤ ‖sampleAvgFin g y - sampleAvgFin g (x n)‖} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, dist_eq_norm, add_sub_cancel] at hy ⊢
      have hdiff : √(k n : ℝ) • (sampleAvgFin (fun e ↦ Φ e (η_hat n)) y -
            sampleAvgFin (fun e ↦ Φ e (η_hat n)) (x n)) -
          √(k n : ℝ) • (sampleAvgFin (fun e ↦ Φ e η₀) y -
            sampleAvgFin (fun e ↦ Φ e η₀) (x n)) =
          √(k n : ℝ) • (sampleAvgFin g y - sampleAvgFin g (x n)) := by
        simp only [g, sampleAvgFin_def, Finset.sum_sub_distrib, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg hsq_pos.le] at hy
      exact (div_le_iff₀' hsq_pos).mpr hy
    have hcheb := bootstrap_cheb_vec hm hk x
      ((hΦ_meas (η_hat n) (hη_hat_mem n)).sub (hΦ_meas η₀ hη₀)) (div_pos hε hsq_pos) n
    rw [let_fun_apply (Fin.pos_iff_nonempty.mp (hm n))
      (fun (h : Nonempty (Fin (m n))) ↦
        (@bootstrapSampleLaw (Fin (k n)) _ (Fin (m n)) E _ h _ (x n)).real _ ≤ _)] at hcheb
    refine ((measureReal_mono heq_set).trans hcheb).trans ?_
    have hinv_eq : (ε / √(k n : ℝ))⁻¹ ^ 2 * (k n : ℝ)⁻¹ = ε⁻¹ ^ 2 := by
      rw [inv_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [(Nat.cast_pos.mpr (hk n)).ne', hε.ne']
    rw [← mul_assoc, hinv_eq]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [sampleAvgFin_def, smul_eq_mul, Fintype.card_fin]; rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm) (inv_nonneg.mpr (Nat.cast_nonneg _))
    have h1 : ‖g (x n i)‖ ≤ env (x n i) * ‖η_hat n - η₀‖ := by
      simpa [dist_eq_norm] using hΦ_lip (x n i) (η_hat n) (hη_hat_mem n) η₀ hη₀
    simpa [mul_pow, mul_comm] using pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma bootstrap_path_shift_equicont {E : Type*} [MeasurableSpace E] {d : ℕ}
    {m k : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    (x : ∀ n, Fin (m n) → E) {Φ : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DΦ : E → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {envD : E → ℝ} {M_envD : ℝ} {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DΨ : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {η₀ : EuclideanSpace ℝ (Fin d)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {η_hat : ℕ → EuclideanSpace ℝ (Fin d)}
    {η_star : ∀ n, (Fin (k n) → E) → EuclideanSpace ℝ (Fin d)}
    (hη_hat_tend : Tendsto η_hat atTop (𝓝 η₀)) (henvD_nn : ∀ e, 0 ≤ envD e)
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt (Φ e) (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD)
    (henvD_bd : ∀ᶠ (n : ℕ) in atTop, sampleAvgFin envD (x n) ≤ M_envD)
    (henvD_sq_bd : ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop, sampleAvgFin (fun e ↦ envD e ^ 2) (x n) ≤ C)
    (hDΦ_var : ∀ η ∈ Metric.closedBall η₀ δ₀, Tendsto (fun (n : ℕ) ↦
      (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ‖DΦ e η‖ ^ 2) (x n)) atTop (𝓝 0))
    (hDU_sample : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop, ∀ η ∈ Metric.closedBall η₀ δ₀,
      ‖sampleAvgFin (fun e ↦ DΦ e η) (x n) - DΨ η‖ < c)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      (have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n);
        bootstrapSampleLaw (Fin (k n)) (x n)).real
        {y | ε ≤ ‖(η₀ + (η_star n y - η_hat n)) - η₀‖}) atTop (𝓝 0)) :
    let θ_hat_shift (n : ℕ) (y : Fin (k n) → E) := η₀ + (η_star n y - η_hat n)
    let Ψ_est_shift (n : ℕ) (y : Fin (k n) → E) (η : EuclideanSpace ℝ (Fin d)) :=
      sampleAvgFin (fun e ↦ Φ e (η + (η_hat n - η₀))) y -
        sampleAvgFin (fun e ↦ Φ e (η_hat n)) (x n)
    ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      (have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n);
        bootstrapSampleLaw (Fin (k n)) (x n)).real
        {y | ε * ((√(k n : ℝ))⁻¹ + ‖θ_hat_shift n y - η₀‖) ≤
          ‖(Ψ_est_shift n y (θ_hat_shift n y) - Ψ (θ_hat_shift n y)) -
            (Ψ_est_shift n y η₀ - Ψ η₀)‖}) atTop (𝓝 0) := by
  intro θ_hat_shift Ψ_est_shift ε hε
  have hη₀_B : η₀ ∈ Metric.closedBall η₀ δ₀ := Metric.mem_closedBall_self hδ₀.le
  let P (n : ℕ) := (have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n);
    bootstrapSampleLaw (Fin (k n)) (x n))
  have hprob (n : ℕ) : IsProbabilityMeasure (P n) :=
    isProbabilityMeasure_let_bootstrapSampleLaw (hm n) (x n)
  let B := Metric.closedBall η₀ δ₀; let B' := Metric.closedBall η₀ (δ₀ / 2)
  have hB_cmp : IsCompact B := isCompact_closedBall η₀ δ₀
  let DΦvec (e : E) (ζ : EuclideanSpace ℝ (Fin d)) := clmToVecCLM d (DΦ e ζ)
  have hlip_d : ∀ e, ∀ ζ₁ ∈ B, ∀ ζ₂ ∈ B,
      ‖DΦvec e ζ₁ - DΦvec e ζ₂‖ ≤ ((d : ℝ) * envD e) * dist ζ₁ ζ₂ := fun e ζ₁ h₁ ζ₂ h₂ ↦ by
    rw [show DΦvec e ζ₁ - DΦvec e ζ₂ = clmToVecCLM d (DΦ e ζ₁ - DΦ e ζ₂) from
      (map_sub (clmToVecCLM d) _ _).symm, mul_assoc]
    exact (norm_clmToVecCLM_apply_le d (DΦ e ζ₁ - DΦ e ζ₂)).trans
      (mul_le_mul_of_nonneg_left (hDΦ_lip e ζ₁ h₁ ζ₂ h₂) (Nat.cast_nonneg d))
  have hvarD : Tendsto (fun (n : ℕ) ↦
      (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ((d : ℝ) * envD e) ^ 2) (x n)) atTop (𝓝 0) := by
    have hbd := inv_mul_sampleAvgFin_sq_tendsto hk_top x henvD_sq_bd
    refine (by simpa only [mul_zero] using hbd.const_mul ((d : ℝ) ^ 2) :
      Tendsto (fun n ↦ (d : ℝ) ^ 2 * ((k n : ℝ)⁻¹ *
        sampleAvgFin (fun e ↦ envD e ^ 2) (x n))) atTop (𝓝 0)).congr fun n ↦ ?_
    simp only [sampleAvgFin_def, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
  have hDΦ_ulln := bootstrap_uniform_lln_in_prob hm hk x
    (Φ := DΦvec) (env := fun e ↦ (d : ℝ) * envD e) (M_env := (d : ℝ) * M_envD) hB_cmp hlip_d
    (fun ζ hζ ↦ (clmToVecCLM d).continuous.measurable.comp (hDΦ_meas ζ hζ))
    (measurable_const.mul henvD_meas)
    (henvD_bd.mono fun n hn ↦ by
      simp only [sampleAvgFin_def, smul_eq_mul, ← Finset.mul_sum] at hn ⊢
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    hvarD
    (fun ζ hζ ↦ by
      have h0 : Tendsto (fun n ↦ (d : ℝ) ^ 2 *
          ((k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ‖DΦ e ζ‖ ^ 2) (x n))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hDΦ_var ζ hζ).const_mul ((d : ℝ) ^ 2)
      refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (sampleAvgFin_nonneg (fun _ ↦ sq_nonneg _) _)) (fun n ↦ ?_) h0
      simp only [sampleAvgFin_def, smul_eq_mul, Fintype.card_fin]
      have hsum_le : ∑ i : Fin (m n), ‖DΦvec (x n i) ζ‖ ^ 2 ≤
          (d : ℝ) ^ 2 * ∑ i : Fin (m n), ‖DΦ (x n i) ζ‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
          simpa [DΦvec, mul_pow] using
            pow_le_pow_left₀ (norm_nonneg _) (norm_clmToVecCLM_apply_le d (DΦ (x n i) ζ)) 2
      calc (k n : ℝ)⁻¹ * (((m n : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m n), ‖DΦvec (x n i) ζ‖ ^ 2)
          ≤ (k n : ℝ)⁻¹ * (((m n : ℕ) : ℝ)⁻¹ *
              ((d : ℝ) ^ 2 * ∑ i : Fin (m n), ‖DΦ (x n i) ζ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le
              (inv_nonneg.mpr (Nat.cast_nonneg (m n)))) (inv_nonneg.mpr (Nat.cast_nonneg (k n)))
        _ = (d : ℝ) ^ 2 * ((k n : ℝ)⁻¹ * (((m n : ℕ) : ℝ)⁻¹ *
              ∑ i : Fin (m n), ‖DΦ (x n i) ζ‖ ^ 2)) := by ring)
  have hDΦ_ulln' : Tendsto (fun (n : ℕ) ↦ (P n).real
      {y | ε / (3 * ((d * d : ℝ) + 1)) ≤ sSup (Set.range fun ζ : B ↦
        ‖sampleAvgFin (fun e ↦ DΦvec e ζ.1) y -
          sampleAvgFin (fun e ↦ DΦvec e ζ.1) (x n)‖)}) atTop (𝓝 0) :=
    (hDΦ_ulln (ε / (3 * ((d * d : ℝ) + 1))) (by positivity)).congr fun _ ↦
      (let_measureReal_eq _ _ _).symm
  have hsum_tend : Tendsto (fun (n : ℕ) ↦
      (P n).real {y | δ₀ / 2 ≤ ‖θ_hat_shift n y - η₀‖} +
      (P n).real {y | ε / (3 * ((d * d : ℝ) + 1)) ≤ sSup (Set.range fun ζ : B ↦
        ‖sampleAvgFin (fun e ↦ DΦvec e ζ.1) y - sampleAvgFin (fun e ↦ DΦvec e ζ.1) (x n)‖)})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hθ_cons (δ₀ / 2) (half_pos hδ₀)).add hDΦ_ulln'
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hB_cmp.uniformContinuousOn_of_continuous hDΨ_cont) (ε / 3) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hη_hat_tend).eventually
      (gt_mem_nhds (lt_min (half_pos hδ₀) hδ_uc_pos)),
    hDU_sample (ε / 3) (by positivity)] with n hhat hDUs
  have hDU_bdd (y : Fin (k n) → E) :=
    bddAbove_range_norm_sub_of_lip (F := EuclideanSpace ℝ (Fin (d * d)))
      hB_cmp.isBounded (η₀ := η₀)
      (sampleAvgFin_nonneg (fun e ↦ mul_nonneg (Nat.cast_nonneg d) (henvD_nn e)) y)
      (sampleAvgFin_nonneg (fun e ↦ mul_nonneg (Nat.cast_nonneg d) (henvD_nn e)) (x n))
      (fun ζ hζ ↦ sampleAvgFin_lip hlip_d y hζ hη₀_B)
      (fun ζ hζ ↦ sampleAvgFin_lip hlip_d (x n) hζ hη₀_B)
  have hsub : {y | ε * ((√(k n : ℝ))⁻¹ + ‖θ_hat_shift n y - η₀‖) ≤
        ‖(Ψ_est_shift n y (θ_hat_shift n y) - Ψ (θ_hat_shift n y)) -
          (Ψ_est_shift n y η₀ - Ψ η₀)‖} ⊆
      {y | δ₀ / 2 ≤ ‖θ_hat_shift n y - η₀‖} ∪
      {y | ε / (3 * ((d * d : ℝ) + 1)) ≤ sSup (Set.range fun ζ : B ↦
        ‖sampleAvgFin (fun e ↦ DΦvec e ζ.1) y -
          sampleAvgFin (fun e ↦ DΦvec e ζ.1) (x n)‖)} := by
    intro y hy; simp only [Set.mem_ofPred_eq, Set.mem_union] at hy ⊢; by_contra! hgood
    have hmem_hat : θ_hat_shift n y ∈ B' :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hgood.1.le)
    let G (η : EuclideanSpace ℝ (Fin d)) :=
      sampleAvgFin (fun e ↦ Φ e (η + (η_hat n - η₀))) y - Ψ η
    have hshift_mem {η : EuclideanSpace ℝ (Fin d)} (hη : η ∈ B') : η + (η_hat n - η₀) ∈ B := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show η + (η_hat n - η₀) - η₀ = (η - η₀) + (η_hat n - η₀) by abel]
      exact (norm_add_le _ _).trans (by
        linarith [show ‖η - η₀‖ ≤ δ₀ / 2 from Metric.mem_closedBall.mp hη,
          hhat.trans_le (min_le_left _ _)])
    have hG_diff : ∀ η ∈ B', HasFDerivAt G
        (sampleAvgFin (fun e ↦ DΦ e (η + (η_hat n - η₀))) y - DΨ η) η := fun η hη ↦ by
      have hcomp (i : Fin (k n)) : HasFDerivAt (fun η' ↦ Φ (y i) (η' + (η_hat n - η₀)))
          (DΦ (y i) (η + (η_hat n - η₀))) η :=
        (hasFDerivAt_comp_add_right (η_hat n - η₀)).mpr
          (hdiff_Φ (y i) (η + (η_hat n - η₀)) (hshift_mem hη))
      have hsum_d : HasFDerivAt (fun η' ↦ sampleAvgFin (fun e ↦ Φ e (η' + (η_hat n - η₀))) y)
          (sampleAvgFin (fun e ↦ DΦ e (η + (η_hat n - η₀))) y) η := by
        simp_rw [sampleAvgFin_def, Fintype.card_fin]
        exact ((HasFDerivAt.fun_sum fun i _ ↦ hcomp i).const_smul ((k n : ℝ)⁻¹) :
          HasFDerivAt (fun η' ↦ ((k n : ℝ)⁻¹) • ∑ i : Fin (k n),
            Φ (y i) (η' + (η_hat n - η₀))) _ η)
      exact hsum_d.sub
        (hdiff_Ψ η (Metric.closedBall_subset_closedBall (half_le_self hδ₀.le) hη))
    have hDG_bd : ∀ η ∈ B',
        ‖sampleAvgFin (fun e ↦ DΦ e (η + (η_hat n - η₀))) y - DΨ η‖ < ε := by
      intro η hη; let ζ := η + (η_hat n - η₀); have hζ : ζ ∈ B := hshift_mem hη
      have h1 : ‖sampleAvgFin (fun e ↦ DΦ e ζ) y -
          sampleAvgFin (fun e ↦ DΦ e ζ) (x n)‖ < ε / 3 := by
        refine clm_opNorm_lt_of_clmToVecCLM_lt ?_
        rw [show clmToVecCLM d (sampleAvgFin (fun e ↦ DΦ e ζ) y -
            sampleAvgFin (fun e ↦ DΦ e ζ) (x n)) =
            sampleAvgFin (fun e ↦ DΦvec e ζ) y - sampleAvgFin (fun e ↦ DΦvec e ζ) (x n) by
          simp only [DΦvec, sampleAvgFin_def, map_sub, map_smul, map_sum],
          div_div ε 3 ((d * d : ℝ) + 1)]
        exact (le_csSup (hDU_bdd y) ⟨⟨ζ, hζ⟩, rfl⟩).trans_lt hgood.2
      have h3 : ‖DΨ ζ - DΨ η‖ < ε / 3 := by
        rw [← dist_eq_norm]
        exact hδ_uc ζ hζ η (Metric.closedBall_subset_closedBall (half_le_self hδ₀.le) hη)
          (by simpa [ζ, dist_eq_norm] using hhat.trans_le (min_le_right _ _))
      linarith [hDUs ζ hζ, norm_sub_le_norm_sub_add_norm_sub (sampleAvgFin (fun e ↦ DΦ e ζ) y)
        (sampleAvgFin (fun e ↦ DΦ e ζ) (x n)) (DΨ η),
        norm_sub_le_norm_sub_add_norm_sub (sampleAvgFin (fun e ↦ DΦ e ζ) (x n))
        (DΨ ζ) (DΨ η)]
    have hmvt := (convex_closedBall η₀ (δ₀ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun η hη ↦ (hG_diff η hη).hasFDerivWithinAt)
      (fun η hη ↦ (hDG_bd η hη).le) (Metric.mem_closedBall_self (half_pos hδ₀).le) hmem_hat
    rw [show (Ψ_est_shift n y (θ_hat_shift n y) - Ψ (θ_hat_shift n y)) -
        (Ψ_est_shift n y η₀ - Ψ η₀) = G (θ_hat_shift n y) - G η₀ by
      simp only [Ψ_est_shift, G]; abel] at hy
    have hinv_pos : 0 < ε * (√(k n : ℝ))⁻¹ :=
      mul_pos hε (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hk n))))
    linarith
  exact (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)

/-- Pathwise bootstrap Huber sandwich consistency for `C¹` Z-estimators on compact `Θ`. -/
theorem bootstrap_zEstimator_huber_sandwich_of_path {E : Type*} [MeasurableSpace E] {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {m k : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hk : ∀ n, 0 < k n)
    (hk_top : Tendsto k atTop atTop) (x : ∀ n, Fin (m n) → E)
    {Φ : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DΦ : E → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {env envD : E → ℝ} {M_env M_envD : ℝ}
    {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DΨ : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {η₀ : EuclideanSpace ℝ (Fin d)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {η_hat : ℕ → EuclideanSpace ℝ (Fin d)}
    {η_star : ∀ n, (Fin (k n) → E) → EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hΘ : IsCompact Θ) (hη₀ : η₀ ∈ Θ)
    (hB_sub : Metric.closedBall η₀ δ₀ ⊆ Θ) (hη_hat_mem : ∀ n, η_hat n ∈ Θ)
    (hη_hat_tend : Tendsto η_hat atTop (𝓝 η₀)) (hη_star_mem : ∀ n y, η_star n y ∈ Θ)
    (hη_star_meas : ∀ n, have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      AEMeasurable (η_star n) (bootstrapSampleLaw (Fin (k n)) (x n)))
    (henv_nn : ∀ e, 0 ≤ env e) (henvD_nn : ∀ e, 0 ≤ envD e)
    (hΦ_lip : ∀ e, ∀ η₁ ∈ Θ, ∀ η₂ ∈ Θ, ‖Φ e η₁ - Φ e η₂‖ ≤ env e * dist η₁ η₂)
    (hΦ_meas : ∀ η ∈ Θ, Measurable (fun e ↦ Φ e η)) (henv_meas : Measurable env)
    (henv_bd : ∀ᶠ (n : ℕ) in atTop, sampleAvgFin env (x n) ≤ M_env)
    (henv_sq_bd : ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop, sampleAvgFin (fun e ↦ env e ^ 2) (x n) ≤ C)
    (hΦ_var : ∀ η ∈ Θ, Tendsto (fun (n : ℕ) ↦
      (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ‖Φ e η‖ ^ 2) (x n)) atTop (𝓝 0))
    (hdiff_Φ : ∀ e, ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt (Φ e) (DΦ e η) η)
    (hdiff_Ψ : ∀ η ∈ Metric.closedBall η₀ δ₀, HasFDerivAt Ψ (DΨ η) η)
    (hDΦ_lip : ∀ e, ∀ η₁ ∈ Metric.closedBall η₀ δ₀, ∀ η₂ ∈ Metric.closedBall η₀ δ₀,
      ‖DΦ e η₁ - DΦ e η₂‖ ≤ envD e * dist η₁ η₂)
    (hDΨ_cont : ContinuousOn DΨ (Metric.closedBall η₀ δ₀))
    (hDΦ_meas : ∀ η ∈ Metric.closedBall η₀ δ₀, Measurable (fun e ↦ DΦ e η))
    (henvD_meas : Measurable envD)
    (henvD_bd : ∀ᶠ (n : ℕ) in atTop, sampleAvgFin envD (x n) ≤ M_envD)
    (henvD_sq_bd : ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop, sampleAvgFin (fun e ↦ envD e ^ 2) (x n) ≤ C)
    (hDΦ_var : ∀ η ∈ Metric.closedBall η₀ δ₀, Tendsto (fun (n : ℕ) ↦
      (k n : ℝ)⁻¹ * sampleAvgFin (fun e ↦ ‖DΦ e η‖ ^ 2) (x n)) atTop (𝓝 0))
    (hU_sample : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop, ∀ η ∈ Θ,
      ‖sampleAvgFin (fun e ↦ Φ e η) (x n) - Ψ η‖ < c)
    (hDU_sample : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop, ∀ η ∈ Metric.closedBall η₀ δ₀,
      ‖sampleAvgFin (fun e ↦ DΦ e η) (x n) - DΨ η‖ < c)
    (hid : HasIdentifiableZero (fun η : Θ ↦ Ψ η.1) ⟨η₀, hη₀⟩)
    (hV_unit : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)).det) (hS : S.PosSemidef)
    (hscore_clt : TendstoInDistribution
      (fun (n : ℕ) y ↦ √(k n : ℝ) • (sampleAvgFin (fun e ↦ Φ e η₀) y -
        sampleAvgFin (fun e ↦ Φ e η₀) (x n)))
      atTop id (fun (n : ℕ) ↦ have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
        bootstrapSampleLaw (Fin (k n)) (x n))
      (multivariateGaussian 0 S))
    (hZ_sample : Tendsto (fun (n : ℕ) ↦ √(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_hat n)) (x n))
      atTop (𝓝 0))
    (hZ_boot : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      (bootstrapSampleLaw (Fin (k n)) (x n)).real
        {y | ε ≤ ‖√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖}) atTop (𝓝 0)) :
    let V : Matrix (Fin d) (Fin d) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DΨ η₀)
    TendstoInDistribution (fun (n : ℕ) y ↦ √(k n : ℝ) • (η_star n y - η_hat n))
      atTop id (fun (n : ℕ) ↦ have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
        bootstrapSampleLaw (Fin (k n)) (x n))
      (multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose)) := by
  intro V
  have hη₀_B : η₀ ∈ Metric.closedBall η₀ δ₀ := Metric.mem_closedBall_self hδ₀.le
  let P (n : ℕ) := (have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n);
    bootstrapSampleLaw (Fin (k n)) (x n))
  have hprob (n : ℕ) : IsProbabilityMeasure (P n) :=
    isProbabilityMeasure_let_bootstrapSampleLaw (hm n) (x n)
  let θ_hat_shift (n : ℕ) (y : Fin (k n) → E) := η₀ + (η_star n y - η_hat n)
  let Ψ_est_shift (n : ℕ) (y : Fin (k n) → E) (η : EuclideanSpace ℝ (Fin d)) :=
    sampleAvgFin (fun e ↦ Φ e (η + (η_hat n - η₀))) y -
      sampleAvgFin (fun e ↦ Φ e (η_hat n)) (x n)
  have hshift_eq (n : ℕ) (y : Fin (k n) → E) : θ_hat_shift n y - η₀ = η_star n y - η_hat n := by
    dsimp only [θ_hat_shift]; abel
  have hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) η₀ := by
    dsimp only [V]; rw [(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply (DΨ η₀)]
    exact hdiff_Ψ η₀ hη₀_B
  have hθ_meas (n : ℕ) : AEMeasurable (θ_hat_shift n) (P n) := by
    dsimp only [P]
    have h1 := hη_star_meas n
    rw [let_fun_apply (Fin.pos_iff_nonempty.mp (hm n))
      (fun (h : Nonempty (Fin (m n))) ↦
        AEMeasurable (η_star n) (@bootstrapSampleLaw _ _ _ _ _ h _ (x n)))] at h1
    exact (h1.sub_const _).const_add _
  have hΦ_ulln := bootstrap_uniform_lln_in_prob hm hk x hΘ hΦ_lip hΦ_meas henv_meas
    henv_bd (inv_mul_sampleAvgFin_sq_tendsto hk_top x henv_sq_bd) hΦ_var
  have hθ_cons := bootstrap_path_shift_consistency hm hk x hΘ hη₀ hη_hat_tend
    hη_star_mem henv_nn hΦ_lip hΦ_ulln hU_sample hid hZ_boot
  have hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) ↦ (P n).real
      {y | ε ≤ ‖√(k n : ℝ) • Ψ_est_shift n y (θ_hat_shift n y)‖}) atTop (𝓝 0) := by
    intro ε hε
    have hZb' : Tendsto (fun (n : ℕ) ↦ (P n).real
        {y | ε / 2 ≤ ‖√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_star n y)) y‖}) atTop (𝓝 0) :=
      (hZ_boot (ε / 2) (half_pos hε)).congr fun _ ↦ (let_measureReal_eq _ _ _).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZb'
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hZ_sample).eventually
      (gt_mem_nhds (half_pos hε))] with n hn
    refine measureReal_mono (μ := P n) fun y hy ↦ ?_
    have harg : θ_hat_shift n y + (η_hat n - η₀) = η_star n y := by dsimp [θ_hat_shift]; abel
    simp only [Set.mem_ofPred_eq, Ψ_est_shift, harg, smul_sub] at hy ⊢; rw [sub_zero] at hn
    linarith [norm_sub_le (√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_star n y)) y)
      (√(k n : ℝ) • sampleAvgFin (fun e ↦ Φ e (η_hat n)) (x n))]
  have hCLT_score := bootstrap_path_shift_score_clt hm hk x (hB_sub hη₀_B) hη_hat_mem
    hη_hat_tend hΦ_lip hΦ_meas henv_sq_bd hscore_clt
  have hequicont := bootstrap_path_shift_equicont hm hk hk_top x hδ₀ hη_hat_tend henvD_nn
    hdiff_Φ hdiff_Ψ hDΦ_lip hDΨ_cont hDΦ_meas henvD_meas henvD_bd henvD_sq_bd hDΦ_var
    hDU_sample hθ_cons
  simpa only [hshift_eq] using tendstoInDistribution_huber_sandwich_multivariateGaussian
    (r := fun n ↦ √(k n : ℝ)) (Ψ_est := Ψ_est_shift) (θ_hat := θ_hat_shift)
    hV_unit hS (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_top))
    (hasIdentifiableZero_iff.mp hid).1 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT_score
    (HasLaw.id (μ := multivariateGaussian 0 S))
    (HasLaw.id (μ := multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose)))

/-- Countable rational supremum representation of `ProbabilityTheory.kolmogorovCdfDist` for
right-continuous functions. -/
theorem kolmogorovCdfDist_eq_sSup_rat {F G : ℝ → ℝ}
    (hF_rc : ∀ x, ContinuousWithinAt F (Set.Ici x) x)
    (hG_rc : ∀ x, ContinuousWithinAt G (Set.Ici x) x)
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ |F x - G x|)) :
    kolmogorovCdfDist F G = sSup (Set.range fun q : ℚ ↦ |F q - G q|) := by
  have hbdd_q : BddAbove (Set.range fun q : ℚ ↦ |F q - G q|) := by
    obtain ⟨M, hM⟩ := hbdd; exact ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q, rfl⟩⟩
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨q, rfl⟩; exact abs_sub_le_kolmogorovCdfDist hbdd q))
  rw [kolmogorovCdfDist_def]; refine csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨x, rfl⟩; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (((hF_rc x).sub (hG_rc x)).abs) ε hε
    obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ_pos)
    have hclose := Real.dist_eq _ _ ▸
      hδ hxq.le (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxq)]; linarith)
    simp only [Pi.sub_apply] at hclose; linarith [(abs_lt.mp hclose).1, le_csSup hbdd_q ⟨q, rfl⟩])

/-- Measurability of the empirical bootstrap CDF in the sample `ω`. -/
theorem cdf_bootstrapLaw_measurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {m k : ℕ} (hm : 0 < m) (X : Ω → Fin m → E) (hX : Measurable X) {T : Ω → (Fin k → E) → ℝ}
    (hT : Measurable (fun p : Ω × (Fin k → E) ↦ T p.1 p.2)) (t : ℝ) :
    Measurable (fun ω ↦ have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      cdf (bootstrapLaw (Fin k) (T ω) (X ω)) t) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have heq (ω : Ω) : cdf (bootstrapLaw (Fin k) (T ω) (X ω)) t =
      ((m : ℝ) ^ k)⁻¹ * ∑ s : Fin k → Fin m,
        (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (T ω (fun i ↦ X ω (s i))) := by
    have hTω : Measurable (T ω) := hT.comp (measurable_const.prodMk measurable_id)
    have hprob : IsProbabilityMeasure (bootstrapLaw (Fin k) (T ω) (X ω)) :=
      isProbabilityMeasure_bootstrapLaw_of_measurable hTω (X ω)
    rw [cdf_eq_real, ← mul_one ((bootstrapLaw (Fin k) (T ω) (X ω)).real (Set.Iic t)),
      ← smul_eq_mul, ← setIntegral_const, ← integral_indicator measurableSet_Iic]
    exact (integral_bootstrapLaw (ι := Fin k) hTω
      (measurable_const.indicator measurableSet_Iic).stronglyMeasurable (X ω)).trans
      (by simp [Fintype.card_fin, smul_eq_mul])
  simp_rw [heq]; exact ((Finset.measurable_fun_sum Finset.univ fun s _ ↦
    (measurable_const.indicator measurableSet_Iic).comp
      (hT.comp (measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (s i)).comp hX)))).const_mul _)

/-- Convergence in probability to `0` of the bootstrap Kolmogorov CDF distance from almost-sure
pointwise conditional CDF convergence. -/
theorem bootstrap_kolmogorovCdfDist_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {m k : ℕ → ℕ}
    (hm : ∀ n, 0 < m n) (X : ∀ n, Ω → Fin (m n) → E) (hX : ∀ n, Measurable (X n))
    (T : ∀ n, Ω → (Fin (k n) → E) → ℝ)
    (hT : ∀ n, Measurable (fun p : Ω × (Fin (k n) → E) ↦ T n p.1 p.2))
    {G : ℝ → ℝ} (hG : IsCdf G) (hG_cont : Continuous G)
    (hpoint : ∀ᵐ ω ∂P, ∀ t : ℝ, Tendsto (fun (n : ℕ) ↦
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      cdf (bootstrapLaw (Fin (k n)) (T n ω) (X n ω)) t) atTop (𝓝 (G t))) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      kolmogorovCdfDist (cdf (bootstrapLaw (Fin (k n)) (T n ω) (X n ω))) G) atTop (fun _ ↦ 0) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun (n : ℕ) ↦ P.real {ω |
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      δ < kolmogorovCdfDist (cdf (bootstrapLaw (Fin (k n)) (T n ω) (X n ω))) G}) atTop (𝓝 0) := by
  have hkol : TendstoInMeasure P (fun (n : ℕ) ω ↦
      have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
      kolmogorovCdfDist (cdf (bootstrapLaw (Fin (k n)) (T n ω) (X n ω))) G) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_kolmogorovCdfDist_of_pointwise
      (fun n ω ↦ by
        have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n); exact monotone_cdf _)
      (fun n ω t ↦ by
        have : Nonempty (Fin (m n)) := Fin.pos_iff_nonempty.mp (hm n)
        exact (isCdf_cdf _).mem_Icc t)
      hG.monotone hG_cont hG.tendsto_atBot hG.tendsto_atTop fun t ↦
      tendstoInMeasure_of_tendsto_ae (fun n ↦
        (cdf_bootstrapLaw_measurable (hm n) (X n) (hX n) (hT n) t).aestronglyMeasurable)
        (hpoint.mono fun _ hω ↦ hω t)
  refine ⟨hkol, fun δ hδ ↦ ?_⟩
  have hr := tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
    ((tendstoInMeasure_iff_dist.mp hkol) δ hδ)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hr
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  exact hω.le.trans (le_abs_self _)

end BootstrapConsistency

end Papers.arxiv_2106_12677

end
