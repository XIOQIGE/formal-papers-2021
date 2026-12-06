module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Shen, Yan Zhang, Scott Nivison, Zachary
   I. Bell, Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with
   Residual Feedback", arXiv:2109.13866, https://arxiv.org/abs/2109.13866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_13866.LocalSmoothing
public import Papers.arxiv_2109_13866.ProblemSetup

import PaperLib.Probability.Moments.GaussianMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Recursive Second-Moment Bound for Asynchronous Residual Feedback

Minimum activation probability `pMin`, expected squared norm `expectedSqNormGradEst` of the
asynchronous residual-feedback gradient estimator, initial `k = 0` bound, and the geometrically
discounted recursive second-moment inequality (Section 3 Lemma 4).

## Main declarations

* `Papers.arxiv_2109_13866.pMin`: minimum agent activation probability `min_i (p i).toReal`.
* `Papers.arxiv_2109_13866.expectedSqNormGradEst`: total expected squared norm
  `𝔼[‖G_{μ̃}(x_k)‖²] = ∑ i, (p i).toReal * 𝔼[‖G_{μ_i}(x_k)‖²]`.
* `Papers.arxiv_2109_13866.integral_norm_sq_selected_gradEst_eq`: identity
  `𝔼[‖G_{μ_{i_k}}(x_k)‖²] = expectedSqNormGradEst f μ α x₀ p k`.
* `Papers.arxiv_2109_13866.expectedSqNormGradEst_zero_le`: initial second-moment bound at `k = 0`.
* `Papers.arxiv_2109_13866.lemma_4_second_moments_agent`,
  `Papers.arxiv_2109_13866.lemma_4_second_moments`: agent-wise and total recursive second-moment
  bounds (Section 3 Lemma 4).
* `Papers.arxiv_2109_13866.exists_uniformBlock_secondMoment_witness`: concrete non-vacuity witness
  on `UniformBlockEuclidean 2 2`.

## Source correspondence

Formalizes Section 3 Lemma 4 (`root.tex`, lines 313–325; Eq. (12))
of Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, and Michael M. Zavlanos, "Asynchronous
Zeroth-Order Distributed Optimization with Residual Feedback" (`arXiv:2109.13866v1`,
`root.tex`, lines 313–582):

* Minimum activation rate and total estimator second moment: `pMin`, `expectedSqNormGradEst`,
  `integral_norm_sq_selected_gradEst_eq`, `expectedSqNormGradEst_zero_le`.
* Lemma 4 (`root.tex`, lines 313–325): `lemma_4_second_moments_agent`,
  `lemma_4_second_moments`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_13866

/-! ### Minimum Activation Rate and Total Estimator Second Moment -/

section SecondMomentBound

private lemma abs_sub_blockEmbed_le {N d : ℕ}
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    (i : Fin N) (μ : ℝ) (x y : UniformBlockEuclidean N d) (u : EuclideanSpace ℝ (Fin d)) :
    |f (x + μ • blockEmbed (n := fun _ ↦ d) i u) - f y| ≤
      L₀ * (‖x - y‖ + |μ| * ‖u‖) := by
  let v : UniformBlockEuclidean N d := blockEmbed (n := fun _ ↦ d) i u
  calc |f (x + μ • v) - f y|
      ≤ L₀ * ‖(x + μ • v) - y‖ := hf (x + μ • v) y
    _ = L₀ * ‖(x - y) + μ • v‖ := by rw [show (x + μ • v) - y = (x - y) + μ • v by abel]
    _ ≤ L₀ * (‖x - y‖ + ‖μ • v‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hL₀
    _ = L₀ * (‖x - y‖ + |μ| * ‖u‖) := by
        rw [norm_smul, Real.norm_eq_abs, (blockEmbed (n := fun _ ↦ d) i).norm_map]

private lemma integrable_sq_of_memLp_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 μ) : Integrable (fun ω ↦ X ω ^ 2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using hX.integrable_sq

private lemma integrable_finsetSum_block {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_asyncGradEst_pair {N d : ℕ}
    {f : UniformBlockEuclidean N d → ℝ} (hf : Measurable f)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N) (k : ℕ) :
    Measurable (fun q :
        (Finset.range k → Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))) ×
          EuclideanSpace ℝ (Fin d) ↦
      ((f ((asyncStatePrefix f μ α x₀ k q.1).1 +
          μ i • blockEmbed (n := fun _ ↦ d) i q.2) -
        f ((asyncStatePrefix f μ α x₀ k q.1).2 i)) / μ i) •
        blockEmbed (n := fun _ ↦ d) i q.2) := by
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
  have hst := (measurable_asyncStatePrefix hf μ α x₀ k).comp
    (measurable_fst : Measurable (fun q : (Finset.range k → Step) ×
      EuclideanSpace ℝ (Fin d) ↦ q.1))
  have hemb := (blockEmbed (n := fun _ ↦ d) i).continuous.measurable.comp
    (measurable_snd : Measurable (fun q : (Finset.range k → Step) ×
      EuclideanSpace ℝ (Fin d) ↦ q.2))
  exact (((hf.comp ((measurable_fst.comp hst).add (hemb.const_smul (μ i)))).sub
    (hf.comp ((measurable_pi_apply i).comp (measurable_snd.comp hst)))).div_const (μ i)).smul hemb

/-- Minimum agent activation probability `pMin p = min_i (p i).toReal` for `p : PMF (Fin N)`. -/
@[expose]
noncomputable def pMin {N : ℕ} (p : PMF (Fin N)) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.inf' h (fun i ↦ (p i).toReal)
  else 0

/-- Defining formula for `pMin`. -/
theorem pMin_def {N : ℕ} (p : PMF (Fin N)) :
    pMin p = if h : (Finset.univ : Finset (Fin N)).Nonempty then
      Finset.univ.inf' h (fun i ↦ (p i).toReal) else 0 := rfl

private lemma finset_univ_nonempty_of_pmf {N : ℕ} (p : PMF (Fin N)) :
    (Finset.univ : Finset (Fin N)).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsum : ∑' i : Fin N, p i = 0 := by
    rw [tsum_eq_sum (s := Finset.univ) fun i hi ↦ absurd (Finset.mem_univ i) hi, hempty,
      Finset.sum_empty]
  have h1 := p.tsum_coe; rw [hsum] at h1; exact zero_ne_one h1

/-- `pMin p` bounds every agent probability `(p i).toReal` from below. -/
theorem pMin_le {N : ℕ} (p : PMF (Fin N)) (i : Fin N) : pMin p ≤ (p i).toReal := by
  rw [pMin_def, dite_eq_left (finset_univ_nonempty_of_pmf p)]
  exact Finset.inf'_le (fun j : Fin N ↦ (p j).toReal) (Finset.mem_univ i)

/-- Nonnegativity of `pMin p`. -/
theorem pMin_nonneg {N : ℕ} (p : PMF (Fin N)) : 0 ≤ pMin p := by
  rw [pMin_def, dite_eq_left (finset_univ_nonempty_of_pmf p)]
  exact (Finset.le_inf'_iff _ _).2 fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `pMin p ≤ 1`. -/
theorem pMin_le_one {N : ℕ} (p : PMF (Fin N)) : pMin p ≤ 1 := by
  obtain ⟨i, _⟩ := finset_univ_nonempty_of_pmf p
  exact (pMin_le p i).trans
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one i))

private lemma sum_pmf_toReal {N : ℕ} (p : PMF (Fin N)) :
    ∑ i : Fin N, (p i).toReal = 1 := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin N)), p i ≠ ⊤ := fun i _ ↦ p.apply_ne_top i
  have htsum : ∑' i : Fin N, p i = ∑ i : Fin N, p i := tsum_fintype (fun i : Fin N ↦ p i)
  rw [← ENNReal.toReal_sum hne, ← htsum, p.tsum_coe, ENNReal.toReal_one]

/-- Total expected squared norm of the asynchronous gradient estimator at iteration `k`:
`𝔼[‖G_{μ̃}(x_k)‖²] = ∑ i, (p i).toReal * 𝔼[‖G_{μ_i}(x_k)‖²]`. -/
@[expose]
noncomputable def expectedSqNormGradEst {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (p : PMF (Fin N)) (k : ℕ) : ℝ :=
  ∑ i : Fin N,
    (p i).toReal * ∫ ω, ‖asyncGradEst f μ α x₀ i k ω‖ ^ 2 ∂(asyncMeasure p (fun _ ↦ d))

/-- Defining formula for `expectedSqNormGradEst`. -/
theorem expectedSqNormGradEst_def {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (p : PMF (Fin N)) (k : ℕ) :
    expectedSqNormGradEst f μ α x₀ p k =
      ∑ i : Fin N, (p i).toReal *
        ∫ ω, ‖asyncGradEst f μ α x₀ i k ω‖ ^ 2 ∂(asyncMeasure p (fun _ ↦ d)) := rfl

/-- Nonnegativity of `expectedSqNormGradEst`. -/
theorem expectedSqNormGradEst_nonneg {N d : ℕ} (f : UniformBlockEuclidean N d → ℝ)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) (p : PMF (Fin N)) (k : ℕ) :
    0 ≤ expectedSqNormGradEst f μ α x₀ p k :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Independence of the prefix-and-perturbation pair
`((Finset.range k).restrict ω, samplePerturb k ω i)` from the active agent `selectedAgent k ω`
under `asyncMeasure p n`. -/
theorem indepFun_restrict_range_prod_samplePerturb_selectedAgent {N : ℕ} {n : Fin N → ℕ}
    (p : PMF (Fin N)) (k : ℕ) (i : Fin N) :
    ProbabilityTheory.IndepFun
      (fun ω : AsyncSampleSpace N n ↦ ((Finset.range k).restrict ω, samplePerturb k ω i))
      (selectedAgent (n := n) k) (asyncMeasure p n) := by
  let P := asyncMeasure p n
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin (n j)))
  let R := (Finset.range k).restrict (π := fun _ : ℕ ↦ Step)
  let I := selectedAgent (N := N) (n := n) k
  let U : AsyncSampleSpace N n → EuclideanSpace ℝ (Fin (n i)) := fun ω ↦ samplePerturb k ω i
  have hR_meas : Measurable R := Finset.measurable_restrict (Finset.range k)
  have hI_meas : Measurable I := measurable_selectedAgent k
  have hU_meas : Measurable U := measurable_samplePerturb k i
  have hRIU : ProbabilityTheory.IndepFun R (fun ω ↦ (I ω, U ω)) P :=
    (indepFun_restrict_range_step p k).comp measurable_id
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hmap_RU : P.map (fun ω ↦ (R ω, U ω)) = (P.map R).prod (P.map U) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hR_meas.aemeasurable hU_meas.aemeasurable).1 (hRIU.comp measurable_id measurable_snd)
  have hmap_IU : P.map (fun ω ↦ (I ω, U ω)) = (P.map I).prod (P.map U) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hI_meas.aemeasurable hU_meas.aemeasurable).1 (indepFun_selectedAgent_samplePerturb p k i)
  have hmap_RIU : P.map (fun ω ↦ (R ω, (I ω, U ω))) =
      (P.map R).prod ((P.map I).prod (P.map U)) := by
    rw [← hmap_IU]
    exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hR_meas.aemeasurable (hI_meas.prodMk hU_meas).aemeasurable).1 hRIU
  let e : (Finset.range k → Step) × (Fin N × EuclideanSpace ℝ (Fin (n i))) ≃ᵐ
      ((Finset.range k → Step) × EuclideanSpace ℝ (Fin (n i))) × Fin N :=
    { toFun := fun q ↦ ((q.1, q.2.2), q.2.1), invFun := fun q ↦ (q.1.1, (q.2, q.1.2)),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      measurable_toFun := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp measurable_snd),
      measurable_invFun := (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) }
  have he_mp : MeasurePreserving e
      ((P.map R).prod ((P.map I).prod (P.map U)))
      (((P.map R).prod (P.map U)).prod (P.map I)) := by
    refine ⟨e.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (hs.prod ht)]
    have hmeas_pre := e.measurable (hs.prod ht)
    rw [Measure.prod_apply (μ := P.map R) (ν := (P.map I).prod (P.map U)) hmeas_pre,
      Measure.prod_apply (μ := P.map R) (ν := P.map U) hs,
      ← lintegral_mul_const' ((P.map I) t) _ (measure_ne_top (P.map I) t)]
    refine lintegral_congr_ae (Eventually.of_forall fun (r : Finset.range k → Step) ↦ ?_)
    dsimp only
    have hsub_eq : Prod.mk r ⁻¹' (e ⁻¹' (s ×ˢ t)) = t ×ˢ (Prod.mk r ⁻¹' s) := by
      ext ⟨j, u⟩; simp [e, and_comm]
    rw [hsub_eq, Measure.prod_prod, mul_comm]
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    ((hR_meas.prodMk hU_meas).aemeasurable) hI_meas.aemeasurable]
  have hcomp_eq : (fun ω : AsyncSampleSpace N n ↦ ((R ω, U ω), I ω)) =
      e ∘ fun ω ↦ (R ω, (I ω, U ω)) := rfl
  rw [hcomp_eq, ← Measure.map_map e.measurable (hR_meas.prodMk (hI_meas.prodMk hU_meas)),
    hmap_RIU, he_mp.map_eq, ← hmap_RU]

/-- Expectation of the active agent's squared gradient-estimator norm equals
`expectedSqNormGradEst`:
`𝔼[‖G_{μ_{i_k}}(x_k)‖²] = ∑ i, (p i).toReal * 𝔼[‖G_{μ_i}(x_k)‖²]`. -/
theorem integral_norm_sq_selected_gradEst_eq {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (hμ : ∀ i : Fin N, μ i ≠ 0)
    (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    ∫ ω, ‖asyncGradEst f μ α x₀ (selectedAgent k ω) k ω‖ ^ 2
        ∂(asyncMeasure p (fun _ ↦ d)) =
      expectedSqNormGradEst f μ α x₀ p k := by
  let P := asyncMeasure p (fun _ ↦ d)
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
  have hpt : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      ‖asyncGradEst f μ α x₀ (selectedAgent k ω) k ω‖ ^ 2) =
      fun ω ↦ ∑ i : Fin N,
        (if selectedAgent k ω = i then (1 : ℝ) else 0) *
          ‖asyncGradEst f μ α x₀ i k ω‖ ^ 2 := funext fun ω ↦ by simp
  have hint_term : ∀ i : Fin N, Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      (if selectedAgent k ω = i then (1 : ℝ) else 0) *
        ‖asyncGradEst f μ α x₀ i k ω‖ ^ 2) P := fun i ↦ by
    have hsq_int := (memLp_two_asyncGradEst p h.lipschitz_bound hμ α x₀ i k).norm.integrable_sq
    have hsq_meas := (measurable_asyncGradEst h.measurable μ α x₀ i k).norm.pow_const 2
    have hind_meas : Measurable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        if selectedAgent k ω = i then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun (measurable_selectedAgent k) measurable_const)
        measurable_const measurable_const
    refine hsq_int.mono' (hind_meas.mul hsq_meas).aestronglyMeasurable ?_
    filter_upwards with ω; split_ifs <;> simp [norm_nonneg]
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hint_term i, expectedSqNormGradEst_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let X₁ : AsyncSampleSpace N (fun _ ↦ d) → ℝ := fun ω ↦ ‖asyncGradEst f μ α x₀ i k ω‖ ^ 2
  let X₂ : AsyncSampleSpace N (fun _ ↦ d) → ℝ :=
    fun ω ↦ if selectedAgent k ω = i then (1 : ℝ) else 0
  have hdet := (measurable_asyncGradEst_pair h.measurable μ α x₀ i k).norm.pow_const 2
  have hcomp : X₁ = (fun q : (Finset.range k → Step) × EuclideanSpace ℝ (Fin d) ↦
      ‖((f ((asyncStatePrefix f μ α x₀ k q.1).1 +
          μ i • blockEmbed (n := fun _ ↦ d) i q.2) -
        f ((asyncStatePrefix f μ α x₀ k q.1).2 i)) / μ i) •
        blockEmbed (n := fun _ ↦ d) i q.2‖ ^ 2) ∘
      fun ω ↦ ((Finset.range k).restrict ω, samplePerturb k ω i) := by
    ext ω; simp [X₁, asyncGradEst_def, asyncIterate_eq_prefix, asyncPrevQuery_eq_prefix]
  have hX₁_meas : Measurable X₁ := by
    rw [hcomp]
    exact hdet.comp ((Finset.measurable_restrict (Finset.range k)).prodMk
      (measurable_samplePerturb k i))
  have hX₂_meas : Measurable X₂ :=
    Measurable.ite (measurableSet_eq_fun (measurable_selectedAgent k) measurable_const)
      measurable_const measurable_const
  have hindep : ProbabilityTheory.IndepFun X₁ X₂ P := by
    have hcomp2 : X₂ = (fun j : Fin N ↦ if j = i then (1 : ℝ) else 0) ∘ selectedAgent k := rfl
    rw [hcomp, hcomp2]
    exact (indepFun_restrict_range_prod_samplePerturb_selectedAgent p k i).comp
      hdet Measurable.of_discrete
  have hmul_eq : (fun ω ↦ (if selectedAgent k ω = i then (1 : ℝ) else 0) *
      ‖asyncGradEst f μ α x₀ i k ω‖ ^ 2) = fun ω ↦ X₁ ω * X₂ ω :=
    funext fun ω ↦ by simp [X₁, X₂, mul_comm]
  rw [hmul_eq, hindep.integral_fun_mul_eq_mul_integral
    hX₁_meas.aestronglyMeasurable hX₂_meas.aestronglyMeasurable]
  have hX₂_int : ∫ ω, X₂ ω ∂P = (p i).toReal := by
    change ∫ ω, ((fun j : Fin N ↦ if j = i then (1 : ℝ) else 0) ∘ selectedAgent k) ω ∂P =
      (p i).toReal
    have hdiscr : Measurable (fun j : Fin N ↦ if j = i then (1 : ℝ) else 0) :=
      Measurable.of_discrete
    rw [(selectedAgent_hasLaw p k).integral_comp hdiscr.aestronglyMeasurable]
    simp [PMF.integral_eq_sum]
  rw [hX₂_int, mul_comm]

private lemma integral_norm_sq_samplePerturb {N d : ℕ} (p : PMF (Fin N)) (t : ℕ) (i : Fin N) :
    ∫ ω : AsyncSampleSpace N (fun _ ↦ d), ‖samplePerturb t ω i‖ ^ 2
        ∂(asyncMeasure p (fun _ ↦ d)) = (d : ℝ) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) := by fun_prop
  change ∫ ω, ((fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) ∘ fun ω ↦ samplePerturb t ω i) ω
    ∂(asyncMeasure p (fun _ ↦ d)) = (d : ℝ)
  rw [(samplePerturb_hasLaw (N := N) (n := fun _ ↦ d) p t i).integral_comp
      hcont.aestronglyMeasurable,
    ProbabilityTheory.integral_norm_sq_stdGaussian_of_inner, finrank_euclideanSpace_fin]

private lemma integral_norm_pow_four_samplePerturb_le {N d : ℕ} (p : PMF (Fin N)) (t : ℕ)
    (i : Fin N) :
    ∫ ω : AsyncSampleSpace N (fun _ ↦ d), ‖samplePerturb t ω i‖ ^ 4
        ∂(asyncMeasure p (fun _ ↦ d)) ≤ ((d : ℝ) + 4) ^ 2 := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 4) := by fun_prop
  change ∫ ω, ((fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 4) ∘ fun ω ↦ samplePerturb t ω i) ω
    ∂(asyncMeasure p (fun _ ↦ d)) ≤ ((d : ℝ) + 4) ^ 2
  rw [(samplePerturb_hasLaw (N := N) (n := fun _ ↦ d) p t i).integral_comp
    hcont.aestronglyMeasurable]
  simpa only [finrank_euclideanSpace_fin] using
    ProbabilityTheory.integral_norm_pow_four_stdGaussian_le (EuclideanSpace ℝ (Fin d))

private lemma integral_asyncGradEst_zero_sq_le {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N) :
    ∫ ω, ‖asyncGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ i 0 ω‖ ^ 2
        ∂(asyncMeasure p (fun _ ↦ d)) ≤
      4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) := by
  let P := asyncMeasure p (fun _ ↦ d)
  have hL₀ := h.nonneg_lip
  have hμ_pos : 0 < |μ| := abs_pos.2 hμ
  have hpt : ∀ ω : AsyncSampleSpace N (fun _ ↦ d),
      ‖asyncGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ i 0 ω‖ ^ 2 ≤
        L₀ ^ 2 * ‖samplePerturb 0 ω i‖ ^ 4 := by
    intro ω
    rw [asyncGradEst_def, asyncIterate_zero, asyncPrevQuery_zero, norm_smul, Real.norm_eq_abs,
      abs_div, (blockEmbed (n := fun _ ↦ d) i).norm_map]
    set u0 : EuclideanSpace ℝ (Fin d) := samplePerturb 0 ω i
    have hdiff := abs_sub_blockEmbed_le hL₀ h.lipschitz_bound i μ x₀ x₀ u0
    rw [sub_self, norm_zero, zero_add] at hdiff
    have hdiv : |f (x₀ + μ • blockEmbed (n := fun _ ↦ d) i u0) - f x₀| / |μ| ≤ L₀ * ‖u0‖ := by
      rw [div_le_iff₀ hμ_pos]; linarith
    calc ((|f (x₀ + μ • blockEmbed (n := fun _ ↦ d) i u0) - f x₀| / |μ|) * ‖u0‖) ^ 2
        ≤ (L₀ * ‖u0‖ * ‖u0‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hdiv (norm_nonneg u0)) 2
      _ = L₀ ^ 2 * ‖u0‖ ^ 4 := by ring
  have hLHS_int :=
    (memLp_two_asyncGradEst p h.lipschitz_bound (fun _ ↦ hμ) (fun _ ↦ α) x₀ i 0).norm.integrable_sq
  have h4_int : Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      ‖samplePerturb 0 ω i‖ ^ 4) P := by
    rw [show (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ ‖samplePerturb 0 ω i‖ ^ 4) =
      fun ω ↦ (‖samplePerturb 0 ω i‖ ^ 2) ^ 2 from funext fun ω ↦ by ring]
    exact integrable_sq_of_memLp_real (memLp_two_norm_sq_samplePerturb p 0 i)
  calc ∫ ω, ‖asyncGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ i 0 ω‖ ^ 2 ∂P
      ≤ ∫ ω, L₀ ^ 2 * ‖samplePerturb 0 ω i‖ ^ 4 ∂P :=
        integral_mono hLHS_int (h4_int.const_mul (L₀ ^ 2)) hpt
    _ = L₀ ^ 2 * ∫ ω, ‖samplePerturb 0 ω i‖ ^ 4 ∂P := integral_const_mul _ _
    _ ≤ L₀ ^ 2 * ((d : ℝ) + 4) ^ 2 :=
        mul_le_mul_of_nonneg_left (integral_norm_pow_four_samplePerturb_le p 0 i) (sq_nonneg L₀)
    _ ≤ 4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) := by
        nlinarith [sq_nonneg L₀, sq_nonneg (d : ℝ), sq_nonneg (4 + (d : ℝ))]

/-- Initial second-moment bound at iteration `k = 0`:
`𝔼[‖G_{μ̃}(x_0)‖²] ≤ 4 L₀² ((4 + d)² + d²)`. -/
theorem expectedSqNormGradEst_zero_le {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d) :
    expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p 0 ≤
      4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) := by
  rw [expectedSqNormGradEst_def]
  set C : ℝ := 4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2)
  calc ∑ i : Fin N, (p i).toReal *
          ∫ ω, ‖asyncGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ i 0 ω‖ ^ 2
            ∂(asyncMeasure p (fun _ ↦ d))
      ≤ ∑ i : Fin N, (p i).toReal * C :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (integral_asyncGradEst_zero_sq_le p h hμ α x₀ i) ENNReal.toReal_nonneg
    _ = (∑ i : Fin N, (p i).toReal) * C := (Finset.sum_mul Finset.univ _ C).symm
    _ = C := by rw [sum_pmf_toReal, one_mul]

/-! ### Recursive Second-Moment Bound (Section 3 Lemma 4) -/

private def lastActiveAge {N d : ℕ} (i : Fin N) (k : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) : ℕ :=
  if h : (Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range k)).Nonempty then
    k - (Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range k)).max' h
  else k

private def lastActivePerturb {N d : ℕ} (i : Fin N) (k : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) : EuclideanSpace ℝ (Fin d) :=
  if h : (Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range k)).Nonempty then
    samplePerturb ((Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range k)).max' h) ω i
  else 0

private def noHitIco {N d : ℕ} (i : Fin N) (a b : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) : ℝ :=
  ∏ r ∈ Finset.Ico a b, if selectedAgent r ω = i then (0 : ℝ) else 1

private lemma lastActiveAge_le {N d : ℕ} (i : Fin N) (k : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    lastActiveAge i k ω ≤ k := by
  dsimp only [lastActiveAge]; split_ifs; exacts [Nat.sub_le _ _, le_rfl]

private lemma le_lastActiveAge_iff {N d : ℕ} (i : Fin N) {k s : ℕ} (hs : s < k)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    s + 1 ≤ lastActiveAge i k ω ↔
      ∀ r ∈ Finset.Ico (k - s) k, selectedAgent r ω ≠ i := by
  dsimp only [lastActiveAge]
  set S := Finset.filter (fun r ↦ selectedAgent r ω = i) (Finset.range k)
  split_ifs with h
  · have hmax := Finset.max'_mem S h
    rw [Finset.mem_filter, Finset.mem_range] at hmax
    refine ⟨fun hle r hr hri ↦ ?_, fun hnone ↦ ?_⟩
    · rw [Finset.mem_Ico] at hr
      have hle_max := Finset.le_max' S r (Finset.mem_filter.2 ⟨Finset.mem_range.2 hr.2, hri⟩)
      omega
    · by_contra hlt
      exact hnone (S.max' h) (Finset.mem_Ico.2 ⟨by omega, hmax.1⟩) hmax.2
  · refine ⟨fun _ r hr hri ↦ ?_, fun _ ↦ by omega⟩
    rw [Finset.mem_Ico] at hr
    exact h ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr.2, hri⟩⟩

private lemma noHitIco_eq_ite {N d : ℕ} (i : Fin N) (a b : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    noHitIco i a b ω =
      if ∀ r ∈ Finset.Ico a b, selectedAgent r ω ≠ i then (1 : ℝ) else 0 := by
  classical
  dsimp only [noHitIco]
  split_ifs with h
  · exact Finset.prod_eq_one fun r hr ↦ by simp [h r hr]
  · push Not at h; obtain ⟨r, hr, hri⟩ := h
    exact Finset.prod_eq_zero hr (by simp [hri])

private lemma indicator_lastActiveAge_eq_noHitIco {N d : ℕ} (i : Fin N) {k s : ℕ}
    (hs : s < k) (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) = noHitIco i (k - s) k ω := by
  rw [noHitIco_eq_ite]
  by_cases h : s + 1 ≤ lastActiveAge i k ω
  · have hiff := (le_lastActiveAge_iff i hs ω).1 h
    rw [ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot h),
      ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hiff)]
  · have hiff : ¬ ∀ r ∈ Finset.Ico (k - s) k, selectedAgent r ω ≠ i :=
      fun hall ↦ h ((le_lastActiveAge_iff i hs ω).2 hall)
    rw [ite_eq_right_iff.2 fun hpos ↦ False.elim (h hpos),
      ite_eq_right_iff.2 fun hpos ↦ False.elim (hiff hpos)]

private lemma asyncPrevQuery_eq_lastActiveAge {N d : ℕ}
    (f : UniformBlockEuclidean N d → ℝ) (μ α : Fin N → ℝ)
    (x₀ : UniformBlockEuclidean N d) (i : Fin N) (k : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    asyncPrevQuery f μ α x₀ k ω i =
      asyncIterate f μ α x₀ (k - lastActiveAge i k ω) ω +
        μ i • blockEmbed i (lastActivePerturb i k ω) := by
  induction k with
  | zero => simp [lastActiveAge, lastActivePerturb]
  | succ k ih =>
    by_cases hik : selectedAgent k ω = i
    · have hk_mem : k ∈ Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range (k + 1)) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self k), hik⟩
      have hne1 :
          (Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range (k + 1))).Nonempty :=
        ⟨k, hk_mem⟩
      have hmax1 :
          (Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range (k + 1))).max' hne1 = k :=
        (Finset.max'_eq_iff _ hne1 k).2 ⟨hk_mem, fun r hr ↦
          Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)⟩
      have hage1 : lastActiveAge i (k + 1) ω = 1 := by simp [lastActiveAge, hne1, hmax1]
      have hpert1 : lastActivePerturb i (k + 1) ω = samplePerturb k ω i := by
        simp [lastActivePerturb, hne1, hmax1]
      rw [hage1, hpert1, Nat.add_sub_cancel, ← hik, asyncPrevQuery_succ_self]
    · have hSk_eq : Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range (k + 1)) =
          Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range k) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨hr, hri⟩ ↦ ⟨hr.resolve_right (fun h ↦ hik (h ▸ hri)), hri⟩,
          fun ⟨hr, hri⟩ ↦ ⟨Or.inl hr, hri⟩⟩
      rw [asyncPrevQuery_succ_ne f μ α x₀ k ω (Ne.symm hik), ih]
      dsimp only [lastActiveAge, lastActivePerturb]; rw [hSk_eq]
      split_ifs with hne
      · have hmax_lt := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1
        rw [show k + 1 - (k + 1 - (Finset.filter (fun s ↦ selectedAgent s ω = i)
          (Finset.range k)).max' hne) =
          k - (k - (Finset.filter (fun s ↦ selectedAgent s ω = i)
            (Finset.range k)).max' hne) by omega]
      · simp

private lemma norm_sub_sq_le_sum_steps {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) {m k : ℕ} (hm : m ≤ k) :
    ‖x k - x (k - m)‖ ^ 2 ≤
      (k : ℝ) * ∑ s ∈ Finset.range k,
        (if s + 1 ≤ m then (1 : ℝ) else 0) * ‖x (k - s) - x (k - (s + 1))‖ ^ 2 := by
  have htele : x k - x (k - m) = ∑ s ∈ Finset.range m, (x (k - s) - x (k - (s + 1))) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]; abel
  rw [htele]
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le (Finset.range m) fun s ↦ x (k - s) - x (k - (s + 1))) 2
  have hsq2 : (∑ s ∈ Finset.range m, ‖x (k - s) - x (k - (s + 1))‖) ^ 2 ≤
      (m : ℝ) * ∑ s ∈ Finset.range m, ‖x (k - s) - x (k - (s + 1))‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range m)
      (f := fun s ↦ ‖x (k - s) - x (k - (s + 1))‖)
  have hsum_ite : ∑ s ∈ Finset.range m, ‖x (k - s) - x (k - (s + 1))‖ ^ 2 =
      ∑ s ∈ Finset.range k,
        (if s + 1 ≤ m then (1 : ℝ) else 0) * ‖x (k - s) - x (k - (s + 1))‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.range_mono hm)]
    · refine Finset.sum_congr rfl fun s hs ↦ by simp [Finset.mem_range.1 hs]
    · intro s _ hs_not
      simp [show ¬ (s + 1 ≤ m) from fun hle ↦ hs_not (Finset.mem_range.2 hle)]
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range k,
      (if s + 1 ≤ m then (1 : ℝ) else 0) * ‖x (k - s) - x (k - (s + 1))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  calc ‖∑ s ∈ Finset.range m, (x (k - s) - x (k - (s + 1)))‖ ^ 2
      ≤ (m : ℝ) * ∑ s ∈ Finset.range m, ‖x (k - s) - x (k - (s + 1))‖ ^ 2 := hsq1.trans hsq2
    _ = (m : ℝ) * ∑ s ∈ Finset.range k,
          (if s + 1 ≤ m then (1 : ℝ) else 0) * ‖x (k - s) - x (k - (s + 1))‖ ^ 2 := by
        rw [hsum_ite]
    _ ≤ (k : ℝ) * ∑ s ∈ Finset.range k,
          (if s + 1 ≤ m then (1 : ℝ) else 0) * ‖x (k - s) - x (k - (s + 1))‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) hsum_nn

private lemma norm_asyncGradEst_succ_sq_le {N d : ℕ}
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : ℝ} (hμ : μ ≠ 0) (i : Fin N)
    (xk xm : UniformBlockEuclidean N d) (uk wm : EuclideanSpace ℝ (Fin d)) :
    ‖((f (xk + μ • blockEmbed (n := fun _ ↦ d) i uk) -
        f (xm + μ • blockEmbed (n := fun _ ↦ d) i wm)) / μ) •
        blockEmbed (n := fun _ ↦ d) i uk‖ ^ 2 ≤
      (2 * L₀ ^ 2 / μ ^ 2) * (‖xk - xm‖ ^ 2 * ‖uk‖ ^ 2) +
        4 * L₀ ^ 2 * ‖uk‖ ^ 4 + 4 * L₀ ^ 2 * (‖wm‖ ^ 2 * ‖uk‖ ^ 2) := by
  have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  let vk : UniformBlockEuclidean N d := blockEmbed (n := fun _ ↦ d) i uk
  let vm : UniformBlockEuclidean N d := blockEmbed (n := fun _ ↦ d) i wm
  have hvk : ‖vk‖ = ‖uk‖ := (blockEmbed (n := fun _ ↦ d) i).norm_map uk
  have hgrad_norm : ‖((f (xk + μ • vk) - f (xm + μ • vm)) / μ) • vk‖ ^ 2 =
      ((f (xk + μ • vk) - f (xm + μ • vm)) ^ 2 / μ ^ 2) * ‖uk‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hvk, mul_pow, abs_div, div_pow, sq_abs, sq_abs]
  have ha_bound : (f (xk + μ • vk) - f (xm + μ • vk)) ^ 2 ≤ L₀ ^ 2 * ‖xk - xm‖ ^ 2 := by
    have h1 : |f (xk + μ • vk) - f (xm + μ • vk)| ≤ L₀ * ‖xk - xm‖ := by
      have hsub : (xk + μ • vk) - (xm + μ • vk) = xk - xm := by abel
      calc |f (xk + μ • vk) - f (xm + μ • vk)|
          ≤ L₀ * ‖(xk + μ • vk) - (xm + μ • vk)‖ := hf (xk + μ • vk) (xm + μ • vk)
        _ = L₀ * ‖xk - xm‖ := by rw [hsub]
    rw [← sq_abs (f (xk + μ • vk) - f (xm + μ • vk))]
    calc |f (xk + μ • vk) - f (xm + μ • vk)| ^ 2
        ≤ (L₀ * ‖xk - xm‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = L₀ ^ 2 * ‖xk - xm‖ ^ 2 := by ring
  have hb_bound : (f (xm + μ • vk) - f (xm + μ • vm)) ^ 2 ≤
      2 * L₀ ^ 2 * μ ^ 2 * (‖uk‖ ^ 2 + ‖wm‖ ^ 2) := by
    have h1 := abs_sub_blockEmbed_le hL₀ hf i μ xm (xm + μ • vm) uk
    have hsub : xm - (xm + μ • vm) = -(μ • vm) := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs,
      (blockEmbed (n := fun _ ↦ d) i).norm_map] at h1
    have h1' : |f (xm + μ • vk) - f (xm + μ • vm)| ≤ L₀ * (|μ| * (‖wm‖ + ‖uk‖)) := by
      simpa [mul_add, add_comm] using h1
    have h2 : (f (xm + μ • vk) - f (xm + μ • vm)) ^ 2 ≤
        L₀ ^ 2 * μ ^ 2 * (‖wm‖ + ‖uk‖) ^ 2 := by
      rw [← sq_abs (f (xm + μ • vk) - f (xm + μ • vm))]
      calc |f (xm + μ • vk) - f (xm + μ • vm)| ^ 2
          ≤ (L₀ * (|μ| * (‖wm‖ + ‖uk‖))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
        _ = L₀ ^ 2 * μ ^ 2 * (‖wm‖ + ‖uk‖) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
    nlinarith [sq_nonneg (‖wm‖ - ‖uk‖), mul_nonneg (sq_nonneg L₀) (sq_nonneg μ)]
  have hsq_ab : (f (xk + μ • vk) - f (xm + μ • vm)) ^ 2 ≤
      2 * (f (xk + μ • vk) - f (xm + μ • vk)) ^ 2 +
        2 * (f (xm + μ • vk) - f (xm + μ • vm)) ^ 2 := by
    nlinarith [sq_nonneg ((f (xk + μ • vk) - f (xm + μ • vk)) -
      (f (xm + μ • vk) - f (xm + μ • vm)))]
  have hdiv : (f (xk + μ • vk) - f (xm + μ • vm)) ^ 2 / μ ^ 2 ≤
      (2 * L₀ ^ 2 / μ ^ 2) * ‖xk - xm‖ ^ 2 + 4 * L₀ ^ 2 * (‖uk‖ ^ 2 + ‖wm‖ ^ 2) := by
    rw [div_le_iff₀ hμ2_pos]
    have heq : ((2 * L₀ ^ 2 / μ ^ 2) * ‖xk - xm‖ ^ 2 +
        4 * L₀ ^ 2 * (‖uk‖ ^ 2 + ‖wm‖ ^ 2)) * μ ^ 2 =
        2 * L₀ ^ 2 * ‖xk - xm‖ ^ 2 + 4 * L₀ ^ 2 * μ ^ 2 * (‖uk‖ ^ 2 + ‖wm‖ ^ 2) := by
      field_simp
    linarith
  rw [hgrad_norm]
  calc ((f (xk + μ • vk) - f (xm + μ • vm)) ^ 2 / μ ^ 2) * ‖uk‖ ^ 2
      ≤ ((2 * L₀ ^ 2 / μ ^ 2) * ‖xk - xm‖ ^ 2 +
          4 * L₀ ^ 2 * (‖uk‖ ^ 2 + ‖wm‖ ^ 2)) * ‖uk‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    _ = (2 * L₀ ^ 2 / μ ^ 2) * (‖xk - xm‖ ^ 2 * ‖uk‖ ^ 2) +
          4 * L₀ ^ 2 * ‖uk‖ ^ 4 + 4 * L₀ ^ 2 * (‖wm‖ ^ 2 * ‖uk‖ ^ 2) := by ring

private def lastActiveEvent {N d : ℕ} (i : Fin N) (k t : ℕ) :
    Set (AsyncSampleSpace N (fun _ ↦ d)) :=
  {ω : AsyncSampleSpace N (fun _ ↦ d) |
    selectedAgent t ω = i ∧ ∀ r ∈ Finset.Ico (t + 1) k, selectedAgent r ω ≠ i}

private lemma measurableSet_lastActiveEvent {N d : ℕ} (i : Fin N) (k t : ℕ) :
    MeasurableSet (lastActiveEvent (N := N) (d := d) i k t) := by
  dsimp only [lastActiveEvent]
  rw [Set.ofPred_and]
  refine MeasurableSet.inter
    (measurableSet_eq_fun (measurable_selectedAgent t)
      (measurable_const : Measurable (fun _ : AsyncSampleSpace N (fun _ ↦ d) ↦ i))) ?_
  have heq : {ω : AsyncSampleSpace N (fun _ ↦ d) |
      ∀ r ∈ Finset.Ico (t + 1) k, selectedAgent r ω ≠ i} =
      ⋂ r ∈ Finset.Ico (t + 1) k,
        {ω : AsyncSampleSpace N (fun _ ↦ d) | selectedAgent r ω ≠ i} := by
    ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biInter (Finset.Ico (t + 1) k) fun r _ ↦
    (measurableSet_eq_fun (measurable_selectedAgent r)
      (measurable_const : Measurable (fun _ : AsyncSampleSpace N (fun _ ↦ d) ↦ i))).compl

private lemma pairwiseDisjoint_lastActiveEvent {N d : ℕ} (i : Fin N) (k : ℕ) :
    Set.PairwiseDisjoint (Finset.range k : Set ℕ)
      (lastActiveEvent (N := N) (d := d) i k) := by
  intro t₁ ht₁ t₂ ht₂ hne
  change Disjoint (lastActiveEvent (N := N) (d := d) i k t₁)
    (lastActiveEvent (N := N) (d := d) i k t₂)
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h1.2 t₂ (Finset.mem_Ico.2 ⟨hlt, ht₂⟩) h2.1
  · exact h2.2 t₁ (Finset.mem_Ico.2 ⟨hlt, ht₁⟩) h1.1

private lemma indicator_lastActiveEvent_eq_noHitIco {N d : ℕ} (i : Fin N) (k t : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    (lastActiveEvent (N := N) (d := d) i k t).indicator (fun _ ↦ (1 : ℝ)) ω =
      noHitIco i (t + 1) k ω * (if selectedAgent t ω = i then (1 : ℝ) else 0) := by
  rw [noHitIco_eq_ite]
  by_cases h1 : selectedAgent t ω = i <;>
    by_cases h2 : ∀ r ∈ Finset.Ico (t + 1) k, selectedAgent r ω ≠ i
  · have hmem : ω ∈ lastActiveEvent (N := N) (d := d) i k t := ⟨h1, h2⟩
    rw [Set.indicator_of_mem hmem,
      ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot h2),
      ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot h1), mul_one]
  · have hnot : ω ∉ lastActiveEvent (N := N) (d := d) i k t := fun hmem ↦ h2 hmem.2
    rw [Set.indicator_of_notMem hnot,
      ite_eq_right_iff.2 fun hpos ↦ False.elim (h2 hpos),
      ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot h1), zero_mul]
  · have hnot : ω ∉ lastActiveEvent (N := N) (d := d) i k t := fun hmem ↦ h1 hmem.1
    rw [Set.indicator_of_notMem hnot,
      ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot h2),
      ite_eq_right_iff.2 fun hpos ↦ False.elim (h1 hpos), mul_zero]
  · have hnot : ω ∉ lastActiveEvent (N := N) (d := d) i k t := fun hmem ↦ h1 hmem.1
    rw [Set.indicator_of_notMem hnot,
      ite_eq_right_iff.2 fun hpos ↦ False.elim (h2 hpos),
      ite_eq_right_iff.2 fun hpos ↦ False.elim (h1 hpos), mul_zero]

private lemma norm_sq_lastActivePerturb_eq_sum {N d : ℕ} (i : Fin N) (k : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    ‖lastActivePerturb i k ω‖ ^ 2 =
      ∑ t ∈ Finset.range k,
        (lastActiveEvent (N := N) (d := d) i k t).indicator
          (fun ω' ↦ ‖samplePerturb t ω' i‖ ^ 2) ω := by
  dsimp only [lastActivePerturb]
  split_ifs with h
  · set S := Finset.filter (fun s ↦ selectedAgent s ω = i) (Finset.range k)
    set t₀ := S.max' h
    have ht₀_mem := Finset.max'_mem S h
    rw [Finset.mem_filter, Finset.mem_range] at ht₀_mem
    have hω_in : ω ∈ lastActiveEvent (N := N) (d := d) i k t₀ := by
      refine ⟨ht₀_mem.2, fun r hr hri ↦ ?_⟩
      rw [Finset.mem_Ico] at hr
      have hle := Finset.le_max' S r (Finset.mem_filter.2 ⟨Finset.mem_range.2 hr.2, hri⟩)
      omega
    rw [Finset.sum_eq_single t₀ (fun t ht hne ↦ Set.indicator_of_notMem
        (fun (hmem : ω ∈ lastActiveEvent (N := N) (d := d) i k t) ↦
          Set.disjoint_left.1 (pairwiseDisjoint_lastActiveEvent (N := N) (d := d) i k ht
            (Finset.mem_range.2 ht₀_mem.1) hne) hmem hω_in) _)
      (fun ht₀ ↦ absurd (Finset.mem_range.2 ht₀_mem.1) ht₀),
      Set.indicator_of_mem hω_in]
  · rw [norm_zero, sq, mul_zero]
    exact (Finset.sum_eq_zero fun t ht ↦
      Set.indicator_of_notMem
        (fun (hmem : ω ∈ lastActiveEvent (N := N) (d := d) i k t) ↦
          False.elim (h ⟨t, Finset.mem_filter.2 ⟨ht, hmem.1⟩⟩)) _).symm

private lemma measurable_noHitIco {N d : ℕ} (i : Fin N) (a b : ℕ) :
    Measurable (noHitIco (N := N) (d := d) i a b) := by
  classical
  exact Finset.measurable_prod (Finset.Ico a b) fun r _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_selectedAgent r) measurable_const)
      measurable_const measurable_const

private lemma indepFun_noHitIco_and_prefix {N d : ℕ} (p : PMF (Fin N)) (i : Fin N)
    {a b : ℕ} (_hab : a ≤ b)
    {g : (Finset.range a → Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))) → ℝ}
    (hg : Measurable g) :
    ProbabilityTheory.IndepFun (noHitIco (N := N) (d := d) i a b)
      (g ∘ (Finset.range a).restrict) (asyncMeasure p (fun _ ↦ d)) := by
  classical
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
  let gIco : (Finset.Ico a b → Step) → ℝ :=
    fun η ↦ ∏ r : Finset.Ico a b, if (η r).1 = i then (0 : ℝ) else 1
  have hgIco : Measurable gIco := Finset.measurable_prod Finset.univ fun r _ ↦
    Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply r)) measurable_const)
      measurable_const measurable_const
  have hcomp : noHitIco (N := N) (d := d) i a b = gIco ∘ (Finset.Ico a b).restrict := by
    ext ω
    exact (Finset.prod_coe_sort (Finset.Ico a b)
      fun r ↦ if (ω r).1 = i then (0 : ℝ) else 1).symm
  rw [hcomp]
  exact (indepFun_restrict_range_Ico (n := fun _ ↦ d) p a b).symm.comp hgIco hg

private lemma indepFun_noHitIco_mul_prefix_and_samplePerturb_k {N d : ℕ} (p : PMF (Fin N))
    (i : Fin N) {a k : ℕ} (hak : a ≤ k)
    {g : (Finset.range a → Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))) → ℝ}
    (hg : Measurable g) :
    ProbabilityTheory.IndepFun
      (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        noHitIco i a k ω * g ((Finset.range a).restrict ω))
      (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ ‖samplePerturb k ω i‖ ^ 2)
      (asyncMeasure p (fun _ ↦ d)) := by
  classical
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
  let res : (Finset.range k → Step) → (Finset.range a → Step) :=
    fun η u ↦ η ⟨u.1, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 u.2) hak)⟩
  have hres : Measurable res := Measurable.of_eval fun u ↦
    measurable_pi_apply (⟨u.1, Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 u.2) hak)⟩ : Finset.range k)
  let gPref : (Finset.range k → Step) → ℝ :=
    fun η ↦ (∏ r : Finset.Ico a k,
      if (η ⟨r.1, Finset.mem_range.2 (Finset.mem_Ico.1 r.2).2⟩).1 = i then (0 : ℝ) else 1) *
      g (res η)
  have hgPref : Measurable gPref :=
    (Finset.measurable_prod Finset.univ fun r _ ↦
      Measurable.ite
        (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply
          (⟨r.1, Finset.mem_range.2 (Finset.mem_Ico.1 r.2).2⟩ : Finset.range k)))
          measurable_const)
        measurable_const measurable_const).mul (hg.comp hres)
  have hcomp1 : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      noHitIco i a k ω * g ((Finset.range a).restrict ω)) =
      gPref ∘ (Finset.range k).restrict := by
    ext ω
    dsimp only [Function.comp_apply, gPref, res]
    congr 1
    exact (Finset.prod_coe_sort (Finset.Ico a k)
      fun r ↦ if (ω r).1 = i then (0 : ℝ) else 1).symm
  have hcomp2 : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ ‖samplePerturb k ω i‖ ^ 2) =
      (fun s : Step ↦ ‖s.2 i‖ ^ 2) ∘ fun ω ↦ ω k := rfl
  rw [hcomp1, hcomp2]
  exact (indepFun_restrict_range_step (n := fun _ ↦ d) p k).comp hgPref
    (((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2)

private lemma integral_noHitIco_mul_step_eq {N d : ℕ} (p : PMF (Fin N)) (i : Fin N)
    {t k : ℕ} (htk : t < k)
    {ψ : Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d)) → ℝ} (hψ : Measurable ψ) :
    ∫ ω : AsyncSampleSpace N (fun _ ↦ d), noHitIco i (t + 1) k ω * ψ (ω t)
        ∂(asyncMeasure p (fun _ ↦ d)) =
      (∫ ω : AsyncSampleSpace N (fun _ ↦ d), noHitIco i (t + 1) k ω
          ∂(asyncMeasure p (fun _ ↦ d))) *
        ∫ ω : AsyncSampleSpace N (fun _ ↦ d), ψ (ω t) ∂(asyncMeasure p (fun _ ↦ d)) := by
  let idx : Finset.range (t + 1) := ⟨t, Finset.mem_range.2 (Nat.lt_succ_self t)⟩
  exact (indepFun_noHitIco_and_prefix p i htk
    (hψ.comp (measurable_pi_apply idx))).integral_fun_mul_eq_mul_integral
    (measurable_noHitIco i (t + 1) k).aestronglyMeasurable
    (hψ.comp (measurable_pi_apply t)).aestronglyMeasurable

private lemma integral_lastActivePerturb_sq_mul_norm_sq_le {N d : ℕ} (p : PMF (Fin N))
    (i : Fin N) (k : ℕ) :
    ∫ ω : AsyncSampleSpace N (fun _ ↦ d), ‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2
        ∂(asyncMeasure p (fun _ ↦ d)) ≤ (d : ℝ) ^ 2 := by
  classical
  let P := asyncMeasure p (fun _ ↦ d)
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
  have hpt : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      ‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2) =
      fun ω ↦ ∑ t ∈ Finset.range k,
        (lastActiveEvent (N := N) (d := d) i k t).indicator
          (fun ω' ↦ ‖samplePerturb t ω' i‖ ^ 2 * ‖samplePerturb k ω' i‖ ^ 2) ω := by
    ext ω; rw [norm_sq_lastActivePerturb_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hω : ω ∈ lastActiveEvent (N := N) (d := d) i k t <;> simp [hω]
  have hint_term : ∀ t ∈ Finset.range k,
      Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        (lastActiveEvent (N := N) (d := d) i k t).indicator
          (fun ω' ↦ ‖samplePerturb t ω' i‖ ^ 2 * ‖samplePerturb k ω' i‖ ^ 2) ω) P := fun t _ ↦
    ((memLp_two_norm_sq_samplePerturb p t i).integrable_mul
      (memLp_two_norm_sq_samplePerturb p k i)).indicator (measurableSet_lastActiveEvent i k t)
  rw [hpt, integral_finsetSum (Finset.range k) hint_term]
  have hterm_eq : ∀ t ∈ Finset.range k,
      ∫ ω : AsyncSampleSpace N (fun _ ↦ d),
        (lastActiveEvent (N := N) (d := d) i k t).indicator
          (fun ω' ↦ ‖samplePerturb t ω' i‖ ^ 2 * ‖samplePerturb k ω' i‖ ^ 2) ω ∂P =
        (P (lastActiveEvent (N := N) (d := d) i k t)).toReal * (d : ℝ) ^ 2 := by
    intro t ht
    rw [Finset.mem_range] at ht
    let ψ₁ : Step → ℝ := fun s ↦ if s.1 = i then 1 else 0
    let ψ₂ : Step → ℝ := fun s ↦ (if s.1 = i then (1 : ℝ) else 0) * ‖s.2 i‖ ^ 2
    have hψ₁ : Measurable ψ₁ :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const measurable_const
    have hψ₂ : Measurable ψ₂ :=
      hψ₁.mul (((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2)
    have hind_eq : ∀ ω : AsyncSampleSpace N (fun _ ↦ d),
        (lastActiveEvent (N := N) (d := d) i k t).indicator
          (fun ω' ↦ ‖samplePerturb t ω' i‖ ^ 2 * ‖samplePerturb k ω' i‖ ^ 2) ω =
        (noHitIco i (t + 1) k ω * ψ₂ (ω t)) * ‖samplePerturb k ω i‖ ^ 2 := by
      intro ω
      have h1 := indicator_lastActiveEvent_eq_noHitIco (N := N) (d := d) i k t ω
      have h1' : (lastActiveEvent (N := N) (d := d) i k t).indicator (fun _ ↦ (1 : ℝ)) ω =
          noHitIco i (t + 1) k ω * ψ₁ (ω t) := by
        dsimp only [ψ₁]
        rw [selectedAgent_def] at h1
        exact h1
      by_cases hω : ω ∈ lastActiveEvent (N := N) (d := d) i k t
      · simp only [Set.indicator_of_mem hω] at h1' ⊢
        calc ‖samplePerturb t ω i‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2
            = (1 * ‖samplePerturb t ω i‖ ^ 2) * ‖samplePerturb k ω i‖ ^ 2 := by ring
          _ = ((noHitIco i (t + 1) k ω * ψ₁ (ω t)) * ‖samplePerturb t ω i‖ ^ 2) *
                ‖samplePerturb k ω i‖ ^ 2 := by rw [← h1']
          _ = (noHitIco i (t + 1) k ω * ψ₂ (ω t)) * ‖samplePerturb k ω i‖ ^ 2 := by
              dsimp only [ψ₁, ψ₂, samplePerturb_def]; ring
      · simp only [Set.indicator_of_notMem hω] at h1' ⊢
        calc (0 : ℝ)
            = ((0 : ℝ) * ‖samplePerturb t ω i‖ ^ 2) * ‖samplePerturb k ω i‖ ^ 2 := by ring
          _ = ((noHitIco i (t + 1) k ω * ψ₁ (ω t)) * ‖samplePerturb t ω i‖ ^ 2) *
                ‖samplePerturb k ω i‖ ^ 2 := by rw [← h1']
          _ = (noHitIco i (t + 1) k ω * ψ₂ (ω t)) * ‖samplePerturb k ω i‖ ^ 2 := by
              dsimp only [ψ₁, ψ₂, samplePerturb_def]; ring
    have hprob_eq : (P (lastActiveEvent (N := N) (d := d) i k t)).toReal =
        (∫ ω, noHitIco i (t + 1) k ω ∂P) * (∫ ω, ψ₁ (ω t) ∂P) := by
      change Measure.real P (lastActiveEvent (N := N) (d := d) i k t) = _
      rw [← integral_indicator_one (measurableSet_lastActiveEvent i k t)]
      change ∫ ω, (lastActiveEvent (N := N) (d := d) i k t).indicator
          (fun _ ↦ (1 : ℝ)) ω ∂P = _
      rw [integral_congr_ae (Eventually.of_forall
          (indicator_lastActiveEvent_eq_noHitIco (N := N) (d := d) i k t))]
      exact integral_noHitIco_mul_step_eq p i ht hψ₁
    have hsplit12_3 : ∫ ω, (noHitIco i (t + 1) k ω * ψ₂ (ω t)) *
          ‖samplePerturb k ω i‖ ^ 2 ∂P =
        (∫ ω, noHitIco i (t + 1) k ω * ψ₂ (ω t) ∂P) *
          ∫ ω, ‖samplePerturb k ω i‖ ^ 2 ∂P := by
      let idx : Finset.range (t + 1) := ⟨t, Finset.mem_range.2 (Nat.lt_succ_self t)⟩
      exact (indepFun_noHitIco_mul_prefix_and_samplePerturb_k p i ht
        (hψ₂.comp (measurable_pi_apply idx))).integral_fun_mul_eq_mul_integral
        ((measurable_noHitIco i (t + 1) k).mul
          (hψ₂.comp (measurable_pi_apply t))).aestronglyMeasurable
        ((measurable_samplePerturb k i).norm.pow_const 2).aestronglyMeasurable
    have hstep_indep : ProbabilityTheory.IndepFun
        (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ ψ₁ (ω t))
        (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ ‖samplePerturb t ω i‖ ^ 2) P :=
      (indepFun_selectedAgent_samplePerturb p t i).comp
        (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
          measurable_const measurable_const)
        (measurable_id.norm.pow_const 2)
    have hψ₂_split : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ ψ₂ (ω t)) =
        fun ω ↦ ψ₁ (ω t) * ‖samplePerturb t ω i‖ ^ 2 := rfl
    rw [integral_congr_ae (Eventually.of_forall hind_eq), hsplit12_3,
      integral_noHitIco_mul_step_eq p i ht hψ₂, hψ₂_split,
      hstep_indep.integral_fun_mul_eq_mul_integral
        (hψ₁.comp (measurable_pi_apply t)).aestronglyMeasurable
        ((measurable_samplePerturb t i).norm.pow_const 2).aestronglyMeasurable,
      integral_norm_sq_samplePerturb p t i, integral_norm_sq_samplePerturb p k i]
    have hassoc : (∫ ω, noHitIco i (t + 1) k ω ∂P) * ((∫ ω, ψ₁ (ω t) ∂P) * (d : ℝ)) * (d : ℝ) =
        ((∫ ω, noHitIco i (t + 1) k ω ∂P) * (∫ ω, ψ₁ (ω t) ∂P)) * (d : ℝ) ^ 2 := by ring
    rw [hassoc, ← hprob_eq]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
  have hsum_prob : ∑ t ∈ Finset.range k, (P (lastActiveEvent (N := N) (d := d) i k t)).toReal ≤
      1 := by
    have hne : ∀ t ∈ Finset.range k, P (lastActiveEvent (N := N) (d := d) i k t) ≠ ⊤ :=
      fun t _ ↦ measure_ne_top P _
    rw [← ENNReal.toReal_sum hne,
      ← measure_biUnion_finset (pairwiseDisjoint_lastActiveEvent (N := N) (d := d) i k)
        (fun t _ ↦ measurableSet_lastActiveEvent i k t)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  calc (∑ t ∈ Finset.range k, (P (lastActiveEvent (N := N) (d := d) i k t)).toReal) *
          (d : ℝ) ^ 2
      ≤ 1 * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsum_prob (sq_nonneg _)
    _ = (d : ℝ) ^ 2 := one_mul _

private lemma integral_noHitIco_eq {N d : ℕ} (p : PMF (Fin N)) (i : Fin N)
    (a b : ℕ) (hab : a ≤ b) :
    ∫ ω : AsyncSampleSpace N (fun _ ↦ d), noHitIco i a b ω ∂(asyncMeasure p (fun _ ↦ d)) =
      (1 - (p i).toReal) ^ (b - a) := by
  classical
  let P := asyncMeasure p (fun _ ↦ d)
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.1 hab; simp [noHitIco]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp [noHitIco]
    · have hab' : a ≤ b := Nat.lt_succ_iff.1 hab_lt
      rw [show b + 1 - a = (b - a) + 1 by omega, pow_succ]
      have hpt : noHitIco (N := N) (d := d) i a (b + 1) =
          fun ω ↦ noHitIco i a b ω * (if selectedAgent b ω = i then (0 : ℝ) else 1) := by
        ext ω; dsimp only [noHitIco]
        rw [Nat.Ico_succ_right_eq_insert_Ico hab', Finset.prod_insert (by simp)]; ring
      have hindep : ProbabilityTheory.IndepFun (noHitIco (N := N) (d := d) i a b)
          (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
            if selectedAgent b ω = i then (0 : ℝ) else 1) P := by
        have hcomp2 : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
            if selectedAgent b ω = i then (0 : ℝ) else 1) =
            (fun s : Step ↦ if s.1 = i then (0 : ℝ) else 1) ∘ fun ω ↦ ω b := rfl
        have hcomp1 : noHitIco (N := N) (d := d) i a b =
            (fun η : Finset.range b → Step ↦
              ∏ r : Finset.Ico a b,
                if (η ⟨r.1, Finset.mem_range.2 (Finset.mem_Ico.1 r.2).2⟩).1 = i
                then (0 : ℝ) else 1) ∘ (Finset.range b).restrict := by
          ext ω
          exact (Finset.prod_coe_sort (Finset.Ico a b)
            fun r ↦ if (ω r).1 = i then (0 : ℝ) else 1).symm
        rw [hcomp1, hcomp2]
        exact (indepFun_restrict_range_step (n := fun _ ↦ d) p b).comp
          (Finset.measurable_prod Finset.univ fun r _ ↦
            Measurable.ite (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply
              (⟨r.1, Finset.mem_range.2 (Finset.mem_Ico.1 r.2).2⟩ : Finset.range b)))
              measurable_const) measurable_const measurable_const)
          (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
            measurable_const measurable_const)
      have hm2 : Measurable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
          if selectedAgent b ω = i then (0 : ℝ) else 1) :=
        Measurable.ite (measurableSet_eq_fun (measurable_selectedAgent b) measurable_const)
          measurable_const measurable_const
      rw [hpt, hindep.integral_fun_mul_eq_mul_integral
        (measurable_noHitIco i a b).aestronglyMeasurable hm2.aestronglyMeasurable, ih hab']
      have hb_eq : ∫ ω, (if selectedAgent b ω = i then (0 : ℝ) else 1) ∂P =
          1 - (p i).toReal := by
        change ∫ ω, ((fun j : Fin N ↦ if j = i then (0 : ℝ) else 1) ∘ selectedAgent b) ω ∂P =
          1 - (p i).toReal
        have hdiscr : Measurable (fun j : Fin N ↦ if j = i then (0 : ℝ) else 1) :=
          Measurable.of_discrete
        rw [(selectedAgent_hasLaw p b).integral_comp hdiscr.aestronglyMeasurable,
          PMF.integral_eq_sum]
        simp only [smul_eq_mul]
        have hadd : (∑ j : Fin N, (p j).toReal * (if j = i then (0 : ℝ) else 1)) +
            (p i).toReal = ∑ j : Fin N, (p j).toReal := by
          have hsingle : (p i).toReal = ∑ j : Fin N, if j = i then (p j).toReal else 0 := by simp
          rw [hsingle, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i <;> simp [hj]
        linarith [sum_pmf_toReal p]
      rw [hb_eq]

private lemma exists_measurable_stepDiff_prefix {N d : ℕ}
    {f : UniformBlockEuclidean N d → ℝ} (hf : Measurable f)
    (μ α : Fin N → ℝ) (x₀ : UniformBlockEuclidean N d) {k s : ℕ} (hs : s < k) :
    ∃ gRange :
        (Finset.range (k - s) → Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))) → ℝ,
      Measurable gRange ∧
      (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        ‖asyncIterate f μ α x₀ (k - s) ω - asyncIterate f μ α x₀ (k - (s + 1)) ω‖ ^ 2) =
      gRange ∘ (Finset.range (k - s)).restrict := by
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin d))
  have hk_sub : k - (s + 1) ≤ k - s := by omega
  let res : (Finset.range (k - s) → Step) → (Finset.range (k - (s + 1)) → Step) :=
    fun η u ↦ η ⟨u.1, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 u.2) hk_sub)⟩
  have hres : Measurable res := Measurable.of_eval fun u ↦
    measurable_pi_apply (⟨u.1, Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 u.2) hk_sub)⟩ : Finset.range (k - s))
  refine ⟨fun η ↦ ‖(asyncStatePrefix f μ α x₀ (k - s) η).1 -
      (asyncStatePrefix f μ α x₀ (k - (s + 1)) (res η)).1‖ ^ 2, ?_, ?_⟩
  · exact ((measurable_fst.comp (measurable_asyncStatePrefix hf μ α x₀ (k - s))).sub
      (measurable_fst.comp
        ((measurable_asyncStatePrefix hf μ α x₀ (k - (s + 1))).comp hres))).norm.pow_const 2
  · ext ω; simp only [Function.comp_apply, res, asyncIterate_eq_prefix]; rfl

private lemma integrable_age_indicator_mul_step_sq_mul_norm_sq {N d : ℕ} (p : PMF (Fin N))
    {L₀ L₁ fStar : ℝ} {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N)
    {k s : ℕ} (hs : s < k) :
    let μ' : Fin N → ℝ := fun _ ↦ μ
    let α' : Fin N → ℝ := fun _ ↦ α
    Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
        ‖asyncIterate f μ' α' x₀ (k - s) ω - asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
        ‖samplePerturb k ω i‖ ^ 2) (asyncMeasure p (fun _ ↦ d)) := by
  intro μ' α'
  let P := asyncMeasure p (fun _ ↦ d)
  let X₂ : AsyncSampleSpace N (fun _ ↦ d) → ℝ :=
    fun ω ↦ ‖asyncIterate f μ' α' x₀ (k - s) ω - asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2
  have hpt : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
        ‖asyncIterate f μ' α' x₀ (k - s) ω - asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
        ‖samplePerturb k ω i‖ ^ 2) =
      fun ω ↦ (noHitIco i (k - s) k ω * X₂ ω) * ‖samplePerturb k ω i‖ ^ 2 := by
    ext ω; simp only [X₂, indicator_lastActiveAge_eq_noHitIco i hs ω]
  rw [hpt]
  have hX₂_int := integrable_sq_of_memLp_real
    ((memLp_two_asyncIterate p h.lipschitz_bound (fun _ ↦ hμ) α' x₀ (k - s)).sub
      (memLp_two_asyncIterate p h.lipschitz_bound (fun _ ↦ hμ) α' x₀ (k - (s + 1)))).norm
  have hX₂_meas : Measurable X₂ :=
    ((measurable_asyncIterate h.measurable μ' α' x₀ (k - s)).sub
      (measurable_asyncIterate h.measurable μ' α' x₀ (k - (s + 1)))).norm.pow_const 2
  have hX₁₂_int : Integrable (fun ω ↦ noHitIco i (k - s) k ω * X₂ ω) P := by
    refine hX₂_int.mono' ((measurable_noHitIco i (k - s) k).mul hX₂_meas).aestronglyMeasurable ?_
    filter_upwards with ω
    have hle1 : |noHitIco i (k - s) k ω| ≤ 1 := by
      rw [noHitIco_eq_ite]; split_ifs <;> norm_num
    have hX₂_nn : 0 ≤ X₂ ω := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hX₂_nn]
    exact mul_le_of_le_one_left hX₂_nn hle1
  obtain ⟨gRange, hgRange, hX₂_eq⟩ := exists_measurable_stepDiff_prefix h.measurable μ' α' x₀ hs
  have hindep := indepFun_noHitIco_mul_prefix_and_samplePerturb_k p i (Nat.sub_le k s) hgRange
  have hX₂_pt : ∀ ω : AsyncSampleSpace N (fun _ ↦ d),
      X₂ ω = gRange ((Finset.range (k - s)).restrict ω) :=
    fun ω ↦ congr_fun hX₂_eq ω
  simp_rw [← hX₂_pt] at hindep
  exact hindep.integrable_mul hX₁₂_int
    (integrable_sq_of_memLp_real (memLp_two_norm_samplePerturb p k i))

private lemma integral_age_indicator_mul_step_sq_mul_norm_sq_eq {N d : ℕ} (p : PMF (Fin N))
    {L₀ L₁ fStar : ℝ} {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N) {k s : ℕ} (hs : s < k) :
    let μ' : Fin N → ℝ := fun _ ↦ μ
    let α' : Fin N → ℝ := fun _ ↦ α
    ∫ ω : AsyncSampleSpace N (fun _ ↦ d),
        (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
          ‖asyncIterate f μ' α' x₀ (k - s) ω - asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
          ‖samplePerturb k ω i‖ ^ 2 ∂(asyncMeasure p (fun _ ↦ d)) =
      (d : ℝ) * (1 - (p i).toReal) ^ s * α ^ 2 *
        ∫ ω : AsyncSampleSpace N (fun _ ↦ d),
          ‖asyncGradEst f μ' α' x₀ (selectedAgent (k - s - 1) ω) (k - s - 1) ω‖ ^ 2
            ∂(asyncMeasure p (fun _ ↦ d)) := by
  intro μ' α'
  let P := asyncMeasure p (fun _ ↦ d)
  let X₂ : AsyncSampleSpace N (fun _ ↦ d) → ℝ :=
    fun ω ↦ ‖asyncIterate f μ' α' x₀ (k - s) ω - asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2
  have hpt : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
        ‖asyncIterate f μ' α' x₀ (k - s) ω - asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
        ‖samplePerturb k ω i‖ ^ 2) =
      fun ω ↦ (noHitIco i (k - s) k ω * X₂ ω) * ‖samplePerturb k ω i‖ ^ 2 := by
    ext ω; simp only [X₂, indicator_lastActiveAge_eq_noHitIco i hs ω]
  have hX₂_meas : Measurable X₂ :=
    ((measurable_asyncIterate h.measurable μ' α' x₀ (k - s)).sub
      (measurable_asyncIterate h.measurable μ' α' x₀ (k - (s + 1)))).norm.pow_const 2
  obtain ⟨gRange, hgRange, hX₂_eq⟩ := exists_measurable_stepDiff_prefix h.measurable μ' α' x₀ hs
  have hX₂_pt : ∀ ω : AsyncSampleSpace N (fun _ ↦ d),
      X₂ ω = gRange ((Finset.range (k - s)).restrict ω) :=
    fun ω ↦ congr_fun hX₂_eq ω
  have hindep12_3 := indepFun_noHitIco_mul_prefix_and_samplePerturb_k p i (Nat.sub_le k s) hgRange
  have hindep1_2 := indepFun_noHitIco_and_prefix p i (Nat.sub_le k s) hgRange
  simp_rw [← hX₂_pt] at hindep12_3
  rw [← hX₂_eq] at hindep1_2
  rw [hpt,
    hindep12_3.integral_fun_mul_eq_mul_integral
      ((measurable_noHitIco i (k - s) k).mul hX₂_meas).aestronglyMeasurable
      ((measurable_samplePerturb k i).norm.pow_const 2).aestronglyMeasurable,
    hindep1_2.integral_fun_mul_eq_mul_integral
      (measurable_noHitIco i (k - s) k).aestronglyMeasurable hX₂_meas.aestronglyMeasurable]
  have hX₁_int : ∫ ω, noHitIco (N := N) (d := d) i (k - s) k ω ∂P = (1 - (p i).toReal) ^ s := by
    simpa [show k - (k - s) = s by omega] using
      integral_noHitIco_eq p i (k - s) k (Nat.sub_le k s)
  have hX₂_step : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
      ‖asyncIterate f μ' α' x₀ (k - s) ω - asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2) =
      fun ω ↦ α ^ 2 *
        ‖asyncGradEst f μ' α' x₀ (selectedAgent (k - s - 1) ω) (k - s - 1) ω‖ ^ 2 := by
    ext ω
    rw [show k - s = (k - s - 1) + 1 by omega, show k - (s + 1) = k - s - 1 by omega,
      asyncIterate_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    rfl
  rw [hX₁_int, integral_norm_sq_samplePerturb p k i]
  change (1 - (p i).toReal) ^ s * (∫ ω : AsyncSampleSpace N (fun _ ↦ d),
      ‖asyncIterate f μ' α' x₀ (k - s) ω - asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 ∂P) *
      (d : ℝ) = _
  rw [hX₂_step, integral_const_mul]
  ring

private lemma pointwise_asyncGradEst_succ_sq_le {N d : ℕ}
    {f : UniformBlockEuclidean N d → ℝ} {L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hf : ∀ x y : UniformBlockEuclidean N d, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N) (k : ℕ)
    (ω : AsyncSampleSpace N (fun _ ↦ d)) :
    let μ' : Fin N → ℝ := fun _ ↦ μ
    let α' : Fin N → ℝ := fun _ ↦ α
    ‖asyncGradEst f μ' α' x₀ i k ω‖ ^ 2 ≤
      (2 * L₀ ^ 2 / μ ^ 2) *
        ((k : ℝ) * ∑ s ∈ Finset.range k,
          (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
            ‖asyncIterate f μ' α' x₀ (k - s) ω -
              asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
            ‖samplePerturb k ω i‖ ^ 2) +
        (4 * L₀ ^ 2 * ‖samplePerturb k ω i‖ ^ 4 +
          4 * L₀ ^ 2 * (‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2)) := by
  intro μ' α'
  have hy_eq := asyncPrevQuery_eq_lastActiveAge f μ' α' x₀ i k ω
  have hbase := norm_asyncGradEst_succ_sq_le hL₀ hf hμ i
    (asyncIterate f μ' α' x₀ k ω)
    (asyncIterate f μ' α' x₀ (k - lastActiveAge i k ω) ω)
    (samplePerturb k ω i) (lastActivePerturb i k ω)
  have htele := norm_sub_sq_le_sum_steps (fun t ↦ asyncIterate f μ' α' x₀ t ω)
    (lastActiveAge_le i k ω)
  have ha_mul : ‖asyncIterate f μ' α' x₀ k ω -
        asyncIterate f μ' α' x₀ (k - lastActiveAge i k ω) ω‖ ^ 2 *
        ‖samplePerturb k ω i‖ ^ 2 ≤
      (k : ℝ) * ∑ s ∈ Finset.range k,
        (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
          ‖asyncIterate f μ' α' x₀ (k - s) ω -
            asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
          ‖samplePerturb k ω i‖ ^ 2 := by
    calc ‖asyncIterate f μ' α' x₀ k ω -
            asyncIterate f μ' α' x₀ (k - lastActiveAge i k ω) ω‖ ^ 2 *
            ‖samplePerturb k ω i‖ ^ 2
        ≤ ((k : ℝ) * ∑ s ∈ Finset.range k,
            (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
              ‖asyncIterate f μ' α' x₀ (k - s) ω -
                asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2) *
            ‖samplePerturb k ω i‖ ^ 2 := mul_le_mul_of_nonneg_right htele (sq_nonneg _)
      _ = (k : ℝ) * ∑ s ∈ Finset.range k,
            (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
              ‖asyncIterate f μ' α' x₀ (k - s) ω -
                asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
              ‖samplePerturb k ω i‖ ^ 2 := by rw [mul_assoc, Finset.sum_mul]
  rw [asyncGradEst_def, hy_eq]
  have hbase' : ‖((f (asyncIterate f μ' α' x₀ k ω +
          μ' i • blockEmbed (n := fun _ ↦ d) i (samplePerturb k ω i)) -
        f (asyncIterate f μ' α' x₀ (k - lastActiveAge i k ω) ω +
          μ' i • blockEmbed (n := fun _ ↦ d) i (lastActivePerturb i k ω))) / μ' i) •
        blockEmbed (n := fun _ ↦ d) i (samplePerturb k ω i)‖ ^ 2 ≤
      (2 * L₀ ^ 2 / μ ^ 2) * (‖asyncIterate f μ' α' x₀ k ω -
        asyncIterate f μ' α' x₀ (k - lastActiveAge i k ω) ω‖ ^ 2 *
        ‖samplePerturb k ω i‖ ^ 2) +
        (4 * L₀ ^ 2 * ‖samplePerturb k ω i‖ ^ 4 +
          4 * L₀ ^ 2 * (‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2)) := by
    simpa [μ', add_assoc] using hbase
  exact hbase'.trans (by gcongr)

/-- Agent-wise recursive second-moment bound for the asynchronous residual-feedback gradient
estimator: for every agent `i : Fin N` and step `k : ℕ`,
`𝔼[‖G_{μ_i}(x_k)‖²] ≤ (2 d L₀² α² k / μ²) ∑_{m=0}^{k-1} (1 - pMin p)^m 𝔼[‖G_{μ̃}(x_{k-m-1})‖²]`
`+ 4 L₀² ((4 + d)² + d²)`. -/
theorem lemma_4_second_moments_agent {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d) (i : Fin N) (k : ℕ) :
    ∫ ω, ‖asyncGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ i k ω‖ ^ 2
        ∂(asyncMeasure p (fun _ ↦ d)) ≤
      (2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * (k : ℝ) / μ ^ 2) *
        ∑ m ∈ Finset.range k, (1 - pMin p) ^ m *
          expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p (k - m - 1) +
        4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) := by
  cases k with
  | zero => simpa using integral_asyncGradEst_zero_sq_le p h hμ α x₀ i
  | succ k' =>
    set k : ℕ := k' + 1
    let P := asyncMeasure p (fun _ ↦ d)
    let μ' : Fin N → ℝ := fun _ ↦ μ
    let α' : Fin N → ℝ := fun _ ↦ α
    have hL₀ := h.nonneg_lip
    have hLHS_int : Integrable (fun ω ↦ ‖asyncGradEst f μ' α' x₀ i k ω‖ ^ 2) P :=
      (memLp_two_asyncGradEst p h.lipschitz_bound (fun _ ↦ hμ) α' x₀ i k).norm.integrable_sq
    have h_a_term_int : ∀ s ∈ Finset.range k,
        Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
          (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
            ‖asyncIterate f μ' α' x₀ (k - s) ω -
              asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
            ‖samplePerturb k ω i‖ ^ 2) P :=
      fun s hs ↦ integrable_age_indicator_mul_step_sq_mul_norm_sq p h hμ α x₀ i
        (Finset.mem_range.1 hs)
    have h_a_sum_int : Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        (2 * L₀ ^ 2 / μ ^ 2) * ((k : ℝ) * ∑ s ∈ Finset.range k,
          (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
            ‖asyncIterate f μ' α' x₀ (k - s) ω -
              asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
            ‖samplePerturb k ω i‖ ^ 2)) P :=
      ((integrable_finsetSum_block _ h_a_term_int).const_mul (k : ℝ)).const_mul
        (2 * L₀ ^ 2 / μ ^ 2)
    have h_uk4_int : Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        ‖samplePerturb k ω i‖ ^ 4) P := by
      rw [show (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦ ‖samplePerturb k ω i‖ ^ 4) =
        fun ω ↦ (‖samplePerturb k ω i‖ ^ 2) ^ 2 from funext fun ω ↦ by ring]
      exact integrable_sq_of_memLp_real (memLp_two_norm_sq_samplePerturb p k i)
    have h_wm_int : Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        ‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2) P := by
      have hpt : (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
          ‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2) =
          fun ω ↦ ∑ t ∈ Finset.range k,
            (lastActiveEvent (N := N) (d := d) i k t).indicator
              (fun ω' ↦ ‖samplePerturb t ω' i‖ ^ 2 * ‖samplePerturb k ω' i‖ ^ 2) ω := by
        ext ω; rw [norm_sq_lastActivePerturb_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hω : ω ∈ lastActiveEvent (N := N) (d := d) i k t <;> simp [hω]
      rw [hpt]
      exact integrable_finsetSum_block _ fun t _ ↦
        ((memLp_two_norm_sq_samplePerturb p t i).integrable_mul
          (memLp_two_norm_sq_samplePerturb p k i)).indicator (measurableSet_lastActiveEvent i k t)
    have h_b_int : Integrable (fun ω : AsyncSampleSpace N (fun _ ↦ d) ↦
        4 * L₀ ^ 2 * ‖samplePerturb k ω i‖ ^ 4 +
          4 * L₀ ^ 2 * (‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2)) P :=
      (h_uk4_int.const_mul (4 * L₀ ^ 2)).add (h_wm_int.const_mul (4 * L₀ ^ 2))
    have hint_mono := integral_mono hLHS_int (h_a_sum_int.add h_b_int)
      (pointwise_asyncGradEst_succ_sq_le hL₀ h.lipschitz_bound hμ α x₀ i k)
    simp only [Pi.add_apply] at hint_mono
    rw [integral_add h_a_sum_int h_b_int,
      integral_add (h_uk4_int.const_mul (4 * L₀ ^ 2)) (h_wm_int.const_mul (4 * L₀ ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum (Finset.range k) h_a_term_int] at hint_mono
    have ha_sum_bound : (2 * L₀ ^ 2 / μ ^ 2) * ((k : ℝ) * ∑ s ∈ Finset.range k,
        ∫ ω, (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
          ‖asyncIterate f μ' α' x₀ (k - s) ω -
            asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
          ‖samplePerturb k ω i‖ ^ 2 ∂P) ≤
        (2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * (k : ℝ) / μ ^ 2) *
          ∑ m ∈ Finset.range k, (1 - pMin p) ^ m *
            expectedSqNormGradEst f μ' α' x₀ p (k - m - 1) := by
      have hterm_le : ∀ s ∈ Finset.range k,
          ∫ ω, (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
            ‖asyncIterate f μ' α' x₀ (k - s) ω -
              asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
            ‖samplePerturb k ω i‖ ^ 2 ∂P ≤
            (d : ℝ) * α ^ 2 * ((1 - pMin p) ^ s *
              expectedSqNormGradEst f μ' α' x₀ p (k - s - 1)) := by
        intro s hs
        rw [integral_age_indicator_mul_step_sq_mul_norm_sq_eq p h μ α x₀ i
          (Finset.mem_range.1 hs),
          integral_norm_sq_selected_gradEst_eq p h μ' α' (fun _ ↦ hμ) x₀ (k - s - 1)]
        have hp_nn : 0 ≤ 1 - (p i).toReal := by
          have hle1 : (p i).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one i)
          linarith
        have hpow_le := pow_le_pow_left₀ hp_nn (sub_le_sub_left (pMin_le p i) 1) s
        have hexp_nn := expectedSqNormGradEst_nonneg f μ' α' x₀ p (k - s - 1)
        calc (d : ℝ) * (1 - (p i).toReal) ^ s * α ^ 2 *
                expectedSqNormGradEst f μ' α' x₀ p (k - s - 1)
            = (d : ℝ) * α ^ 2 * ((1 - (p i).toReal) ^ s *
                expectedSqNormGradEst f μ' α' x₀ p (k - s - 1)) := by ring
          _ ≤ (d : ℝ) * α ^ 2 * ((1 - pMin p) ^ s *
                expectedSqNormGradEst f μ' α' x₀ p (k - s - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hexp_nn)
                (by positivity)
      calc (2 * L₀ ^ 2 / μ ^ 2) * ((k : ℝ) * ∑ s ∈ Finset.range k,
              ∫ ω, (if s + 1 ≤ lastActiveAge i k ω then (1 : ℝ) else 0) *
                ‖asyncIterate f μ' α' x₀ (k - s) ω -
                  asyncIterate f μ' α' x₀ (k - (s + 1)) ω‖ ^ 2 *
                ‖samplePerturb k ω i‖ ^ 2 ∂P)
          ≤ (2 * L₀ ^ 2 / μ ^ 2) * ((k : ℝ) * ∑ s ∈ Finset.range k,
              (d : ℝ) * α ^ 2 * ((1 - pMin p) ^ s *
                expectedSqNormGradEst f μ' α' x₀ p (k - s - 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (Nat.cast_nonneg k))
              (by positivity)
        _ = (2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * (k : ℝ) / μ ^ 2) *
              ∑ m ∈ Finset.range k, (1 - pMin p) ^ m *
                expectedSqNormGradEst f μ' α' x₀ p (k - m - 1) := by
            rw [← Finset.mul_sum]; ring
    have hb_sum_bound : 4 * L₀ ^ 2 * ∫ ω, ‖samplePerturb k ω i‖ ^ 4 ∂P +
        4 * L₀ ^ 2 * ∫ ω, ‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2 ∂P ≤
        4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) := by
      have h4 : ∫ ω : AsyncSampleSpace N (fun _ ↦ d), ‖samplePerturb k ω i‖ ^ 4 ∂P ≤
          (4 + (d : ℝ)) ^ 2 := by
        have h4' := integral_norm_pow_four_samplePerturb_le (d := d) p k i
        rwa [add_comm (d : ℝ) 4] at h4'
      have hL₀2 : 0 ≤ 4 * L₀ ^ 2 := by positivity
      calc 4 * L₀ ^ 2 * ∫ ω, ‖samplePerturb k ω i‖ ^ 4 ∂P +
              4 * L₀ ^ 2 * ∫ ω, ‖lastActivePerturb i k ω‖ ^ 2 * ‖samplePerturb k ω i‖ ^ 2 ∂P
          ≤ 4 * L₀ ^ 2 * (4 + (d : ℝ)) ^ 2 + 4 * L₀ ^ 2 * (d : ℝ) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left h4 hL₀2)
              (mul_le_mul_of_nonneg_left (integral_lastActivePerturb_sq_mul_norm_sq_le p i k) hL₀2)
        _ = 4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) := by ring
    exact hint_mono.trans (add_le_add ha_sum_bound hb_sum_bound)

/-- Recursive second-moment bound for the asynchronous residual-feedback gradient estimator
(Section 3 Lemma 4):
`𝔼[‖G_{μ̃}(x_k)‖²] ≤ (2 d L₀² α² k / μ²) ∑_{m=0}^{k-1} (1 - pMin p)^m 𝔼[‖G_{μ̃}(x_{k-m-1})‖²]`
`+ 4 L₀² ((4 + d)² + d²)`. -/
theorem lemma_4_second_moments {N d : ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : UniformBlockEuclidean N d → ℝ}
    {gradf : UniformBlockEuclidean N d → UniformBlockEuclidean N d}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (x₀ : UniformBlockEuclidean N d) (k : ℕ) :
    expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p k ≤
      (2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * (k : ℝ) / μ ^ 2) *
        ∑ m ∈ Finset.range k, (1 - pMin p) ^ m *
          expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p (k - m - 1) +
        4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2) := by
  rw [expectedSqNormGradEst_def]
  set RHS : ℝ :=
    (2 * (d : ℝ) * L₀ ^ 2 * α ^ 2 * (k : ℝ) / μ ^ 2) *
      ∑ m ∈ Finset.range k, (1 - pMin p) ^ m *
        expectedSqNormGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ p (k - m - 1) +
      4 * L₀ ^ 2 * ((4 + (d : ℝ)) ^ 2 + (d : ℝ) ^ 2)
  calc ∑ i : Fin N, (p i).toReal *
          ∫ ω, ‖asyncGradEst f (fun _ ↦ μ) (fun _ ↦ α) x₀ i k ω‖ ^ 2
            ∂(asyncMeasure p (fun _ ↦ d))
      ≤ ∑ i : Fin N, (p i).toReal * RHS :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (lemma_4_second_moments_agent p h hμ α x₀ i k) ENNReal.toReal_nonneg
    _ = (∑ i : Fin N, (p i).toReal) * RHS := (Finset.sum_mul Finset.univ _ RHS).symm
    _ = RHS := by rw [sum_pmf_toReal, one_mul]

/-- Concrete non-vacuity witness on `UniformBlockEuclidean 2 2`: instantiates `pMin`,
`expectedSqNormGradEst`, `expectedSqNormGradEst_zero_le`, and `lemma_4_second_moments` on a
non-constant `1`-Lipschitz, `1`-smooth objective with uniform activation distribution. -/
theorem exists_uniformBlock_secondMoment_witness :
    ∃ (p : PMF (Fin 2)) (f : UniformBlockEuclidean 2 2 → ℝ)
      (gradf : UniformBlockEuclidean 2 2 → UniformBlockEuclidean 2 2),
      IsSmoothLipschitzBoundedBelow 1 1 (-1) f gradf ∧
      pMin p = 1 / 2 ∧
      expectedSqNormGradEst f (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 p 0 ≤ 160 ∧
      expectedSqNormGradEst f (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 p 1 ≤ 320 := by
  let v : UniformBlockEuclidean 2 2 :=
    blockEmbed (n := fun _ ↦ 2) 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hv : ‖v‖ = 1 := by
    rw [(blockEmbed (n := fun _ ↦ 2) 0).norm_map]; simp [EuclideanSpace.single]
  let p : PMF (Fin 2) :=
    PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by simp [ENNReal.mul_inv_cancel])
  let f : UniformBlockEuclidean 2 2 → ℝ := fun x ↦ Real.cos ⟪v, x⟫
  let gradf : UniformBlockEuclidean 2 2 → UniformBlockEuclidean 2 2 :=
    fun x ↦ (-Real.sin ⟪v, x⟫) • v
  have hreg := isSmoothLipschitzBoundedBelow_cos_inner hv
  have hpmin : pMin p = 1 / 2 := by
    rw [pMin_def, dite_eq_left (finset_univ_nonempty_of_pmf p)]
    refine le_antisymm
      ((Finset.inf'_le (fun j : Fin 2 ↦ (p j).toReal) (Finset.mem_univ 0)).trans_eq (by simp [p]))
      ((Finset.le_inf'_iff _ _).2 fun j _ ↦ by simp [p])
  have h0 : expectedSqNormGradEst f (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 p 0 ≤ 160 := by
    have hbound := expectedSqNormGradEst_zero_le p hreg one_ne_zero (1 / 2) 0
    norm_num at hbound; exact hbound
  have h1 : expectedSqNormGradEst f (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 p 1 ≤ 320 := by
    have hrec := lemma_4_second_moments p hreg one_ne_zero (1 / 2) 0 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.sub_self,
      Nat.cast_ofNat, Nat.cast_one, one_pow, mul_one, div_one] at hrec
    linarith
  exact ⟨p, f, gradf, hreg, hpmin, h0, h1⟩

end SecondMomentBound

end Papers.arxiv_2109_13866

end
